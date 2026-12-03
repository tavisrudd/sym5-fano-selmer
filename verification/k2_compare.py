"""K2: compare graph functionals of the Fano classes A, B with the descent kernel units.

Theorem under test: the reductions mod 7 of A and B span the two-dimensional
unit kernel of the original descent.  With nu_p the normalized i=2 functional of
the kernel basis (k2_descent_rows.json) and lambda_p the graph functional
(k2_graph_rows.json), the theorem predicts a 2x2 matrix C over F_7, independent
of p, with (lambda_p(A), lambda_p(B)) = C nu_p for every prime p, and C
invertible.  Equivalently the stacked matrix [nu_p | lambda_p] has rank two.

Usage (from the repository root):
  sage -python k2_compare.py > k2_compare.json
"""
import json
from pathlib import Path

from sage.all import GF, matrix, vector

HERE = Path(__file__).resolve().parent
ORIG = HERE
F7 = GF(7)


def main():
    descent = json.loads((HERE / "k2_descent_rows.json").read_text())["graph_prime_rows"]
    graph = {r["p"]: r for r in json.loads((HERE / "k2_graph_rows.json").read_text())["rows"]}

    # The recomputed graph entries reproduce the published ones (original, read only).
    published = json.loads((ORIG / "rational_pair_97.json").read_text())
    entries = {(r["p"], r["column"]): r for r in published["minimal_model_nonzero_entries"]}
    assert published["row_at_23"][0] is None and graph[23]["A"]["log_mod_7"] == 0
    assert graph[23]["B"]["point"] == entries[23, "B"]["point"]
    assert graph[23]["B"]["log_mod_7"] == entries[23, "B"]["log_mod_7"] == 1
    assert graph[97]["A"]["point"] == entries[97, "A"]["point"]
    assert graph[97]["A"]["log_mod_7"] == entries[97, "A"]["log_mod_7"] == 3

    primes = sorted(graph)
    nu = {p: vector(F7, descent[str(p)]["nu"]) for p in primes}
    lam = {p: vector(F7, [graph[p]["A"]["log_mod_7"], graph[p]["B"]["log_mod_7"]])
           for p in primes}
    stacked = matrix(F7, [list(nu[p]) + list(lam[p]) for p in primes])
    descent_rank = matrix(F7, [nu[p] for p in primes]).rank()
    graph_rank = matrix(F7, [lam[p] for p in primes]).rank()
    out = {"primes": primes,
           "rows": {str(p): {"nu_kernel": list(map(int, nu[p])), "graph_AB": list(map(int, lam[p]))}
                    for p in primes},
           "descent_rank": int(descent_rank), "graph_rank": int(graph_rank),
           "stacked_rank": int(stacked.rank())}

    # Fit C on the two published primes only, then predict the rest.
    fit = [23, 97]
    basis = matrix(F7, [nu[p] for p in fit])
    assert basis.det() != 0
    a = basis.solve_right(vector(F7, [lam[p][0] for p in fit]))
    out["A_in_kernel_basis_from_23_97"] = list(map(int, a))
    predictions = {}
    for p in primes:
        predictions[str(p)] = {"A_predicted": int(a.dot_product(nu[p])),
                               "A_observed": int(lam[p][0])}
    # B: fit on 23 and 97 (the B entry at 97 is new here), predict the rest.
    b = basis.solve_right(vector(F7, [lam[p][1] for p in fit]))
    out["B_in_kernel_basis_from_23_97"] = list(map(int, b))
    for p in primes:
        predictions[str(p)].update(B_predicted=int(b.dot_product(nu[p])),
                                   B_observed=int(lam[p][1]))
    out["predictions"] = predictions
    # Registered predictions for every descent prime: the graph row C nu_p.
    out["predicted_graph_rows"] = {
        q: [int(a.dot_product(vector(F7, r["nu"]))), int(b.dot_product(vector(F7, r["nu"])))]
        for q, r in sorted(descent.items(), key=lambda x: int(x[0])) if "nu" in r}
    change = matrix(F7, [a, b])
    out["change_of_basis_det"] = int(change.det())
    out["independent_checks"] = 2*len([p for p in primes if p not in fit])
    out["consistent"] = all(v["A_predicted"] == v["A_observed"] and
                            v["B_predicted"] == v["B_observed"] for v in predictions.values())
    print(json.dumps(out, indent=1, sort_keys=True))


if __name__ == "__main__":
    main()
