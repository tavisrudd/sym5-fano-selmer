"""Assemble the mod-7 graph matrix of the 176c2 rational pair (A, B) at 23, 97 and 653.

Reads the per-marking raw star logs in data/<p>-<source>-<s>.json (from
k1_marked_sums.py), projects each marking to its seven-primary root graph point
with the original detector row, transports A through 9*phi (phi the normalized
degree-three Velu map B_z -> C_z) and B through the reciprocal isomorphism
B_w -> C_z with scale 3u/z (u=7), takes the half-trace over the two markings,
maps to the minimal model of 176c2 and takes the log against the
lexicographically first affine point of order seven.  Usage: sage -python k1_independence_row.py [23,97,653].  Prints the canonical
certificate on stdout; the entries already published in original are asserted.
"""
import json
import sys
from itertools import combinations
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ORIG = HERE
sys.path.insert(0, str(ORIG))

from sage.all import EllipticCurve, GF, PolynomialRing, QQ, matrix, vector  # noqa: E402

from conjugate_pair import coefficients  # noqa: E402
from detector_rows import reduce_equations  # noqa: E402

ELL, U = 7, 7
PRIMES = {23: {"z": 9, "w": 3}, 97: {"z": 38, "w": 39}, 653: {"z": 51, "w": 231}}


def coordinates(point):
    return None if point.is_zero() else list(map(int, point.xy()))


def eligibility(p, minimal):
    k = GF(p)
    z = k(-11)
    n = int(minimal.change_ring(k).cardinality())
    assert z.is_square() and n % ELL == 0 and n % ELL**2 and (p-1) % ELL
    assert minimal.change_ring(k).discriminant() != 0
    return n


def projected_root_point(p, data, row):
    k = GF(p)
    root = EllipticCurve(k, data["root_a4_a6"])
    values = [[x % ELL for x in c["logs"]] for c in data["classes"]]
    u, v = values[0][0], values[0][2]
    a, b, w = [values[i][0] for i in (1, 2, 3)]
    assert values == [[u, u, v, v, 0], [a, 0, 0, 0, 0], [b, 0, 0, 0, 0], [w, w, w, 0, 0]]
    raw = vector(GF(ELL), [u, v, a, b, w])
    assert all(raw.dot_product(vector(GF(ELL), r)) == 0 for r in row["raw_relations"])
    log = int(8*raw.dot_product(vector(GF(ELL), row["raw_to_unit_graph"])))
    order = data["order"]
    exponent = next(i for i in range(0, order, order//ELL) if i % ELL == log)
    point = exponent*root(*data["generator"])
    assert point.order() == (ELL if log else 1)
    return root, list(map(int, raw)), log, point


def local_row(p, minimal):
    k = GF(p)
    z = k(-11)
    w = 729/z
    order = eligibility(p, minimal)
    row = reduce_equations(p, ELL)
    root_z = EllipticCurve(k, coefficients(z)[0])
    quotient = EllipticCurve(k, coefficients(z)[1])
    x = PolynomialRing(k, "x").gen()
    phi = root_z.isogeny(x-3*(z-5)*(z+27))
    assert phi.degree() == 3 and phi.codomain() == quotient
    c = 3*k(U)/z
    root_w = EllipticCurve(k, coefficients(w)[0])
    assert root_w.a4() == c**4*quotient.a4() and root_w.a6() == c**6*quotient.a6()

    local = minimal.change_ring(k)
    generator = min((P for P in local.points() if P.order() == ELL),
                    key=lambda P: tuple(map(int, P.xy())))

    def to_minimal(point):
        if point.is_zero():
            return local(0)
        X, Y = point.xy()
        return local((X+192)/24**2, Y/24**3)

    columns, markings = {}, []
    for source, base in (("z", PRIMES[p]["z"]), ("w", PRIMES[p]["w"])):
        images = []
        for s in (base, -base):
            data = json.loads((HERE / "marked-sums-k1" / f"{p}-{source}-{s}.json").read_text())
            assert (data["p"], data["source"], data["s"]) == (p, source, s)
            root, raw, log, point = projected_root_point(p, data, row)
            if source == "z":
                assert root == root_z
                image = 9*phi(point)
            else:
                assert root == root_w
                image = quotient(0) if point.is_zero() else \
                    quotient(point.xy()[0]/c**2, point.xy()[1]/c**3)
            images.append(image)
            markings.append({"source": source, "s": s, "enumerator": data["enumerator"],
                             "fixed_line_counts": [cl["count"] for cl in data["classes"]],
                             "chord_coordinates_checked": data.get("chord_coordinates_checked", 0),
                             "raw_mod_7": raw, "root_log_mod_7": log,
                             "root_point": coordinates(point),
                             "pencil_quotient_point": coordinates(image)})
        # The two markings of one source give the same projected class.
        assert images[0] == images[1]
        half_trace = 4*(images[0]+images[1])
        assert 2*half_trace == images[0]+images[1]
        image = to_minimal(half_trace)
        log = next(i for i in range(ELL) if i*generator == image)
        columns["A" if source == "z" else "B"] = {"point": coordinates(image), "log_mod_7": log}
    return {"p": p, "p_mod_7": p % ELL, "order_176c2": order, "z": int(z), "w": int(w),
            "reciprocal_scale_3u_over_z": int(c), "graph_cup_rank": row["cup_rank"],
            "raw_to_unit_graph": row["raw_to_unit_graph"],
            "fixed_symmetric_power_indices": row["fixed_symmetric_power_indices"],
            "minimal_generator": coordinates(generator), "markings": markings,
            "A": columns["A"], "B": columns["B"]}


SCAN_BOUND = 1500


def eligible_primes(minimal, bound=SCAN_BOUND):
    """Primes 5 <= p < bound, p != 11, where both sources split (-11 a square), 7 exactly
    divides #E(F_p), p != 1 mod 7, and the original detector row recovers the graph."""
    from sage.all import prime_range
    out = []
    for p in prime_range(5, bound):
        if p == 11:
            continue
        k = GF(p)
        n = int(minimal.change_ring(k).cardinality())
        if not k(-11).is_square() or n % ELL or n % ELL**2 == 0 or p % ELL == 1:
            continue
        try:
            reduce_equations(p, ELL)
            graph = True
        except (AssertionError, ValueError):
            graph = False
        out.append({"p": int(p), "p_mod_7": int(p % ELL), "order": n, "graph_recovered": graph})
    return out


def main():
    target = EllipticCurve(QQ, coefficients(QQ(-11))[1])
    minimal = target.global_minimal_model()
    assert minimal.cremona_label() == "176c2" and not minimal.has_cm()
    assert target.isomorphism_to(minimal).tuple() == (24, -192, 0, 0)
    primes = sorted(PRIMES) if len(sys.argv) < 2 else sorted(map(int, sys.argv[1].split(",")))
    assert {23, 97} <= set(primes) <= set(PRIMES)
    rows = [local_row(p, minimal) for p in primes]

    # Agreement with the entries published in original (read only).
    old97 = json.loads((ORIG / "rational_pair_97.json").read_text())
    published = {(r["p"], r["column"]): r for r in old97["minimal_model_nonzero_entries"]}
    by_p = {r["p"]: r for r in rows}
    assert by_p[23]["A"]["point"] is None and by_p[23]["A"]["log_mod_7"] == 0
    assert by_p[23]["B"]["point"] == published[23, "B"]["point"]
    assert by_p[23]["B"]["log_mod_7"] == published[23, "B"]["log_mod_7"]
    assert by_p[97]["A"]["point"] == published[97, "A"]["point"]
    assert by_p[97]["A"]["log_mod_7"] == published[97, "A"]["log_mod_7"]

    entries = {r["p"]: [r["A"]["log_mod_7"], r["B"]["log_mod_7"]] for r in rows}
    minors = []
    for p, q in combinations(sorted(entries), 2):
        det = int(matrix(GF(ELL), [entries[p], entries[q]]).det())
        minors.append({"primes": [p, q], "determinant_mod_7": det})
    print(json.dumps({"curve": "176c2", "minimal_model": list(map(int, minimal.a_invariants())),
                      "ell": ELL, "u": U, "rows": rows,
                      "matrix_A_B_mod_7": {str(p): v for p, v in sorted(entries.items())},
                      "minors": minors,
                      "prime_scan": {"bound_exclusive": SCAN_BOUND,
                                     "eligible": eligible_primes(minimal)},
                      "rank_mod_7": int(matrix(GF(ELL), [entries[p] for p in sorted(entries)]).rank())},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
