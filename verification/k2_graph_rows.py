"""K2: graph-functional entries of the 176c2 rational pair (A, B) at extra primes.

Reads per-marking raw star logs data/<p>-<source>-<s>.json written by
k1_marked_sums.py (the original fixed-class evaluator run at a new
prime), projects each marking with the original detector row, transports A by
9*phi and B by the reciprocal isomorphism with scale 3u/z (u=7), takes the
half-trace, maps to the minimal model and takes the log against the
lexicographically first point of order seven.  The assembly follows
original rational_pair_97.certificate line by line.

Usage (from the repository root):
  sage -python k2_graph_rows.py > k2_graph_rows.json
"""
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ORIG = HERE
sys.path.insert(0, str(ORIG))

from sage.all import EllipticCurve, GF, PolynomialRing, QQ, vector  # noqa: E402

from conjugate_pair import coefficients  # noqa: E402
from detector_rows import reduce_equations  # noqa: E402

ELL, U = 7, 7
# 23 and 97: K2 runs (published original entries are replayed as controls).
# 653: raw logs from marked-sums-k1 (k1_marked_sums.py, control K1).
# The original detector reduction has a graph formula only for p = 2, 4, 6 mod 7
# (no solution at 19, 59, 103); 653 is the next eligible prime after 97.
MARKINGS = {23: {"z": 9, "w": 3}, 97: {"z": 38, "w": 39}, 653: {"z": 51, "w": 231}}
DATA = {23: HERE / "marked-sums-k2", 97: HERE / "marked-sums-k2", 653: HERE / "marked-sums-k1"}


def coordinates(point):
    return None if point.is_zero() else list(map(int, point.xy()))


def projected_root_point(data, row, k):
    root = EllipticCurve(k, [0, 0, 0] + data["root_a4_a6"])
    values = [[x % ELL for x in c["logs"]] for c in data["classes"]]
    u, v = values[0][0], values[0][2]
    a, b, w = [values[i][0] for i in (1, 2, 3)]
    assert values == [[u, u, v, v, 0], [a, 0, 0, 0, 0], [b, 0, 0, 0, 0], [w, w, w, 0, 0]]
    raw = vector(GF(ELL), [u, v, a, b, w])
    assert all(raw.dot_product(vector(GF(ELL), r)) == 0 for r in row["raw_relations"])
    log = int(8*raw.dot_product(vector(GF(ELL), row["raw_to_unit_graph"])))
    order = data["order"]
    assert order % ELL == 0 and order % ELL**2
    if "seven_torsion_generator" in data:
        # k2_marked_sums: raw logs against a generator H of the 7-primary part.
        point = log*root(*data["seven_torsion_generator"])
    else:
        # k1_marked_sums (cyclic root group): original projection exponent*generator.
        exponent = next(i for i in range(0, order, order//ELL) if i % ELL == log)
        point = exponent*root(*data["generator"])
    assert point.order() == (ELL if log else 1)
    return root, list(map(int, raw)), log, point


def local_row(p, minimal):
    k = GF(p)
    z = k(-11)
    w = 729/z
    local = minimal.change_ring(k)
    n = int(local.cardinality())
    assert n % ELL == 0 and n % ELL**2 and (p-1) % ELL
    row = reduce_equations(p, ELL)
    root_z = EllipticCurve(k, coefficients(z)[0])
    quotient = EllipticCurve(k, coefficients(z)[1])
    x = PolynomialRing(k, "x").gen()
    phi = root_z.isogeny(x-3*(z-5)*(z+27))
    assert phi.degree() == 3 and phi.codomain() == quotient
    c = 3*k(U)/z
    root_w = EllipticCurve(k, coefficients(w)[0])
    assert root_w.a4() == c**4*quotient.a4() and root_w.a6() == c**6*quotient.a6()
    generator = min((P for P in local.points() if P.order() == ELL),
                    key=lambda P: tuple(map(int, P.xy())))

    def to_minimal(point):
        if point.is_zero():
            return local(0)
        X, Y = point.xy()
        return local((X+192)/24**2, Y/24**3)

    columns, markings = {}, []
    for source in ("z", "w"):
        images = []
        for s in (MARKINGS[p][source], -MARKINGS[p][source]):
            data = json.loads((DATA[p] / f"{p}-{source}-{s}.json").read_text())
            assert (data["p"], data["source"], data["s"]) == (p, source, s)
            root, raw, log, point = projected_root_point(data, row, k)
            if source == "z":
                assert root == root_z
                image = 9*phi(point)
            else:
                assert root == root_w
                image = quotient(0) if point.is_zero() else \
                    quotient(point.xy()[0]/c**2, point.xy()[1]/c**3)
            images.append(image)
            markings.append({"source": source, "s": s,
                             "fixed_line_counts": [cl["count"] for cl in data["classes"]],
                             "raw_mod_7": raw, "root_log_mod_7": log,
                             "pencil_quotient_point": coordinates(image)})
        # The two markings of one source give the same projected class.
        assert images[0] == images[1]
        half_trace = 4*(images[0]+images[1])
        image = to_minimal(half_trace)
        log = next(i for i in range(ELL) if i*generator == image)
        columns["A" if source == "z" else "B"] = {"point": coordinates(image), "log_mod_7": log}
    return {"p": p, "order_176c2": n, "raw_to_unit_graph": row["raw_to_unit_graph"],
            "fixed_symmetric_power_indices": row["fixed_symmetric_power_indices"],
            "minimal_generator": coordinates(generator), "markings": markings,
            "A": columns["A"], "B": columns["B"]}


def complete(path):
    """A raw-log file counts once it exists and is nonempty (K1 may still be writing)."""
    return path.exists() and path.stat().st_size > 0


def main():
    target = EllipticCurve(QQ, coefficients(QQ(-11))[1])
    minimal = target.global_minimal_model()
    assert minimal.cremona_label() == "176c2"
    assert target.isomorphism_to(minimal).tuple() == (24, -192, 0, 0)
    primes = [p for p in sorted(MARKINGS)
              if all(complete(DATA[p] / f"{p}-{src}-{sign*MARKINGS[p][src]}.json")
                     for src in ("z", "w") for sign in (1, -1))]
    rows = [local_row(p, minimal) for p in primes]
    print(json.dumps({"rows": rows}, indent=1, sort_keys=True))


if __name__ == "__main__":
    main()
