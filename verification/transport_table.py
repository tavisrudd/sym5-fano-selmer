"""Recompute the transport table of the manuscript (tab:transport).

For p in {23, 97, 653} and the two sources z = -11 (root curve R_z, carried to E by
kappa_0 o phi_z, degree 3) and w = 729/z (root curve R_w, carried by kappa_0 o
kappa_w, an isomorphism), print as JSON: the reduced root model, the generator G_R
(lexicographically first point of full order), T_1 (the point of R[7] with log 1),
its image tau(T_1) on E: y^2 = x^3 - x^2 - 77x + 289, mu = log_{G_p} tau(T_1), and
the final log 9*mu*l_R or mu*l_R for the raw value l_R of tab:raw.  The script asserts
that the root models and generators agree with the marked-sum files of control K1,
that phi_z lands on the model E_z, and that the final values are those of
prop:independence.  Exact finite-field arithmetic only.

  sage -python transport_table.py | cmp - transport_table.json
"""
import json
from pathlib import Path

from sage.all import GF, EllipticCurve, PolynomialRing

HERE = Path(__file__).resolve().parent
E_Q = EllipticCurve([0, -1, 0, -77, 289])
# Last column of tab:raw (equal for the two markings of each source).
RAW = {23: {"z": 0, "w": 4}, 97: {"z": 5, "w": 0}, 653: {"z": 1, "w": 2}}
FINAL = {23: (0, 1), 97: (3, 0), 653: (5, 2)}  # (A, B) in prop:independence
MARKING = {23: {"z": 9, "w": 3}, 97: {"z": 38, "w": 39}, 653: {"z": 51, "w": 231}}


def root_model(k, z):
    d = z - 5
    return [-27 * d**2 * (z + 3) * (z + 27), 54 * d**3 * (z + 27) * (z**2 + 18 * z - 27)]


def quotient_model(k, z):
    d = z - 5
    return [-27 * d**2 * (z + 27) * (z + 243), 54 * d**3 * (z + 27) * (z**2 - 486 * z - 19683)]


def key(P):
    return tuple(int(c) for c in P.xy())


def first_point(curve, order):
    return min((P for P in curve.points() if not P.is_zero() and P.order() == order), key=key)


def log(G, P):
    return next(i for i in range(7) if i * G == P)


rows = []
for p in (23, 97, 653):
    k = GF(p)
    z = k(-11)
    w = 729 / z
    c = k(-21) / k(11)
    assert c == 3 * 7 / z and c**2 == 9 * (5 * z - 729) / (z**2 * (z - 5))
    E = E_Q.change_ring(k)
    G_p = first_point(E, 7)
    Ez = EllipticCurve(k, quotient_model(k, z))
    kappa0 = lambda Q: E((Q[0] + 192) / 24**2, Q[1] / 24**3)
    for source in ("z", "w"):
        R = EllipticCurve(k, root_model(k, z if source == "z" else w))
        n = R.order()
        G_R = first_point(R, n)
        data = json.loads((HERE / "marked-sums-k1" / f"{p}-{source}-{MARKING[p][source]}.json").read_text())
        assert [int(a) for a in R.a_invariants()[3:]] == data["root_a4_a6"]
        assert list(key(G_R)) == data["generator"] and n == data["order"]
        e = next(i for i in range(0, n, n // 7) if i % 7 == 1)
        T1 = e * G_R
        if source == "z":
            x = PolynomialRing(k, "x").gen()
            phi = R.isogeny(x - 3 * (z - 5) * (z + 27))
            assert phi.codomain().a_invariants() == Ez.a_invariants()
            image = kappa0(phi(T1))
            factor = 9
        else:
            image = kappa0(Ez(T1[0] / c**2, T1[1] / c**3))
            factor = 1
        mu = log(G_p, image)
        value = factor * mu * RAW[p][source] % 7
        assert value == FINAL[p][0 if source == "z" else 1]
        rows.append({"p": p, "source": source, "root_a4_a6": data["root_a4_a6"],
                     "order": int(n), "G_R": list(key(G_R)), "T1": list(key(T1)),
                     "tau_T1": list(key(image)), "G_p": list(key(G_p)), "mu": mu,
                     "factor": factor, "raw": RAW[p][source], "final_log": value})
print(json.dumps({"rows": rows}, sort_keys=True))
