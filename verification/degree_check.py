"""Intersection numbers on the Fano surface from the unit-scale form times four.

Used only as a completeness check on the number of solved intersection points.
Generators (i, g): star factor i, g = 0, 1 for a symplectic basis of H^1(B).
"""
from fractions import Fraction
from itertools import product


def mul(A, B):
    out = {}
    for ka, va in A.items():
        for kb, vb in B.items():
            if set(ka) & set(kb):
                continue
            w = list(ka + kb)
            sgn = (-1)**sum(w[i] > w[j] for i in range(len(w)) for j in range(i + 1, len(w)))
            k = tuple(sorted(w))
            out[k] = out.get(k, 0) + sgn * va * vb
    return out


def add(*terms):
    out = {}
    for c, A in terms:
        for k, v in A.items():
            out[k] = out.get(k, 0) + c * v
    return out


def gen(i, g):
    return {((i, g),): 1}


def pair(g, d):
    return {(0, 1): 1, (1, 0): -1}.get((g, d), 0)


def omega(x, y):
    (i, g), (j, d) = x, y
    return (int(i == j) + 1) * pair(g, d)


def integ(A):
    total = 0
    for k, v in A.items():
        if len(k) == 4:
            a, b, c, d = k
            total += v * 4 * (omega(a, b) * omega(c, d) - omega(a, c) * omega(b, d)
                              + omega(a, d) * omega(b, c))
    return total


def pt(i):
    return mul(gen(i, 0), gen(i, 1))


def mixed(a, b, fm):
    """Mixed Kunneth part of the graph of an endomorphism with matrix fm on H^1(B)."""
    M = {}
    for g, d in product(range(2), repeat=2):
        # Pairing against a_g' b_d' picks the unique (g, d) with nonzero coefficient.
        g2, d2 = 1 - g, 1 - d
        lhs = -pair(g, g2) * pair(d, d2)
        rhs = sum(fm[i][d2] * pair(g2, i) for i in range(2))
        M = add((1, M), (Fraction(rhs, lhs), mul(gen(a, g), gen(b, d))))
    return M


def graph(a, b, degree, fm):
    return add((degree, pt(a)), (1, pt(b)), (1, mixed(a, b, fm)))


def selftest(p, trace):
    """Lefschetz on B x B and the calibration degree 12 for two star maps."""
    frob = [[0, -p], [1, trace]]
    ident = [[1, 0], [0, 1]]
    top = ((0, 0), (0, 1), (1, 0), (1, 1))
    gf, gi = graph(0, 1, p, frob), graph(0, 1, 1, ident)
    assert mul(gf, gi).get(top, 0) == p + 1 - trace
    assert mul(gi, gi).get(top, 0) == 0
    assert integ(mul(pt(0), pt(1))) == 12


def edge_pt(i, j):
    """Pullback of the point class along the edge map f_i - f_j (f_5 = 0)."""
    def lin(g):
        return add((1, gen(i, g)), (-1, gen(j, g))) if j < 5 else gen(i, g)
    return mul(lin(0), lin(1))
