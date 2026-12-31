"""Positive Gaussian polynomials for the Mordell-Weil lattice. Run with -B."""

from pathlib import Path
from math import comb, factorial
import json
from flint import arb as A, ctx, fmpq as Q, fmpq_poly as P

if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = 160


def positive(p):
    """Cover [0,infinity] by exact Bernstein subdivision, returning the leaf count."""
    n = p.degree()
    # Coefficients of (1-u)^n p(u/(1-u)) in the Bernstein basis.
    scale = factorial(n) * int(p.denom())
    coeff = [p[j] * scale / comb(n, j) for j in range(n + 1)]
    assert all(z.denom() == 1 for z in coeff)
    stack = [([int(z) for z in coeff], 0)]
    leaves = 0
    while stack:
        w, depth = stack.pop()
        if min(w) >= 0:
            leaves += 1
            continue
        assert depth < 90 and w[0] >= 0 and w[-1] >= 0
        left, right = [], []
        for j in range(n + 1):
            left.append(w[0] << (n - j))
            right.append(w[-1] << (n - j))
            w = [a + b for a, b in zip(w, w[1:])]
        stack.extend([(left, depth + 1), (right[::-1], depth + 1)])
    return leaves


def polynomial(d, q):
    data = Path(f"relative_ce{d}.hex").read_text().split()
    c = [Q(*float.fromhex(z).as_integer_ratio()) for z in data]
    x = P([0, 1])
    r = [P([1]), 1 - x / d]
    for j in range(1, len(c)):
        r.append(((2 * j + d - x) * r[-1] - j * r[-2]) / (j + d))
    g = sum(z * r[j] for j, z in enumerate(c))
    h = sum((-1) ** j * z * r[j] for j, z in enumerate(c))
    f = sum(
        (-1) ** j * z * ((q - d - 2 * j) * r[j] - (d + j) * r[j + 1] - j * r[j - 1])
        for j, z in enumerate(c)
    )
    assert g[0] > 0 and f[0] > 0
    return g, h, f


def floor(x):
    return int((10**6 * x).floor().unique_fmpz())
