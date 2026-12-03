"""Enumerate the F_p-rational lines on a cubic threefold without the p^4 pair test.

Input is the coefficient list produced by original twist_fixed_lines.cubic_coefficients:
pairs (exponent tuple, integer coefficient mod p).  Output: every line as the
10-tuple of its reduced echelon basis, the same normal form as the original
enumerators (original fixed_lines.rational_lines, original rational_pair_97.batched_lines),
so the sets can be compared directly.

A line through a (pivot i) and b (pivot j) lies on the cubic C iff
C(a)=T(a,a,b)=T(a,b,b)=C(b)=0 for the symmetric trilinear form T of C.
On the dominant chart (pivots 0,1) the code fixes a and b_2, uses the linear
condition T(a,a,b)=0 to eliminate one of b_3,b_4, and solves the quadratic
condition T(a,b,b)=0 in the other by a square-root table; C(b)=0 is then
tested.  Degenerate cases fall back to a direct test against all points of the
b-chart.  Smaller charts use a chunked direct pair test.  Cost O(p^3).
"""
from itertools import combinations, permutations

import numpy as np


def tensor(coeffs, p):
    """Symmetric T with C(x) = sum T_ijk x_i x_j x_k, entries mod p (p > 3)."""
    t = np.zeros((5, 5, 5), dtype=np.int64)
    for exponents, c in coeffs:
        idx = tuple(i for i in range(5) for _ in range(exponents[i]))
        perms = set(permutations(idx))
        share = c * pow(len(perms), -1, p) % p
        for q in perms:
            t[q] = (t[q] + share) % p
    return t


def cubic(t, x, p):
    """C(x) mod p from the monomial coefficients recovered from T (int64 stays exact)."""
    total = np.zeros(len(x), dtype=np.int64)
    for i in range(5):
        for j in range(i, 5):
            for k in range(j, 5):
                c = int(t[i, j, k]) * len({(i, j, k), (i, k, j), (j, i, k),
                                           (j, k, i), (k, i, j), (k, j, i)}) % p
                if c:
                    total += c * (x[:, i]*x[:, j] % p) * x[:, k] % p
    return total % p


def chart_zeros(t, p, fixed, free):
    """Points of the affine chart (fixed + free coordinates) on the cubic, chunked."""
    out = []
    base = np.array(fixed, dtype=np.int64)
    if not free:
        x = base[None, :]
        return x[cubic(t, x, p) == 0]
    # Write C restricted to each line {last free coordinate varies} as c0+c1 v+c2 v^2+c3 v^3,
    # interpolating from v=0,1,2,3, then evaluate that cubic at every v in F_p.
    head, last = free[:-1], free[-1]
    grid = (np.indices([p]*len(head)).reshape((len(head), -1)).T if head
            else np.zeros((1, 0), dtype=np.int64))
    values = np.arange(p, dtype=np.int64)
    inv6, inv2 = pow(6, -1, p), pow(2, -1, p)
    for s in range(0, len(grid), 8192):
        g = grid[s:s+8192]
        x = np.tile(base, (len(g), 1))
        if head:
            x[:, head] = g
        f = []
        for v in range(4):
            x[:, last] = v
            f.append(cubic(t, x, p))
        f0, f1, f2, f3 = f
        # Newton forward differences on 0,1,2,3.
        d1, d2, d3 = (f1-f0) % p, (f2-2*f1+f0) % p, (f3-3*f2+3*f1-f0) % p
        c3 = d3*inv6 % p
        c2 = (d2*inv2 - 3*c3) % p
        c1 = (d1 - c2 - c3) % p
        c0 = f0
        val = (c3[:, None]*values[None, :] + c2[:, None]) % p
        val = (val*values[None, :] + c1[:, None]) % p
        val = (val*values[None, :] + c0[:, None]) % p
        r, c = np.nonzero(val == 0)
        x = np.tile(base, (len(r), 1))
        if head:
            x[:, head] = g[r]
        x[:, last] = c
        out.append(x)
    return np.concatenate(out)


def pair_test(t, p, a, b, block=2048):
    """All (a,b) with T(a,a,b)=T(a,b,b)=0, by chunked direct test."""
    if len(a) == 0 or len(b) == 0:
        return
    for s in range(0, len(a), block):
        aa = a[s:s+block]
        ma = np.einsum("ijk,ni->njk", t, aa) % p          # T(a,.,.)
        ga = np.einsum("njk,nj->nk", ma, aa) % p           # T(a,a,.)
        first = (ga @ b.T) % p == 0
        tb = np.einsum("ijk,mj,mk->mi", t, b, b) % p      # T(.,b,b)
        second = (aa @ tb.T) % p == 0
        for r, c in zip(*(first & second).nonzero()):
            yield tuple(aa[r].tolist() + b[c].tolist())


def main_chart(t, p, block=4096):
    """Lines with echelon pivots (0,1): a=(1,0,a2,a3,a4), b=(0,1,b2,b3,b4)."""
    a_pts = chart_zeros(t, p, [1, 0, 0, 0, 0], [2, 3, 4])
    b_pts = chart_zeros(t, p, [0, 1, 0, 0, 0], [2, 3, 4])
    inv = np.zeros(p, dtype=np.int64)
    inv[1:] = [pow(x, -1, p) for x in range(1, p)]
    root = np.full(p, -1, dtype=np.int64)
    for r in range(p):
        root[r*r % p] = r
    found = set()
    e = np.eye(5, dtype=np.int64)
    for s in range(0, len(a_pts), block):
        a = a_pts[s:s+block]
        n = len(a)
        m = np.einsum("ijk,ni->njk", t, a) % p
        g = np.einsum("njk,nj->nk", m, a) % p
        fallback = np.zeros(n, dtype=bool)
        case4 = g[:, 4] != 0
        case3 = (~case4) & (g[:, 3] != 0)
        fallback |= ~(case4 | case3)
        # On the linear condition b = v0 + x*v1 with v0 = w0 + b2*w1; v1, w0, w1 depend on a only.
        w0 = np.tile(e[1], (n, 1))
        w1 = np.tile(e[2], (n, 1))
        v1 = np.zeros((n, 5), dtype=np.int64)
        i4 = inv[g[:, 4]]
        i3 = inv[g[:, 3]]
        # case4: b4 = -(g1 + g2 b2 + g3 b3)/g4, free x = b3
        w0[case4, 4] = (-g[case4, 1]*i4[case4]) % p
        w1[case4, 4] = (-g[case4, 2]*i4[case4]) % p
        v1[case4, 3] = 1
        v1[case4, 4] = (-g[case4, 3]*i4[case4]) % p
        # case3: b3 = -(g1 + g2 b2)/g3, free x = b4
        w0[case3, 3] = (-g[case3, 1]*i3[case3]) % p
        w1[case3, 3] = (-g[case3, 2]*i3[case3]) % p
        v1[case3, 4] = 1
        mv1 = np.einsum("njk,nk->nj", m, v1) % p
        mw0 = np.einsum("njk,nk->nj", m, w0) % p
        mw1 = np.einsum("njk,nk->nj", m, w1) % p
        qa = np.einsum("nj,nj->n", v1, mv1) % p
        qb0 = 2*np.einsum("nj,nj->n", w0, mv1) % p
        qb1 = 2*np.einsum("nj,nj->n", w1, mv1) % p
        qc0 = np.einsum("nj,nj->n", w0, mw0) % p
        qc1 = 2*np.einsum("nj,nj->n", w0, mw1) % p
        qc2 = np.einsum("nj,nj->n", w1, mw1) % p
        for b2 in range(p):
            v0 = (w0 + b2*w1) % p
            qb = (qb0 + b2*qb1) % p
            qc = (qc0 + b2*(qc1 + b2*qc2 % p)) % p
            active = ~fallback
            cand_rows, cand_x = [], []
            quad = active & (qa != 0)
            disc = (qb*qb - 4*qa*qc) % p
            r = root[disc]
            ok = quad & (r >= 0)
            den = inv[(2*qa) % p]
            for sign in (1, -1):
                x = ((-qb + sign*r) % p) * den % p
                cand_rows.append(np.nonzero(ok)[0])
                cand_x.append(x[ok])
            lin = active & (qa == 0) & (qb != 0)
            cand_rows.append(np.nonzero(lin)[0])
            cand_x.append(((-qc) * inv[qb] % p)[lin])
            whole = active & (qa == 0) & (qb == 0) & (qc == 0)
            for row in np.nonzero(whole)[0]:
                cand_rows.append(np.full(p, row))
                cand_x.append(np.arange(p, dtype=np.int64))
            rows = np.concatenate(cand_rows)
            xs = np.concatenate(cand_x)
            if len(rows) == 0:
                continue
            b = (v0[rows] + xs[:, None]*v1[rows]) % p
            keep = cubic(t, b, p) == 0
            for ai, bi in zip(a[rows[keep]], b[keep]):
                found.add(tuple(ai.tolist() + bi.tolist()))
        for line in pair_test(t, p, a[fallback], b_pts):
            found.add(line)
    return found


def rational_lines(coeffs, p):
    t = tensor(coeffs, p)
    lines = set(main_chart(t, p))
    for i, j in combinations(range(5), 2):
        if (i, j) == (0, 1):
            continue
        first, second = [0]*5, [0]*5
        first[i], second[j] = 1, 1
        a = chart_zeros(t, p, first, [h for h in range(i+1, 5) if h != j])
        b = chart_zeros(t, p, second, list(range(j+1, 5)))
        lines.update(pair_test(t, p, a, b))
    return lines
