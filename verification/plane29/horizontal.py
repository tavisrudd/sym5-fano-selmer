"""Linear tests for the graph scalar. Coefficients in ascending order."""
import json
from math import comb

if not __debug__:
    raise SystemExit("Run without Python optimization.")

P = 29


def mul(*factors, n=None):
    out = [1]
    for f in factors:
        size = len(out) + len(f) - 1
        if n is not None:
            size = min(n, size)
        new = [0] * size
        for i, x in enumerate(out):
            for j in range(min(len(f), size - i)):
                new[i + j] += x * f[j]
        out = [v % P for v in new]
    return out


def add(*terms):
    out = [0] * max(map(len, terms))
    for f in terms:
        for i, x in enumerate(f):
            out[i] = (out[i] + x) % P
    return out


def scale(a, f):
    return [a * v % P for v in f]


def inv(a):
    return pow(a, -1, P)


def reciprocal(f):
    b = [inv(f[0])]
    for i in range(1, P):
        b.append(-b[0] * sum(f[j]*b[i-j] for j in range(1, min(i+1, len(f)))) % P)
    return b


def model(z):
    d = [z-5, 1]
    w = [z+27, 1]
    a = mul([-27], d, d, [z+3, 1], w)
    b = mul([54], d, d, d, w, [z*z+18*z-27, 2*z+18, 1])
    return a, b


def cartier(z, k):
    a, b = model(z)
    return add(*(mul([comb(14, i)*comb(14-i, k-3*i)],
                     *([a]*(k-3*i)), *([b]*(14+2*i-k)))
                 for i in range(15) if 0 <= k-3*i <= 14-i))


def constraints():
    h = cartier(0, 28)
    f = mul(*([h]*5))
    for root in [5, -27]:
        q = [0]* (len(f)-1)
        for j in reversed(range(len(q))):
            q[j] = (f[j+1] + (root*q[j+1] if j+1 < len(q) else 0)) % P
        assert mul([-root, 1], q) == f
        f = q
    assert len(f) == 139
    return [[-inv(12)*f[k-i] % P for i in range(6)] for k in range(28, 144, 29)]


def local(z, sign=1):
    a, _ = model(z)
    g = reciprocal(mul([-12], [z, 1], [z+27, 1], [z-5, 1]))
    alpha = scale(-inv(12), add(reciprocal([z, 1]), scale(2, reciprocal([z+27, 1])),
                                 scale(6, reciprocal([z-5, 1]))))
    h = mul([inv(3)], a, g, n=P)

    def hor(x, y):
        u, v = [x], [y]
        for i in range(P-1):
            du = sum(alpha[j]*u[i-j]+h[j]*v[i-j] for j in range(i+1))
            dv = sum(g[j]*u[i-j]-alpha[j]*v[i-j] for j in range(i+1))
            u.append(-inv(i+1)*du % P)
            v.append(-inv(i+1)*dv % P)
        return u, v

    assert cartier(z, 28)[0] == 0
    c = sign * inv(cartier(z, 27)[0])
    u, v = hor(0, 1)
    assert sum(alpha[j]*u[28-j]+h[j]*v[28-j] for j in range(P)) % P == -g[0]*inv(c*c) % P
    assert sum(g[j]*u[28-j]-alpha[j]*v[28-j] for j in range(P)) % P == 0

    def row(i, shift=0, factor=1):
        b = hor(1, 0)[1]
        d = hor(shift, factor)[1]
        f = mul([-1], g, *([b]*i), *([d]*(5-i)), n=P)
        return [mul(f, *([[z, 1]]*j), n=P)[28] for j in range(1, 7)]

    pure = row(5)
    assert reduce_rows(constraints()+[pure]) == reduce_rows(constraints())
    if z == -3:
        return pure, {str(j): scale(inv((6-j)*g[0]*inv(c)), row(j-1, 0, c))
                for j in range(2, 6)}
    return pure, {str(j): row(j, -6*(z-5)*(z+27), 3) for j in range(1, 5)}


def reduce_rows(rows):
    rows = [r.copy() for r in rows]
    pivots = []
    for col in range(6):
        i = len(pivots)
        for j in range(i, len(rows)):
            if rows[j][col]:
                rows[i], rows[j] = rows[j], rows[i]
                rows[i] = scale(inv(rows[i][col]), rows[i])
                for k, r in enumerate(rows):
                    if k != i:
                        rows[k] = add(r, scale(-r[col], rows[i]))
                pivots.append(col)
                break
    return rows[:len(pivots)]


def dot(row, vector):
    return sum(a*b for a, b in zip(row, vector, strict=True)) % P


def shifted(raw, a, r, s):
    """Discrepancies on x^i D^(5-i), changed to y0=aD-rx."""
    result = []
    for j in range(2, 6):
        n = 6-j
        row = add(*(scale(comb(n, k)*a**(n-k)*(-r)**k, raw[j-1+k])
                    for k in range(n+1)))
        result.append(scale(inv(n*s), row))
    return result


def verify(sign):
    pure_f, E = local(-3, sign)
    pure_z, T = local(-11)
    C = constraints()
    assert len(reduce_rows(C)) == 2
    assert reduce_rows([pure_f, pure_z]) == reduce_rows(C)
    laws = C + [E['4'], add(E['2'], scale(-1, E['3']))]

    # Keep the two lowest coefficients as free coordinates.
    reduced = reduce_rows([row[::-1] for row in laws])
    assert [row[:4] for row in reduced] == [[int(i == j) for i in range(4)]
                                          for j in range(4)]
    basis = [[1, 0] + [-row[5] % P for row in reversed(reduced)],
             [0, 1] + [-row[4] % P for row in reversed(reduced)]]
    assert all(dot(row, v) == 0 for row in laws for v in basis)
    c = sign * inv(cartier(-3, 27)[0])
    delta = (-21*inv(11))**2 % P
    gf, ga = [inv(-12*z*(z+27)*(z-5)) for z in (-3, -11)]
    r = -24*inv(11)*gf*inv(c) % P
    assert (c*c % P, delta, gf, ga) == (25, 7, 26, 4)
    assert inv(3*c*delta)**2 % P == cartier(-11, 27)[0]**2 % P
    rb = {j-1: scale((6-j)*gf*inv(c), E[str(j)]) for j in range(2, 6)}
    ra = {j: T[str(j)] for j in range(1, 5)}
    rb[5], ra[5] = pure_f, pure_z
    B = shifted(rb, 1, r, gf*inv(c))
    A = shifted(ra, c*delta, r, ga*inv(3*c*delta))

    def periods(rows, vector):
        e2, e3, e4, e5 = [dot(row, vector) for row in rows]
        return [(e2-e3) % P, -e4 % P, -e5 % P]

    def fixed_minor(vector):
        a3, a4, a5 = periods(A, vector)
        b3, b4, b5 = periods(B, vector)
        return (a4*(b3+b5) - b4*(a3+a5)) % P

    # Polarize the fixed minor, then check all nonzero vectors.
    x, y = basis
    q, t = fixed_minor(x), fixed_minor(y)
    s = (fixed_minor(add(x, y))-q-t) % P
    count = 0
    for u in range(P):
        for v in range(P):
            if u or v:
                vector = add(scale(u, x), scale(v, y))
                assert fixed_minor(vector) == (q*u*u+s*u*v+t*v*v) % P != 0
                count += 1
    assert count == P**2-1
    return dict(c=c, C=C, E=E, T=T, pure=[pure_f, pure_z], kernel=basis,
                A=[periods(A, v) for v in basis], B=[periods(B, v) for v in basis],
                fixed=[q, s, t], discriminant=(s*s-4*q*t) % P, nonzero=count)


if __name__ == '__main__':
    print(json.dumps([verify(sign) for sign in (1, -1)], sort_keys=True, indent=2))
