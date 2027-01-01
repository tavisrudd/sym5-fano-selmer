"""Second route. Differentiate rational functions on the entire z-line."""
from math import comb
import json

if not __debug__:
    raise SystemExit("Run without Python optimization.")

p = 29


def poly(*terms):
    size = max(len(t) for t in terms)
    return [sum(t[i] for t in terms if i < len(t)) % p for i in range(size)]


def times(*args):
    t = [1]
    for b in args:
        if isinstance(b, int):
            b = [b]
        u = [0]*(len(t)+len(b)-1)
        for i, x in enumerate(t):
            for j, y in enumerate(b):
                u[i+j] += x*y
        t = [v % p for v in u]
    return t


def diff(t):
    return [j*t[j] % p for j in range(1, len(t))] or [0]


def at(t, z):
    return sum(x*pow(z, j, p) for j, x in enumerate(t)) % p


Z, D, W = [0, 1], [-5, 1], [27, 1]
R = times(-12, Z, D, W)
a = poly(times(D, W), times(6, W, Z), times(2, D, Z))
h = times(-9, D, D, [3, 1], W)


def discrepancy(k):
    # Numerator of the covariant derivative of a row with denominator R^n.
    f = [[0]*k+[1]] + [[0]]*5
    for n in range(1, p):
        f = [poly(times(R, diff(t)), times(-n, diff(R), t),
                  times(5-2*j, a, t), times(-j, f[j-1]),
                  times(j-5, h, f[j+1] if j < 5 else [0]))
             for j, t in enumerate(f)]
    return {z: [at(t, z)*pow(at(R, z), -p, p) % p for t in f]
            for z in (-3, -11)}


def elliptic(z):
    # Direct column recurrence for Psi(eta).
    u, v = [0], [1]
    for n in range(p):
        u, v = (poly(times(R, diff(u)), times(-n, diff(R), u), times(a, u), times(h, v)),
                poly(times(R, diff(v)), times(-n, diff(R), v), times(-1, a, v), u))
    assert at(v, z) == 0
    return at(u, z)*pow(at(R, z), -p, p) % p


def rows(z, a0, b0):
    # x^i (a0*eta+b0*x)^(5-i)
    return [[sum(comb(5-i, t)*a0**(5-i-t)*b0**t*d[z][i+t]
                 for t in range(6-i)) % p for d in columns] for i in range(1, 6)]


def on(row, x):
    return sum(v*w for v, w in zip(row, x, strict=True)) % p


def evaluate(rows, x):
    return [on(r, x) for r in rows]


def kernel(mat):
    # Right-to-left column elimination on basis vectors.
    basis = [[int(j == k) for j in range(6)] for k in range(6)]
    for row in mat:
        pivot = next((x for x in reversed(basis) if on(row, x)), None)
        if pivot is not None:
            basis.remove(pivot)
            for x in basis:
                t = on(row, x)*pow(on(row, pivot), -1, p)
                x[:] = [(v-t*w) % p for v, w in zip(x, pivot)]
    return basis


def E(z, m, b):
    return [[v*m*at(R, z)*pow(4-i, -1, p) % p for v in row]
            for i, row in enumerate(rows(z, m, b)[:4])]


def period(e, x):
    u, v, w, t = evaluate(e, x)
    return [(u-v) % p, -w % p, -t % p]


def verify(c):
    f, z = -3, -11
    delta = (9*(5*z-729)*pow(z*z*(z-5), -1, p)) % p
    r = ((729+3*z)//p)*pow(z*c*at(R, f), -1, p) % p
    b = -r
    m = c*delta*3 % p
    shift = b - c*delta*6*(z-5)*(z+27)
    assert (elliptic(f)*at(R, f)*c*c) % p == 1
    assert (elliptic(z)*at(R, z)*m*m) % p == 1
    ef, eb, ea = E(f, c, 0), E(f, c, b), E(z, m, shift)
    poles = [rows(t, 1, 0)[4] for t in (f, z)]
    assert len(kernel(poles)) == 4
    laws = poles + [ef[2], [(i-j) % p for i, j in zip(ef[0], ef[1])]]
    basis = kernel(laws)
    assert len(basis) == 2

    def cross(a, b):
        return [(a[i-2]*b[i-1]-b[i-2]*a[i-1]) % p for i in range(3)]

    a, b = [period(ea, x) for x in basis]
    d, e = [period(eb, x) for x in basis]
    u = cross(a, d)
    v = [(x+y) % p for x, y in zip(cross(a, e), cross(b, d))]
    w = cross(b, e)
    det = on(u, cross(v, w))
    assert det == {5: 28, -5: 2}[c]
    # Columns e4 and e5+e3. Their wedge has coordinates (1,0,-1).
    fixed = [(q[0]-q[2]) % p for q in (u, v, w)]
    disc = (fixed[1]**2-4*fixed[0]*fixed[2]) % p
    assert pow(disc, 14, p) == p-1
    # Verify projective directions independently by minors.
    total = passes = 0
    for left, right in [(1, i) for i in range(p)] + [(0, 1)]:
        x = [(left*i+right*j) % p for i, j in zip(*basis)]
        a1, b1 = period(ea, x), period(eb, x)
        ok = any((a1[i]*b1[j]-a1[j]*b1[i]) % p for i in range(3) for j in range(i))
        assert (a1[1]*(b1[0]+b1[2])-b1[1]*(a1[0]+a1[2])) % p == on(
            fixed, [left**2, left*right, right**2]) != 0
        total += 1
        passes += int(ok)
    assert total == passes == 30
    return dict(c=c, pure=poles, kernel=basis, A=[a, b], B=[d, e],
                wedge=[u, v, w], fixed=fixed, discriminant=disc, determinant=det, directions=passes)


if __name__ == '__main__':
    columns = [discrepancy(k) for k in range(1, 7)]
    print(json.dumps([verify(c) for c in (5, -5)], sort_keys=True, indent=2))
