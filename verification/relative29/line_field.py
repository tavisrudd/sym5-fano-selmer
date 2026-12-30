"""Recover the polynomial of the sum of the 14 abscissas on a line."""
from functools import cache
from flint import fmpz, fmpz_poly as Z, nmod_poly

if not __debug__:
    raise RuntimeError("enable assertions")

X = Z([0, 1])
g = X**3-X**2-77*X+289

@cache
def psi(k):
    # Divide by 2y at even indices.
    if k in (1, 2):
        return Z([1])
    a, b, c, d = -4, -154, 1156, -7085
    if k == 3:
        return 3*X**4+a*X**3+3*b*X**2+3*c*X+d
    if k == 4:
        return 2*X**6+a*X**5+5*b*X**4+10*c*X**3+10*d*X**2+(a*d-b*c)*X+b*d-c*c
    m = k//2
    if k%2 == 0:
        return psi(m)*(psi(m+2)*psi(m-1)**2-psi(m-2)*psi(m+1)**2)
    left = psi(m+2)*psi(m)**3
    right = psi(m-1)*psi(m+1)**3
    return left*(4*g)**2-right if m%2 == 0 else left-right*(4*g)**2

@cache
def coord(j):
    v = psi(j) ** 2 * ((4 * g) if j % 2 == 0 else 1)
    u = X * v - (
        psi(j + 1) * psi(j - 1) * (4 * g if j % 2 else 1) if j > 1 else 0
    )
    return u, v

def primes():
    q = 2**60-2**60%58+1
    for _ in range(9):
        while not fmpz(q).is_prime():
            q += 58
        assert 2**60 < q < 2**61
        yield q
        q += 58

def recover():
    a, b = 0, 1
    for j in range(1, 15):
        u, v = coord(j)
        a, b = a * v + b * u, b * v
    H = psi(29)
    assert H.degree() == 420 and H[420] == 29
    assert all(abs(H[k]) <= 29*1024**(420-k) for k in range(420))
    residues = [0] * 31
    m = 1
    for p in primes():

        def red(F, p=p):
            return nmod_poly([int(x % p) for x in F], p)

        h = red(H) * pow(29, -1, p)
        assert h.gcd(h.derivative()).degree() == 0
        g, t, _ = red(b).xgcd(h)
        assert g == 1
        r = red(a) * t % h
        tr = [0]
        w = h.derivative()
        c = [1]
        for i in range(1, 31):
            w = w * r % h
            tr.append(int(w[419]) * pow(14, -1, p) % p)
            c.append(-sum(c[-j] * tr[j] for j in range(1, i + 1)) * pow(i, -1, p) % p)
        residues = [
            x + m * ((y - x) * pow(m, -1, p) % p)
            for x, y in zip(residues, c, strict=True)
        ]
        m *= p
    C = [x if x * 2 < m else x - m for x in residues]
    assert m > 2 * (1 + 14 * 2048) ** 30
    F = nmod_poly([z % p for z in reversed(C)], p)
    assert F.gcd(F.derivative()).degree() == 0
    return C


if __name__ == "__main__":
    print(recover())
