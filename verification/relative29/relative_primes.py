"""Signed half-traces of the degree-seven relative product, with interval bounds."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from heapq import merge
from itertools import chain
import json
from pathlib import Path
import sys

from flint import arb as A, ctx, nmod_poly

if not __debug__:
    raise RuntimeError("assertions required")
ctx.prec = 112
X = 2**26
R = A(X).log()
line = json.loads(Path('line_field.json').read_text())[::-1]
cases = Counter()
history = sha256()


@lru_cache(None)
def repeated(q):
    x = nmod_poly([0, 1], q)
    f = nmod_poly([z % q for z in line], q)
    assert f.gcd(f.derivative()).degree() == 0
    roots = (pow(x, q, f)-x).gcd(f).degree()
    assert roots in (1, 30)
    cases[roots] += 1
    return 3*roots


def good(q, a):
    disc = a*a-4*q
    twist = a if pow(q, 14, 29) == 1 else -a
    prev, tr = 2, twist
    # g^j = x + y*g in the companion algebra.
    x, y = 0, 1
    n, j = q, 1
    symbol = pow(disc, 14, 29)
    while n < X:
        if not y:
            factor = 90
        elif symbol == 0:
            factor = 3 if disc % 841 else repeated(q)
        elif symbol != 1:
            factor = 0
        elif tr % 29 == 0 or (tr*tr-2*n) % 29 == 0:
            factor = 6
        else:
            factor = -1
        if factor and tr:
            yield n, j, tr*factor
        x, y = -q*y % 29, (x+a*y) % 29
        prev, tr = tr, twist*tr-q*prev
        n, j = n*q, j+1


def rows(path):
    assert sha256(path.read_bytes()).hexdigest() == '0bb231f3449f51945c111d8313096edda6dffb38b74ff1a99eee008e869459d4'
    small = [(11**j, j, (-1)**j*(6 if j == 7 else -1)) for j in range(1, 8)]
    small += [(29**j, j, 6*(-29)**(j//2)) for j in (2, 4)]
    with path.open('rb') as stream:
        for row in stream:
            q, a = map(int, row.split())
            if q > 8192:
                break
            small.extend(good(q, a))
        rest = chain.from_iterable(good(*map(int, r.split())) for r in chain([row], stream))
        yield from merge(sorted(small), rest)


def phi(k):
    y = A(k)/104
    if not k: return A(1)
    if k == 104: return A(0)
    a,b = A(1),y/(2-y)
    total = A(0)
    for i in range(60):
        total += (a-b)*(i+1)/2**(i+2)
        a *= (i+1)/(i+1+y)
        b *= (i+1)/(i+3-y)
    return total+A(0, '3e-17')


def weighted_bound(caps):
    return sum((phi(k)-phi(k+1))*caps[k]/1000 for k in range(104))


if __name__ == "__main__":
    tri = prefix = A(0)
    count = last = 0
    caps = [None]*104
    current = 0
    caps[0] = 0
    for n, j, c in rows(Path(sys.argv[1])):
        assert last < n < X
        last = n
        count += 1
        history.update(f'{n} {j} {c}\n'.encode())
        weight = A(c)/(n*j)
        k = (n**4).bit_length()-1
        if k != current:
            for h in range(current+1,k+1):
                caps[h] = int((prefix*1000).ceil().unique_fmpz())
            current = k
        prefix += weight
        assert prefix < A('1.73')
        if not (prefix*1000 <= caps[k]):
            caps[k] = int((prefix*1000).ceil().unique_fmpz())
        logn = A(n).log()
        tri += weight*logn*(1-logn/R)
    assert tri > -27, tri
    assert current == 103
    upper = weighted_bound(caps)
    assert upper < -1
    print(json.dumps(dict(nonzero=count, last=last, repeated=cases, rows=history.hexdigest(),
                          triangle_floor=int((tri*10**6).floor().unique_fmpz()),
                          final_floor=int((prefix*10**6).floor().unique_fmpz()),
                          prefix_upper_hundredths=173, caps=caps, weighted_upper=int((upper*10**6).ceil().unique_fmpz())), sort_keys=True))
