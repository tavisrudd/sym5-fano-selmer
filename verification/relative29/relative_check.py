"""Check half-traces by fixed lines, with a floating diagnostic on the sums."""
from functools import cache
from hashlib import sha256
from itertools import chain
from heapq import merge
from math import log
from pathlib import Path
import json
import sys
from flint import nmod_poly

if not __debug__:
    raise RuntimeError
p = 29
bound = 2**26
poly = json.loads(Path('line_field.json').read_text())[::-1]


@cache
def trace(q, a, j):
    # Count invariant lines and the eigenvalue ratios of a companion power.
    x, y, z, w = 1, 0, 0, 1
    for _ in range(j):
        x, y, z, w = -q*z % p, -q*w % p, (x+a*z) % p, (y+a*w) % p
    total = 0
    for u, v in [(1,t) for t in range(p)] + [(0,1)]:
        r, s = (x*u+y*v) % p, (z*u+w*v) % p
        if (u*s-v*r) % p == 0:
            lam = r if u else s
            ratio = lam**2*pow(q,-j,p) % p
            total += 6 if pow(ratio,16,p)==1 else -1
    assert total % 2 == 0
    return total//2


def terms(q, a):
    n, j = q, 1
    prev, b = 2, a
    while n < bound:
        t = trace(q%p, a%p, j)
        if t == 3 and (a*a-4*q) % 841 == 0:
            f = nmod_poly([v%q for v in poly],q)
            if all(h.degree()==1 and e==1 for h,e in f.factor()[1]):
                t = 90
        if t*b:
            eps = 1 if pow(n,14,p)==1 else -1
            yield n,j,t*b*eps
        n *= q
        j += 1
        prev, b = b, a*b-q*prev


def ordered():
    small = [(11**j,j,c) for j,c in enumerate([1,-1,1,-1,1,-1,-6],1)]
    small += [(841,2,-174),(841**2,4,5046)]
    with open(sys.argv[1],'rb') as f:
        for line in f:
            q,a = map(int,line.split())
            if q > 8192:
                break
            small.extend(terms(q,a))
        rest = chain.from_iterable(terms(*map(int,row.split())) for row in chain([line],f))
        yield from merge(sorted(small),rest)


if __name__ == "__main__":
    digest = sha256()
    s = peak = tri = 0.
    for n,j,c in ordered():
        digest.update(f'{n} {j} {c}\n'.encode())
        s += c/n/j
        peak = max(s,peak)
        tri += c/n/j*log(n)*(1-log(n)/log(bound))
    ref = json.loads(Path('relative_primes.json').read_text())
    assert digest.hexdigest() == ref['rows']
    assert abs(tri-ref['triangle_floor']/1e6)<1e-6 and peak<1.73
    print('PASS', digest.hexdigest())
