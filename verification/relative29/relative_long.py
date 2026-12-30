"""Longer triangle with trace blocks and a second fixed-line calculation."""
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from math import isqrt
from pathlib import Path
from prime_traces import trace_block
import sys
import os
import json
import relative_primes as rp
import relative_check as rc
from flint import arb as A

if not __debug__:
    raise RuntimeError
root = Path(sys.argv[1])
root.mkdir(exist_ok=True)
exponent = int(os.environ.get("RELATIVE_EXPONENT", "30"))
assert exponent in (30, 31)
X = 2**exponent
rp.X = rc.bound = X
R = A(X).log()
block = 2**20


def window(i):
    lo,hi = i*block,(i+1)*block
    bits = bytearray(b'\1')*block
    for k in range(2,isqrt(hi)+1):
        if k > 2 and k%2 == 0:
            continue
        start = max(k*k-lo, (-lo)%k)
        if start < block:
            bits[start::k] = bytes(1+(block-start-1)//k)
    primes = [lo+t for t in range(block) if bits[t] and lo+t not in (0,1,2,11,29)]
    path = root/f'primes-{i}'
    path.write_text(''.join(f'{q}\n' for q in primes))
    data = trace_block(path, primes)
    tri = A(0)
    rows = sha256()
    count = 0
    for q,row in zip(primes,data.splitlines(),strict=True):
        p,a = map(int,row.split())
        assert p==q and a*a<=4*p
        v = list(rp.good(q,a))
        assert v == list(rc.terms(q,a))
        for n,j,c in v:
            rows.update(f'{n} {j} {c}\n'.encode())
            count += 1
            l = A(n).log()
            tri += A(c)/(n*j)*l*(1-l/R)
    return (len(primes),sha256(data).digest(),count,rows.digest(),tri.str(25))


if __name__ == '__main__':
    with ProcessPoolExecutor(max_workers=8) as pool:
        totals = []
        for i,w in enumerate(pool.map(window,range(X//block))):
            totals.append(w)
            if (i+1)%64 == 0:
                (root/'milestone').write_text(str(i+1))
    def digest(k,items):
        return sha256(b''.join(t[k] for t in items)).hexdigest()
    assert digest(1,totals[:64]) == json.loads(Path('traces.json').read_text())['windows']
    tri = sum(A(w[4]) for w in totals)
    bad = [(11**j,j,(-1)**j*(6 if j%7==0 else -1)) for j in range(1,9)]
    bad += [(29**j,j,6*(-29)**(j//2)) for j in (2,4,6)]
    for n,j,c in bad:
        assert n<X
        l = A(n).log()
        tri += A(c)/(n*j)*l*(1-l/R)
    peak = (818+180*A.pi()**2/(6*R)-2*tri)/(3*R)
    print(json.dumps(dict(traces=digest(1,totals),rows=digest(3,totals),
          primes=sum(t[0] for t in totals),nonzero_good=sum(t[2] for t in totals),
          triangle_floor=int((tri*10**6).floor().unique_fmpz()),
          multiplicity_upper=int((peak*10**6).ceil().unique_fmpz())),sort_keys=True))
