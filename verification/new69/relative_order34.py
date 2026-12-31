"""Incremental order triangles via the two coefficient algorithms."""
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import os
import sys
from flint import arb as A, ctx
from stream import rp, rc
from prime_traces import trace_block

if not __debug__:
    raise RuntimeError
ctx.prec = 128
root = Path(sys.argv[1])
X = 2**34
rp.X = rc.bound = X
block = 2**20


def window(i):
    lo, hi = i*block, (i+1)*block
    bits = bytearray(b'\1')*block
    for k in range(2, isqrt(hi)+1):
        if k > 2 and k%2 == 0:
            continue
        start = max(k*k-lo, (-lo)%k)
        if start < block:
            bits[start::k] = bytes(1+(block-start-1)//k)
    primes = [lo+t for t in range(block) if bits[t] and lo+t not in (0,1,2,11,29)]
    path = root/f'primes-{i}'
    path.write_text(''.join(f'{q}\n' for q in primes))
    data = trace_block(path, primes)
    path.unlink()
    rows = sha256()
    s, z = A(0), A(0)
    powers = []
    count = 0
    for q,row in zip(primes,data.splitlines(),strict=True):
        p,a = map(int,row.split())
        assert p==q and a*a<=4*p
        v = list(rp.good(q,a))
        assert v == list(rc.terms(q,a))
        for n,j,c in v:
            if j != 1:
                powers.append((n,j,c))
                continue
            rows.update(f'{n} {j} {c}\n'.encode())
            count += 1
            l = A(n).log()
            w = (A(c)/n)*l
            s += w
            z += w*l
    return [i,len(primes),sha256(data).hexdigest(),count,rows.hexdigest(),s.str(30),z.str(30),powers]


def digest(items,k):
    return sha256(b''.join(bytes.fromhex(t[k]) for t in items)).hexdigest()


def result(items):
    limit = len(items)*block
    R = A(limit).log()
    tri = sum(A(t[5])-A(t[6])/R for t in items)
    powers = [p for t in items for p in t[7] if p[0]<limit]
    bad = [(11**j,j,(-1)**j*(6 if j%7==0 else -1)) for j in range(1,11) if 11**j<limit]
    bad += [(29**j,j,6*(-29)**(j//2)) for j in (2,4,6) if 29**j<limit]
    for n,j,c in powers+bad:
        l = A(n).log()
        tri += A(c)/(n*j)*l*(1-l/R)
    floor = int((tri*10**6).floor().unique_fmpz())
    bound = (832+30*A.pi()**2/R-2*A(floor)/10**6)/R
    return dict(limit=limit,traces=digest(items,2),first=digest(items,4),
                powers=sha256(''.join(f'{n} {j} {c}\n' for n,j,c in sorted(powers)).encode()).hexdigest(),
                primes=sum(t[1] for t in items),nonzero_good=sum(t[3] for t in items)+len(powers),
                triangle_floor=floor,atom_upper=int((bound*10**6).ceil().unique_fmpz()))



if __name__ == "__main__":
    root.mkdir(exist_ok=False)
    with ProcessPoolExecutor(int(os.getenv("JOBS","1"))) as pool, (root/"windows").open("w") as out:
        for record in pool.map(window,range(12288)):
            print(json.dumps(record), file=out, flush=True)
