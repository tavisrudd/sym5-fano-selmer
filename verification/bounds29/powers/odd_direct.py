"""Positive triangles for direct odd powers of 176c2 using Arb."""
from hashlib import sha256
from pathlib import Path
from flint import arb as A, ctx
import json, sys

if not __debug__:
    raise RuntimeError
ctx.prec=240
raw=Path(sys.argv[1]).read_bytes()
assert sha256(raw).hexdigest()=='f72bd5a7817ca6fa02f25f10668f601a0d4d1948bb47ae612642597436a39590'
traces=[tuple(map(int,line.split())) for line in raw.splitlines()]
traces.extend([(11,1),(29,0)])
traces.sort()


def compute(X):
    J=A(X).log()
    sums=[A(0)]*5
    for q,a in traces:
        if q>=X:
            break
        z=A(q).log()
        b,c,n=a,2,q
        while n<X:
            w=z*(1-A(n).log()/J)
            u,v=b,1
            for j in range(1,12):
                if j%2 and j>=3:
                    sums[(j-3)//2]+=w*(1 if q==11 else u)/n**((j+1)//2)
                u,v=b*u-n*v,u
            n,b,c=n*q,a*b-q*c,b
    gamma=A(0)
    tail=A.pi()**2/6
    for d in range(1,7):
        gamma+=A(d).digamma()-(2*A.pi()).log()+tail/J
        tail-=A(1)/(d*d)
        if d>=2:
            G=(4*d*A(2).log()+(2*d-1)*A(11).log())/2+gamma
            r=2*(G-sums[d-2])/J
            yield int((r*10**6).ceil().unique_fmpz())


print(json.dumps({x:list(compute(x)) for x in (403,8103,2**16,2**20)}))
