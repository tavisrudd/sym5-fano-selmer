"""Verify a trigonometric minorant on a full half period with Arb."""
from functools import lru_cache
from flint import arb as A, ctx
from pathlib import Path
import json, sys

if not __debug__:
    raise RuntimeError
ctx.prec = 112
R = 26 * A(2).log()
coeff = [A(s) / 10**10 - A(1)/110000 for s in Path(sys.argv[1]).read_text().split()]
assert len(coeff) == 33
k = range(1,34)
quad = sum(c*(A(i)/13)**2/2 for i,c in zip(k,coeff))
quart = sum(abs(c)*(A(i)/13)**4/24 for i,c in zip(k,coeff))
deriv = sum(abs(c)*(A(i)/13)**2 for i,c in zip(k,coeff))
assert deriv + 2*A(2).log() < 5
t = A(1)
assert quad + quart/16 < (t.tanh()-t.cosh().log())*(t/4).cos()**2*16/17
assert quad - quart/16 > -A(".25")
assert (1+32*A(2).log()).log() < A(".8")*(1+R**2/4).log()
assert ((A(1)/16+R**2/64)/(A(1)/16+2*A(2).log())).log() > A(".5")
assert quad - quart/16 > -A(".055")*(1+(R/2)**2).log()

weights = []
prev = A(0)
for j in range(1,16385):
    u = A(j)/2048
    cur = u*u.tanh()-u.cosh().log()
    assert cur > prev
    weights.append((u*u,cur-prev))
    prev = cur


@lru_cache(None)
def values(n):
    v = A(n)/4096
    p = sum(c*(1-(i*v/13).cos()) for i,c in zip(k,coeff))
    return v*v,v.cos()**2,p


@lru_cache(None)
def kernel(n):
    t = values(n)[0]
    return sum(w*t/(t+u2) for u2,w in weights)


def cover(a,b):
    va,ca,pa = values(a)
    vb,cb,pb = values(b)
    penalty = A(5)*(b-a)**2/(8*4096**2)
    eta = A(".055")*va*(1+R*R/(64*va)).log()
    if (pa+eta > penalty and pb+eta > penalty
            and ca*kernel(a)-pa > penalty and cb*kernel(a)-pb > penalty):
        return 1
    assert b-a > 1,(a,b,pa,ca*kernel(a),eta)
    mid = (a+b)//2
    return cover(a,mid)+cover(mid,b)


if __name__ == "__main__":
    assert 41 > 13*A.pi()
    print(json.dumps(dict(leaves=cover(1024,41*4096))))
