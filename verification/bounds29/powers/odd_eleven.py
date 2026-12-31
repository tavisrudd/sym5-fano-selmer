"""Arb extension to Sym^11, 64 blocks of good primes."""
from pathlib import Path
from hashlib import sha256
from concurrent.futures import ProcessPoolExecutor
from flint import arb as A, ctx
import sys

ctx.prec=192
root=Path(sys.argv[1])
X=2**26
J=A(X).log()


def window(i):
    raw=(root/f"raw-{i}").read_bytes()
    traces=[tuple(map(int,s.split())) for s in raw.splitlines()]
    if i==0:
        traces.extend([(11,1),(29,0)])
    total=A(0)
    for q,a in traces:
        z=A(q).log()
        b,c,n,j=a,2,q,1
        while n<X:
            u,v=b,1
            for _ in range(10):
                u,v=b*u-n*v,u
            total+=z*(1-j*z/J)*(1 if q==11 else u)/n**6
            b,c,n,j=a*b-q*c,b,n*q,j+1
    return total.str(40)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError
    digest=sha256()
    for i in range(64):
        digest.update((root/f"raw-{i}").read_bytes())
    assert digest.hexdigest()=="0bb231f3449f51945c111d8313096edda6dffb38b74ff1a99eee008e869459d4"
    with ProcessPoolExecutor(max_workers=8) as pool:
        f=sum(A(t) for t in pool.map(window,range(64)))
    g=A(2**24*11**11).log()-12*((2*A.pi()).log()+A.const_euler())
    g+=2*sum(A(6-i)/i for i in range(1,6))
    g+=2*(A.pi()**2-sum(A(6-i)/(i*i) for i in range(1,6)))/J
    print(X,int((f*10**6).floor().unique_fmpz()),int(((g-2*f)*10**6/J).ceil().unique_fmpz()))
