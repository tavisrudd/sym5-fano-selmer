"""Independent diagnostic. Recover character contrasts from projective fixed lines."""
from functools import cache
from hashlib import sha256
from math import log,cos,pi,fsum
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("enable assertions")

block = 2**20
# For the common part use the earlier signed total. Scalar and unipotent
# powers, including ambiguous repeated roots, contribute zero to contrasts.
labels = {pow(2,t,29):min(t%7,(-t)%7) for t in range(28)}
eps = [0]+[1 if pow(p,14,29)==1 else -1 for p in range(1,29)]


@cache
def label(p,a,j):
    x,y,z,w = 1,0,0,1
    for _ in range(j):
        x,y,z,w = -p*z%29,-p*w%29,(x+a*z)%29,(y+a*w)%29
    found = []
    for u,v in [(1,i) for i in range(29)]+[(0,1)]:
        r,s = (x*u+y*v)%29,(z*u+w*v)%29
        if (r*v-s*u)%29==0:
            found.append(labels[(r if u else s)**2*pow(p,-j,29)%29])
    if len(found)!=2:
        return 0
    assert found[0]==found[1]
    return found[0]


table = [[label(p,a,1) for a in range(29)] for p in range(1,29)]
table.insert(0,None)


def window(args):
    i,root,limit = args
    data = (root/f'raw-{i}').read_bytes()
    rows = data.splitlines()
    first = [[],[],[],[]]
    second = [[],[],[],[]]
    def add(n,j,c,k):
        if k:
            y = log(n)
            v = 2*c*y/(n*j)
            first[k].append(v)
            second[k].append(v*y)
    for line in rows:
        p,a = map(int,line.split())
        k = table[p%29][a%29]
        if k:
            add(p,1,a*eps[p%29],k)
        if i==0 and p*p<limit:
            j,n,b,c = 2,p*p,a*a-2*p,a
            while n<limit:
                add(n,j,b*eps[n%29],label(p%29,a%29,j))
                j,n,b,c = j+1,n*p,a*b-p*c,b
    if i==0:
        for j in range(1,11):
            if 11**j<limit:
                add(11**j,j,(-1)**j,labels[pow(11,j,29)])
    return len(rows),sha256(data).digest(),list(map(fsum,first+second))


if __name__=="__main__":
    from concurrent.futures import ProcessPoolExecutor
    root = Path(sys.argv[1])
    data = [json.loads(s) for s in Path(sys.argv[2]).read_text().splitlines()]
    ref = data[-1]
    limit = ref["limit"]
    workers = int(sys.argv[3])
    assert 1<=workers<=12
    with ProcessPoolExecutor(max_workers=workers) as pool:
        rows = list(pool.map(window,((i,root,limit) for i in range(limit//block))))
    assert sum(x[0] for x in rows)==ref["primes"]
    assert sha256(b''.join(x[1] for x in rows)).hexdigest()==ref["traces"]
    v = [fsum(r[2][k]-r[2][k+4]/log(limit) for r in rows) for k in range(4)]
    for k in (1,2,3):
        assert abs(v[k]*1e6-ref["buckets"][k]-.5)<.501
    total = (ref["triangle_floor"]+.5)/1e6
    values = [total/3+sum(v[k]*(cos(2*pi*k*a/7)+1/6) for k in (1,2,3)) for a in (1,2,3)]
    assert all(abs(x*1e6-y-.5)<.668 for x,y in zip(values,ref["individual"]))
    print("PASS fixed-line contrasts",limit,ref["primes"])
