"""Arithmetic Frobenius traces for the relative characters, intervals via Arb."""
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from math import isqrt
import os
from pathlib import Path
from contextlib import chdir
import sys

from flint import arb as A, ctx
provider = Path("../../relative29").resolve()
sys.path.insert(0, str(provider))
with chdir(provider):
    from relative_primes import repeated
    from prime_traces import trace_block

if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = 128
root = Path(sys.argv[1])
block = 2**20
history = {r['limit']//block: r for r in json.loads(Path("../../new69/relative_order34.json").read_text())}
end = max(history)
limit = block*end
assert limit == 12*2**30 < 3**29
def trace_file(i):
    path = root/f"raw-{i}"
    if path.exists():
        return path.read_bytes()  # whole stream checked against historical digest
    lo,hi = i*block,(i+1)*block
    bits = bytearray(b'\1')*block
    for k in range(2,isqrt(hi)+1):
        if k>2 and k%2==0:
            continue
        start = max(k*k-lo,(-lo)%k)
        if start<block:
            bits[start::k] = bytes(1+(block-start-1)//k)
    primes = [lo+t for t in range(block) if bits[t] and lo+t not in (0,1,2,11,29)]
    inp = root/f'p-{i}'
    inp.write_text(''.join(f'{q}\n' for q in primes))
    data = trace_block(inp, primes)
    inp.unlink()
    assert [int(row.split()[0]) for row in data.splitlines()] == primes
    path.write_bytes(data)
    return data


# Split powers have ratio r with r+1/r = b^2/n - 2.
# At r=-1 that equality alone does not distinguish the nonsplit case.
label = {}
for j in range(28):
    u = pow(2,j,29)
    key = (u+pow(u,-1,29))%29
    label[key] = min(j%7,(-j)%7)
assert len(label) == 15
square = {j*j%29 for j in range(1,29)}


def terms(p,a):
    t = a if p%29 in square else -a
    n,j,b,c = p,1,t,2
    y,z = 1,0
    while n<limit:
        if b:
            if y==0:
                yield n,j,0,30*b
            elif (a*a-4*p)%29 == 0:
                count = 1 if (a*a-4*p)%841 else repeated(p)//3
                yield n,j,0,count*b
            elif (a*a-4*p)%29 in square:
                r = label[(b*b*pow(n,-1,29)-2)%29]
                yield n,j,r,2*b
        n,j,b,c,y,z = n*p,j+1,t*b-p*c,b,(t*y+z)%29,-p*y%29


def window(i):
    data = trace_file(i)
    sums = [A(0)]*8
    powers = []
    rows = data.splitlines()
    for row in rows:
        p,a = map(int,row.split())
        assert i*block<=p<(i+1)*block and a*a<=4*p
        for n,j,r,c in terms(p,a):
            if j!=1:
                powers.append((n,j,r,c))
            else:
                l = A(n).log()
                x = A(c)*l/n
                sums[r] += x
                sums[r+4] += x*l
    return [i,len(rows),sha256(data).hexdigest(),[x.str(32) for x in sums],powers]


def result(items):
    ref = history[len(items)]
    digest = sha256(b''.join(bytes.fromhex(t[2]) for t in items)).hexdigest()
    assert digest == ref["traces"] and sum(t[1] for t in items)==ref["primes"]
    X = len(items)*block
    J = A(X).log()
    w = [sum(A(row[3][k])-A(row[3][4+k])/J for row in items) for k in range(4)]
    powers = [p for row in items for p in row[4] if p[0]<X]
    g = next(u for u in range(28) if pow(2,u,29)==11)
    for j in range(1,11):
        if 11**j<X:
            powers.append((11**j,j,min((g*j)%7,(-g*j)%7),2*(-1)**j))
        if j%2==0 and 29**j<X:
            powers.append((29**j,j,0,2*(-29)**(j//2)))
    for n,j,r,c in powers:
        l = A(n).log()
        w[r] += A(c)*l/(j*n)*(1-l/J)
    pi = A.pi()
    G = (120*A(2).log()+58*(A(11).log()+A(29).log()))/2-30*((2*pi).log()+A.const_euler())
    sums = [sum(w[k]*(2*pi*k*a/7).cos() for k in range(4)) for a in (1,2,3)]
    bounds = [(2*G+10*pi*pi/J-2*t)/J for t in sums]
    def floor(t):
        return int((t*10**6).floor().unique_fmpz())
    assert floor(sum(sums))==ref['triangle_floor']
    return dict(limit=X,primes=ref["primes"],traces=digest,triangle_floor=floor(sum(sums)),
                buckets=list(map(floor,w)),individual=list(map(floor,sums)),upper=[-floor(-t) for t in bounds])


if __name__=='__main__':
    root.mkdir(exist_ok=True)
    workers = int(os.environ.get("JOBS", "1"))
    assert 1 <= workers <= 12
    items = []
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for row in pool.map(window, range(end)):
            assert row[0] == len(items)
            items.append(row)
            if len(items) in history:
                print(json.dumps(result(items), sort_keys=True), flush=True)
    assert len(items) == end
