from math import log,pi,fsum,cos,acos,sqrt
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import sys
root=Path(sys.argv[1])
X=2**26
J=log(X)
def calc(i):
 def vals():
  traces=[tuple(map(int,s.split())) for s in (root/f"raw-{i}").read_bytes().splitlines()]
  if i==0:traces.extend([(11,1),(29,0)])
  for q,a in traces:
   z=log(q);n=q;j=1;theta=acos(a/(2*sqrt(q)))
   while n<X:
    w=z*(1-log(n)/J)
    yield w*(1/n**6 if q==11 else 2*sum(cos(r*j*theta) for r in range(1,12,2))/sqrt(n))
    n*=q;j+=1
 return fsum(vals())
if __name__=='__main__':
 with ProcessPoolExecutor(max_workers=8) as pool:
  f=fsum(pool.map(calc,range(64)))
 k=6
 g=log(2**24*11**11)-12*(log(2*pi)+.57721566490153286)
 g+=2*sum((k-i)/i for i in range(1,k))
 g+=2*(k*pi**2/6-sum((k-i)/(i*i) for i in range(1,k)))/J
 assert -550015<f*1e6<-550014 and 1825865<(g-2*f)*1e6/J<1825866
 print("PASS Sym^11 by angular sums")
