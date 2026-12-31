"""Independent diagnostic, direct conjugate eigenvalues and P^n weights."""
from math import sqrt, pi, log, fsum
import sys,json
from pathlib import Path

expected=json.loads(Path("odd_direct.json").read_text())
traces=[tuple(map(int,s.split())) for s in Path(sys.argv[1]).read_bytes().splitlines()]
traces.append((29,0))
for X in map(int,expected):
    J=log(X)
    term=[[] for _ in range(5)]
    for q,a in traces:
        if q>=X: continue
        z=complex(a,sqrt(4*q-a*a))/(2*sqrt(q))
        p=q
        while p<X:
            w=log(q)*(1-log(p)/J)/sqrt(p)
            for k in range(2,7):
                term[k-2].append(w*2*sum((z**j).real for j in range(1,2*k,2)))
            p*=q
            z*=complex(a,sqrt(4*q-a*a))/(2*sqrt(q))
    for k in range(2,7):
        f=fsum(term[k-2])
        for j in range(1,7):
            if 11**j<X:
                f+=log(11)*(1-j*log(11)/J)/(11**(j*k))
        C=2**(4*k)*11**(2*k-1)
        g=log(C)-2*k*(log(2*pi)+.57721566490153286)
        g+=2*sum((k-i)/i for i in range(1,k))
        g+=2*(k*pi**2/6-sum((k-i)/(i*i) for i in range(1,k)))/J
        value=(g-2*f)/J
        assert 0<expected[str(X)][k-2]-1e6*value<1
print("PASS 20 triangle bounds by conjugate eigenvalue sums")
