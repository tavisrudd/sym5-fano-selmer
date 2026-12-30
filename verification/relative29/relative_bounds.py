"""Archimedean and completion bounds, and the rank endpoints."""
from math import factorial
from flint import arb as A, ctx
import json

if not __debug__:
    raise RuntimeError
ctx.prec = 128
pi = A.pi()
L2,L11,L29 = (A(q).log() for q in [2,11,29])
R = 26*L2
D = 20*L2+28*L11+29*L29
G = 3*(120*L2+58*(L11+L29))/2-90*((2*pi).log()+A.const_euler())
assert G < 409
assert (2*G+180*pi**2/(6*R)+54)/R < 51

# Bound the nome from j using |E4-1| and |log(product)| at both endpoints.
j = A(128*29)**3/(2**8*11**3)
for b in (149000,151000):
    q = 1/A(b)
    E = 240*q*(1+4*q+q*q)/(1-q)**5
    U = 24*q/(1-q)**2
    if b == 149000:
        assert b*(1+E)**3*U.exp() < j
    else:
        assert b*(1-E)**3*(-U).exp() > j
lo, hi = A(149000).log(), A(151000).log()
u = 24*A(149000)/(148999**2)
omega = (2*pi).log()-(hi+u+8*L2+3*L11)/12
base = 30*omega+14*(lo/pi).log()-D/2+20*L2
assert base > -A('63.4')

# t=1/2-r. Use lower endpoints for t^2 and upper endpoints for cosh.
h = (-lo/2).exp()
def arch(a,b):
    return (lo*a*a/2-hi/24-(1+2*h*(lo*b).cosh()+h*h).log()
            -h*h*(1+h*h)/(1-h*h))

N = 10000
for i in range(N):
    a,b = A(i)/(2*N), A(i+1)/(2*N)
    c,d = abs(N-2*i), abs(N-2*i-2)
    twice = arch(A(min(c,d))/(2*N),A(max(c,d))/(2*N))
    H = (5*L11/4+4*arch(a,b)+twice+L2/3)/8
    assert H*420 > A('72.6'), (i,H)

# Upper bound C=integral (tanh^2(x/2)-1_{x>=1}) dx/x.
# First panel uses tanh(x/2)<=x/2. Thereafter use monotonicity.
M = 10000
C = 1/(8*A(M)**2)
for i in range(1,12*M):
    C += (((A(i+1)/(2*M)).tanh()**2-int(i>=M))
          *(A(i+1)/i).log())
assert C < -A('.483')
cost = G*2*L2/R+90*(pi**2/(6*R))**2+A(json.loads(open('relative_primes.json').read())['weighted_upper'])/10**6
def bound(m):
    d = 3*m
    s = (cost + d*(R.log()+C) - 3*base + m*A(7).log()/2
         + A(factorial(d+1)).log() - d*(pi*A('72.6')/2).log())
    return m+2+s/L29
def up(x):
    return int((x*10**6).ceil().unique_fmpz())
print(json.dumps(dict(G=up(G), neg_base=up(-base), constant=up(C),
                      cost=up(cost), endpoints=[up(bound(m)) for m in range(17)]),
                 sort_keys=True))
