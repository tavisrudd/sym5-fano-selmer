"""Scalar rank endpoints from verified Gaussian and spectral certificates."""
from contextlib import chdir
import json
from math import factorial
from pathlib import Path
from relative_ce import A, floor, polynomial, positive
from flint import ctx

if not __debug__:
    raise RuntimeError
ctx.prec = 160




pi, L = A.pi(), A(2).log()
G = 3 * (120 * L + 58 * (A(11).log() + A(29).log())) / 2 - 90 * (
    (2 * pi).log() + A.const_euler()
)
R = 26 * L
c = A(11).log()/4 + 45*L/192 + A(29).log()/900
C = A(11).log()/4 + L + A(29).log()/30
prime = A(json.loads(Path("relative_smooth.json").read_text())["upper"]) / 10**6
base = G/13 + 90*pi**2/6 * (2*L/R**2) + prime

def jvalue(n):
    t = A(1)/n
    e = 240*t*((1+4*t+t*t)/(1-t)**5-1)
    logerr = 24*t/(1-t)**2
    return n*(1-240*t+A(0,e))**3*A(0,logerr).exp()


assert jvalue(150800) < A(128*29)**3/(2**8 * 11**3) < jvalue(150900)
l,u = A(150800).log(),A(150900).log()
omega = (2*pi).log()-(u+24*A(149000)/148999**2+8*L+3*A(11).log())/12
period = 30*omega+14*(l/pi).log()-(20*L+28*A(11).log()+29*A(29).log())/2+20*L
radius = A(".38")
D = 420*(c-radius**2/(4*l))
diag = 420*(C+u/12-radius.log()+A(1)/4+A(2)/148999)/D
gamma = 90*(A("3.5")*A(3).zeta()/R**3-2*pi**4/(15*R**4))
tri = json.loads(Path("relative_triangles.json").read_text())
assert len(tri)==33


def gain(d,h,label):
    coef = [A(s)/10**10-A(1)/110000 for s in Path(f"minor{label}.txt").read_text().split()]
    assert len(coef)==33
    total = A(0)
    for i,(a,b) in enumerate(zip(coef,tri),1):
        J=i*L
        t=A(b+(1 if a>0 else 0))/10**6
        mass=(2*(G+h)+180*(pi**2/6-(A(1)/2**i).polylog(2))/J-2*t)/J
        total += a*(mass-d)*i*i/338
    return total



row = json.loads(Path("relative_order34.json").read_text())[-1]
assert row["limit"] == 12884901888
J = A(row["limit"]).log()
assert 8/J < A(".65")
assert A(4)/13 - (gain(0,4,33)-gain(0,0,33)) < A(".60")
assert row["primes"] == 579626879 and row["triangle_floor"] == -30484263
assert (2*G+30*pi**2/J-2*A(row["triangle_floor"])/10**6)/J < A("38.302104")
assert period > A("-63.313847")
assert json.loads(Path("relative_smooth.json").read_text())["upper"] == -2337980
values = []
for m in range(13):
    d,q = 3*m,4*m+12
    if d >= 18:
        g,h,f = polynomial(d,q)
        for p in (g,h,f):
            positive(p)
        vol = d*(2*pi*D/q).log()+A(f[0]/(q*g[0])).log()-diag.log()
    elif d:
        vol = d*(pi*D/2).log()-diag.log()-A(factorial(d+1)).log()
    else:
        vol = A(0)
    x = 2+m+(base-gamma+A(".60")+d*(R.log()-A(".48359"))-3*period+
             m*A(7).log()/2-vol-gain(d,0,33))/A(29).log()
    values.append(-floor(-x))
assert max(values)<70000000
print(json.dumps(dict(d_upper=36, maximum=max(values), dimensions=len(values))))
