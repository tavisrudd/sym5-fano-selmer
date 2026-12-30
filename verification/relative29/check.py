"""Check the interval deductions from the stored prime sums and the gluing totals."""
import json
from pathlib import Path

from flint import arb as A
from relative_primes import weighted_bound

if not __debug__:
    raise RuntimeError("enable assertions")


def load(name):
    return json.loads(Path(name + ".json").read_text())


short = load("relative_primes")
assert len(short["caps"]) == 104
assert short["triangle_floor"] > -27_000_000
assert weighted_bound(short["caps"]) <= A(short["weighted_upper"])/10**6
assert short["weighted_upper"] < -10**6
endpoints = load("relative_bounds")["endpoints"]
assert len(endpoints) == 17
for exponent, name, m, ceiling in [(30, "relative_long", 14, 92),
                                    (31, "relative_deeper", 13, 89)]:
    result = load(name)
    R = A(2).log() * exponent
    # Lower rounding of the triangle suffices to recover the integer cutoff.
    triangle = A(result["triangle_floor"])/10**6
    peak = (818+180*A.pi()**2/(6*R)-2*triangle)/(3*R)
    assert peak < m+1 and result["multiplicity_upper"] // 10**6 == m
    assert max(endpoints[:m+1]) // 10**6 == ceiling

# The stored diagnostics use shift zero. Recompute with Re D >= -4,
# including the outward rounding in the printed proof.
from math import factorial
assert (826 + 30*A.pi()**2/R - 2*triangle)/(3*R) < A("13.91")
bounds = load("relative_bounds")
assert bounds["cost"] <= 30_002_000 and bounds["constant"] <= -483_590
assert bounds["neg_base"] <= 63_330_000
R = 26*A(2).log()
for m in range(14):
    d = 3*m
    s = (A("30.002") + A(4)/13 + d*(R.log()-A(".48359"))
         + 3*A("63.33") + m*A(7).log()/2 + A(factorial(d+1)).log()
         - d*(A.pi()*A("72.6")/2).log())
    upper = m + 2 + s/A(29).log()
    assert upper < A("89.973")
    if m == 0:
        assert upper < A("67.424")

digits = load("gluing_digits")
prefix = digits["prefixes"]["2738381"]
assert sum(prefix.values()) == 7074 and prefix["raw"] == 7
assert digits["raw_count"] == 140
assert load("gluing_orbits")["slots"] == 385
print("Conditional ceiling 89. Both digits vanish at 7 of 7074 primes and at 140 primes in the extended list (385 slots).")
