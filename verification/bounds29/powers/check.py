"""Enclose the three orders and all even-rank budgets from rounded inputs."""
from contextlib import chdir
import json
from pathlib import Path
from runpy import run_path
import sys

from flint import arb as A, ctx

if not __debug__:
    raise RuntimeError("enable assertions")

signed = Path("../../new69").resolve()
sys.path.insert(0, str(signed))
with chdir(signed):
    old = run_path("check.py")["values"]
    total = json.loads(Path("relative_order34.json").read_text())[-1]
assert old == json.loads(Path("relative_two_tests.json").read_text())

ctx.prec = 160
last = json.loads(Path("relative_character.jsonl").read_text().splitlines()[-1])
assert last["limit"] == 12 * 2**30
for key in ("primes", "traces", "triangle_floor", "limit"):
    assert last[key] == total[key]
assert len(last["buckets"]) == 4
J = A(last["limit"]).log()
pi = A.pi()
G = (120*A(2).log() + 58*A(11*29).log())/2 - 30*((2*pi).log()+A.const_euler())
# Each stored bucket is a floor in millionths. Choose the lower end of
# the weighted term separately for each sign of the cosine.
upper = []
for a in (1, 2, 3):
    lower = A(0)
    for k, b in enumerate(last["buckets"]):
        weight = (2*pi*k*a/7).cos()
        assert weight > 0 or weight < 0
        lower += (b + int(weight < 0)) * weight
    bound = (2*G + 10*pi**2/J - 2*lower/10**6)/J
    upper.append(int((bound*10**6).ceil().unique_fmpz()))
assert upper == last["upper"] and upper[1] < 12*10**6
print("Order ceilings in millionths", *upper)

# Retain only two decimals of the gain, always rounding down or further.
gains = [1607, 1454, 1322, 1191, 1059, 928, 796]
budgets = []
for m, cents in zip(range(0, 13, 2), gains, strict=True):
    shift = 42*A(3).log() + 6*(A(378)/100).log() + 3*m*(A(3645)/7630).log()
    if m:
        shift += (A(473)/957).log()
    assert shift / A(29).log() > A(cents)/100
    budgets.append((old[m] - cents*10**4)//10**6)
assert budgets == [51, 51, 52, 53, 56, 58, 61]
print("Ceilings for m = 0, 2, ..., 12", *budgets)
assert max(budgets[:-1]) == 58
