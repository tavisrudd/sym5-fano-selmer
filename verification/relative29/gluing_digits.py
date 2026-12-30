"""Classify the matching primes and their initial segment modulo 29 squared."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("enable assertions")
p = 29
m = p*p
data = Path(sys.argv[1]).read_bytes()
assert sha256(data).hexdigest() == json.loads(Path("traces.json").read_text())["stream"]


def digit(x):
    assert x % p == 1
    return x % m // p


def classify(q, tr):
    assert (tr*pow(q, 5, p)-1-pow(q, 11, p)) % p == 0
    if q % p == 1:
        return ("skip" if (q+1-tr) % m == 0 else "Jordan"), None
    d = pow(q, 6, p)
    d = (d-(d*d-tr*d+q)*pow(2*d-tr, -1, m)) % m
    a = (tr-d) % m
    assert a*d % m == q % m and a % p == pow(q, -5, p)
    R = d*pow(a, -1, m) % m
    D = digit(pow(d, 5, m)*pow(q, -2, m))
    H = digit(pow(R, 1-p, m))
    status = ("both" if H else "weight") if D else ("slope" if H else "raw")
    return status, [D, H]


counts = Counter()
raw, pilots, prefixes = [], {}, {}
orders = Counter()
small = {}
previous = -1
digest = sha256()
for line in data.splitlines():
    q, tr = map(int, line.split())
    assert previous < q < 2**26
    previous = q
    status, digits = classify(q, tr)
    if status == "skip":
        continue
    counts[status] += 1
    digest.update(f"{q} {status} {digits}\n".encode())
    if status == "raw":
        raw.append(q)
        k = next(i for i in (2, 4, 7, 14, 28) if pow(q, i, p) == 1)
        orders[k] += 1
        if q <= 2738381:
            small[str(q)] = k
    if q <= 181:
        pilots[str(q)] = digits
    if q in (491737, 588433, 774601, 1270301, 2738381):
        prefixes[str(q)] = dict(counts)
assert sum(prefixes["2738381"].values()) == 7074
print(json.dumps(dict(through=2**26-1, counts=counts, pilots=pilots,
                      raw_count=len(raw), first_raw=raw[:12],
                      raw_prefix=small, orders=orders,
                      prefixes=prefixes, rows_sha256=digest.hexdigest()), sort_keys=True))
