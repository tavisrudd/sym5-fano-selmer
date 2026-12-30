"""Cross-check the local ambiguity by orbit sums in a companion frame."""
from hashlib import sha256
from pathlib import Path
from collections import Counter
import json
import sys

if not __debug__:
    raise RuntimeError("enable assertions")
data = Path(sys.argv[1]).read_bytes()
assert sha256(data).hexdigest() == 'fd668c4022af55ce6ab939ba24e0499a6efcc24cfffe43a9c30e6d49b65555ae'
p = 29
m = 841


def orbits(q, tr):
    # In the basis X, gX-aX, the second line is reflected.
    a = pow(q, -5, p)
    iq = pow(q, -1, m)
    slope = {}
    weight = {}
    for t in range(p):
        scale = ((tr-a)+(q-a*(tr-a))*t)*iq % m
        slope[t] = (a*t-1)*iq*pow(scale, -1, m) % m
        weight[t] = pow(q, 3, m)*pow(scale, 5, m) % m
        assert weight[t] % p == 1
    rho = iq*pow((tr-a)*iq, -2, p) % p
    remaining = set(range(p))
    value, tangent, lengths = [], [], []
    while remaining:
        x = t = min(remaining)
        u = 1
        carry = motion = size = 0
        while True:
            remaining.remove(t)
            size += 1
            carry += weight[t]//p
            u = u*pow(rho, -1, p) % p
            motion += u*(slope[t]//p)
            t = slope[t] % p
            if t == x:
                break
        lengths.append(size)
        value.append(carry % p)
        if u == 1:
            tangent.append(motion % p)
    if lengths == [p]:
        assert not any(value) and all(tangent) and len(tangent) == 1
        return "Jordan", None, None
    k = max(lengths)
    assert sorted(lengths) == [1]+[k]*(28//k)
    assert len(tangent) == len(lengths)-1
    assert all(value) or not any(value)
    assert all(tangent) or not any(tangent)
    D = value[lengths.index(1)]
    assert all(c == n*D % p for c, n in zip(value, lengths))
    # On each nonsingleton orbit choose (t-center)*u_t=1.
    center = next(t for t in slope if slope[t] % p == t)
    H = set()
    seen = set()
    for t in range(p):
        if t == center or t in seen:
            continue
        x, total = t, 0
        while True:
            seen.add(t)
            total += (slope[t]//p)*pow(slope[t]-center, -1, p)
            t = slope[t] % p
            if t == x:
                break
        H.add(-total*pow(k, -1, p) % p)
    assert len(H) == 1
    h = H.pop()
    assert bool(h) == any(tangent)
    label = {(False, False): "raw", (True, False): "weight",
             (False, True): "slope", (True, True): "both"}
    return label[any(value), any(tangent)], [D, h], k


records = json.loads(Path("gluing_digits.json").read_text())
accum = sha256()
raw, types = {}, Counter()
for line in data.splitlines():
    q, tr = map(int, line.split())
    if (q-1) % p == 0 and (q+1-tr) % m == 0:
        continue
    status, digits, k = orbits(q, tr)
    accum.update(f"{q} {status} {digits}\n".encode())
    if status == "raw":
        raw[str(q)] = k
        types[k] += 1
assert accum.hexdigest() == records["rows_sha256"]
assert {q: k for q,k in raw.items() if int(q) <= 2738381} == records["raw_prefix"]
assert {str(k): n for k,n in types.items()} == records["orders"]
assert len(raw) == records["raw_count"]
print(json.dumps(dict(probes_by_order=types, slots=sum((28//k-5//k)*n
    for k, n in types.items()), rows_sha256=accum.hexdigest()), sort_keys=True))
