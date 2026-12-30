"""Generate the ordered good-prime traces and the matching subsequence."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from math import isqrt
from pathlib import Path
from prime_traces import trace_block
import json, sys

if not __debug__:
    raise RuntimeError("enable assertions")

root = Path(sys.argv[1])
root.mkdir(parents=True, exist_ok=True)
limit = 2**26
sieve = bytearray(b'\x01') * (limit+1)
for p in range(2, isqrt(limit)+1):
    if sieve[p]:
        sieve[p*p::p] = bytes(1+(limit-p*p)//p)

def check(i):
    lo = max(2, i*2**20)
    hi = (i+1)*2**20
    primes = [p for p in range(lo, hi) if sieve[p] and p not in (2,11,29)]
    path = root / f"primes-{i}"
    path.write_text("".join(f"{p}\n" for p in primes))
    data = trace_block(path, primes)
    (root/f"raw-{i}").write_bytes(data)
    out = []
    for q, line in zip(primes, data.splitlines(), strict=True):
        p,a = map(int, line.split())
        assert p == q and a*a <= 4*p
        if (a*pow(p,5,29)-1-pow(p,11,29))%29 == 0:
            out.append(line+b"\n")
    return len(primes),sha256(data).digest(),b"".join(out)

with ThreadPoolExecutor(max_workers=8) as pool:
    blocks = list(pool.map(check, range(64)))
stream = b"".join(row[2] for row in blocks)
(root/"stream").write_bytes(stream)
record = dict(primes=sum(row[0] for row in blocks),
              windows=sha256(b"".join(row[1] for row in blocks)).hexdigest(),
              matches=stream.count(b"\n"),stream=sha256(stream).hexdigest())
print(json.dumps(record,sort_keys=True))
assert record['stream'] == json.loads(Path('traces.json').read_text())['stream']
