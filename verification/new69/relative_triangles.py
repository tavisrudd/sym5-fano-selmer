"""Recover triangles at integral bit widths from the order replay and the short stream."""
import json
import sys
from pathlib import Path
from relative_order34 import A, result, root, rp, rc


def collect(raw):
    records = []
    with (root/"windows").open() as f:
        for i in range(8192):
            row = json.loads(next(f))
            assert row[0] == i
            records.append(row)
    saved = json.loads((Path("relative_order34.json")).read_text())
    for i in (0, 1, 3):
        assert result(records[:saved[i]["limit"]//2**20]) == saved[i]
    rp.X = rc.bound = 2**26
    sums = []
    for k in range(1,20):
        R = A(2**k).log()
        value = A(0)
        for n,j,c in rp.rows(raw):
            if n >= 2**k:
                break
            l = A(n).log()
            value += A(c)*l/(n*j)*(1-l/R)
        sums.append(int((value*10**6).floor().unique_fmpz()))
    for k in range(20,34):
        test = result(records[:2**(k-20)])
        sums.append(test["triangle_floor"])
    return sums


if __name__ == "__main__":
    with (root/"windows").open() as f:
        items = [json.loads(line) for line in f]
    assert [t[0] for t in items] == list(range(12288))
    for r in json.loads(Path("relative_order34.json").read_text()):
        assert result(items[:r["limit"]//2**20]) == r
    print(json.dumps(collect(Path(sys.argv[2]))))
