"""Interpolate the signed prime weight on the short trace stream."""
from stream import rp
from relative_primes import A, Path, json, rows, sha256, sys

N = 4096


def phi(k):
    if k == 0:
        return A(1)
    if k == N:
        return A(0)
    y = A(k) / N
    a, b = A(1), y / (2 - y)
    total = A(0)
    for j in range(60):
        total += (a - b) * (j + 1) / 2**(j + 2)
        a *= (j + 1) / (j + 1 + y)
        b *= (j + 1) / (j + 3 - y)
    return total + A(0, "3e-17")


def calculate(path):
    total = mass = A(0)
    grid = [phi(k) for k in range(N + 1)]
    stream = sha256()
    scale = N / A(2**26).log()
    for n, j, c in rows(path):
        stream.update(f"{n} {j} {c}\n".encode())
        x = scale * A(n).log()
        k = int(float(x))
        assert 0 <= k < N and abs(x - k - A(".5")) < A(".50000001")
        weight = A(c) / (n*j)
        mass += abs(weight)
        total += weight * (grid[k] + (x - k) * (grid[k+1] - grid[k]))
    assert stream.hexdigest() == json.loads(Path('../relative29/relative_primes.json').read_text())["rows"]
    err = mass * 14 / (8 * N**2)
    return {"mass_ceiling": int(mass.ceil().unique_fmpz()),
            "lower": int(((total - err)*10**6).floor().unique_fmpz()),
            "upper": int(((total + err)*10**6).ceil().unique_fmpz())}


if __name__ == "__main__":
    print(json.dumps(calculate(Path(sys.argv[1])), sort_keys=True))
