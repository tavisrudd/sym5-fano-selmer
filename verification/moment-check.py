"""Compare native collector output with direct integer moments on a small stream."""
import json
import struct
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEGREE, MAX_POWER, LIMIT = 20, 44, 1 << 44
PRIMES = (2, 7, 11, 127, 131, 251, 257, 263, 269, 521, 523)


def mul_z(a):
    # z^2 = z - 1 for z = exp(pi*i/3).
    return -a[1], a[0] + a[1]


def z_power(k):
    value = (1, 0)
    for _ in range(k % 6):
        value = mul_z(value)
    return value


def coefficient(code, k):
    if code in (84, 85):
        return (0, 0)
    if code == 86:
        a, b = z_power(2 * k)
        return (1 + a, b)
    return z_power((1 + code % 6) * k)


def label(p):
    if p in (2, 7, 11):
        return {2: 84, 7: 85, 11: 86}[p]
    return p % 7 + 7 * (p % 7 - 1)


def main():
    # General rows are synthetic Euler factors 1-z^e T; the three bad-prime
    # rows match the producer's local factors. No trace-table generator is used.
    table = ''.join(' '.join(str(x) for k in range(1, MAX_POWER + 1)
                             for x in coefficient(code, k)) + '\n'
                    for code in range(87))
    expected = {}
    bin_primes = {}
    for p in PRIMES:
        n, k = p, 1
        while n <= LIMIT:
            coeff = coefficient(label(p), k)
            if coeff != (0, 0):
                shift = max(0, n.bit_length() - 1 - 7)
                center = n // (1 << shift) * (1 << shift)
                offset = n - center
                row = expected.setdefault((center, k), [[0] * (DEGREE + 1)
                                                        for _ in range(2)])
                for component in range(2):
                    for j in range(DEGREE + 1):
                        row[component][j] += coeff[component] * offset**j
                if k == 1:
                    bin_primes.setdefault(center, []).append(p)
            n *= p
            k += 1
    assert bin_primes[520] == [521, 523]
    assert any(key[1] > 1 for key in expected)
    assert any(row[1][0] for row in expected.values())
    assert any(any(component[j] for component in row for j in range(1, DEGREE + 1))
               for row in expected.values())
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        exe, traces, stream = path/'collector', path/'traces', path/'primes'
        subprocess.run(['c++', '-O2', '-std=c++17', str(HERE/'hecke_prime_moments.cpp'),
                        '-lgmpxx', '-lgmp', '-o', str(exe)], check=True)
        traces.write_text(table)
        stream.write_bytes(b''.join(struct.pack('<IB', p, label(p)) for p in PRIMES))
        lines = subprocess.run([str(exe), str(traces), str(stream)], check=True,
                               capture_output=True, text=True).stdout.splitlines()
    assert list(map(int, lines[0].split())) == [len(PRIMES), PRIMES[-1]]
    observed = {}
    for line in lines[1:]:
        values = list(map(int, line.split()))
        assert len(values) == 2 + 2 * (DEGREE + 1)
        key = tuple(values[:2])
        assert key not in observed
        observed[key] = [values[2:2 + DEGREE + 1], values[2 + DEGREE + 1:]]
    assert observed == expected
    print(json.dumps({'primes': list(PRIMES), 'moment_rows': len(observed),
                      'degrees_per_component': DEGREE + 1,
                      'shared_bin_520': bin_primes[520],
                      'bad_prime_codes_checked': [84, 85, 86],
                      'result': 'all exact moments match'}, indent=2))


if __name__ == '__main__':
    main()
