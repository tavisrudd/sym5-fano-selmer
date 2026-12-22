"""Evaluate Fano cycles A, B mod 25 (and mod 5) at eligible primes q with 25 | #E(F_q)."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import sys
import subprocess

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
V = ROOT
sys.path.insert(0, str(V))

from sage.all import EllipticCurve, GF, PolynomialRing, Zmod
import k1_independence_row as rows
from k1_lines import tensor
from twist_fixed_lines import (SEED, coefficients, cubic_coefficients, descended_basis,
                               edge_forms, fixed_lines, quotient_chart, run_path)

minimal = EllipticCurve([0, -1, 0, -77, 289])
pencil = run_path(str(SEED / "elliptic-factor.py"))
original, triples = pencil["cubic_identity"]()


def encode(p, s, g, root):
    degree, basis = descended_basis(g, p)
    K = basis.base_ring()
    t = 6 / (s - 1)

    def digits(x):
        a = list(map(int, K(x).polynomial().list()))
        return a + [0] * (degree - len(a))

    data = [p, degree]
    data.extend(int(-x) for x in K.modulus().list()[:-1])
    for i in range(degree):
        data.extend(digits(K.gen() ** (i * p)))
    data.extend(tensor(cubic_coefficients(basis, t, triples), p).flat)
    data.extend(map(int, (*quotient_chart(s, 1), root.a4(), root.a6())))
    forms = {}
    for h in reversed(fixed_lines.GROUP):
        i, j = h[4:]
        if i < j:
            forms[i, j] = [edge_forms([r[k] for k in h], t) for r in basis]
    assert len(forms) == 15
    for key in sorted(forms):
        for r in forms[key]:
            for entry in r:
                data.extend(digits(entry))
    return " ".join(map(str, data)) + "\n"


def solve(exe, data):
    output = subprocess.run([exe], input=data, text=True,
                            stdout=subprocess.PIPE, check=True).stdout
    return list(map(int, output.split()))


def check_class(g, job, p, root, logs):
    count, *pts = job.result()
    trace = int(root.trace_of_frobenius())
    chi = sum(g[i] == i for i in range(6)) - 1
    chi2 = sum(g[g[i]] == i for i in range(6)) - 1
    assert len(pts) == 10
    assert 2 * count == 2 * (1 + p * p - (1 + p) * trace * chi) + trace**2 * chi**2 - (trace**2 - 2 * p) * chi2
    values = []
    for x, y in zip(pts[::2], pts[1::2]):
        point = root(0) if x == y == -1 else root(x, y)
        values.append(logs[point])
    return dict(permutation=list(g), count=count, logs=values)


def run_prime(p, exe, pool):
    k = GF(p)
    fixed_lines.PRIME = p
    z = k(-11)
    w = 729 / z
    local = minimal.change_ring(k)
    n = int(local.cardinality())
    assert n % 25 == 0 and p % 5 != 1
    # Find exact 5-primary order M = 5^e || n
    M = 1
    tmp = n
    while tmp % 5 == 0:
        M *= 5
        tmp //= 5
    cofactor = n // M
    # Exact universal formula H(q) / d(q) mod M (matches Lambda_q = (q-1)^2/5 * D(l_S))
    R = Zmod(M)
    q = R(p)
    d = 3 * q * q + 4 * q + 3
    t = 5 * q * q + 6 * q + 5
    H = [R(0), (q - 1) ** 2, t, -t, -14 * q * q - 20 * q - 14]
    coeff = [int(x / d) for x in H]

    quotient = EllipticCurve(k, coefficients(z)[1])
    root_z = EllipticCurve(k, coefficients(z)[0])
    x = PolynomialRing(k, "x").gen()
    phi = root_z.isogeny(x - 3 * (z - 5) * (z + 27))
    assert phi.degree() == 3 and phi.codomain() == quotient and phi.scaling_factor() == 1
    c = 3 * k(7) / z

    G = min((P for P in local.points() if P.order() == M), key=rows.coordinates)
    todo = []
    for source, parameter in [("w", w), ("z", z)]:
        root = EllipticCurve(k, coefficients(parameter)[0])
        if source == "w":
            assert (root.a4(), root.a6()) == (c**4 * quotient.a4(), c**6 * quotient.a6())
        assert n == int(root.cardinality())
        gen_M = min((P for P in root.points() if P.order() == M), key=rows.coordinates)
        logs_M = {i * gen_M: i for i in range(M)}
        base = min(int(u) for u in parameter.sqrt(all=True))
        for marking in [base, -base]:
            s = k(marking)
            pencil["check_smooth"](original, k, 6 / (s - 1))
            jobs = [(g, pool.submit(solve, exe, encode(p, s, g, root)))
                    for g in fixed_lines.class_representatives()[1:]]
            todo.append((source, root, gen_M, logs_M, marking, jobs))

    totals = {}
    records = []
    for source, root, gen_M, logs_M, marking, jobs in todo:
        classes = [check_class(g, job, p, root, {P: logs_M[cofactor * P] for P in root.points()}) for g, job in jobs]
        raw_mod_M = [
            classes[0]["logs"][0],
            classes[0]["logs"][2],
            classes[1]["logs"][0],
            classes[2]["logs"][0],
            classes[3]["logs"][0],
        ]
        log_M = sum(ci * ri for ci, ri in zip(coeff, raw_mod_M)) % M
        point = log_M * gen_M
        if source == "z":
            image = 9 * phi(point)
        else:
            image = quotient(0) if point.is_zero() else quotient(point[0] / c**2, point[1] / c**3)
        totals.setdefault(source, []).append(image)
        records.append(dict(source=source, s=marking, raw_mod_M=raw_mod_M, log_mod_M=log_M))

    cols_M = []
    inv2 = pow(2, -1, M)
    for source in ("z", "w"):
        a, b = totals[source]
        assert a == b, (p, source, a, b)
        point = inv2 * (a + b)
        assert 2 * point == a + b
        P = local(0) if not point else local((point[0] + 192) / 24**2, point[1] / 24**3)
        cols_M.append(next(i for i in range(M) if i * G == P))

    cols_5 = [v % 5 for v in cols_M]
    return dict(p=p, card=n, M=M, coeff_mod_M=coeff, cols_mod_M=cols_M, cols_mod_5=cols_5, markings=records)


if __name__ == "__main__":
    exe = sys.argv[1]
    primes = [int(x) for x in sys.argv[2:]]
    with ThreadPoolExecutor(max_workers=6) as pool:
        results = [run_prime(p, exe, pool) for p in primes]
    print(json.dumps(results, indent=2))
