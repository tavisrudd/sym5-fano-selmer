"""Two-prime check. Run with sage -python star.py EXECUTABLE."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import sys
import subprocess

sys.dont_write_bytecode = True
if not __debug__:
    raise RuntimeError('Assertions must be enabled')
V = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(V))
from sage.all import EllipticCurve, GF, PolynomialRing
import k1_independence_row as rows
from k1_lines import tensor
from twist_fixed_lines import (SEED, coefficients, cubic_coefficients, descended_basis,
                               edge_forms, fixed_lines, quotient_chart, run_path)

ell = rows.ELL = 29
minimal = EllipticCurve([0, -1, 0, -77, 289])
pencil = run_path(str(SEED / "elliptic-factor.py"))
original, triples = pencil["cubic_identity"]()


def encode(p, s, g, root):
    degree, basis = descended_basis(g, p)
    K = basis.base_ring()
    t = 6/(s-1)

    def digits(x):
        a = list(map(int, K(x).polynomial().list()))
        return a + [0]*(degree-len(a))

    data = [p, degree]
    data.extend(int(-x) for x in K.modulus().list()[:-1])
    for i in range(degree):
        data.extend(digits(K.gen()**(i*p)))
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
    return ' '.join(map(str, data))+'\n'


def solve(data):
    output = subprocess.run([sys.argv[1]], input=data, text=True,
                            stdout=subprocess.PIPE, check=True).stdout
    return list(map(int, output.split()))


def check(g, job, p, root, logs):
    count, *pts = job.result()
    trace = int(root.trace_of_frobenius())
    chi = sum(g[i] == i for i in range(6))-1
    chi2 = sum(g[g[i]] == i for i in range(6))-1
    assert len(pts) == 10
    assert 2*count == 2*(1+p*p-(1+p)*trace*chi)+trace**2*chi**2-(trace**2-2*p)*chi2
    values = []
    for x, y in zip(pts[::2], pts[1::2]):
        point = root(0) if x == y == -1 else root(x, y)
        values.append(logs[point])
    return dict(permutation=list(g), count=count, logs=values)


def run(p, pool):
    k = GF(p)
    fixed_lines.PRIME = p
    z = k(-11)
    w = 729/z
    n = rows.eligibility(p, minimal)
    graph = rows.reduce_equations(p, ell)
    # Independent closed tensor formula from pencil.gp, factor eight included.
    q = GF(29)(p)
    d = 3*q*q + 4*q + 3
    t = 5*q*q + 6*q + 5
    assert d and q != 1
    coeff = [0, (q-1)**2, t, -t, -14*q*q-20*q-14]
    assert [int(x/(8*d)) for x in coeff] == graph["raw_to_unit_graph"]
    assert graph["fixed_symmetric_power_indices"] == [2]
    quotient = EllipticCurve(k, coefficients(z)[1])
    root_z = EllipticCurve(k, coefficients(z)[0])
    x = PolynomialRing(k, "x").gen()
    phi = root_z.isogeny(x-3*(z-5)*(z+27))
    assert phi.degree() == 3 and phi.codomain() == quotient and phi.scaling_factor() == 1
    c = 3*k(7)/z
    local = minimal.change_ring(k)
    G = min((P for P in local.points() if P.order() == ell), key=rows.coordinates)
    todo = []
    for source, parameter in [('w', w), ('z', z)]:
        root = EllipticCurve(k, coefficients(parameter)[0])
        if source == 'w':
            assert (root.a4(), root.a6()) == (c**4*quotient.a4(), c**6*quotient.a6())
        assert n == root.cardinality()
        gen = min((P for P in root.points() if P.order() == n), key=rows.coordinates)
        logs = {i*gen: i for i in range(n)}
        base = min(int(t) for t in parameter.sqrt(all=True))
        for marking in [base, -base]:
            s = k(marking)
            pencil["check_smooth"](original, k, 6/(s-1))
            jobs = [(g, pool.submit(solve, encode(p, s, g, root)))
                    for g in fixed_lines.class_representatives()[1:]]
            todo.append((source, root, gen, logs, marking, jobs))
    totals = {}
    records = []
    for source, root, gen, logs, marking, jobs in todo:
        classes = [check(g, job, p, root, logs) for g, job in jobs]
        data = dict(order=n, root_a4_a6=[int(root.a4()), int(root.a6())],
                    generator=rows.coordinates(gen), classes=classes)
        _, raw, log, point = rows.projected_root_point(p, data, graph)
        if source == 'z':
            image = 9*phi(point)
        else:
            image = quotient(0) if point.is_zero() else quotient(point[0]/c**2, point[1]/c**3)
        totals.setdefault(source, []).append(image)
        data.update(source=source, s=marking, raw_mod_29=raw, root_log_mod_29=log,
                    root_point=rows.coordinates(point), quotient_point=rows.coordinates(image))
        records.append(data)
    columns = []
    for source in ('z', 'w'):
        a, b = totals[source]
        assert a == b
        point = 15*(a+b)
        assert 2*point == a+b
        P = local(0) if not point else local((point[0]+192)/24**2, point[1]/24**3)
        columns.append(next(i for i in range(ell) if i*G == P))
    return dict(p=p, graph=graph, minimal_generator=rows.coordinates(G),
                markings=records, columns=columns)


with ThreadPoolExecutor(max_workers=6) as pool:
    results = []
    for p in (71, 971):
        r = run(p, pool)
        print(p, r['columns'], file=sys.stderr, flush=True)
        results.append(r)
    (a, b), (c, d) = [r['columns'] for r in results]
    assert (a, b, c, d) == (3, 0, 6, 4)
    print(json.dumps(dict(rows=results, determinant=(a*d-b*c)%ell), sort_keys=True, indent=2))
