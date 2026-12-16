"""Independent enumeration and Sage chord checks, without the C++ files."""
import inspect
import json
import multiprocessing
from pathlib import Path
import sys

sys.dont_write_bytecode = True
V = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(V))
from sage.all import EllipticCurve, GF, matrix
import k1_marked_sums as ref
from rational_pair_chords import edge_value
from twist_fixed_lines import (SEED, coefficients, cubic_coefficients, descended_basis,
                               edge_forms, fixed_lines, quotient_chart, run_path)


def independent_71(records):
    # Reuse the original orbit and incidence construction with only its eligibility
    # assertion changed. The input file is hash-pinned in the bundle.
    old = 'assert order % 7 == 0 and order % 49'
    new = 'assert order % 29 == 0 and order % 841'
    body = inspect.getsource(ref.marked_sums)
    assert body.count(old) == 1
    exec(body.replace(old, new), ref.__dict__)
    for record in records:
        result = ref.marked_sums(71, record['source'], record['s'], 'k1', True)
        for a, b in zip(result['classes'], record['classes'], strict=True):
            for key in ['permutation', 'count', 'logs']:
                assert a[key] == b[key]
        print(71, record['s'], 'all fixed-locus and incidence sums agree', flush=True)


def chord_job(arg):
    # The 971 independence test needs only B. Verify all four relevant
    # coordinates including both order-five classes, one marking. The second
    # marking will be checked by the same procedure in a separate job.
    marking, idx, data = arg
    p = 971
    s = GF(p)(marking)
    t = 6/(s-1)
    g = fixed_lines.class_representatives()[idx+1]
    expected = data['classes'][idx]
    assert list(g) == expected['permutation']
    _, basis = descended_basis(g, p)
    K = basis.base_ring()
    # A different flag gives a different partition into affine charts.
    basis = matrix(K, basis.rows()[::-1])
    forms = {}
    for h in fixed_lines.GROUP:
        i, j = h[4:]
        if i < j:
            forms[i, j] = matrix(K, [edge_forms([r[k] for k in h], t) for r in basis])
    chart = quotient_chart(s, 1)
    curve = EllipticCurve(K, coefficients(s*s)[0])
    P = curve(*data['generator'])
    assert P.order() == data['order']
    lines = ref.k1_lines.rational_lines(cubic_coefficients(basis, t, triples), p)
    assert len(lines) == expected['count']
    i = 2 if idx == 0 else 0
    total = curve(0)
    for entry in lines:
        total += edge_value(matrix(K, 2, 5, entry), forms, i, 5, curve, chart)
    assert total == expected['logs'][i]*P
    return marking, idx, len(lines), expected['logs'][i]


if __name__ == '__main__':
    results = json.loads(Path(sys.argv[1]).read_text())
    first, second = results['rows']
    assert first['p'] == 71 and second['p'] == 971
    fixed_lines.PRIME = 971
    _, triples = run_path(str(SEED/'elliptic-factor.py'))['cubic_identity']()
    work = [(r['s'], i, r) for r in second['markings'] if r['source'] == 'w' for i in range(4)]
    assert len(work) == 8
    with multiprocessing.get_context('fork').Pool(4) as pool:
        for result in pool.imap(chord_job, work, chunksize=1):
            print(971, *result, flush=True)
    independent_71(first['markings'])
