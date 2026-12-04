"""Recount two fixed-line sums for both markings using the K1 line enumerator."""
import hashlib
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
VERIFIER = Path(__file__).resolve().parent
from sage.all import EllipticCurve, GF
import k1_lines
from k1_fixed_class import fixed_class
from twist_fixed_lines import SEED, coefficients, fixed_lines, run_path


def recount(mark):
    p = 71
    field = GF(p)
    s = field(mark)
    assert s*s == -field(11)
    fixed_lines.PRIME = p
    curve = EllipticCurve(field, coefficients(s*s)[0])
    assert curve.cardinality() == 87
    generator = min((point for point in curve.points() if point.order() == 87),
                    key=lambda point: tuple(map(int, point.xy())))
    logs = {tuple(map(int, i*generator)): i for i in range(87)}
    _, triples = run_path(str(SEED / 'elliptic-factor.py'))['cubic_identity']()
    checks = []
    for g, i in [((0, 1, 3, 2, 5, 4), 2), ((1, 2, 0, 5, 3, 4), 0)]:
        row = fixed_class(g, p, s, 1, triples, curve, logs,
                          lambda coeffs: k1_lines.rational_lines(coeffs, p))
        assert sum(int(d)*int(n) for d, n in row['closed_points'].items()) == row['count']
        checks.append(dict(permutation=row['permutation'], edge=i, log=row['logs'][i],
                           count=row['count'], chord_checks=row['chord_checks'],
                           closed_points=row['closed_points']))
        print(f'marking {mark}, edge {i}: count {row["count"]}, log {row["logs"][i]}',
              file=sys.stderr, flush=True)
    assert [item['log'] for item in checks] == [81, 63]
    old = json.loads((VERIFIER / f'selmer_29_incidence_{mark}.json').read_text())
    assert all(all(check[key] == prior[key] for key in prior)
               for check, prior in zip(checks, old['checks']))
    return dict(s=mark, checks=checks, generator=list(map(int, generator.xy())))


if __name__ == '__main__':
    results = [recount(s) for s in (29, 42)]
    # Record all locally imported Python sources, including run_path's pencil source.
    sources = {Path(module.__file__).resolve() for module in list(sys.modules.values())
               if getattr(module, '__file__', None)
               and Path(module.__file__).resolve().parent == VERIFIER}
    sources.add(SEED / 'elliptic-factor.py')
    dependencies = {path.name: hashlib.sha256(path.read_bytes()).hexdigest()
                    for path in sorted(sources)}
    print(json.dumps(dict(prime=71, enumerator='k1', markings=results,
                          source_sha256=dependencies), indent=2, sort_keys=True))
