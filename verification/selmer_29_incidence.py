"""Check the two contributing edge sums by split incidence and Frobenius orbits."""

import json
import sys

from sage.all import EllipticCurve, GF

from rational_pair_97 import batched_lines
from twist_fixed_lines import SEED, coefficients, fixed_class, fixed_lines, run_path


def inspect(mark):
    p = 71
    field = GF(p)
    s = field(mark)
    assert s*s == -field(11)
    fixed_lines.PRIME = p
    curve = EllipticCurve(field, coefficients(s*s)[0])
    generator = min((point for point in curve.points() if point.order() == 87),
                    key=lambda point: tuple(map(int, point.xy())))
    logs = {tuple(map(int, i*generator)): i for i in range(87)}
    _, triples = run_path(str(SEED / 'elliptic-factor.py'))['cubic_identity']()
    classes = fixed_lines.class_representatives()[1:]
    checks = []
    for g, i in [(classes[0], 2), (classes[-1], 0)]:
        row = fixed_class(g, p, s, 1, triples, curve, logs, batched_lines)
        assert sum(int(d)*int(n) for d, n in row['closed_points'].items()) == row['count']
        checks.append(dict(permutation=row['permutation'], edge=i, log=row['logs'][i],
                           count=row['count'], chord_checks=row['chord_checks']))
    assert [item['log'] for item in checks] == [81, 63]
    print(json.dumps(dict(s=mark, checks=checks), sort_keys=True))


if __name__ == '__main__':
    inspect(int(sys.argv[1]))
