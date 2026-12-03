"""Specialized Fano incidence map and local Abel–Jacobi target for 324c2."""
import json
from collections import Counter
from itertools import product

from sage.all import EllipticCurve, GF, PolynomialRing, QQ, ZZ, matrix


def cubic(v, w, q, y, h):
    return (v**3 + 6*v*v*w + 3*v*w*w - w**3 - 9*(v+w)*q*q
            + v*y*y + 2*q*y*h + w*h*h)


def mixed_terms(first, second):
    # The two coefficients of v^2 w and v w^2 after the endpoints vanish.
    a, c, e = first
    b, d, f = second
    return (6-9*a*a-18*a*b+2*c*d+2*(b*c*e+a*d*e+a*c*f)+e*e,
            3-9*b*b-18*a*b+d*d+2*(a*d*f+b*c*f+b*d*e)+2*e*f)


def endpoints(p, at_infinity):
    v, w = (1, 0) if at_infinity else (0, 1)
    return [coords for coords in product(range(p), repeat=3)
            if cubic(v, w, *coords) % p == 0]


def incidence_sum(first, second, p):
    a, c, e = first
    b, d, f = second
    inv = pow(a, -1, p)
    slope = (e + a*d + c*(inv-b)) % p
    intercept = (f + b*d - c*b*b*inv) % p
    x = (slope*slope - 2 + (1-2*a*b)*inv*inv) % p
    return x, (slope*x - slope - intercept) % p


def direct_incidence(first, second, quadratic_field, curve):
    # Intersect the line with the discriminant conic over its splitting field.
    a, c, e = first
    b, d, f = second
    v = PolynomialRing(quadratic_field, 'v').gen()
    roots = ((a*v+b)**2-v).roots()
    assert sum(m for _, m in roots) == 2
    total = curve(0)
    for t, multiplicity in roots:
        point = curve(1-t, e*t+f + (a*t+b)*(c*t+d))
        total += multiplicity*point
    return total


def check_incidence(p):
    field = GF(p)
    degree_two = GF(p**2, name='k')
    curve = EllipticCurve(field, [-9, 9])
    extended_curve = curve.change_ring(degree_two)
    firsts = endpoints(p, True)
    seconds = endpoints(p, False)
    histogram = Counter()
    chart_lines = []
    projection_chart = 0
    splitting = Counter()
    one_witness = {}
    for first in firsts:
        for second in seconds:
            if any(c % p for c in mixed_terms(first, second)):
                continue
            projection_chart += 1
            a, c, e = first
            b, d, f = second
            if not a:
                t = b*b % p
                point = ((1-t) % p, (e*t+f+b*(c*t+d)) % p)
                assert curve(*point)
                chart_lines.append((marked_coordinates(1, 0, *first),
                                    marked_coordinates(0, 1, *second), point))
                continue
            # Four vanishing coefficients and two independent evaluations.
            for v in (1, 2):
                assert cubic(v, 1, a*v+b, c*v+d, e*v+f) % p == 0
            x, y = incidence_sum(first, second, p)
            assert extended_curve(x, y) == direct_incidence(first, second, degree_two,
                                                            extended_curve)
            histogram[(x, y)] += 1
            chart_lines.append((marked_coordinates(1, 0, *first),
                                marked_coordinates(0, 1, *second), (x, y)))
            discriminant = field(1-4*a*b)
            kind = 'tangent' if not discriminant else 'split' if discriminant.is_square() else 'inert'
            splitting[kind] += 1
            if kind not in one_witness:
                one_witness[kind] = [list(first), list(second), [x, y]]
    extra_lines = constant_direction_lines(p, degree_two, extended_curve)
    order = int(curve.cardinality())
    return {'p': p, 'endpoint_chart': projection_chart, 'chord_chart': sum(histogram.values()),
            'image_size': len(histogram), 'curve_order': order,
            'cover_type': dict(splitting), 'witnesses': one_witness,
            'constant_direction_chart': len(extra_lines),
            'marked_surface': marked_surface(chart_lines + extra_lines, curve, p)}


def constant_direction_lines(p, field, curve):
    # Here v=b*w and q,w are independent. The two intersections have the same v.
    qe = PolynomialRing(field, 'q').gen()
    lines = []
    for b, d, f in endpoints_constant_direction(p):
        roots = (qe**2-b).roots()
        for c, e in ((c, 0) for c in range(p)):
            add_constant_line(lines, curve, p, b, c, d, e, f, roots)
        for e in range(1, p):
            add_constant_line(lines, curve, p, b, 0, d, e, f, roots)
    return lines


def endpoints_constant_direction(p):
    return [(b,d,f) for b,d,f in product(range(p), repeat=3)
            if cubic(b,1,0,d,f) % p == 0]


def add_constant_line(lines, curve, p, b, c, d, e, f, roots):
    if any(cubic(b,1,q,c*q+d,e*q+f) % p for q in (1,2)):
        return
    point = sum((m*curve(1-b, e*q+f+q*(c*q+d)) for q,m in roots), curve(0))
    coordinates = None if not point else tuple(map(int, point.xy()))
    lines.append((marked_coordinates(0,0,1,c,e), marked_coordinates(b,1,0,d,f),
                  coordinates))


def marked_coordinates(v, w, q, y, h):
    return (-v-2*w+3*q, -v-2*w-3*q, 2*v+w+y, 2*v+w-y, -v+w+h, -v+w-h)


def canonical_line(row, other, p):
    # A point of the Grassmannian in reduced row echelon form.
    row, other = list(row), list(other)
    pivot = next(i for i in range(6) if row[i] % p or other[i] % p)
    if not row[pivot] % p:
        row, other = other, row
    unit = pow(row[pivot], -1, p)
    row = [unit*x % p for x in row]
    other = [(y-other[pivot]*x) % p for x, y in zip(row, other)]
    second = next(i for i in range(pivot+1, 6) if other[i])
    unit = pow(other[second], -1, p)
    other = [unit*y % p for y in other]
    return tuple((x-row[second]*y) % p for x, y in zip(row, other)) + tuple(other)


def marked_permutations():
    labels = (5, 0, 1, 4, 2, 3)
    permutations = set()
    for a, b, c, d in product(range(5), repeat=4):
        if (a*d-b*c) % 5 != 1:
            continue
        images = []
        for x in labels:
            n, den = (a, c) if x == 5 else (a*x+b, c*x+d)
            images.append(labels.index(n*pow(den, -1, 5) % 5 if den % 5 else 5))
        permutations.add(tuple(images))
    assert len(permutations) == 60
    return sorted(permutations)


def marked_surface(lines, curve, p):
    generator = next(point for point in curve.points() if point.order() == curve.order())
    order = int(curve.order())
    point_logs = {tuple(map(int, (i*generator).xy())): i for i in range(1, order)}
    point_logs[None] = 0
    edges = {}
    for permutation in marked_permutations():
        inverse = [permutation.index(i) for i in range(6)]
        i, j = permutation[4], permutation[5]  # The marked labels 2 and 3.
        for first, second, point in lines:
            key = canonical_line([first[k] for k in inverse], [second[k] for k in inverse], p)
            values = edges.setdefault(key, {})
            log = point_logs[point]
            if (i, j) in values:
                assert values[i, j] == log
            values[i, j], values[j, i] = log, -log % order
    connected = 0
    minimum_edges = 15
    for values in edges.values():
        offsets = {0: 0}
        for _ in range(5):
            for (i, j), value in values.items():
                if i in offsets:
                    proposed = (offsets[i]-value) % order
                    if j in offsets:
                        assert offsets[j] == proposed
                    offsets[j] = proposed
        connected += len(offsets) == 6
        minimum_edges = min(minimum_edges, len(values)//2)
    a = p+1-order
    total = 1+p*p-5*(p+1)*a+10*a*a+5*p
    assert len(edges) == connected == total
    return {'distinct_lines_seen': len(edges), 'connected_edge_graphs': connected,
            'zeta_point_count': total, 'minimum_visible_edges': minimum_edges}


def local_target(p, ell):
    curve = EllipticCurve(GF(p), [-9, 9])
    a = p+1-ZZ(curve.cardinality())
    # On Tate modules a Frobenius companion matrix has characteristic x^2-a*x+p.
    u, v = PolynomialRing(QQ, names=('u', 'v')).gens()
    basis = [u**(5-i)*v**i for i in range(6)]
    frobenius = matrix(QQ, [[g.monomial_coefficient(b) for b in basis]
                            for g in [v**(5-i)*(-p*u+a*v)**i / QQ(p)**2 for i in range(6)]])
    det = (frobenius-1).det()
    fifth = a**5-5*p*a**3+5*p*p*a
    third = a**3-3*p*a
    numerator = (p**3+p**2-fifth)*(p**2+p-third)*(p+1-a)
    assert det == numerator/QQ(p)**3
    return {'p': p, 'trace': int(a), 'determinant': str(det),
            'ell_valuation': int(det.valuation(ell)),
            'residual_coinvariant_dimension': 6-int((frobenius-1).change_ring(GF(ell)).rank())}


def main():
    coordinate_ring = PolynomialRing(GF(29), names=('v','w','q','y','h'))
    assert coordinate_ring.ideal(cubic(*coordinate_ring.gens()).gradient()).dimension() == 0
    root = EllipticCurve(QQ, [-9,9])
    assert root.cremona_label() == '324c1' and root.torsion_order() == 3
    assert root.is_isogenous(EllipticCurve('324c2')) and not root.has_cm()
    local = [local_target(p, 11) for p in (5, 29)]
    assert [r['ell_valuation'] for r in local] == [0, 1]
    assert [r['residual_coinvariant_dimension'] for r in local] == [0, 1]
    print(json.dumps({'incidence': check_incidence(29), 'local_targets': local},
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
