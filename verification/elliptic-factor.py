"""Recompute the two elliptic models and the marked fibres in SageMath 10.9."""
from itertools import product
import json

from sage.all import EllipticCurve, GF, NumberField, PolynomialRing, QQ, prime_range, prod


def cubic_identity():
    ring = PolynomialRing(QQ, names=('a', 'b', 'x', 'y', 'z', 't'))
    a, b, x, y, z, t = ring.gens()
    labels = (5, 0, 1, 4, 2, 3)  # 5 denotes infinity.
    vector = dict(zip(labels, (a+x, a-x, b+y, b-y, -a-b+z, -a-b-z)))

    def image(matrix, point):
        h, i, j, k = matrix
        n, d = (h, j) if point == 5 else (h*point+i, j*point+k)
        return n*pow(d, -1, 5) % 5 if d % 5 else 5

    triples = {tuple(sorted(image(matrix, p) for p in (5, 0, 1)))
               for matrix in product(range(5), repeat=4)
               if (matrix[0]*matrix[3]-matrix[1]*matrix[2]) % 5 == 1}
    original = sum(v**3 for v in vector.values()) + t*sum(
        prod(vector[p] for p in triple) for triple in triples)
    plane = t*(a**3+a*a*b-2*a*b*b-b**3)-3*a*b*(a+b)
    rewritten = (plane + (3*a-t*b)*x*x + (t*a+(t+3)*b)*y*y
                 - ((t+3)*a+3*b)*z*z + 2*t*x*y*z)
    assert len(triples) == 10 and original == 2*rewritten
    return original, sorted(tuple(labels.index(p) for p in triple) for triple in triples)


def check_smooth(original, field, parameter):
    original = original.change_ring(field)
    fibre = PolynomialRing(field, names=('a', 'b', 'x', 'y', 'z'))
    specialize = original.parent().hom([*fibre.gens(), fibre(parameter)], fibre)
    assert fibre.ideal(specialize(original).gradient()).dimension() == 0


def elliptic_models():
    k = PolynomialRing(QQ, 's').fraction_field()
    s = k.gen()
    t = 6/(s-1)
    v = PolynomialRing(k, 'v').gen()
    m = t*t+3*t+9
    a = (-3*v-t-3)/m
    b = ((t+3)*v+t)/m
    assert t*a+(t+3)*b == v and -(t+3)*a-3*b == 1
    plane = t*(a**3+a*a*b-2*a*b*b-b**3)-3*a*b*(a+b)
    f = -plane-(3*a-t*b)*v/t**2
    assert f.degree() == 3 and f[0] and f.discriminant()
    quotient = EllipticCurve(k, [0, f[2], 0, f[1]*f[3], f[0]*f[3]**2])
    z = s*s
    d = z-5
    root = EllipticCurve(k, [-27*d**2*(z+3)*(z+27),
                              54*d**3*(z+27)*(z*z+18*z-27)])
    scale = 18*(z+3)/(s-1)
    assert [v*scale**n for v,n in zip(quotient.c_invariants(), (4,6))] == list(root.c_invariants())
    assert root.j_invariant() == (z+27)*(z+3)**3/z
    assert root.division_polynomial(2).is_irreducible()
    factors = list(root.division_polynomial(3).factor())
    assert sorted((p.degree(), e) for p,e in factors) == [(1,1), (3,1)]
    kernel = next(p for p,e in factors if p.degree() == 1)
    assert -kernel[0] == 3*d*(z+27)
    fixed = root.isogeny(kernel).codomain()
    x0 = -kernel[0]
    assert fixed.a4() == root.a4() - 10*(3*x0**2 + root.a4())
    assert fixed.a6() == root.a6() - 14*(5*x0**3 + 3*root.a4()*x0 + 2*root.a6())
    assert fixed.a4() == -27*d**2*(z+27)*(z+243)
    assert fixed.a6() == 54*d**3*(z+27)*(z*z-486*z-19683)
    assert fixed.j_invariant() == (z+27)*(z+243)**3/z**3
    return root, fixed


def nonsquare_place(polynomial, twist):
    for p in prime_range(5, 2000):
        fp = GF(p)
        if any(c.denominator() % p == 0 for c in polynomial.list()):
            continue
        red = polynomial.change_ring(fp)
        for a,multiplicity in sorted(red.roots(), key=lambda item: int(item[0])):
            if multiplicity != 1:
                continue
            try:
                value = fp(twist.numerator().change_ring(fp)(a))/fp(twist.denominator().change_ring(fp)(a))
            except (ZeroDivisionError, ValueError):
                continue
            if value and not value.is_square():
                return [int(p), int(a), int(value)]
    raise ArithmeticError('No residue witness within the specified range')


def target_fibres(fixed, original):
    j = fixed.j_invariant()
    target = EllipticCurve('816b1')
    assert target.a_invariants() == (0,-1,0,-52,-128) and target.ap(5) == 2
    rows = []
    for curve in sorted(target.isogeny_class(), key=lambda e: e.cremona_label()):
        short = curve.short_weierstrass_model()
        twist = fixed.a6()*short.a4()/(fixed.a4()*short.a6())
        covers = []
        for polynomial, multiplicity in (j-curve.j_invariant()).numerator().factor():
            assert multiplicity == 1
            field = NumberField(polynomial, 'b')
            b = field.gen()
            delta = twist(b)
            assert fixed.a4()(b) == short.a4()*delta**2
            assert fixed.a6()(b) == short.a6()*delta**3
            assert not delta.is_square()
            place = nonsquare_place(polynomial, twist)
            p, residue, _ = place
            fp = GF(p)
            check_smooth(original, fp, fp(6)/(fp(residue)-1))
            covers.append({'monic_polynomial': [str(c) for c in polynomial.list()],
                           'degree': int(polynomial.degree()),
                           'nonsquare_place': place})
        assert sum(row['degree'] for row in covers) == 8
        rows.append({'cremona': curve.cremona_label(), 'j': str(curve.j_invariant()),
                     'short_coefficients': [int(short.a4()), int(short.a6())],
                     'branches': covers})
    return rows


def rank_three_comparison(fixed):
    # The four high-conductor representatives are from John Cremona's ecdata.
    inputs = {'16698s': [1,0,1,-2302,54932], '16848r': [0,0,0,-360,-2628],
              '18816n': [0,-1,0,-79,295], '57024du': [0,0,0,-144,1656]}
    labels = '816b 2340i 2432d 3776h 5248a 6480t 7950w 8640bl 16698s 16848r 18816n 57024du'
    rows = {}
    for label in labels.split():
        curve = EllipticCurve(inputs.get(label, label+'1'))
        members = list(curve.isogeny_class(algorithm='sage'))
        invariants = sorted({e.j_invariant() for e in members})
        for invariant in invariants:
            assert not (fixed.j_invariant()-invariant).numerator().roots(QQ)
        rows[label] = len(invariants)
    return rows


def point_checks(triples, fixed):
    records = []
    for p,t in ((7,2),(11,3),(13,1),(17,2)):
        s = QQ(1)+QQ(6)/t
        coefficient = [fixed.a4()(s), fixed.a6()(s)]
        curve = EllipticCurve(GF(p), coefficient)
        trace = p+1-curve.cardinality()
        count = 0
        for pivot in range(5):
            for tail in product(range(p), repeat=4-pivot):
                coords = [0]*pivot+[1]+list(tail)
                coords.append(-sum(coords) % p)
                value = sum(x**3 for x in coords)+t*sum(coords[i]*coords[j]*coords[k] for i,j,k in triples)
                count += int(value % p == 0)
        assert count == 1+p+p**2+p**3-5*p*trace
        records.append([p,t,int(count),int(trace)])
    return records


if __name__ == '__main__':
    original, orbit = cubic_identity()
    root, fixed = elliptic_models()
    check_smooth(original, QQ, 3)
    example = EllipticCurve(QQ, [fixed.a4()(3), fixed.a6()(3)]).global_minimal_model()
    assert example.cremona_label() == '324c2' and example.j_invariant() == 790272
    print(json.dumps({'sage': '10.9', 'fixed_j': str(fixed.j_invariant().factor()),
                      'target_fibres': target_fibres(fixed, original),
                      'rank_three_isogeny_class_sizes': rank_three_comparison(fixed),
                      't3_model': [int(a) for a in example.a_invariants()],
                      'point_counts': point_checks(orbit, fixed)}, indent=2, sort_keys=True))
