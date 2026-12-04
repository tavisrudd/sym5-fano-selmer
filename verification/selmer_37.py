"""Project the first rational Fano cycle on 176c2 onto a primary subgroup."""

import json

from sage.all import EllipticCurve, GF, PolynomialRing, QQ, matrix, vector

from rational_pair_97 import batched_lines, coordinates
from rational_pair_chords import edge_value
from detector_rows import reduce_equations
from twist_fixed_lines import (SEED, coefficients, cubic_coefficients, descended_basis,
                              edge_forms, fixed_lines, quotient_chart, run_path)


def raw_at_marking(s, triples, root, generator):
    p = int(root.base_ring().cardinality())
    order = int(generator.order())
    t = 6/(s-1)
    chart = quotient_chart(s, 1)
    rows, raw = [], []
    reps = fixed_lines.class_representatives()[1:]
    for g, indices in zip(reps, [(0, 2), (0,), (0,), (0,)], strict=True):
        _, basis = descended_basis(g, p)
        field = basis.base_ring()
        curve = root.change_ring(field)
        forms = {}
        for h in fixed_lines.GROUP:
            i, j = h[4:]
            if i < j:
                forms[i, j] = matrix(field, [edge_forms([r[k] for k in h], t) for r in basis])
        totals = [curve(0) for _ in indices]
        count = 0
        for entry in batched_lines(cubic_coefficients(basis, t, triples)):
            count += 1
            line = matrix(field, 2, 5, entry)
            for j, i in enumerate(indices):
                totals[j] += edge_value(line, forms, i, 5, curve, chart)
        trace = root.trace_of_frobenius()
        chi = sum(g[i] == i for i in range(6))-1
        chi2 = sum(g[g[i]] == i for i in range(6))-1
        assert count == 1+p*p-(1+p)*trace*chi+(trace**2*chi**2-(trace**2-2*p)*chi2)/2
        logs = [next(k for k in range(order) if point == curve(k*generator)) for point in totals]
        rows.append(dict(permutation=list(g), count=count, logs=logs))
        raw.extend(logs)
    return rows, raw


def certificate(p, ell):
    fixed_lines.PRIME = p
    field, residues = GF(p), GF(ell)
    z = field(-11)
    root_ab, quotient_ab = coefficients(z)
    root, quotient = EllipticCurve(field, root_ab), EllipticCurve(field, quotient_ab)
    order = int(root.cardinality())
    assert order == quotient.cardinality() and order % ell == 0
    cofactor = order // ell
    # Act identically on the order-ell subgroup and annihilate its complement.
    projector = cofactor * int(1/residues(cofactor))
    generator = min((x for x in root.points() if x.order() == order), key=lambda x: tuple(map(int, x.xy())))
    phi = root.isogeny(PolynomialRing(field, 'x').gen()-3*(z-5)*(z+27))
    assert phi.codomain() == quotient and phi.degree() == 3
    cup = reduce_equations(p, ell)
    pencil = run_path(str(SEED / 'elliptic-factor.py'))
    cubic, triples = pencil['cubic_identity']()
    rows, images = [], []
    for s in sorted(z.sqrt(all=True), key=int):
        pencil['check_smooth'](cubic, field, 6/(s-1))
        classes, values = raw_at_marking(s, triples, root, generator)
        raw = vector(residues, values)
        assert all(raw.dot_product(vector(residues, rel)) == 0 for rel in cup['raw_relations'])
        exponent = int(8*raw.dot_product(vector(residues, cup['raw_to_unit_graph'])))
        point = 9*phi(projector*exponent*generator)
        rows.append(dict(s=int(s), classes=classes, exponent=exponent, image=coordinates(point)))
        images.append(point)
    assert len(images) == 2
    half = int(1/residues(2))*sum(images, quotient(0))
    target = EllipticCurve(QQ, coefficients(QQ(-11))[1])
    minimal = target.global_minimal_model()
    assert target.isomorphism_to(minimal).tuple() == (24, -192, 0, 0)
    local = minimal.change_ring(field)
    point = local(0) if half.is_zero() else local((half[0]+192)/24**2, half[1]/24**3)
    assert minimal.ap(5) == -3 and residues(QQ(10044)/125) != 0
    assert len(cup['fixed_symmetric_power_indices']) == 1
    return dict(p=p, ell=ell, branch="A", raw_generator=coordinates(generator),
                cup=cup, markings=rows, minimal_point=coordinates(point),
                point_order=int(point.order()))


def main():
    row = certificate(31, 37)
    assert row['minimal_point'] == [24, 23] and row['point_order'] == 37
    print(json.dumps(row, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
