"""Enclose the relative regulator quotient and bound its rational recovery denominator."""

import json

from sage.all import (ComplexBallField, EllipticCurve, Matrix, QQ, RealBallField, ZZ,
                      pari, set_random_seed, zero_matrix)

from selmer_descent_rows import HERE, Marking


def archimedean_blocks(sigma, conjugation, step):
    """Group embeddings into the infinite places of the fixed field of sigma^step."""
    places = []
    seen = set()
    for i in range(len(sigma)):
        if i in seen:
            continue
        orbit = set()
        j = i
        while j not in orbit:
            orbit.add(j)
            for _ in range(step):
                j = sigma[j]
        block = orbit | {conjugation[t] for t in orbit}
        places.append((block, len(block)//len(orbit)))
        seen.update(block)
    return places


def inclusion(smaller, larger):
    # Weighted logarithms have sum zero. Use the chart omitting the last place.
    rows = []
    for block, weight in larger[:-1]:
        j, = [i for i, (source, _) in enumerate(smaller) if block <= source]
        ratio = QQ(weight)/smaller[j][1]
        rows.append([ratio*(int(i == j)-int(j == len(smaller)-1))
                     for i in range(len(smaller)-1)])
    return Matrix(QQ, rows)


def faithful_log_chart(places, base_places, sigma):
    # A relative unit has successive unweighted logs a, b, b-a, -a, -b, a-b.
    shape = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    place_of = {root: i for i, (block, _) in enumerate(places) for root in block}
    chart = zero_matrix(QQ, len(places), 8)
    coordinates = []
    for block, _ in base_places:
        first = min(block)
        orbit = [first]
        for _ in range(5):
            orbit.append(sigma[orbit[-1]])
        rows = [place_of[root] for root in orbit]
        if len(set(rows)) == 3:
            continue
        assert len(set(rows)) == 6
        offset = len(coordinates)
        coordinates.extend(orbit[:2])
        for row, (a, b) in zip(rows, shape):
            weight = places[row][1]
            chart[row, offset] = weight*a
            chart[row, offset+1] = weight*b
    assert len(coordinates) == 8
    return coordinates, chart[:-1, :]


def certificate():
    set_random_seed(0)
    marked = Marking(EllipticCurve([0, -1, 0, -77, 289]))
    polynomial = marked.field.defining_polynomial()
    nf = pari.nfinit(pari(polynomial))
    real_field = RealBallField(4096)
    complex_field = ComplexBallField(real_field.precision())
    roots = polynomial.roots(ring=complex_field, multiplicities=False)
    assert len(roots) == 48

    def match(z):
        i, = [i for i, x in enumerate(roots) if x.overlaps(z)]
        return i

    sigma = [match(marked.conjugates[1].polynomial()(x)) for x in roots]
    conjugation = [match(x.conjugate()) for x in roots]
    K, M2, M3, M = [archimedean_blocks(sigma, conjugation, step) for step in (1, 2, 3, 6)]
    assert [[w for _, w in places].count(1) for places in (K, M2, M3, M)] == [2, 2, 6, 6]
    assert [len(v) for v in (K, M2, M3, M)] == [5, 9, 15, 27]

    log_columns = []
    coordinates, chart = faithful_log_chart(M, K, sigma)
    relative_columns = []
    for vector in json.loads((HERE / "selmer_unit_coordinates.json").read_text()):
        value = nf.nfbasistoalg(pari.Col([ZZ(x) for x in vector])).lift()
        function = polynomial.parent()(list(reversed(value.Vec().python())))
        logs = [abs(function(x)).log() for x in roots]
        for indices in (list(range(48)), sigma):
            column = [weight*logs[indices[min(block)]] for block, weight in M]
            assert sum(column).contains_zero()
            log_columns.append(column[:-1])
            relative_columns.append([logs[indices[root]] for root in coordinates])
    logs = Matrix(real_field, log_columns).transpose()
    embedding = inclusion(K, M2).stack(-inclusion(K, M3)).stack(zero_matrix(QQ, 8, 4))
    subfields = inclusion(M2, M).augment(inclusion(M3, M))
    projection = subfields.change_ring(real_field).augment(logs)
    assert all(x.contains_zero() for x in (projection*embedding.change_ring(real_field)).list())
    pivot = embedding.transpose().pivots()
    complement = [i for i in range(30) if i not in pivot]
    quotient = abs(projection.matrix_from_columns(complement).det()
                   / embedding.matrix_from_rows(pivot).det())
    gram = ((projection*projection.transpose()).det()
            / (embedding.transpose()*embedding).det()).sqrt()
    assert quotient > 0 and quotient.overlaps(gram)

    relative = Matrix(real_field, relative_columns).transpose()
    assert all(x.contains_zero() for x in (chart.change_ring(real_field)*relative-logs).list())
    covolume = abs(relative.det())
    factor = abs(subfields.augment(chart).matrix_from_columns(complement).det()
                 / embedding.matrix_from_rows(pivot).det())
    xi = (complex_field(1) + complex_field(-3).sqrt())/2
    eisenstein = Matrix(complex_field, 4, 4,
                        lambda j, k: relative[2*j, 2*k] - xi*relative[2*j+1, 2*k])
    compact = factor*abs(eisenstein.det())**2
    assert quotient.overlaps(factor*covolume) and quotient.overlaps(compact)

    previous = json.loads((HERE / "selmer_descent_rows.json").read_text())["intermediate_fields"]
    d2, d3 = [abs(ZZ(previous[str(n)]["discriminant"])) for n in (16, 24)]
    dk = abs(ZZ(pari.nfdisc(pari(marked.octic.defining_polynomial()))))
    dm = abs(ZZ(nf[2]))
    conductor = 2**16*7**9*11**6
    assert dm*dk == conductor**2*d2*d3
    separation = real_field(1)/260
    assert (2*separation.sinh())*(2*separation.cosh())**7 < 1
    # Four hexagons of area three form the unit ball in the faithful log chart.
    packing_bound = covolume/(3**4*(separation/2)**8)
    relative_index_bound = ZZ(packing_bound.upper().floor())
    assert packing_bound > relative_index_bound
    # One faithful rational block has characteristic polynomial x^2-x+1.
    rotation = Matrix(ZZ, [[0, 1], [-1, 1]])
    multiplier = abs((rotation**3-1).det()*(rotation**2-1).det())**4
    assert factor == 256*multiplier
    denominator = multiplier*relative_index_bound
    # Distinct Y are separated by at least 1/(multiplier * relative_index_bound^2).
    digits = len(str(2*multiplier*relative_index_bound**2))
    places = 326
    scale = ZZ(10)**places
    low = ZZ((scale*quotient).lower().floor())
    assert scale*quotient > low and scale*quotient < low+1
    assert all(scale*v > low and scale*v < low+1 for v in (gram, compact))
    return {"absolute_conductor": str(conductor),
            "regulator_decimal_places": places, "scaled_regulator_floor": str(low),
            "regulator_to_faithful_log_covolume": str(factor),
            "class_number_multiplier": int(multiplier),
            "scaled_rational_width_exponent": len(str(2*relative_index_bound**2)),
            "relative_unit_index_upper_bound": str(relative_index_bound),
            "rational_denominator_upper_bound": str(denominator),
            "sufficient_absolute_decimal_width_exponent": digits}


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2))
