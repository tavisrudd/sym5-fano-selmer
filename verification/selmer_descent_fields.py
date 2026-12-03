"""Replay the residual representation and field construction for 176c2."""

import json

from sage.all import EllipticCurve, GF, Matrix, NumberField, PolynomialRing, QQ, pari, set_random_seed


def residual_matrices():
    field = GF(7)
    lines = [(1, t) for t in range(7)] + [(0, 1)]
    evaluation = Matrix(field, [[x**(5-i) * y**i for i in range(6)] for x, y in lines])
    moment = 6 * Matrix(field, lines).transpose()
    assert (evaluation.rank(), moment.rank()) == (6, 2)
    assert (moment * evaluation).is_zero()
    return [int(evaluation.rank()), int(moment.rank())]


def archimedean_unit_multiplicity():
    # The 48 embeddings correspond to nonzero vectors for W twisted by det^2.
    # Conjugation fixes the first coordinate and negates the second.
    def place(x, y):
        return (x, min(y, -y % 7))

    places = sorted({place(x, y) for x in range(7) for y in range(7) if x or y})
    image = [places.index(place(3*x % 7, 3*y % 7)) for x, y in places]
    unseen = set(range(len(places)))
    lengths = []
    while unseen:
        index = min(unseen)
        length = 0
        while index in unseen:
            unseen.remove(index)
            index = image[index]
            length += 1
        lengths.append(length)
    assert sorted(lengths) == [3, 6, 6, 6, 6]
    # Each free orbit contains the faithful character once. Augmentation is trivial.
    return lengths.count(6)


def marked_tower(curve):
    polys = PolynomialRing(QQ, "t")
    octic = polys([-313, 496, 56, -154, -63, 70, -14, -2, 1])
    assert octic.is_irreducible()
    line_field = NumberField(octic, "a")
    x_ring = PolynomialRing(line_field, "x")
    x = x_ring.gen()
    elliptic = curve.change_ring(line_field)
    factors = x_ring(elliptic.division_polynomial(7)).factor()
    assert sorted((h.degree(), e) for h, e in factors) == [(3, 1), (21, 1)]
    kernel = next(h for h, _ in factors if h.degree() == 3)
    isogeny = elliptic.isogeny(kernel)
    assert isogeny.degree() == 7
    sign_square = kernel.resultant(x**3 - x**2 - 77*x + 289)
    dual_kernel = isogeny.dual().kernel_polynomial()
    assert dual_kernel.degree() == 3 and dual_kernel.is_irreducible()
    cubic = line_field.extension(dual_kernel, "b")
    y = PolynomialRing(cubic, "y").gen()
    quadratic = y**2 - cubic(sign_square)
    assert quadratic.is_irreducible()
    tower = cubic.extension(quadratic, "c")
    return line_field, kernel, isogeny, sign_square, cubic, tower


def descent_fields(curve):
    line_field, kernel, _, _, _, tower = marked_tower(curve)
    kummer = tower.absolute_field("z")
    assert kummer.degree() == 48 and kummer.signature() == (6, 21)
    at_seven = pari.nfinit([kummer.defining_polynomial(), [7]])
    local_degrees = sorted([int(p[2]), int(p[3])] for p in pari.idealprimedec(at_seven, 7))
    assert local_degrees == [[2, 3], [21, 2]]
    return {
        "kummer_local_e_f_at_7": local_degrees,
        "octic_coefficients_ascending": [int(c) for c in line_field.defining_polynomial()],
        "octic_discriminant": int(line_field.discriminant()),
        "octic_signature": list(map(int, line_field.signature())),
        "octic_local_e_f": {
            p: sorted([int(q.ramification_index()), int(q.residue_class_degree())]
                      for q in line_field.primes_above(p)) for p in (2, 7, 11)
        },
        "kernel_factor_degrees": [int(kernel.degree()), 24 - int(kernel.degree())],
        "absolute_degree": int(kummer.degree()),
        "absolute_signature": list(map(int, kummer.signature())),
    }


def moment_quotient(curve):
    twist = curve.quadratic_twist(-7).global_minimal_model()
    rank_bounds = list(map(int, twist.pari_curve().ellrank()[:2]))
    assert rank_bounds == [0, 0]
    return {
        "minus_seven_twist": [int(n) for n in twist.a_invariants()],
        "conductor": int(twist.conductor()),
        "rank_bounds": rank_bounds,
        "L_ratio_sage": str(twist.lseries().L_ratio()),
        "tamagawa_product": int(twist.tamagawa_product()),
        "torsion_order": int(twist.torsion_order()),
        "real_components": int(twist.real_components()),
    }


def check_split_prime(curve, prime):
    field = GF(prime)
    elliptic = curve.change_ring(field)
    roots = elliptic.division_polynomial(7).roots(multiplicities=False)
    assert len(roots) == 24
    assert all((x**3 - x**2 - 77*x + 289).is_square() for x in roots)
    # Two rational independent points give a second splitting check.
    points = [elliptic.lift_x(x) for x in sorted(roots)]
    first = points[0]
    span = {i * first for i in range(7)}
    second = next(point for point in points if point not in span)
    assert 7 * first == elliptic(0) and 7 * second == elliptic(0)
    pairing = first.weil_pairing(second, 7)
    assert pairing.multiplicative_order() == 7
    return {
        "p": prime,
        "trace": int(curve.ap(prime)),
        "torsion_basis_xy": [[int(point[0]), int(point[1])] for point in (first, second)],
        "pairing": int(pairing),
    }


if __name__ == "__main__":
    set_random_seed(0)
    curve = EllipticCurve([0, -1, 0, -77, 289])
    print(json.dumps({
        "curve": [int(a) for a in curve.a_invariants()],
        "conductor": int(curve.conductor()),
        "traces_3_7_11": [int(curve.ap(p)) for p in (3, 7, 11)],
        "evaluation_and_moment_ranks": residual_matrices(),
        "fields": descent_fields(curve),
        "moment_quotient": moment_quotient(curve),
        "faithful_unit_multiplicity": archimedean_unit_multiplicity(),
        "split_primes": [check_split_prime(curve, p) for p in (65731, 67033, 88607)],
    }, indent=2))
