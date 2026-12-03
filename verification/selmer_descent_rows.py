"""Evaluate the ordinary and split-prime equations on marked Kummer elements."""

import json
from pathlib import Path

from sage.all import EllipticCurve, GF, PolynomialRing, QQ, ZZ, pari, prod, set_random_seed

from selmer_descent_fields import marked_tower


# Six times the character idempotent, using representatives modulo seven.
WEIGHTS = (1, 3, 2, -1, -3, -2)
HERE = Path(__file__).parent


def horner(coefficients, point):
    result = point.parent().zero()
    for coefficient in reversed(coefficients):
        result = result * point + point.parent()(coefficient)
    return result


class Marking:
    def __init__(self, curve):
        self.octic, self.kernel, self.isogeny, self.d, cubic, self.tower = marked_tower(curve)
        self.field = self.tower.absolute_field("z")
        to_tower, to_absolute = self.field.structure()
        self.to_absolute = to_absolute
        z = self.field.gen()
        self.relative_z = to_tower(z)
        b = cubic.gen()
        _, a2, _, a4, a6 = self.isogeny.codomain().a_invariants()
        doubled = (3*b**2 + 2*a2*b + a4)**2 / (4*(b**3 + a2*b**2 + a4*b + a6)) - a2 - 2*b
        assert cubic.relative_polynomial()(doubled) == 0
        element = self.relative_z
        self.conjugates = []
        for _ in WEIGHTS:
            self.conjugates.append(to_absolute(element))
            coefficients = [horner(v.list(), doubled) for v in element.list()]
            element = horner(coefficients, -self.tower.gen())
        assert element == self.relative_z and len(set(self.conjugates)) == 6

    def intermediate_models(self):
        cubic = self.tower.base_field()
        ring = PolynomialRing(self.octic, "v")
        quadratic = self.octic.extension(ring.gen()**2 - self.d, "w")

        def into_tower(relative_element, degree):
            if degree == 16:
                return horner(relative_element.list(), self.tower.gen())
            return self.tower(relative_element)

        for field, degree in [(quadratic, 16), (cubic, 24)]:
            absolute = field.absolute_field("s")
            polynomial = absolute.defining_polynomial()
            bnf = pari.bnfinit(pari(polynomial), 1)

            def embed(form, absolute=absolute, polynomial=polynomial, degree=degree):
                coefficients = [QQ(a) for a in reversed(form.lift().Vec())]
                element = absolute(polynomial.parent()(coefficients))
                relative_element = absolute.structure()[0](element)
                return self.to_absolute(into_tower(relative_element, degree))

            yield degree, bnf, embed

    def intermediate_data(self, collect_generators=False):
        units, data, all_units, summands = [], {}, [], []
        # Signed, one-based indices in the two PARI integral bases.
        coefficients = {16: [(2, -10), (2, 4, 5, 7)],
                        24: [(3, -8, 23), (2, -10, 16, 24)]}
        for degree, bnf, embed in self.intermediate_models():
            generators = []
            chosen = None
            for generator in bnf.bnf_get_fu():
                unit = embed(generator)
                if collect_generators:
                    assert unit.is_integral() and abs(unit.norm()) == 1
                    generators.append(unit)
                if chosen is None and unit.minpoly().degree() == degree:
                    assert unit.is_integral() and abs(unit.norm()) == 1
                    chosen = unit
                if not collect_generators and chosen is not None:
                    break
            assert chosen is not None
            units.append(chosen)
            all_units.append(generators)
            basis = bnf[6].nf_get_zk()
            summands.append([embed(sum((1 if j > 0 else -1)*basis[abs(j)-1] for j in row))
                             for row in coefficients[degree]])
            data[degree] = {
                "discriminant": str(bnf[6][2]),
                "unit_minpoly": [str(a) for a in units[-1].minpoly()],
                "pari_class_group_invariants_under_GRH": list(map(int, bnf.bnf_get_cyc())),
            }
        controls = [y-x for x, y in zip(*summands)]
        return units, data, controls, all_units

    def split_roots(self, prime, basis):
        k = GF(prime)
        curve = EllipticCurve(k, [0, -1, 0, -77, 289])
        first, second = [curve(x, y) for x, y in basis]
        pairing = first.weil_pairing(second, 7)
        assert pairing.multiplicative_order() == 7
        polynomials = PolynomialRing(k, "x")
        variable = polynomials.gen()
        octic_roots = self.octic.defining_polynomial().change_ring(k).roots(multiplicities=False)
        dual_kernel = self.isogeny.dual().kernel_polynomial()
        by_line = []
        for i in range(8):
            point, complement = (first + i*second, second) if i < 7 else (second, -first)
            kernel = prod(variable - (j*point)[0] for j in (1, 2, 3))
            a, = [a for a in octic_roots
                  if polynomials([horner(v.list(), a) for v in self.kernel.list()]) == kernel]
            isogeny = curve.isogeny(kernel)
            roots = []
            for j in range(6):
                scale = (3**j) % 7
                generator = scale*point
                other = pow(scale, -1, 7)*complement
                assert generator.weil_pairing(other, 7) == pairing
                c = prod((m*generator)[1] for m in (1, 2, 3))
                b = isogeny(other)[0]
                assert c*c == horner(self.d.list(), a)
                assert horner([horner(v.list(), a) for v in dual_kernel.list()], b) == 0
                coefficients = [horner([horner(v.list(), a) for v in row.list()], b)
                                for row in self.relative_z.list()]
                roots.append(horner(coefficients, c))
            assert all(self.field.defining_polynomial()(ZZ(root)) % prime == 0 for root in roots)
            assert roots == [horner(v.list(), roots[0]) for v in self.conjugates]
            by_line.append(roots)
        assert len({root for line in by_line for root in line}) == 48
        return pairing, by_line


def split_moment(element, pairing, roots):
    p = int(pairing.parent().order())
    logs = {pairing**i: i for i in range(7)}
    line_logs = []
    direct = [0, 0]
    for i, line in enumerate(roots):
        vector = (1, i) if i < 7 else (0, 1)
        raw = [logs[horner(element.list(), root)**((p-1)//7)] for root in line]
        line_logs.append(sum(x*w for x, w in zip(raw, WEIGHTS)) % 7)
        for j, value in enumerate(raw):
            for h in range(2):
                direct[h] += 6*3**j*vector[h]*value
    moment = [6*sum(line_logs[:7]) % 7,
              6*(sum(i*r for i, r in enumerate(line_logs[:7])) + line_logs[7]) % 7]
    assert moment == [v % 7 for v in direct]
    return {"line_logs": line_logs, "moment": moment}


class OrdinaryRow:
    def __init__(self, marking):
        self.nf = pari.nfinit(pari(marking.field.defining_polynomial()))
        prime, = [p for p in self.nf.idealprimedec(7) if int(p[2]) == 2]
        assert int(prime[3]) == 3
        self.modulus = self.nf.idealpow(prime, 3)
        self.group = self.nf.idealstar(self.modulus, 2)
        self.cyclic = list(map(int, self.group.bid_get_cyc()))
        self.conjugates = marking.conjugates
        self.reference_log, self.reference_residue = self.values(marking.field.gen())

    def reduce(self, value):
        return self.nf.nfeltreduce(value, self.modulus)

    def power(self, value, exponent):
        result = self.reduce(1)
        value = self.reduce(value)
        while exponent:
            if exponent & 1:
                result = self.reduce(self.nf.nfeltmul(result, value))
            value = self.reduce(self.nf.nfeltmul(value, value))
            exponent //= 2
        return result

    def values(self, element):
        logs = [0] * len(self.cyclic)
        product = self.reduce(1)
        for root, weight in zip(self.conjugates, WEIGHTS):
            value = horner(element.list(), root)
            # PARI's default number-field variable need not coincide with Sage's.
            value = pari(value.polynomial())
            row = self.nf.ideallog(value, self.group)
            logs = [(a + weight*int(b)) % 7 for a, b in zip(logs, row)]
            # After raising to 342, a local unit has exponent seven modulo P^3.
            product = self.reduce(self.nf.nfeltmul(product, self.power(value, weight % 7)))
        return logs, self.power(product, 342)

    def evaluate(self, element):
        logs, residue = self.values(element)
        ratios = [r for r in range(7)
                  if all((a-r*b) % 7 == 0 for a, b in zip(logs, self.reference_log))]
        ratio, = ratios
        assert self.power(self.reference_residue, ratio) == residue
        assert (ratio == 0) == (residue == self.reduce(1))
        return ratio


def certificate():
    set_random_seed(0)
    marked = Marking(EllipticCurve([0, -1, 0, -77, 289]))
    ordinary = OrdinaryRow(marked)
    previous = json.loads((HERE / "selmer_descent_fields.json").read_text())
    split = {case["p"]: marked.split_roots(case["p"], case["torsion_basis_xy"])
             for case in previous["split_primes"]}
    z = marked.field.gen()
    units, subfield_data, controls, _ = marked.intermediate_data()
    product_unit = prod(units)
    assert product_unit.minpoly().degree() == 48
    data = {}
    for label, element in [("z", z), ("z+1", z+1), ("quadratic_unit", units[0]),
                           ("cubic_unit", units[1]), ("product_unit", product_unit),
                           ("single_prime_A", controls[0]), ("single_prime_B", controls[1])]:
        norm = ZZ(element.norm())
        data[label] = {
            "norm_factors": [[int(p), int(n)] for p, n in norm.abs().factor()],
            "ordinary": ordinary.evaluate(element),
            "split": {p: split_moment(element, *value) for p, value in split.items()},
        }
    for label in ("quadratic_unit", "cubic_unit", "product_unit"):
        assert data[label]["ordinary"] == 0
        assert all(not any(case["line_logs"]) for case in data[label]["split"].values())
    for label, element, prime in (("z", z, 25057), ("z+1", z+1, 13901),
                                  ("single_prime_A", controls[0], 3270187187),
                                  ("single_prime_B", controls[1], 52329024560209)):
        assert [prime, 1] in data[label]["norm_factors"]
        # A single prime of norm p supports the element. Its orbit is free since
        # p splits in M/K at this octic place and is unramified over Q.
        ideals = ordinary.nf.idealprimedec(prime)
        value = pari(element.polynomial())
        chosen, = [P for P in ideals if ordinary.nf.idealval(value, P) > 0]
        assert int(chosen[2]) == int(chosen[3]) == 1
        assert ordinary.nf.idealval(value, chosen) == 1
        data[label]["outside_prime_of_valuation_one"] = prime
    a, b = (data[label] for label in ("single_prime_A", "single_prime_B"))
    minor = (a["ordinary"]*b["split"][65731]["moment"][0]
             - b["ordinary"]*a["split"][65731]["moment"][0]) % 7
    assert minor == 1
    control_prime = 65731
    case, = [case for case in previous["split_primes"] if case["p"] == control_prime]
    first, second = case["torsion_basis_xy"]
    rotated = [second, [first[0], (-first[1]) % control_prime]]
    other_marking = marked.split_roots(control_prime, rotated)
    for record, element in zip((a, b), controls):
        x, y = record["split"][control_prime]["moment"]
        rotated_moment = split_moment(element, *other_marking)["moment"]
        assert rotated_moment == [y, (-x) % 7]
        record["rotated_moment_at_65731"] = rotated_moment
    octic_bnf = pari.bnfinit(pari(marked.octic.defining_polynomial()), 1)
    assert not list(octic_bnf.bnf_get_cyc()) and octic_bnf.bnfcertify() == 1
    return {"octic_class_number_certified": 1, "intermediate_fields": subfield_data,
            "single_prime_minor": minor, "tests": data}


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2))
