"""Certify an archimedean separation for relative units of the marked field."""

from bisect import bisect_right
import hashlib
import json
import subprocess
import tempfile
from pathlib import Path

from sage.all import (ComplexBallField, EllipticCurve, GF, Matrix, PolynomialRing, QQ, RealBallField,
                      ZZ, diagonal_matrix, identity_matrix, pari, set_random_seed, vector)

from selmer_descent_rows import HERE, Marking

RADIUS_SQUARED = 707
PRIME = 65731


def lower_gram(polynomial, basis):
    field = ComplexBallField(2048)
    roots = polynomial.roots(ring=field, multiplicities=False)
    assert len(roots) == 48
    columns = [[form(z) for z in roots] for form in basis]
    real = RealBallField(field.precision())
    re = Matrix(real, [[x.real() for x in col] for col in columns])
    im = Matrix(real, [[x.imag() for x in col] for col in columns])
    gram = 2**20*(re*re.transpose()+im*im.transpose())
    rounded = Matrix(ZZ, 48, 48, [ZZ(x.mid().round()) for x in gram.list()])
    deltas = [abs(delta) for delta in (gram-rounded.change_ring(real)).list()]
    assert all(delta < QQ(51)/100 for delta in deltas)
    worst = max(delta.upper() for delta in deltas)
    return rounded-25*identity_matrix(ZZ, 48), worst


def split_evaluations(marked, basis, transform):
    field = GF(PRIME)
    ring = PolynomialRing(field, "z")
    roots = ring(marked.field.defining_polynomial()).roots(multiplicities=False)
    assert len(roots) == 48
    sigma3 = ring(marked.conjugates[3].polynomial())
    # sigma^3 is an automorphism of M: it maps the generator to a root of the defining
    # polynomial, and modulo PRIME it permutes the roots as a fixed-point-free involution.
    assert marked.field.defining_polynomial()(marked.conjugates[3]) == 0
    assert sorted(sigma3(x) for x in roots) == sorted(roots)
    assert all(sigma3(sigma3(x)) == x != sigma3(x) for x in roots)
    pairs =[(x, sigma3(x)) for x in sorted(roots, key=int) if int(x) < int(sigma3(x))]
    assert len(pairs) == 24
    points = [x for pair in pairs[:2] for x in pair]
    residues = Matrix(field, [[ring(f)(x) for f in basis] for x in points])
    return (residues*transform.change_ring(field)).change_ring(ZZ)


def enumeration_data(gram, residues, radius):
    n = gram.nrows()
    upper = identity_matrix(QQ, n)
    diag = []
    for i in range(n):
        d = gram[i,i]-sum(diag[k]*upper[k,i]**2 for k in range(i))
        assert d > 0
        diag.append(d)
        for j in range(i+1, n):
            upper[i,j] = (gram[i,j]-sum(diag[k]*upper[k,i]*upper[k,j] for k in range(i)))/d
    assert upper.transpose()*diagonal_matrix(diag)*upper == gram
    limits = [ZZ((radius*q).floor()).isqrt() for q in gram.inverse().diagonal()]
    scale, weight = 2**16, 2**10
    budget = radius*weight*scale**2
    data = [scale, budget]
    assert budget < 2**63 and sum(limits)*PRIME < 2**63
    for i in range(n):
        slopes = [ZZ((scale*upper[i,j]).round()) for j in range(i+1,n)]
        errors = sum(limits[i+1:])
        d = ZZ((weight*diag[i]).floor())
        bound = scale*limits[i]+sum(abs(a)*b for a, b in zip(slopes, limits[i+1:]))
        assert 0 < d and bound+errors < 2**62 and d*bound**2 < 2**126
        data.extend([limits[i], d, errors, *slopes])
    data.extend(residues.list())
    return ' '.join(map(str, data))


def trace_body_volume():
    # Four independent hexagon radii with archimedean weights 1, 2, 2, 2.
    mesh, scale = 100, 10**8
    field = RealBallField(128)
    costs = [ZZ((scale*(field(2*i)/mesh).cosh()).upper().ceil()) for i in range(1, 3*mesh+1)]
    budget = (RADIUS_SQUARED-20)*scale//4
    pairs = sorted((2*x+2*y, (2*i+1)*(2*j+1)) for i, x in enumerate(costs)
                   for j, y in enumerate(costs) if 2*x+2*y <= budget)
    pair_costs = [c for c, _ in pairs]
    prefix = [0]
    for _, area in pairs:
        prefix.append(prefix[-1]+area)
    total = 0
    for i, x in enumerate(costs):
        for j, y in enumerate(costs):
            remaining = budget-x-2*y
            total += (2*i+1)*(2*j+1)*prefix[bisect_right(pair_costs, remaining)]
    return QQ(3**4*total)/mesh**8


def certificate():
    set_random_seed(0)
    marked = Marking(EllipticCurve([0, -1, 0, -77, 289]))
    polynomial = marked.field.defining_polynomial()
    nf = pari.nfinit(pari(polynomial))
    basis = [polynomial.parent()(list(reversed(v.Vec().python()))) for v in nf.nf_get_zk()]
    lower, worst_rounding = lower_gram(polynomial, basis)
    digest = lambda m: hashlib.sha256(' '.join(map(str, m.list())).encode()).hexdigest()
    evidence = {"gram_scale": 2**20, "gershgorin_shift": 25,
                "gram_rounding_error_max_upper_in_millionths": int((worst_rounding*10**6).ceil()),
                "integral_form_sha256": digest(lower)}
    transform = Matrix(ZZ, pari(lower).qflllgram())
    assert abs(transform.det()) == 1
    gram = (transform.transpose()*lower*transform).change_ring(QQ)/2**20
    residues = split_evaluations(marked, basis, transform)
    data = enumeration_data(gram, residues, RADIUS_SQUARED)
    evidence.update({"lll_transform_sha256": digest(transform),
                     "enumeration_input_sha256": hashlib.sha256(data.encode()).hexdigest(),
                     "volume_mesh": "1/100", "volume_radius_limit": 3, "cosh_rounding_unit": "1e-8"})
    with tempfile.TemporaryDirectory() as directory:
        executable = Path(directory)/"shell"
        subprocess.run(["cc", "-O3", "-std=c11", str(HERE/"hecke_unit_shell.c"), "-o", str(executable)], check=True)
        # Check the signed small shell against a separate PARI enumeration.
        small = 250
        control = subprocess.run([str(executable), "all"], input=enumeration_data(gram, residues, small),
                                 capture_output=True, text=True, check=True).stdout.splitlines()
        expected = {tuple([0]*48)}
        small_gram = (gram*2**20).change_ring(ZZ)
        for v in pari(small_gram).qfminim(small*2**20, 10000, 2)[2]:
            t = tuple(map(int, v))
            expected.update((t, tuple(-x for x in t)))
        obtained = set()
        for line in control[:-1]:
            t = vector(ZZ, list(map(int, line.split())))
            if t*small_gram*t <= small*2**20:
                obtained.add(tuple(t))
        assert expected == obtained and len(expected) < 10000
        run = subprocess.run([str(executable)], input=data, capture_output=True, text=True, check=True)
    rows = run.stdout.splitlines()
    label, leaves = rows.pop().split()
    assert label == "leaves"
    actual = []
    for line in rows:
        coordinates = transform*vector(ZZ, list(map(int, line.split())))
        unit = nf.nfbasistoalg(pari.Col(list(coordinates))).lift()
        actual.append(int(unit) if unit.poldegree() == 0 else str(unit))
    assert sorted(actual, key=str) == [-1, 1]
    real = RealBallField(256)
    sep = real(7).log()
    assert 20+14*(49+QQ(1)/49) < RADIUS_SQUARED
    regulator = json.loads((HERE/"selmer_relative_regulator.json").read_text())
    refined = json.loads((HERE/"hecke_value_estimate.json").read_text())
    scale = 10**regulator["regulator_decimal_places"]
    lower = ZZ(regulator["scaled_regulator_floor"])
    covol = real((2*lower+1)/QQ(2*scale), QQ(1)/(2*scale))
    covol /= ZZ(regulator["regulator_to_faithful_log_covolume"])*refined["unit_subgroup_index_gain"]
    volume = trace_body_volume()
    assert volume > 3**4*sep**8
    bound = covol*2**8/volume
    limit = ZZ(bound.upper().floor())
    assert bound > limit
    candidate = QQ(1)/refined["candidate_Y_denominator"]
    norm_squared = candidate*(2*real.pi())**8*real((2*lower+1)/QQ(2*scale), QQ(1)/(2*scale))/ZZ(regulator["absolute_conductor"])
    scaled = ZZ((10**15*norm_squared).lower().floor())
    assert 10**15*norm_squared < scaled+1
    return {"independent_small_shell_count": len(expected),
            "trace_body_volume_lower_bound": str(volume),
            "candidate_L_squared_floor_in_quadrillionths": int(scaled),
            "minkowski_square_bound": RADIUS_SQUARED,
            "relaxed_vectors_including_zero": int(leaves), "residue_survivors": sorted(actual),
            "relative_log_separation": "log(7)", "remaining_index_upper_bound": int(limit),
            "candidate_Y_radius_reciprocal": int(limit*refined["candidate_Y_denominator"]),
            "enumeration_evidence": evidence}


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2))
