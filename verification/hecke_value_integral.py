"""Enclose the octic Hecke value, its real and imaginary parts and its squared modulus,
using exact Frobenius moments and Arb quadrature."""

import argparse
import hashlib
import json
import subprocess
from concurrent.futures import ThreadPoolExecutor
from math import lcm
from pathlib import Path
from tempfile import TemporaryDirectory

from sage.all import (ComplexBallField, CyclotomicField, Matrix, PolynomialRing, QQ,
                      RealBallField, ZZ, factorial, next_prime, pari, prime_pi, prod)

from hecke_ray_character import orbit_factor

HERE = Path(__file__).resolve().parent
R = RealBallField(192)
C = ComplexBallField(192)
ORDER, MAX_POWER, CUTOFF = 20, 44, 400000000


def trace_table():
    field = CyclotomicField(6)
    ring = PolynomialRing(field, "T")
    T, z = ring.gen(), field.gen()
    result = []
    for code in range(87):
        if code in (84, 85):
            factor = ring.one()
        elif code == 86:
            factor = (1-T)*(1-z**2*T)
        else:
            tr, det = code % 7, code % 42//7+1
            if code >= 42 and (tr*tr-4*det) % 7:
                factor = ring.one()  # This class label cannot occur.
            else:
                factor = orbit_factor(tr, det, code >= 42, ring, z)
        powers = [field.zero()]
        row = []
        for k in range(1, MAX_POWER+1):
            trace = -k*factor[k]-sum(factor[i]*powers[k-i]
                                     for i in range(1, min(k-1, factor.degree())+1))
            powers.append(trace)
            pair = [int(a) for a in trace.list()]
            row.extend((pair+[0, 0])[:2])
        result.append(" ".join(map(str, row)))
    return "\n".join(result)+"\n"


def audit_stream(paths):
    # Independent PARI/Sage calls at both ends of the range and in each shard.
    from sage.all import prime_range
    sample = set(map(int, prime_range(200))) | {65731, 399999959}
    sample.update(int(next_prime(i*5000000+1234)) for i in range(80))
    nf = pari.nfinit(pari("x^8-2*x^7-14*x^6+70*x^5-63*x^4-154*x^3+56*x^2+496*x-313"))
    elliptic = pari.ellinit([0, -1, 0, -77, 289])
    import numpy as np
    hashed = hashlib.sha256()
    counts = np.zeros(87, dtype=np.int64)
    for i, path in enumerate(paths):
        data = path.read_bytes()
        hashed.update(data)
        block = np.frombuffer(data, dtype=[("p","<u4"),("code","u1")])
        lo, hi = i*5000000, (i+1)*5000000
        assert len(block) == prime_pi(hi)-prime_pi(lo)
        assert lo < int(block["p"][0]) and int(block["p"][-1]) <= hi
        assert np.all(block["p"][1:] > block["p"][:-1])
        counts += np.bincount(block["code"], minlength=87)
        for p in sorted(v for v in sample if lo < v <= hi):
            if not ZZ(p).is_prime():
                continue
            pos = int(np.searchsorted(block["p"], p))
            assert int(block["p"][pos]) == p
            if p in (2, 7, 11):
                code = {2:84, 7:85, 11:86}[p]
            else:
                tr, det = int(pari.ellap(elliptic, p)) % 7, p % 7
                scalar = (tr*tr-4*det) % 7 == 0 and len(nf.idealprimedec(p)) == 8
                code = tr+7*(det-1)+42*scalar
            assert code == int(block["code"][pos]), p
    for code in range(42,84):
        if ((code%7)**2-4*(code%42//7+1)) % 7:
            assert counts[code] == 0
    return hashed.hexdigest()


def read_moments(path, cutoff):
    denominator = lcm(*range(1, MAX_POWER+1))
    totals = {}
    with path.open() as data:
        count, last = map(int, next(data).split())
        assert count == prime_pi(cutoff) and next_prime(last) > cutoff
        for line in data:
            m, k, *values = map(int, line.split())
            assert len(values) == 2*(ORDER+1) and 1 <= k <= MAX_POWER
            row = totals.setdefault(m, [0]*len(values))
            scale = denominator//k
            for j,v in enumerate(values):
                row[j] += scale*v
    return denominator, totals


def log_values(path, step, half_nodes, cutoff=CUTOFF):
    denominator, totals = read_moments(path, cutoff)
    z = C(QQ(1)/2, R(3).sqrt()/2)
    centres = sorted(totals)
    js = list(range(-half_nodes, half_nodes+1))
    sums = Matrix(C, len(js), ORDER+1)
    for start in range(0, len(centres), 96):
        block = centres[start:start+96]
        moments = []
        phases = []
        for m in block:
            row = totals[m]
            moments.extend((C(row[k])+z*row[k+ORDER+1])/(denominator*m**(3+k))
                           for k in range(ORDER+1))
            phase = C(0, -R(m).log()*step).exp()
            powers = [C.one(), phase]
            for j in range(2, half_nodes+1):
                val = powers[j//2]**2
                powers.append(val*phase if j%2 else val)
            phases.extend([v.conjugate() for v in reversed(powers[1:])]+powers)
        weights = Matrix(C, len(block), len(js), phases).transpose()
        sums += weights*Matrix(C, len(block), ORDER+1, moments)

    # Omitted prime powers have k >= 2. Rankin's bound uses b=3/4.
    b = R(3)/4
    omitted = 8*(R(2)**MAX_POWER)**(b-3)*(R(2)*b).zeta()/(1-R(2)**(-b))
    first = prod((QQ(51+j)/(j+1))/128 for j in range(ORDER+1))
    tail = first/(1-QQ(51+ORDER+1)/(128*(ORDER+2)))
    # The absolute mass of m^-3-weighted traces is bounded by the zeta Euler product.
    taylor = 8*(QQ(129)/128)**3*R(3).zeta().log()*tail
    error = (omitted+taylor).upper()
    parts = (omitted.upper(), R(taylor).upper())
    log_product = []
    for index, j in enumerate(js):
        w = C(3, j*step)
        coefficient = C.one()
        value = sums[index, 0]
        for k in range(1, ORDER+1):
            coefficient *= (-w-k+1)/k
            value += coefficient*sums[index, k]
        log_product.append(value + C(R(0,error),R(0,error)))
    return [v.exp() for v in log_product], error, parts


def integral(moments, info, data, mesh_denominator):
    step = QQ(1)/mesh_denominator
    half_nodes = 50*mesh_denominator
    products, log_error, (omitted, taylor) = log_values(moments, step, half_nodes)
    c = data["gamma_parameter"]
    D = R(data["absolute_conductor"]).sqrt()/(2*R.pi())**4
    z = C(0, 2*R.pi()/84).exp()
    epsilon = sum(c*z**k for k,c in enumerate(info["root_number_times_7_in_zeta84_ascending"]))/7
    const = (factorial(c-1)*factorial(c))**2
    value = C.zero()
    for i,j in enumerate(range(-half_nodes,half_nodes+1)):
        w = C(3,j*step)
        gam = w.gamma()**4 / ((c+w).gamma()*(c+1-w).gamma())**2
        weight = C(D)**(w-1)*const*gam
        value += weight*(products[i]/(w-1)+epsilon*products[-i-1].conjugate()/w)
    value *= step/(2*R.pi())
    def strip_integral(x):
        indices = list(range(x,x+c))+list(range(x,c+1-x))
        weight = QQ(const)/prod(k*k for k in indices)
        return (D**(x-1)*R(x).zeta()**8*(QQ(1)/(x-1)+QQ(1)/x)*weight*x/2)
    M2, M4 = strip_integral(2), strip_integral(4)
    mesh = (M2+M4)/((2*R.pi()/step).exp()-1)
    decay = 4*c-10
    tails = 2*D**2*const*R(3).zeta()**8/(decay*R.pi()*(half_nodes*step)**decay)
    error = R((mesh+tails+R(data["L_error_upper_in_trillionths"])/10**12).upper())
    # Use the disk error directly when bounding the modulus.
    modulus = abs(value)
    assert modulus > error
    lower, upper = (modulus-error)**2, (modulus+error)**2
    def bounds(x,y,scale):
        return [int((x*scale).lower().floor()),int((y*scale).upper().ceil())]
    # The error bounds the modulus of a complex difference, hence each of its
    # real and imaginary parts; the ball already holds the rounding.
    re, im = value.real(), value.imag()
    return {"gamma_parameter": c, "mesh_denominator": mesh_denominator,
            "finite_squared_in_trillionths": bounds(modulus**2,modulus**2,10**12),
            "unconditional_squared_in_trillionths": bounds(lower,upper,10**12),
            "mesh_error_upper_in_quadrillionths": int((mesh*10**15).upper().ceil()),
            "node_tail_upper_in_quadrillionths": int((tails*10**15).upper().ceil()),
            "log_error_upper_in_units_1e_minus_27": int((R(log_error)*10**27).upper().ceil()),
            "strip_integral_J2_upper": int(M2.upper().ceil()),
            "strip_integral_J4_upper": int(M4.upper().ceil()),
            "omitted_prime_powers_log_error_upper_in_units_1e_minus_30": int((R(omitted)*10**30).upper().ceil()),
            "taylor_binning_log_error_upper_in_units_1e_minus_30": int((R(taylor)*10**30).upper().ceil()),
            "finite_real_part_in_trillionths": bounds(re,re,10**12),
            "finite_imaginary_part_in_trillionths": bounds(im,im,10**12),
            "unconditional_real_part_in_trillionths": bounds(re-error,re+error,10**12),
            "unconditional_imaginary_part_in_trillionths": bounds(im-error,im+error,10**12)}


def check_small_product(work, stream, collector, table):
    from hecke_ray_character import ray_character
    from sage.all import prime_range
    limit = 197
    small, moments = work/"small-primes.bin", work/"small-moments.txt"
    with small.open("wb") as output:
        subprocess.run([stream,"2",str(limit)],stdout=output,check=True)
    with moments.open("w") as output:
        subprocess.run([collector,table,small],stdout=output,check=True)
    # Step 50 puts the three evaluations at heights -50, 0 and 50.
    compressed, _, _ = log_values(moments, QQ(50), 1, limit)
    bnf, ray, char, _ = ray_character()
    root = C(QQ(1)/2, R(3).sqrt()/2)
    direct = [C.one() for _ in compressed]
    for p in prime_range(limit+1):
        if p in (2, 7):
            continue
        for place in bnf.idealprimedec(p):
            phase = 6*pari.chareval(ray, char, place)
            assert phase.denominator() == 1
            q = C(p**int(place[3]))
            for j in range(3):
                direct[j] /= 1-root**int(phase)*q**(-C(3,50*(j-1)))
    assert all(a.overlaps(b) for a,b in zip(direct,compressed))
    return limit


def replay(work, stream, collector, jobs, reuse):
    paths = [work/f"{i:02}.bin" for i in range(80)]
    def produce(i):
        with paths[i].open("wb") as output:
            subprocess.run([stream,str(max(2,5000000*i+1)),str((i+1)*5000000)],
                           stdout=output,check=True)
    if not reuse:
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(produce,range(80)))
    digest = audit_stream(paths)
    table, moments = work/"traces.txt", work/"moments.txt"
    table.write_text(trace_table())
    with moments.open("w") as output:
        subprocess.run([collector,table,*paths],stdout=output,check=True)
    info = json.loads((HERE/"hecke_ray_character.json").read_text())
    checks = [integral(moments,info,data,step) for data,step in
              zip(info["finite_euler_product_errors"], (12, 13))]
    separation = json.loads((HERE/"hecke_unit_separation.json").read_text())
    units = json.loads((HERE/"hecke_value_estimate.json").read_text())
    index_bound = ZZ(separation["remaining_index_upper_bound"])
    centre = ZZ(separation["candidate_L_squared_floor_in_quadrillionths"])
    for check in checks:
        lo, hi = check["unconditional_squared_in_trillionths"]
        assert lo <= hi
        assert QQ(1000*lo)/(centre+1) > 1-1/index_bound
        assert QQ(1000*hi)/centre < 1+1/index_bound
    index = ZZ(units["unit_subgroup_index_gain"])
    denominator = ZZ(units["candidate_Y_denominator"])
    assert denominator == 12**4*index and denominator % 7
    result = {"quadratures": checks, "isolated_normalized_rational": 1,
              "exact_Y_denominator": int(denominator),
              "independent_small_product_prime_bound": check_small_product(work,stream,collector,table)}
    result.update({"prime_stream_sha256": digest,
                   "moment_table_sha256": hashlib.sha256(moments.read_bytes()).hexdigest()})
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stream",required=True,type=Path)
    parser.add_argument("--collector",required=True,type=Path)
    parser.add_argument("--work-dir",type=Path)
    parser.add_argument("--jobs",type=int,default=4)
    parser.add_argument("--reuse-stream",action="store_true")
    args=parser.parse_args()
    with TemporaryDirectory() as tmp:
        dest=args.work_dir or Path(tmp)
        dest.mkdir(exist_ok=True,parents=True)
        answer=replay(dest,args.stream.resolve(),args.collector.resolve(),args.jobs,args.reuse_stream)
        print(json.dumps(answer,indent=2))
