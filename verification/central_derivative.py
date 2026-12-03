"""Rigorous central derivative enclosure for the symmetric fifth power of 176c2."""

import json
from math import factorial, prod

from sage.all import ComplexBallField, PolynomialRing, QQ, RealBallField, pari


REAL = RealBallField(96)
COMPLEX = ComplexBallField(96)
PI = REAL.pi()
CONDUCTOR = 659664896
CUBE_CONDUCTOR = 340736
SCALE = REAL(CONDUCTOR).sqrt() / (2 * PI)**3
CUTOFF = 320000
STEP = QQ(1) / 7
STEPS_EACH_SIDE = 210


def gamma_majorant(c, power, angle, d, scale):
    """Gamma envelope before exp(-d*angle*abs(t)), excluding the Dirichlet series."""
    gamma_product = prod(factorial(c + j - 1) for j in range(1, d+1))
    return scale**c * gamma_product / (c**power * angle.cos()**(d*c + d*(d+1)//2))


def error_budget(power, d, scale, cutoff):
    angle = PI / 6
    decay = d * angle

    def bound(c):
        zeta_upper = 1 + REAL(1) / (c - QQ(1)/2)
        return gamma_majorant(c, power, angle, d, scale) * zeta_upper**(2*d)

    alias = 2 * (bound(1) + bound(3)) / (PI * decay * ((2*PI/STEP).exp() - 1))
    omitted_samples = (2 * STEP / PI * bound(2)
                       * (-decay*STEP*(STEPS_EACH_SIDE+1)).exp()
                       / (1-(-decay*STEP).exp()))
    tail_line = 14
    tail_angle = PI / 20
    omitted_coefficients = (2 * gamma_majorant(tail_line, power, tail_angle, d, scale) * 3**(2*d)
                            / (PI * d * tail_angle * cutoff**(tail_line - 1)))
    return alias, omitted_samples, omitted_coefficients


def intervals(m, conductor, cutoff, powers, model=(0, -1, 0, -77, 289)):
    d = (m+1)//2
    scale = REAL(conductor).sqrt() / (2*PI)**d
    data = pari.ellinit(list(model)).lfunsympow(m)
    assert list(data[2]) == sorted(x for i in range(d) for x in (-i, 1-i))
    assert list(data)[3:6] == [2*d, conductor, 1]
    coefficients = pari.lfunan(data, cutoff)
    # Check the symmetric-power trace against independent good-prime point counts.
    a1, a2, a3, a4, a6 = model
    for p in (3, 5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        if conductor % p == 0:
            continue
        affine = sum((y*y + a1*x*y + a3*y - x**3 - a2*x*x - a4*x - a6) % p == 0
                     for x in range(p) for y in range(p))
        trace = p - affine
        previous, current = 1, trace
        for _ in range(2, m+1):
            previous, current = current, trace*current - p*previous
        assert coefficients[p - 1] == current
    ring = PolynomialRing(COMPLEX, "x")
    weights = {power: [] for power in powers}
    for k in range(STEPS_EACH_SIDE + 1):
        z = COMPLEX(2, k*STEP)
        gamma = (z * scale.log()).exp() * prod((j+z).gamma() for j in range(1, d+1))
        for power in weights:
            weights[power].append(gamma * (1 if k == 0 else 2) / z**power)
    polynomials = {power: ring(w) for power, w in weights.items()}
    sums = {power: REAL(0) for power in powers}
    for n, coefficient in enumerate(coefficients, 1):
        a = int(coefficient)
        if a:
            phase = COMPLEX(0, -STEP*REAL(n).log()).exp()
            weight = REAL(a) / n**(d+2)
            for power, polynomial in polynomials.items():
                sums[power] += weight * polynomial(phase).real()
    return {k: (STEP/PI*s).add_error(sum(error_budget(k, d, scale, cutoff))) for k, s in sums.items()}


def main():
    values = intervals(5, CONDUCTOR, CUTOFF, (1, 3))
    cube_cutoff = 18000
    cubic = intervals(3, CUBE_CONDUCTOR, cube_cutoff, (1,))[1]
    assert 3 < cubic < 4
    log_slope = SCALE.log() + QQ(5)/2 - 3*REAL.euler_constant()
    log_curvature = PI**2 / 2 - QQ(9)/4
    central = values[1]/2
    derivative = values[3] + (log_slope**2 - log_curvature)*central
    # Publish outward rational endpoints, independent of ball-printing conventions.
    def enclose(ball, denominator):
        low = int((ball.lower()*denominator).floor()) - 1
        high = int((ball.upper()*denominator).ceil()) + 1
        assert REAL(QQ(low)/denominator) < ball < REAL(QQ(high)/denominator)
        return dict(lower=low, upper=high, denominator=denominator)

    assert -QQ(1)/100 < central < QQ(1)/100 and 40 < derivative < 41
    print(json.dumps(dict(conductor=CONDUCTOR, sign=1, coefficient_cutoff=CUTOFF,
                          step=str(STEP), half_width_steps=STEPS_EACH_SIDE,
                          central=enclose(central, 1000000),
                          symmetric_cube=dict(central=enclose(cubic, 1000000),
                                              conductor=CUBE_CONDUCTOR, cutoff=cube_cutoff),
                          second_derivative=enclose(derivative, 1000000),
                          completed_quadratic_coefficient=enclose(values[3], 1000000),
                          absolute_error_upper_millionths={
                              str(k): [int((b.upper()*10**6).ceil()) for b in error_budget(k, 3, SCALE, CUTOFF)]
                              for k in (1, 3)}), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
