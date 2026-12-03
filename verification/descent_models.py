"""Print the explicit models of the descent fields used by the unit certificates.

Output (JSON): the octic K (coefficients ascending in a), the cubic factor h_l of the
seventh division polynomial over K and the dual kernel polynomial defining M_3 (each
as coefficients in x, ascending, every coefficient a list of rationals in the power
basis of a), the element d of K with M_2 = K(sqrt d), the absolute defining polynomial
of M used by the unit certificates (Sage absolute_field of the tower K(b)(c)), the
images of a, b, c in that model, and the SHA-256 of the integral basis of PARI's
nfinit of that polynomial (one element per line, as PARI prints it), in which
selmer_unit_coordinates.json is written; the basis itself is about 2 MB and is
regenerated, not stored.  Deterministic for the
pinned toolchain; it only re-derives the models and adds no claim.

  sage -python descent_models.py | cmp - descent_models.json
"""
import hashlib
import json

from sage.all import EllipticCurve, pari

from selmer_descent_rows import Marking


def coefficients(element):
    return [str(q) for q in element.list()]


def poly(p):
    return [coefficients(c) for c in p.list()]


def main():
    curve = EllipticCurve([0, -1, 0, -77, 289])
    marked = Marking(curve)
    line_field, kernel, isogeny, sign_square = marked.octic, marked.kernel, marked.isogeny, marked.d
    tower = marked.tower
    cubic = tower.base_field()
    dual_kernel = isogeny.dual().kernel_polynomial()
    field = marked.field
    absolute = field.defining_polynomial()
    to_abs = marked.to_absolute
    nf = pari.nfinit(pari(absolute))
    basis = [str(b) for b in nf.nf_get_zk()]
    out = {
        "octic_ascending": [str(c) for c in line_field.defining_polynomial().list()],
        "h_l_over_K": poly(kernel),
        "d_in_K": coefficients(sign_square),
        "dual_kernel_over_K": poly(dual_kernel),
        "M_absolute_ascending": [str(c) for c in absolute.list()],
        "image_of_c": str(to_abs(tower.gen()).polynomial()),
        "image_of_b": str(to_abs(tower(cubic.gen())).polynomial()),
        "image_of_a": str(to_abs(tower(line_field.gen())).polynomial()),
        "pari_integral_basis_length": len(basis),
        "pari_integral_basis_sha256": hashlib.sha256("\n".join(basis).encode()).hexdigest(),
    }
    print(json.dumps(out, indent=1, sort_keys=True))


if __name__ == "__main__":
    main()
