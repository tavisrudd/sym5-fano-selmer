"""K2: raw star logs of one marked Fano surface of the 176c2 reciprocal pair at a good prime.

Usage: sage -python k2_marked_sums.py P SOURCE MARKING
  SOURCE is z (pencil at z=-11) or w (reciprocal pencil at w=729/z); MARKING is s
  with s^2 equal to that parameter modulo P.

Same computation as original rational_pair_97.marked_sums (original fixed_class with
batched line enumeration, unchanged), generalized to a root elliptic group that
need not be cyclic: each closed-point sum P is logged through its canonical
seven-primary component c*m*P (m = #root/7, c = 1/m mod 7) against a fixed
generator H of root[7].  In the cyclic case this is exactly the original
projection "exponent*generator" with the exponent a multiple of m.
"""
import argparse
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
ORIG = Path(__file__).resolve().parent
sys.path.insert(0, str(ORIG))

from sage.all import EllipticCurve, GF  # noqa: E402

from rational_pair_97 import batched_lines  # noqa: E402
from twist_fixed_lines import SEED, coefficients, fixed_class, fixed_lines, run_path  # noqa: E402

ELL = 7


def marked_sums(p, source, marking):
    k = GF(p)
    s = k(marking)
    value = k(-11) if source == "z" else 729/k(-11)
    assert s*s == value
    root = EllipticCurve(k, coefficients(value)[0])
    order = int(root.cardinality())
    assert order % ELL == 0 and order % ELL**2
    m = order // ELL
    c = pow(m, -1, ELL)
    seven = [P for P in root.points() if P.order() == ELL]
    generator = min(seven, key=lambda P: tuple(map(int, P.xy())))
    multiples = {tuple(map(int, i*generator)): i for i in range(ELL)}
    log_table = {tuple(map(int, P)): multiples[tuple(map(int, c*m*P))] for P in root.points()}
    fixed_lines.PRIME = p
    pencil = run_path(str(SEED / "elliptic-factor.py"))
    original, triples = pencil["cubic_identity"]()
    pencil["check_smooth"](original, k, 6/(s-1))
    classes = [fixed_class(g, p, s, 1, triples, root, log_table, batched_lines)
               for g in fixed_lines.class_representatives()[1:]]
    return {"p": p, "source": source, "parameter": int(value), "s": int(marking),
            "root_a4_a6": [int(root.a4()), int(root.a6())], "order": order,
            "seven_torsion_generator": list(map(int, generator.xy())), "classes": classes}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("p", type=int)
    parser.add_argument("source", choices=("z", "w"))
    parser.add_argument("marking", type=int)
    args = parser.parse_args()
    print(json.dumps(marked_sums(args.p, args.source, args.marking), indent=1, sort_keys=True))
