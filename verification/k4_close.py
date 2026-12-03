"""K4 completion: the graph-against-graph zero-cycles Gamma_i^{ab} . Gamma_i^{cd} on S.

Reuses the setup, the incidence equations and the closed-point splitting of k4_direct.py
unchanged.  Adds
  * normal forms through libSingular with the msolve basis declared a standard basis
    (fastnf.py), which replaces the Python reduction loop;
  * local intersection multiplicities by power series on S (localmult.py), used at the ten
    special lines (guarded out of every solver chart) and at every genuine point whose solver
    length exceeds one;
  * the alternating sum over S_5 of alb f_e,*(Gamma_i^{ab} . Gamma_i^{cd}).

Usage:  sage -python k4_close.py [--work DIR]   (prints the JSON certificate)
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from itertools import permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import k4_direct as K4  # noqa: E402
import fastnf  # noqa: E402
from localmult import Local, parametrize  # noqa: E402
from sage.all import GF, matrix  # noqa: E402

K4.multiplication_matrices = fastnf.multiplication_matrices
P, ELL = K4.P, K4.ELL
NSER = 10          # power-series precision m^NSER
THREADS = int(os.environ.get("K4_THREADS", "2"))
MEM = os.environ.get("K4_MEM", "5G")


def solve(conds, work, pass_):
    R, eqs = K4.build(conds, pass_)
    text = (",".join(R.variable_names()) + "\n" + str(P) + "\n"
            + ",\n".join(str(e).replace(" ", "") for e in eqs) + "\n")
    key = hashlib.sha256(text.encode()).hexdigest()[:20]
    src, out = work / f"{key}.ms", work / f"{key}.gb"
    if not out.exists() or not out.stat().st_size:
        src.write_text(text)
        cmd = ["msolve", "-t", str(THREADS), "-g", "2", "-f", str(src), "-o", str(out) + ".tmp"]
        if MEM != "none":
            cmd = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={MEM}",
                   "-p", "MemorySwapMax=0"] + cmd
        subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL, timeout=4 * 3600)
        os.replace(str(out) + ".tmp", out)
    body = "".join(l for l in out.read_text().splitlines() if not l.startswith("#"))
    body = body.strip().rstrip(":").strip()
    gb = [R(t) for t in body[1:-1].split(",")]
    return R, eqs, gb, key


def rational_lines():
    """All rational lines with their star values over F_{p^2} (original evaluator)."""
    F = GF(P**2, "r")
    model = K4.CURVE.change_ring(F)
    marks = [(i, j, f.change_ring(F)) for (i, j), f in sorted(K4.MARKINGS.items())]
    coeffs = K4.T.cubic_coefficients(K4.BASIS, K4.T6, K4.TRIPLES)
    out = []
    for row in sorted(set(K4.fixed_lines.rational_lines(coeffs))):
        out.append((row, K4.T.edge_coordinates(matrix(F, 2, 5, row), marks, model, K4.CHART)))
    return out


RATIONAL = rational_lines()


def local_multiplicity(conds, line, F, star):
    """dim A/(u1, u2) at the line, A the completed local ring of S (power series)."""
    loc = Local(F, NSER, K4.CURVE.a4())
    rows = parametrize(loc, line, K4.BASIS, K4.T6, K4.TRIPLES)
    vals, used, checked = loc.stars(rows, K4.MARKINGS, K4.CHART)
    model = K4.CURVE.change_ring(F)
    for k in range(5):  # residues agree with the original evaluator
        Q = vals[k]
        res = model(0) if Q[0] == "O" else model(loc.res(Q[1]), loc.res(Q[2]))
        assert res == star[k]
    us = []
    for c in conds:
        if c[0] == "G":
            _, kind, a, b = c
            alpha, beta = K4.AUT[kind]
            psi = loc.add(vals[b], loc.neg(loc.kap(vals[a], F(beta))))
            us.append(loc.uniformizer(psi, model(0)))
        else:  # f_i - f_j = sgn * T, f_5 = O
            _, i, j, sgn, name = c
            psi = vals[i] if j == 5 else loc.add(vals[i], loc.neg(vals[j]))
            us.append(loc.uniformizer(psi, sgn * model(K4.POINTS[name])))
    mult, certified = loc.multiplicity(*us)
    assert certified, "power-series precision too low"
    return int(mult), len(used), checked


def evaluate(conds, work, log, expected=48):
    found, passes, nonreduced, special = {}, [], [], []
    count = 0
    gg = all(c[0] == "G" for c in conds)
    e = next(k for k in range(5) if k not in conds[0][2:] + conds[1][2:]) if gg else None
    # Every rational line on both divisors, with its local multiplicity.  This includes the
    # ten special lines and the lines on which an edge incidence lies at the chart's infinity,
    # which every solver chart guards out.
    scanned = {}
    for row, star2 in RATIONAL:
        F = star2[0].curve().base_ring()
        model = K4.CURVE.change_ring(F)
        if not K4.genuine(conds, star2, model):
            continue
        line = matrix(F, 2, 5, row)
        name = K4.orbit_key(matrix(K4.K, 2, 5, row), 1)
        try:
            mult, edges, checked = local_multiplicity(conds, line, F, star2)
        except (NotImplementedError, AssertionError, ArithmeticError, ZeroDivisionError) as err:
            special.append({"line": list(map(int, row)), "local_multiplicity": None,
                            "error": type(err).__name__})
            continue
        traces = [K4.CURVE(0) if Q.is_zero() else K4.CURVE([K4.K(c) for c in Q.xy()])
                  for Q in star2]
        found[name] = (1, [mult * t for t in traces], mult)
        scanned[name] = mult
        special.append({"line": list(map(int, row)), "local_multiplicity": mult,
                        "vanishing_star_maps": [k for k in range(5) if star2[k].is_zero()],
                        "edges_used": edges, "edges_cross_checked": checked})
    agree = 0
    for pass_ in range(K4.PASSES):
        t0 = time.time()
        R, eqs, gb, key = solve(conds, work, pass_)
        pts = K4.closed_points(R, eqs, gb)
        _, perm = K4.chart_data(pass_)
        rejected, new = {}, 0
        for d, F, vals, mult in pts:
            model = K4.CURVE.change_ring(F)
            marks = [(i, j, f.change_ring(F)) for (i, j), f in sorted(K4.MARKINGS.items())]
            line = matrix(F, [[1, 0] + vals[0:3], [0, 1] + vals[3:6]]) * perm.change_ring(F)
            star = K4.T.edge_coordinates(line, marks, model, K4.CHART)
            if not K4.genuine(conds, star, model):
                rejected[d, mult] = rejected.get((d, mult), 0) + 1
                continue
            name = K4.orbit_key(line, d)
            if name in scanned and mult == 1:  # solver-simple rational point: local check
                assert scanned[name] == 1
                agree += 1
            if name in found:
                continue
            if mult == 1:
                J = matrix(F, [[q.derivative(x)(*vals) for x in R.gens()] for q in eqs])
                assert J.rank() == R.ngens()
                true_mult = 1
            else:
                true_mult, _, _ = local_multiplicity(conds, line, F, star)
                nonreduced.append({"degree": int(d), "solver_length": int(mult),
                                   "local_multiplicity": true_mult, "pass": pass_})
            traces = []
            for k in range(5):
                value, acc = star[k], model(0)
                for _ in range(d):
                    acc += value
                    value = K4.frob(value, model)
                traces.append(K4.CURVE([K4.K(c) for c in acc.xy()]) if not acc.is_zero()
                              else K4.CURVE(0))
            found[name] = (d, [true_mult * Q for Q in traces], true_mult)
            new += 1
        count = int(sum(d * m for d, _, m in found.values()))
        passes.append({"pass": pass_, "key": key, "new_closed_points": new,
                       "rejected_degree_multiplicity": sorted([list(k) + [v]
                                                               for k, v in rejected.items()]),
                       "seconds": round(time.time() - t0, 1)})
        log(f"  {conds} pass {pass_}: {count}/{expected} ({passes[-1]['seconds']}s)")
        if count >= expected:
            break
    total = [sum((tr[k] for _, tr, _ in found.values()), K4.CURVE(0)) for k in range(5)]
    degrees = {}
    for d, _, m in found.values():
        degrees[int(d)] = degrees.get(int(d), 0) + 1
    return {"count": count, "expected": expected, "closed": count == expected, "leftover": e,
            "rational_points": special, "rational_simple_solver_points_with_local_one": agree, "nonreduced_genuine_points": nonreduced,
            "closed_point_degrees": dict(sorted(degrees.items())),
            "passes": [{k: v for k, v in p.items() if k != "seconds"} for p in passes],
            "trace_logs": [K4.LOG[tuple(map(int, Q))] for Q in total]}


def cycles():
    """Orderings (a,b,c,d,e) of the five labels; cycle Gamma_i^{ab} . Gamma_i^{cd}, value f_e."""
    out = []
    for s in permutations(range(5)):
        sign = 1
        for i in range(5):
            for j in range(i + 1, 5):
                if s[i] > s[j]:
                    sign = -sign
        out.append((s, sign))
    return out


def canonical(ab, cd):
    best = None
    for g in K4.STAB:
        img = tuple(sorted([(g[ab[0]], g[ab[1]]), (g[cd[0]], g[cd[1]])]))
        if best is None or img < best[0]:
            best = (img, g)
    return best


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default=os.environ.get("K4_WORK", "k4-work"))
    ap.add_argument("--only", type=int, default=None)
    args = ap.parse_args()
    work = Path(args.work)
    work.mkdir(parents=True, exist_ok=True)
    log = lambda m: print(m, file=sys.stderr, flush=True)  # noqa: E731
    t0 = time.time()
    pred = K4.prediction()
    reps = sorted({canonical((s[0], s[1]), (s[2], s[3]))[0] for s, _ in cycles()})
    values = {}
    for n, rep in enumerate(reps):
        if args.only is not None and n != args.only:
            continue
        conds = (("G", "i", rep[0][0], rep[0][1]), ("G", "i", rep[1][0], rep[1][1]))
        values[rep] = evaluate(conds, work, log)
        log(f"{n + 1}/{len(reps)} {rep} {values[rep]['count']}/48 logs {values[rep]['trace_logs']}"
            f" ({time.time() - t0:.0f}s)")
    # Systems of k4_direct that did not close there, and the additivity checks, re-run with
    # local multiplicities at genuine points of solver length > 1.
    reeval = {}

    def fibre_value(conds):
        rep, g = K4.canonical(tuple(sorted(conds)))
        if rep not in reeval:
            try:
                reeval[rep] = evaluate(rep, work, log, expected=K4.expected_count(rep))
            except (AssertionError, NotImplementedError, ArithmeticError) as err:
                reeval[rep] = {"closed": False, "error": type(err).__name__ + ": " + str(err)}
        return reeval[rep], g
    panel = []
    if args.only is None:
        for label, conds in K4.PANEL:
            v, g = fibre_value(conds)
            row = {"pair": label, "atoms": [list(c) for c in conds], "closed": v["closed"]}
            if "count" in v:
                row.update({"points": v["count"], "intersection_number": v["expected"],
                            "nonreduced_genuine_points": v["nonreduced_genuine_points"]})
            if v["closed"]:
                row["pushforward_logs"] = [v["trace_logs"][g[k]] for k in range(5)]
            panel.append(row)
        additivity = []
        for key, lhs, rhs in K4.additivity_terms():
            vals = [(c, fibre_value(p)) for c, p in lhs + rhs]
            if not all(v["closed"] for _, (v, _) in vals):
                additivity.append({"graph": list(key[:2]), "fibre": list(key[2:]), "closed": False})
                continue
            side = lambda terms: [sum(c * fibre_value(p)[0]["trace_logs"][fibre_value(p)[1][k]]  # noqa: E731
                                      for c, p in terms) % ELL for k in range(5)]
            l_, r_ = side(lhs), side(rhs)
            additivity.append({"graph": list(key[:2]), "fibre": list(key[2:]), "closed": True,
                               "graphs_i_plus_minus_i": l_, "axis_fibres": r_, "agree": l_ == r_})
        log(f"panel and additivity re-run ({time.time() - t0:.0f}s)")
    result = {"prediction_shadow_log_mod_ell": pred["shadow_log_mod_ell"],
              "fibre_panel_rerun": panel if args.only is None else None,
              "additivity_checks_rerun": additivity if args.only is None else None,
              "representatives": [[list(map(list, rep)), values[rep]] for rep in sorted(values)]}
    if len(values) == len(reps) and all(v["closed"] for v in values.values()):
        alt = 0
        terms = []
        for s, sign in cycles():
            rep, g = canonical((s[0], s[1]), (s[2], s[3]))
            # alb f_e(C) = alb f_{g e}(gC) by f_i(gL) = f_{g(i)}(L)
            x = values[rep]["trace_logs"][g[s[4]]]
            alt += sign * x
            terms.append([list(s), sign, x])
        alt %= ELL
        coeff = 2 * 36 * pow(120, -1, ELL) % ELL
        result.update({"alternating_sum_log_mod_ell": alt,
                       "factor_2_36_over_120_mod_ell": coeff,
                       "direct_value_log_mod_ell": coeff * alt % ELL,
                       "agrees_with_prediction": coeff * alt % ELL == pred["shadow_log_mod_ell"],
                       "orderings": terms})
    print(json.dumps(result, indent=1, sort_keys=True, default=int))


if __name__ == "__main__":
    main()
