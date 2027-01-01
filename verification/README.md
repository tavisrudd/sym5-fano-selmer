# Computational supplement

Supplement to *Fano Surfaces of Cubic Threefolds and a Rank-Two Selmer Group
for the Symmetric Fifth Power of an Elliptic Curve* (Tavis Rudd). This
folder accompanies the current manuscript. The DOI 10.5281/zenodo.24802771
resolves to the latest released version. Each released version has its
own DOI and version label.

For Appendix C, run from the paper root

    python3 verification/plane29/check.py

The two calculations in plane29/README.md use horizontal transport
and rational differentiation respectively. They reproduce the local
period matrices and the two nonsquare discriminants. The graph
comparison and the boundary conditions enter as mathematical inputs.

For §15, see bounds29/powers/README.md. From the paper root run

    make -C verification/bounds29/powers check
    make -C verification/bounds29/powers direct

The first checks the estimate of 58 from stored prime sums. The second
regenerates the direct odd-power bounds. Neither checks the projector
or equivariant order assumptions. Their source specifications are
constantterm/gln at 2e2c0bfdd88e (Results/Main.lean, lines 223–230,
Challenge.lean, lines 19564–19584 and 24390–24453) and openai/math
at 0364b3e06d1c (family 387, EquivariantBSDRank.lean). Both are
external to the formal companion.

The [two signed tests](new69/README.md) bound the sum of the fifth
and third residual dimensions by 69 under the analytic assumptions
of §14. From the paper root run

    (cd verification/new69 && uv run --no-project --with python-flint==0.9.0 bash replay.sh check)

This checks the minorant, Gaussian signs and interval estimates from
stored prime sums. Use the full mode to regenerate the prime data. Neither
calculation proves the two signed inequalities. The paired descent
and signed tests are outside the formalization.

The [relative product and strict lifting tests](relative29/README.md)
give the conditional bound 89 and the local ambiguity counts. From
the paper root run

    uv run --no-project --with python-flint==0.9.0 bash verification/relative29/replay.sh check

The compact test takes the signed prime tables and trace stream as
inputs. The full instructions regenerate them. The new statements
have no Lean coverage. Neither replay proves the half-plane inequality.

The [upper bounds at 29](bounds29/README.md) have a Rust replay with
FLINT interval arithmetic and separate regeneration of the trace tables.
From the paper root use `make -C verification/bounds29 check`.
The [two-prime test at 29](detectors29/README.md) includes a separate
manifest and replay for the two independent classes.
The [five-adic Selmer and anticyclotomic supplement](selmer5/README.md)
includes its own manifest and replay (`make -C selmer5 verify`).

This folder contains every program, input and compact output on which a
computer-assisted statement of the article rests, together with the controls
in Appendix A. `SHA256SUMS` lists the SHA-256 hash of every file in the
folder except itself; check it with `sha256sum -c SHA256SUMS`. Appendix A of
the article says what each computation proves; this file says how to replay
it.

## Conventions

- Every command runs from this folder. Python programs are run with SageMath's
  interpreter and print their output on standard output; a replay compares it
  byte for byte with the archived file:

  ```sh
  set -o pipefail
  sage -python NAME.py | cmp - NAME.json
  ```

- Kinds. A *producer* computes a result; replaying it shows that the archived
  output is what the program computes, not that the program is correct. A
  *verifier* reads a compact witness (units, points, matrices) and checks it
  by exact arithmetic. *Exact* means arithmetic in finite fields, number
  fields, the integers or the rationals; *rigorous bound* means ball
  arithmetic with the error terms derived in the article.
- Run times are wall-clock times of replays from this folder on 3 December
  2026 on one workstation, unless stated otherwise.
- Outputs are deterministic: no timestamps or host paths; where randomness is
  used, the seed is fixed in the program.

## Toolchain

| Tool               | Version                     | Used by                                   |
|--------------------|-----------------------------|-------------------------------------------|
| SageMath           | 10.9 (`nix shell nixpkgs#sage`) | all Python programs                   |
| PARI/GP            | 2.17.3                      | through SageMath; the `.gp` scripts       |
| Arb                | as distributed with SageMath | ball arithmetic                          |
| C11 compiler       | with `libpari`, 128-bit integers | `hecke_prime_stream.c`, `hecke_unit_shell.c` |
| C++17 compiler     | with GMP                    | `hecke_prime_moments.cpp`                 |
| msolve             | 0.9.5                       | control K4                                |
| Singular           | through libSingular in SageMath | control K4                            |

The [producer audit](producer-audit.md) traces the two upper-bound computations
and the two-trace recount, including their controls and limits. The central
derivative producer bounds the derivative; exact central vanishing uses the
separate 29-adic argument.

## The computations

Statement labels are those of the LaTeX source of the article.

| Program                                  | Statement                                    | Kind                                  | Replay time  |
|------------------------------------------|----------------------------------------------|---------------------------------------|--------------|
| `reciprocal_pair.py`                     | `lem:models`                                 | verifier of identities; exact         | 5 s          |
| `frobenius-intersection.py`              | optional edge comparison at s = 3              | producer; exact                       | 6 s          |
| `source_orbits.py`, `detector_rows.py`   | `lem:detector`                               | producer; exact over F_7              | 3 s          |
| `twist_target.py`, `twist_fixed_lines.py` | fixed lines at 23                           | producer; exact, Lefschetz count      | 47 s         |
| `rational_pair_97.py`                    | `lem:smoothness`; entries at 23 and 97       | producer; exact, Lefschetz count      | 169 s        |
| `rational_pair_chords.py`                | second incidence evaluator on the above      | check (asserts, prints a summary)     | 39 s         |
| `k1_marked_sums.py`, `k1_independence_row.py` | entry of B at 97; row at 653 (`prop:independence`); `tab:raw` | producer; exact | see K1       |
| `transport_table.py`                     | `tab:transport`                              | verifier; exact                       | under 1 min  |
| `selmer_descent_fields.py`               | fields K, M (`subsec:kummer`)                | producer; exact                       | 23 s         |
| `residue_markings.py`                    | marked places of M above 65731, 67033, 88607; unit residues (`prop:unit-kernel`) | producer of a witness; exact | 25 s |
| `selmer_descent_rows.py`                 | class number of K (`bnfcertify`); conventions | producer; exact                      | 27 s         |
| `descent_models.py`                      | explicit models of the descent fields        | producer; exact; adds no claim        | under 1 min  |
| `selmer_unit_basis.py`                   | `prop:unit-kernel`; determinant in `lem:index-prime` | verifier of four units; exact | 25 s         |
| `selmer_relative_regulator.py`           | `eq:regulator-constant`; the value of abs(det Omega)^2 | exact determinant; 4096-bit balls | 22 s     |
| `hecke_value_estimate.py`                | `lem:overgroup`; Euler factors               | verifier of eight units; exact        | 35 s         |
| `hecke_unit_separation.py`               | `lem:packing`; `eq:P0`                       | producer; exact enumeration, directed rounding | 143 s |
| `hecke_ray_character.py`                 | character and root number (`prop:hecke-value`) | producer; exact                    | 24 s         |
| `hecke_value_integral.py`                | `prop:hecke-value`                           | producer; rigorous bound              | 2 min        |
| `central_derivative.py`                  | derivative bound in `lem:central-derivative` | producer; rigorous bound              | 11 s         |
| `sym5_local_data.gp`, `sym5_feq_scan.gp` | checks of `lem:sym5-local`                   | numerical checks, not certificates    | see below    |
| `cm_transfer.py`                         | nonvanishing of the three companion twists   | producer; rigorous bound              | 39 s         |
| `graph-two-traces-71.gp`, `recount-two-traces-71.py` | two-trace evaluation at 71            | exact identity and independent line enumeration | under 1 min |
| `admissibility_29.py`                    | local arithmetic for the 29-adic argument    | verifier; exact                       | 1 s          |
| `k2_*.py`                                | control K2                                   | control                               | see K2       |
| `k3_octic_hecke_value.gp`                | control K3                                   | control; not rigorous                 | about 40 min |
| `k4_direct.py`, `k4_close.py`            | control K4                                   | control; exact                        | about 33 min |

Inputs that are witnesses rather than outputs: `selmer_unit_coordinates.json`
(four units of M in the PARI integral basis of the absolute model recorded by
`descent_models.json`) and `hecke_unit_overgroup.json` (eight units generating
the larger subgroup of `lem:overgroup`). Modules without their own output:
`elliptic-factor.py`, `fano-shadow.py`, `fixed_lines.py`, `conjugate_pair.py`,
`k1_lines.py`, `k1_fixed_class.py`, `localmult.py`, `fastnf.py`,
`degree_check.py`.

## Compact witnesses by statement

These files can be read without running a program.

| Statement                                  | Files                                                                 |
|--------------------------------------------|-----------------------------------------------------------------------|
| field models (`subsec:kummer`)             | `descent_models.json`: octic polynomial of K, h_l, dual kernel polynomial, d, absolute polynomial of M, images of the tower generators, SHA-256 of the PARI integral basis (regenerated by `descent_models.py`) |
| four units (`prop:unit-kernel`)            | `selmer_unit_coordinates.json` (coordinates in that integral basis)  |
| eight overgroup units (`lem:overgroup`)    | `hecke_unit_overgroup.json`: `units`, and in `old_generators` the exponent vectors of the generators of G in them |
| residue-field embeddings, characters       | `residue_markings.json`: torsion basis, Weil pairing, line generators, the six places above each line in the order sigma^0..sigma^5, unit residues at the 48 places above 65731, seventh-power logarithms, projected line logarithms (weights 3^j) |
| fixed lines and incidence (`lem:detector`, `prop:independence`) | `marked-sums-k1/*.json` (counts, orbit lengths and logarithms per class and marking for all twelve markings; `tab:raw` is read off from these), `twist_fixed_lines.json`, `rational_pair_97.json`, `detector_rows.json`, `transport_table.json` |
| enumeration (`lem:packing`)                | `hecke_unit_separation.json`: vector count, survivors, exact volume bound, and under `enumeration_evidence` the Gram scale, the largest rounding error, and SHA-256 of the integral form, the LLL transform and the enumeration input |
| root number, quadrature, balls (`prop:hecke-value`) | `hecke_ray_character.json` (root number, Euler-tail bound), `hecke_value_integral.json` (every entry of `tab:hecke-budget`, unrounded balls) |
| derivative bound (`lem:central-derivative`) | `central_derivative.json`                                             |

Sign convention at 23. `tab:raw` uses the logarithms of `marked-sums-k1/`,
taken with respect to the lexicographically first point G_R of full order on
the root curve, with the quotient map rho fixed as in Section 2 of the article
(second coordinate k^3 alpha r). The two `z` markings at 23 in
`twist_fixed_lines.json` and the two at 97 in `rational_pair_97.json` agree
with them. For the `w` markings at 23 (`family_to_short_divisor` = -12),
`twist_fixed_lines.py` works on a rescaled model and takes logarithms with
respect to (0,3) there, a point whose image on the root curve is -G_R; its
`raw_mod_ell` and `shadow_log_mod_ell` are therefore the negatives of the rows
of `tab:raw` ((4,4,2,2,1), (0,4,5,5,1) and 3 against (3,3,5,5,6), (0,3,2,2,6)
and 4). Its own transport accounts for the sign and gives the same entry of B
at 23. The archived file is left as recorded.

The fixed-line programs enumerate the four classes h_2, h_5, h_5', h_3 of
`lem:detector` (the identity class is not enumerated) and assert the Lefschetz
count for each. The transverse chord check runs on the first edge of each
orbit on which the chord recipe is defined; the programs assert agreement
wherever it runs and that it runs at least once per class, and record the
number of checks (`chord_checks`), which equals the number of orbits in every
output at 23 and 97.

Parts of some outputs serve no statement of the article:
`hecke_value_estimate.json` also contains smoothed prime sums that assume
Riemann hypotheses, and `selmer_descent_rows.json` contains class groups of
the intermediate fields computed under GRH. The article uses neither.

## Where the proofs meet the code

Two producers carry the decisive numerical steps of the upper bound. The
article states the inequalities they implement; this table says where.

| Statement and step                                                                                                                 | Program and location                                                                                                  |
|------------------------------------------------------------------------------------------------------------------------------------|-----------------------------------------------------------------------------------------------------------------------|
| `lem:packing` step 1: integral form G below 2^20 times the Minkowski form (rounding < 0.51, shift 25)                              | `hecke_unit_separation.py`, `lower_gram`                                                                              |
| `lem:packing` step 2: LLL transform U, exact LDL^T of Q, box L_i                                                                   | `hecke_unit_separation.py`, `certificate` (transform) and `enumeration_data` (`diag`, `upper`, `limits`)              |
| `lem:directed-fp`: S = 2^16, V = 2^10, s_ij = round(S u_ij), delta_i = sum of L_j for j > i, d_i' = floor(V d_i), overflow asserts | `hecke_unit_separation.py`, `enumeration_data` (`scale`, `weight`, `slopes`, `errors`, `d`)                           |
| `lem:directed-fp`: e_i, kappa_i and the pruning inequality `eq:fp-prune`; sign symmetry                                            | `hecke_unit_shell.c`, `enumerate` (`distance`, `cost`, `remaining`; the `nonzero` flag)                               |
| `lem:packing` step 3: test u sigma^3(u) = 1 at two degree-one primes above 65731                                                   | `hecke_unit_separation.py`, `split_evaluations`; `hecke_unit_shell.c`, `visit`                                        |
| `lem:packing`: radius-250 comparison with `qfminim` (a check)                                                                      | `hecke_unit_separation.py`, `certificate`                                                                             |
| `lem:packing`: volume lower bound                                                                                                  | `hecke_unit_separation.py`, `trace_body_volume`                                                                       |
| `prop:hecke-value` (iii): Frobenius class codes of the primes                                                                      | `hecke_prime_stream.c`; audited in `hecke_value_integral.py`, `audit_stream`                                          |
| (iii): power sums a_k(p) by Newton's identities                                                                                    | `hecke_value_integral.py`, `trace_table`                                                                              |
| (iii): bins m, offsets n - m, exact moments with weight lcm(1..44)/k                                                               | `hecke_prime_moments.cpp` (`shift`, `centre`, `offset`); `hecke_value_integral.py`, `read_moments`                    |
| (iii): Taylor sum, binomial recurrence, error radius E_T + E_P, exponential                                                        | `hecke_value_integral.py`, `log_values` (`first`, `tail`, `taylor`, `omitted`)                                        |
| (iii): check against direct local factors for p <= 197                                                                             | `hecke_value_integral.py`, `check_small_product`                                                                      |
| (i), (ii) and the quadrature                                                                                                       | `hecke_value_integral.py`, `integral` (`strip_integral`, `mesh`, `tails`); the tail (i) in `hecke_ray_character.json` |

In `hecke_prime_moments.cpp` the variable `centre` is the left endpoint m of
the bin, so the offset n - m lies in [0, m/128).

## Replay commands

The single-output programs replay with the command under Conventions:
`reciprocal_pair`, `frobenius-intersection`, `source_orbits`, `detector_rows`,
`twist_target`, `twist_fixed_lines`, `rational_pair_97`, `transport_table`,
`selmer_descent_fields`, `selmer_descent_rows`, `descent_models`, `residue_markings`,
`selmer_unit_basis`, `selmer_relative_regulator`, `hecke_value_estimate`,
`hecke_unit_separation`, `hecke_ray_character`, `central_derivative`,
`cm_transfer`. The second incidence evaluator runs without an output file:

```sh
sage -python rational_pair_chords.py
```

### Two-trace evaluation at 71 and arithmetic at 29

```sh
set -euo pipefail
gp -fq graph-two-traces-71.gp < /dev/null | cmp - graph-two-traces-71.out
sage -python admissibility_29.py | cmp - admissibility_29.json
sage -python - <<'PY'
from runpy import run_path
from sage.all import GF

pencil = run_path("elliptic-factor.py")
cubic, _ = pencil["cubic_identity"]()
field = GF(71)
for marking in (29, 42):
    pencil["check_smooth"](cubic, field, field(6) / (field(marking) - 1))
PY
sage -python recount-two-traces-71.py | cmp - recount-two-traces-71.json
sage -python selmer_29_incidence.py 29 | cmp - selmer_29_incidence_29.json
sage -python selmer_29_incidence.py 42 | cmp - selmer_29_incidence_42.json
sage -python selmer_29.py | cmp - selmer_29.json
```

The GP script checks the group identity, every coordinate of the oriented
graph contraction and the elliptic transport. It gives graph log 8 and the
point (20, 32) of order 29 on the minimal curve. The two markings give 6027
and 4116 fixed lines and sums with logs 81 and 63 in the order used by the
identity. The Python recount uses the K1 line enumerator and checks its
results against the two incidence records, which the following commands
regenerate with the batched enumerator. Both enumerators use the same marked
edge maps. The direct chord sum gives a second evaluation of the
half-trace. It uses the shared primary-projection routine in `selmer_37.py`.
The checks use exact arithmetic in SageMath and PARI/GP.

### Octic Hecke value

```sh
set -o pipefail
work=$(mktemp -d)
cc -O3 -std=c11 hecke_prime_stream.c -lpari -o "$work/hecke-prime-stream"
c++ -O3 -std=c++17 hecke_prime_moments.cpp -lgmpxx -lgmp -o "$work/hecke-prime-moments"
sage -python hecke_ray_character.py | cmp - hecke_ray_character.json
sage -python hecke_value_integral.py --stream "$work/hecke-prime-stream" \
  --collector "$work/hecke-prime-moments" --jobs 20 | cmp - hecke_value_integral.json
```

The prime stream (21,336,326 rational primes up to 4·10^8) and the moment
table are regenerated intermediates; they are not archived, and their SHA-256
hashes are recorded in `hecke_value_integral.json` (`prime_stream_sha256`,
`moment_table_sha256`). With twenty jobs the replay takes about two minutes
of wall time and 0.4 GB of memory, most of it in the prime stream. For each
quadrature the output gives a ball for the finite-product value and enclosures
of the real part, the imaginary part and the squared modulus of
L_K(1, psi), and every component of the error budget: the strip integrals
J_2 and J_4, the mesh and node bounds, and the Taylor/binning and omitted
prime-power errors on the logarithms. The Euler-product tail
(`hecke_ray_character.json`) uses Dusart's explicit bounds for pi(x)
(arXiv:1002.0442v1, Theorem 6.9, (6.6)); a sum over exact prime counts is
recorded beside it as a check. The real and imaginary enclosures widen the ball of each part by
the bound on the modulus of the error (Euler product tail, discretization,
omitted nodes), which bounds each part; the squared modulus is enclosed from
the disk, which is sharper than the square of the two intervals. Control K3
evaluates the same number by another program.

### Control K1: the matrix of rows

```sh
set -o pipefail
S="sage -python"
for a in "23 z 9" "23 z -9" "23 w 3" "23 w -3"; do set -- $a
  $S k1_marked_sums.py $1 $2 $3 --enumerator k1 --chords --cross-check \
    | cmp - marked-sums-k1/$1-$2-$3.json; done
for a in "97 z 38" "97 z -38" "97 w 39" "97 w -39"; do set -- $a
  $S k1_marked_sums.py $1 $2 $3 --enumerator batched --chords --cross-check \
    | cmp - marked-sums-k1/$1-$2-$3.json; done
for a in "653 z 51 --chords" "653 z -51" "653 w 231 --chords" "653 w -231"; do set -- $a
  $S k1_marked_sums.py $1 $2 $3 --enumerator k1 $4 | cmp - marked-sums-k1/$1-$2-$3.json; done
$S k1_independence_row.py | cmp - k1_independence_row.json
```

About 3 seconds per marking at 23 and about one minute at 97. At 653 the
recorded run took 47 to 54 minutes of wall time per marking with four class
workers.

### Control K2: cycles against descent

```sh
set -o pipefail
sage -python k2_descent_rows.py | cmp - k2_descent_rows.json
for s in "97 w 39" "97 w -39" "97 z 38" "97 z -38" "23 z 9" "23 z -9" "23 w 3" "23 w -3"; do
  set -- $s; sage -python k2_marked_sums.py $1 $2 $3 | cmp - marked-sums-k2/$1-$2-$3.json; done
sage -python k2_graph_rows.py | cmp - k2_graph_rows.json
sage -python k2_compare.py | cmp - k2_compare.json
```

`k2_graph_rows.py` reads the row at 653 from `marked-sums-k1`. Replay times:
`k2_descent_rows.py` about 5 minutes, each marking at 23 under 10 seconds and
at 97 about 1.5 minutes, the last two programs a few seconds.

### Control K3: the octic value by another program

```sh
set -o pipefail
gp -q --default parisizemax=8G --default nbthreads=20 k3_octic_hecke_value.gp \
  < /dev/null | cmp - k3_octic_hecke_value.json
```

About 40 minutes on twenty threads. The error estimate is empirical, so this
is a control and not a certificate. In the convention of the article
(`conv:psi`) the character selected here takes the value zeta_6^2 on the
prime above 11 of ramification index one; it is the partner of the character
used in `hecke_ray_character.py`, with the same L-function.

### Control K4: direct intersection

```sh
set -o pipefail
sage -python k4_close.py --work "$(mktemp -d)" | cmp - k4_close.json
sage -python k4_direct.py --work "$(mktemp -d)" | cmp - k4_direct.json
```

Run inside an environment providing SageMath and msolve, for instance
`nix shell nixpkgs#sage nixpkgs#msolve`. A fresh run takes about 33 minutes
of wall time, with a peak of 2.5 GB in the Python process and about 2 GB per
msolve run. By default `k4_close.py` runs msolve inside a
`systemd-run --user` scope with `MemoryMax=5G`; set `K4_MEM=none` where no
user systemd is available; the output does not depend on it. The trusted
components are msolve's Gröbner bases, Singular's normal forms and local
standard bases, and SageMath's finite-field and power-series arithmetic.

### Checks of the local factors

```sh
set -o pipefail
gp -q sym5_local_data.gp < /dev/null 2>/dev/null | diff - sym5_local_data.out
gp -q sym5_feq_scan.gp  < /dev/null 2>/dev/null | diff - sym5_feq_scan.out
```

Deterministic, each under two minutes; the scan needs about 2 GB of PARI
stack. These scripts check the hand derivation of the conductor
2^12 · 11^5 and the sign +1; they are not certificates.

## Replays on record

The replay for the current manuscript reproduced the single-output programs,
the octic Hecke integral, both local-factor checks, the two-trace evaluation
and the 29-adic arithmetic. The chord and smoothness checks passed. The
K1 markings at 23 and 97, the K1 independence row and all of K2 also
reproduced byte for byte. The resumed serial pass reproduced both K4 outputs from fresh working
directories and the independent K3 output at its full cutoff. It also
reproduced all four complete K1 marking files at 653 byte for byte using
a native line enumerator and the quadratic-algebra incidence evaluator.
The positive markings included the second chord sum.

On 3 December 2026 every program listed under the single-output replay
command (`transport_table` and `descent_models` twice), K1 at 23 and 97 and
`k1_independence_row.py`, all of K2, and the two checks of the local factors
were replayed from this folder, and every output matched byte for byte;
`rational_pair_chords.py` ran without a failed assertion. Earlier
byte-identical replays: the fields, the unit rows, the ray class character,
the relative regulator and the central derivative were reproduced by an
internal reviewer outside the sessions that produced them; a second run of K4
from an empty working directory, and a replay of the K2 descent rows, were
byte-identical. The octic value was replayed from this folder on 3 December
2026 with the extended program described under Provenance; every field of the
earlier output was reproduced exactly. That replay omitted the markings at
653 of K1, K3 and K4, which each take more than half an hour. After
the change of import paths, the modules of K4 were loaded from this folder
without error.

A second revision on 3 December 2026 changed three programs and added one
(see Provenance). After it, `hecke_ray_character`, `hecke_value_integral`
(two minutes with twenty jobs; the prime-stream and moment-table hashes are
unchanged), `hecke_unit_separation` (twice) and `residue_markings` (twice)
were run from this folder, and the archived outputs are those runs.

## Provenance

The programs and outputs were copied from the bundles in which they were
produced, after checking every file against the manifests of those bundles.
The copies are byte-identical except for these changes, which do not affect
any output: import and data paths were changed to this flat layout (the
marked sums of K1 and K2 are in `marked-sums-k1/` and `marked-sums-k2/`),
and comments that named the original folders were reworded. One output
changed: in `k3_octic_hecke_value.gp` and `k3_octic_hecke_value.json` the
schema label was renamed to `k3-octic-v1`; the rest of the K3 output is the
recorded run. `hecke_value_integral.py` was later extended to record, for each
quadrature, the real and imaginary parts of the finite-product value and their
enclosures (four new fields at the end of each entry of `quadratures`); the
fields of the earlier output are unchanged, and the only other byte change is
the comma that now follows `log_error_upper_in_units_1e_minus_27`. `transport_table.py` and `descent_models.py` were written for
this supplement; their outputs restate data of the other programs in a form
that matches the article.

Second revision. `hecke_ray_character.py` now bounds the Euler-product tail
sum over primes above 4·10^8 by Dusart's explicit bounds for pi(x) (Lemma
`lem:prime-tail` of the article) instead of exact prime counts; the
prime-count sum is kept as a check, and the two bounds are new output fields.
The tail errors rose from 3.681e-9 and 4.718e-9 to 3.853e-9 and 4.939e-9,
and the enclosures of `hecke_value_integral.json` widened accordingly; every
other field of both outputs is unchanged. `hecke_value_integral.py` also
records the strip integrals J_2, J_4 and the two errors on the logarithms
separately. `hecke_unit_separation.py` records the enumeration evidence under
`enumeration_evidence`; its other fields are unchanged. `residue_markings.py`
was written for this supplement.
The expected outputs `sym5_local_data.out` and `sym5_feq_scan.out` of the
local-factor checks were missing from the archive and its manifest; they were
added after both scripts replayed against them.

Third revision. `hecke_unit_separation.py` now asserts, in
`split_evaluations`, that its polynomial for sigma^3 maps the generator of M
to a root of the defining polynomial (so it is an automorphism of M) and that
it permutes the 48 roots modulo 65731 as a fixed-point-free involution. The
program was rerun from this folder on 3 December 2026 (about 2.5 minutes); its
output is byte-identical to the archived `hecke_unit_separation.json`.

The 29-adic supplement includes the graph identity, the two incidence
enumerations and the finite arithmetic checks from the source bundles.
The portable recount reads its inputs beside the script and records
source hashes by filename. Its output also records the hash of the
portable recount itself.
