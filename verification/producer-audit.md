# Source audit of the upper-bound producers

The upper bound uses two substantial producer computations: a complete
relative-unit search and an enclosure of an octic Hecke value. This note
traces their inputs and decision boundaries to the formulas in Section 4 of
the article. It is a source review and a record of existing controls, not a
formal verification or an independent derivation of every analytic estimate.
The replay commands, toolchain, archived outputs and checksums are in the
supplement README and `SHA256SUMS`. In particular, a byte-for-byte replay
checks reproducibility of the implementation; it does not by itself prove its
mathematical assumptions or implementation correct.

## Character, phase and enclosure

The input curve is `[0,-1,0,-77,289]`. The marked tower supplies the degree
8 field K, the quadratic extension M2/K and cyclic cubic extension M3/K.
`hecke_ray_character.py` certifies the class number of K, constructs the
conductor from their relative discriminants, and obtains finite conductor
norm 200704 and one ramified real place. It selects primitive order-six ray
characters whose cubes and squares vanish on the respective quadratic and
cubic norm groups. Of the two candidates it chooses the one taking value
1/3 in additive character notation at the ramification-index-seven prime
over 11. This is the value xi² in Convention `conv:psi`, with
xi = exp(pi i/3); the other candidate is its conjugate. The correspondence
between the marked tower and the stated representation remains a mathematical
input, as do the class-field and local-factor arguments in the article.

The same program forms the finite Gauss sum as counts of powers of zeta_84,
including the factor i^(-1) and division by 448 = sqrt(200704). It checks
unit modulus exactly and compares its complex value with PARI's root number
to 1e-12; that comparison is a numerical cross-check, not the source of the
exact phase. Its 48 algebraic Frobenius-class identities compare orbit factors
with the relevant permutation factors, and 47 rational-prime checks compare
ray-character factors with the selected local factors. These finite checks do
not establish character matching at every prime independently of the
representation-theoretic argument.

`hecke_prime_stream.c` labels primes through 400000000 by trace and determinant
modulo 7; for repeated eigenvalues it tests complete splitting in K, with the
prime 41 handled separately. The integral producer checks the stream count,
order and interval boundaries in each shard, and compares independently
computed labels at selected primes. These checks do not independently recompute
every label. The rational Euler factors at 2 and 7 are 1; at 11 the rational Euler
factor is `(1-T)(1-xi² T)`.

`hecke_value_integral.py` converts each factor to power traces by Newton's
identities. The C++ collector accumulates exact integer moments, separately for
the two coefficients in Z[xi], for p^k <= 2^44, k <= 44, and Taylor degrees
0 through 20. Its bin center clears all but the leading eight binary digits;
Python inserts the exact 1/k denominator and evaluates the binomial expansion
at 192-bit complex-ball nodes. The phases are powers of exp(-ih log m), and
the reflected node supplies the conjugate-character value. An existing
small-product check compares this path against direct ray-character Euler
factors through 197 at heights -50, 0 and 50; it is a control of the
compression and local factors on that range, not a full-stream audit.

A separate bounded check of the native collector is `moment-check.py`. It
constructs synthetic local factors for 11 ordered prime labels, including
the actual special-factor conventions at 2, 7 and 11. For each key (m, k)
and component v, it directly computes the integers
`sum a_k(p)[v] * (p^k - m)^j` for 0 <= j <= 20 over the input primes with
p^k in bin m. It compares the complete set of keys and all 42 integers per
row with the native output; the later Python step applies `lcm(1,...,44)/k`
to obtain the moments in the article. The test includes powers k > 1,
nonzero higher moments, both coefficients of Z[xi], and primes 521 and 523
in the same bin 520. It checks 51 rows. The general factors are synthetic,
so this test does not check the production Frobenius labels or the Newton
trace table. From this folder, with Python 3, a C++17 compiler and GMP:

```sh
python3 moment-check.py | cmp - moment-check.json
```

For example, on the Nix toolchain used here the include and library paths
are supplied by:

```sh
CPLUS_INCLUDE_PATH="$(nix eval --raw nixpkgs#gmp.dev.outPath)/include" \
LIBRARY_PATH="$(nix eval --raw nixpkgs#gmp.outPath)/lib" \
python3 moment-check.py | cmp - moment-check.json
```

The quadrature uses c = 10, h = 1/12 and c = 11, h = 1/13. Its ball
arithmetic encloses rounding, Taylor/binning and omitted prime powers in the
logarithm before exponentiation. It adds the article's Euler-product tail,
strip-discretization and omitted-node bounds to the resulting complex disk;
the squared modulus is bounded from that disk. For c = 10 the archived
endpoints are 0.859331516026 and 0.859331530319. The second quadrature has
wider endpoints 0.859331514015 and 0.859331532330. Both place the normalized
rational in the isolation interval supplied by `hecke_unit_separation.json`
and `hecke_value_estimate.json`; the conclusion also depends on those
inputs and on the article's rationality argument. The tail estimate uses the
cited explicit prime-count bounds and the contour and error estimates proved
in the article. The separate K3 program is a numerical control, not a
rigorous independent enclosure.

## Unit search and pruning

`hecke_unit_separation.py` starts from the marked degree-48 field and its
integral basis. It computes the scaled Minkowski Gram matrix in 2048-bit balls,
rounds each entry, and subtracts 25 from each diagonal entry. The asserted
entrywise error below 0.51 and 48 × 0.51 < 25 make this a lower form. The
unimodular LLL transform preserves the integer lattice, and an exact rational
LDL decomposition is checked against that transformed form. Thus every
algebraic integer of squared Minkowski norm at most 707 is inside the rational
ellipsoid passed to the enumerator.

The input supplies coordinate bounds from the diagonal of the inverse Gram
matrix. At each recursive level `hecke_unit_shell.c` rounds the diagonal
weight down, uses integer approximations to the upper-triangular slopes, and
subtracts an upper bound on their accumulated error before squaring. A branch
is pruned only when this lower cost exceeds the remaining budget. The input
generator asserts positivity and bounds on the integer operations; the
residue products reduce both operands modulo 65731 before multiplying. The
sign symmetry allows the last nonzero coordinate to be positive while both
signs are emitted. These checks justify retaining a superset of the ellipsoid,
so extra vectors do not compromise completeness.

The two residue-pair tests enforce necessary reductions of
u sigma³(u) = 1 at a split prime. The program verifies the 48 roots and the
fixed-point-free involution, reconstructs the surviving algebraic numbers,
and obtains only -1 and 1. The archived run reports 41368797 relaxed vectors
including zero and both signs. At radius 250, a separate PARI `qfminim`
enumeration agrees after exact filtering, with 31 signed vectors including
zero. This bounded control does not verify all branches of the radius-707
search. The subsequent ball and rational calculations bound the logarithmic
body's volume from below and produce the index bound 22776299; the separation
and packing implications are the mathematical arguments in `lem:packing`.

## Additional recount at 71

The two-trace recount replaces the earlier batched line enumeration with the
K1 echelon-chart enumerator. In its main chart the linear and quadratic
conditions are solved, including degenerate and fallback cases; the other
charts use direct pair tests. `k1_fixed_class.py` then checks the expected
fixed-locus count, orbit closure and Frobenius compatibility, and checks one
transverse chord per eligible orbit. Both markings give counts 6027 and 4116
and logs 81 and 63 in the order used by the graph identity. The recount shares
the marked edge maps and orbit evaluation with the earlier calculation; it is
independent at the line-enumeration step and does not independently construct
the graph correspondence.
