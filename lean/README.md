# A seven-adic integral basis from two evaluations and an index bound

The Lean companion checks algebra used in *Fano Surfaces of Cubic Threefolds
and a Rank-Two Selmer Group for the Symmetric Fifth Power of an Elliptic
Curve*. Start with the proof of
`TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.basis_of_detector_and_unit_logs` in
`TavisRudd/Papers/Sym5FanoSelmer/PaperFacing/SelmerBasis.lean`. It uses one residue tensor for both
bounds. Two linear forms distinguish an ordered pair, while an injection
into the kernel of two other forms bounds the dimension by two. The same
two elements form an integral basis. Extension of scalars to the seven-adic
numbers gives dimension two.

To follow section 5 directly, start with
`SelmerComparison.basis_of_ambient_classes` in
`TavisRudd/Papers/Sym5FanoSelmer/PaperFacing/SelmerComparison.lean`.
It takes a submodule of an ambient module, membership of the two
classes and independence of their images after reduction. With the
upper bound on the reduced submodule it returns a basis in the same
order. A supplied comparison identifies the rational target. The
variant `basis_of_ambient_detectors` derives independence from the two
evaluation rows. Neither argument needs injectivity on all of the
reduced submodule to pull back independence.

The lattice in Lean is an arbitrary finite free module over the seven-adic
integers. In the application it is the integral Selmer lattice. The elements
are intended to be the Abel–Jacobi classes of the two cycles. Identifying
these objects, proving membership and freeness, and comparing rational
Selmer cohomology with the scalar extension are outside the formal proof.
The manuscript's integral basis theorem therefore has **fragment** coverage.
## A conditional double zero

See `TavisRudd.Papers.Sym5FanoSelmer.AnalyticOrder.order_two` in
`TavisRudd/Papers/Sym5FanoSelmer/PaperFacing/AnalyticOrder.lean`.
This theorem proves a central zero and computes its analytic order
for a complex function under explicit hypotheses. A putative nonzero
automorphic value must supply a period and global classes with
prescribed local properties. The local pairing laws and global sum
formula apply separately to all classes. From the individual clearing
bounds the proof chooses one exponent for all depths, then a depth,
then a single detecting character. It isolates the rational zero by
three strict bounds and differentiates the reflection identity for
the completed function.

The argument takes the arithmetic realization, numerical enclosures
and analytic comparisons as inputs. It neither constructs the actual
L-function nor uses a rank formula. See the [proof comparison](verification/README.md#the-one-place-argument)
for the exact scope.

## Preserving a primitive class

See `TavisRudd.Papers.Sym5FanoSelmer.PrimitiveRestriction.survives`
in `TavisRudd/Papers/Sym5FanoSelmer/PaperFacing/PrimitiveRestriction.lean`.
Compactness gives a maximal division depth after a single coboundary
correction. A normal subgroup acting without fixed vectors detects
the nonzero reduction even when 29 divides the index. The proof starts
with a nonprincipal integral cocycle and assumes a subgroup element
acting by negation on the residual representation.

See `verification/README.md` for the quotient hypotheses, the separate
two-sign argument, and the arithmetic steps still needed for
`thm:quadratic-transfer`.

## Reading the assumptions

1. `TavisRudd.Papers.Sym5FanoSelmer.DetectorRows` evaluates both markings of each source at
   23, 97 and 653, averages them and transports the logarithms. The input
   vectors and multipliers come from the manuscript tables. Kernel reduction
   checks the arithmetic. The fixed-line enumeration, detector derivation,
   discrete logarithms and identification with cohomological evaluations
   remain external. A changed multiplier at 97 can preserve rank.
2. `TavisRudd.Papers.Sym5FanoSelmer.ResidualPair` checks the minors of the stated numerical
   rows and proves the independence criterion over any field. The basis
   theorem uses only 23 and 97. It assumes the two linear forms evaluate
   to the computed rows on the given pair.
3. `TavisRudd.Papers.Sym5FanoSelmer.UnitKernel` uses the **negative** projected units as
   coordinates. The two rows cut out the plane of vectors
   (a,b,6a+3b,a). In an ambient extension of codimension δ the kernel
   has dimension 2+δ. Its interpretation requires the arithmetic unit
   basis, evaluations, embedding and residual injection.
4. `TavisRudd.Papers.Sym5FanoSelmer.RationalSeparation` propagates the supplied real
   enclosures of the squared absolute Hecke value and its reference
   quantity. With the ratio identity and positive denominator at most
   22,776,299, the integers coincide. The class-group comparison in
   `lem:integrality` bounds δ by the seven-adic valuation of the numerator.
   The class-number identity, enclosures and index bound remain inputs.
5. `TavisRudd.Papers.Sym5FanoSelmer.IntegralPair` lifts the two specified elements over
   a local ring. `TavisRudd.Papers.Sym5FanoSelmer.SevenAdic` transports the scalar action
   through the residue field isomorphism. The separate theorem
   `TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.image_spans_unit_plane` identifies the
   image plane under the stated injection, without assigning a particular
   unit to either cycle.
6. `TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels` proves the two model identities
   in `lem:models`. A change with parameters (u,r,0,0) substitutes
   X = u²X′ + r and Y = u³Y′. Solving gives X′ = (X−r)/u² and
   Y′ = Y/u³. Thus r = −192 gives the positive shift, and the signed
   scale −21/11 fixes the ordinate in the reciprocal map. The changes
   witness isomorphisms over the rationals. The degree-three isogeny
   in the preceding paragraph of the paper remains outside the proof.

7. `TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.index_of_logs` derives a finite index
   prime to seven from two tables with determinants 3 and 4. The four
   columns correspond to the places above 65731 marked by P₁+iP₂ for
   i from 0 to 3. The two sets of weights give negative projections
   because 6 equals −1 modulo seven. The generator acts by 5 and 3.
   Twice the identity plus four times this action separates the first
   component. The second follows by subtraction. The argument applies
   directly to the larger subgroup in the denominator because it
   contains the same lifts. The shorter criterion
   `TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.basis_of_detector_and_index_data`
   instead accepts a positive denominator dividing an index prime to
   seven. The proof does not identify the first projection space in
   the index calculation with the unit directions in the Selmer bound.

8. `TavisRudd.Papers.Sym5FanoSelmer.RealLevel.reaches_ellipsoid` proves completeness
   of the directed Fincke–Pohst search in `lem:directed-fp`. The
   inverse Gram matrix bounds each coordinate. Subtracting the
   rounding allowance gives a lower bound for the cost on a suffix.
   The search extends each surviving suffix by every integer in the
   next interval. It retains equality with the remaining budget.
   For real cutoffs, the recursion needs just the integer widths and
   the floor of the scaled budget. The proof applies in every finite
   dimension. The particular input matrices, arithmetic safety and
   output of the dimension-48 implementation remain separate.
9. `TavisRudd.Papers.Sym5FanoSelmer.PackingEstimate` bounds the
   absolute perturbation of a quadratic form. In dimension 48 a
   diagonal correction of 25 absorbs an entrywise error of 0.51.
   `TavisRudd.Papers.Sym5FanoSelmer.PackingSearch.reduced_bound`
   transfers the norm bound across a supplied integral equivalence.
   The signed search in `TavisRudd.Papers.Sym5FanoSelmer.SignedSearch`
   reaches every point meeting the box and suffix tests after reflection.
   The numerical index estimate uses the packing inequality and the
   volume and determinant bounds as hypotheses.

## Reading a claim

From the paper root the following command shows the exact statement
revision, proof route, remaining hypotheses and source locations.

```sh
python3 -B lean/verification/review_claim.py thm:selmer-basis
```

Try `lem:directed-fp` for the full enumeration result or `lem:packing`
for the limits of its application. Add `--types` to see each elaborated
type and recorded axiom list. The paper-specific proofs are under
`TavisRudd/Papers/Sym5FanoSelmer/PaperFacing/`. General arithmetic
and enumeration results are under `Arithmetic/` and `Enumeration/`
in the same tree. The public namespace is
`TavisRudd.Papers.Sym5FanoSelmer`. For example, the short name
`UnitIndex.index_of_logs` in the TeX source refers to
`TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.index_of_logs`.

## Verification

Of 100 claims, 87 are absent, 11 are fragments, 0 are conditional deductions
and 2 are complete. Of 219 reviewer terminals, 101 are auxiliary results.

Lean v4.32.0-rc1 and the Mathlib revision are pinned in this directory.
The import-only module is `TavisRudd.Papers.Sym5FanoSelmer.PaperInterface`. The audit module
is `TavisRudd.Papers.Sym5FanoSelmer.Verification.AxiomAudit`. Of 219 declarations, 24
use no axioms, four use only propext, 36 use propext and Quot.sound, and 155 also use
Classical.choice. There are no project axioms or native decisions.
A clean kernel audit does not check the truth of a theorem's hypotheses.

From the paper root, use Python 3.11 or later to check the annotation correspondence.

```sh
python3 -B lean/verification/check_formal_artifact.py --source-only
```

The pinned versions are Lean `v4.32.0-rc1` and Mathlib
`571b8a8e54219b4d393f75f4b8653fac08197fcc`. The following replay uses
the development repository's guarded queue on a host with the indicated
cores available. Start at the repository root with a clean package and
its checked-in manifest. The queue and the Nix environment are external
to the paper package.

```bash
paper=papers/sym5-fano-selmer
ns=TavisRudd.Papers.Sym5FanoSelmer
lean/scripts/lean-build-queue.py build --lean-root "$paper/lean" \
  --cores 20-23 --profile single --threads 1 --foreground 3600 \
  --error-lines 8 --cache-mode require \
  "$ns.PaperInterface" "$ns.Verification.AxiomAudit"
```

Require successful completion of both targets and the final queue
checks. Set `run` to the reported run directory. Use the complete
standard output of the audit target from that run.

```bash
logs=("$run"/logs/"$ns.Verification.AxiomAudit.quiet"/*/*/stdout.log)
test "${#logs[@]}" -eq 1 && test -f "${logs[0]}" &&
  (cd "$paper" && python3 -B lean/verification/check_formal_artifact.py \
    --axiom-log "${logs[0]}")
```

For a separate checkout with its own build environment, the input to
the same checker is the full output from successful elaboration of
`TavisRudd/Papers/Sym5FanoSelmer/Verification/AxiomAudit.lean` against
the built interface. A cached build may omit the query output. In that
case a fresh elaboration of the audit file is required.

The source check alone never elaborates Lean. The audit compares each
observed axiom list with `verification/expected_axioms.txt` and the output
of `#check` with `verification/elaborated_types.json`. The correspondence
in `verification/claims.json` partitions the reviewer declarations among
manuscript labels and explicitly identified auxiliary results.
