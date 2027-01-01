# Claim audit

Of 100 claims, 87 are absent, 11 are fragments, 0 are conditional deductions
and 2 are complete. Of 219 reviewer terminals, 101 are auxiliary results.

The eight statements on elliptic descent, the relative product and
strict lifting have no Lean coverage.

The four statements on stability in cyclic extensions and the exact
index at five have no Lean proofs in this package.

The three finite rank tests at 29 are also outside Lean. Whether the
strict group stops growing at level two or the auxiliary rows reach
the required rank remains open for this curve.

The five statements on the upper bound at 29 have no terminals in this
package. The direct bound of 179 uses the full zero strip. The bound of
174 imports the Dedekind zeta theorem
`OAI.NumberTheory.ERH.extended_riemann_hypothesis` for the field of
degree 840. Its proof and independent verification are cited in the
paper. The transfer to the faithful Hecke factors, both estimates at
one and the Selmer argument are in the manuscript. The computational
checks for these bounds are in `verification/bounds29/` at the paper
root. Neither argument determines the rank at 29.

Run `python3 -B lean/verification/review_claim.py lem:models --types`
from the paper root to read a statement comparison. The view derives
from the same data used by the gate. The statement revision is the
SHA-256 digest of the normalized statement, including its title.
The section digest also tracks changes to proofs under an unchanged
statement. It hashes the sorted section filenames, each followed by a
zero byte and the raw SHA-256 digest of that file. Locations point to
the statement and its proof marker where one is present. Use
`thm:selmer-basis --types` to compare the introduction with the proof in
section 5 and inspect the exact hypotheses of the Lean declarations.
The view uses the same graph to distinguish prerequisites cited in a
proof from dependencies in its statement. The status beside each label
refers to that manuscript claim. The list does not describe Lean imports
or imply that a complete proof requires every cited result.

The labels in `claims.json` cover the numbered definitions, lemmas,
propositions, theorems and corollaries. Each row restates the mathematical
claim and distinguishes what follows in Lean from what is still assumed.
A fragment can be an exact calculation or a theorem about abstract linear
maps. For example, a nonzero minor proves independence once the values of
the two functionals have been identified. It cannot identify those values
with Abel–Jacobi evaluations. Absence means that the interface supplies
no result for that claim. A conditional deduction would cover the full
implication with specified inputs. Complete coverage requires all parts
of the stated result.

The macros in `formal-annotations.tex` produce no printed text. Each
label records its coverage and the Lean declarations assigned to it,
its internal prerequisites, external inputs and computational evidence.
The proof markers include the three deferred arguments. Five definitions
have no proof. The arguments for `thm:graph-functional`, `lem:smoothness`,
and `lem:detector` use running text.
The convention for ψ lies outside this inventory.

The edges in `dependency-graph.dot` record mathematical dependencies
selected by hand. Cross-references can also give context or point
forward. Edges run from prerequisite to dependent claim. The checker tests
identifier resolution and agreement with the annotations. Mathematical
dependence and the direction of the inference require review.
The source register `imported-sources.json` records where the manuscript
uses an external result, the statement it needs and the conventions
it uses. The register describes the paper's use of these sources.
Independent comparison with the original literature remains separate.
The evidence register `evidence.json` gives the commands to check the
computational inputs against the existing supplement. Its checksum
manifest is relative to the paper root.

From the paper root, `make formal` checks the sources, the recorded
statement and declaration digests, the graph and the negative tests.
It does not run the computations or elaborate Lean. To regenerate the
graph after reviewing an edge, run

```sh
python3 -B lean/verification/dependency_graph.py lean/verification/dependency-graph.dot
```

After reviewing a changed statement together with its Lean counterparts,
pass that label to `lean/verification/refresh_claim_digests.py` with
Python 3. For Lean the digest covers declaration headers, ambient
variables, local notation, definition bodies and the recorded types
printed by Lean. Changes to proofs and intervening prose need separate
review. Keep the proof comparison in the claim map current even if
the signatures are unchanged.

For the type and axiom comparison, follow the build instructions in
`lean/README.md`, then run
`make formal-audit AXIOM_LOG=AXIOM_AUDIT_STDOUT` from the paper root.
The audit checks the exact types printed by `#check` with implicit
arguments exposed and layout normalized. It compares each kernel
axiom list separately. These reference types come from the reviewed
solution. A comparison against an independently authored mathematical
statement would require a separate target and adapter.

## Coefficient map after descent

The proof of `prop:integral-reciprocity` in `sections/06c-coordinate.tex`
uses the following auxiliary results. Their types and hashes appear
in `elaborated_types.json` and the machinery list of `claims.json`.

* Lines 6–13 use `TorsionQuotient.kernel_of_coordinates` and
  `separate`. Embed the additive lattice in scalar coordinates over a
  common field with diagonal Z action. This comparison is an input.
  The intersection vanishes on U/xU even if the quotient has torsion.
  The square-zero example `nilpotent_obstruction` shows the risk of
  dropping the kernel condition.
* Lines 19–24 use `TorsionQuotient.loss`. Supply the fixed annihilator
  and boundary estimate, taking a to mean the paper's a′. The input
  `descend` of `CoefficientMap.extend` is the implication on the powers
  of the local class furnished by the Hensel comparison at lines 15–18.
* Lines 26–34 use `CoefficientMap.annihilator` to pass from powers to
  the entire annihilator. `PrincipalExtension.quotient_baer` proves the
  ideal criterion by lifting to the principal ideal domain, and
  `prescribe` extends the map on the cyclic span. `CoefficientMap.extend`
  gives a linear functional sending the descended class to π^h₀ P.

Divisibility by π^a suffices to construct the functional. For example,
vπ(P) ≤ a and m > a + h₀ ensure a nonzero value. Uniformity in the place
and exponent, geometric realization, Galois equivariance and crystalline
descent remain separate. The full proposition retains its absent status.

## Restriction and the two signs

Read `PrimitiveRestriction.survives` under
`TavisRudd.Papers.Sym5FanoSelmer` alongside
`sections/06f-transfer.tex`, “The auxiliary field” at ℓ = 29. Start with a continuous
integral cocycle which is not principal. Scaling a rational class
into the lattice is an earlier arithmetic step. The integral maps
ρ(g) are additive and continuous, with continuous orbit maps. Of the
group action laws, only multiplicativity is needed. There is no separate
identity law for ρ(1).

1. `PrimitiveCorrection.exists_primitive` considers all correcting
   vectors at each depth. These sets are closed and nested in a compact
   Hausdorff lattice. If every depth were possible, a single vector
   would work at all depths. Separation would make the cocycle
   principal. At maximal depth, division is continuous because the
   injective multiplication map is a homeomorphism onto its image.
2. Reduce the divided cocycle through the supplied continuous equivariant
   quotient with kernel 29T. A correcting vector downstairs would lift
   to a correction one level deeper, contradicting maximality.
3. `Restriction.correct` subtracts the coboundary of a vector correcting
   the restriction to H. For the resulting cocycle t, evaluating t(hg)
   in two ways gives h·t(g) = t(g) by normality. A subgroup element
   acting by negation on a module killed by a power of 29 therefore
   forces t = 0. `OddTorsion.injective` applies this argument at every
   such level. The conclusion uses Mathlib’s abstract H¹. The reduced
   representative is continuous, and a nonzero abstract class rules
   out a continuous coboundary as well.

Multiplication by the index 58 kills classes annihilated by 29.
`TrivialRestriction.kernel` exhibits the failure of injectivity for
the trivial subgroup of the cyclic group of order 29 with trivial
coefficients in the field of order 29. Compare
`TavisRudd.Papers.Sym5FanoFamily.Restriction.coboundary_of_vanishing`
in `sym5-fano-family`. There an element central modulo the kernel acts by a scalar
whose difference from one is a unit. This element
supplies a correction for a cocycle zero on the kernel. The intended
kernel acts trivially, though that lemma needs only vanishing of the
cocycle there. Here H has zero fixed module.
The packages remain independent.

For “Both eigenspaces”, `QuadraticSigns.vanish_of_two_restrictions` uses
the projectors (1 ± σ)/2. It suffices that each eigenspace is covered
by the image of the corresponding vanishing group. The conclusion for
a lattice requires an injective map. The Galois image, twisting and
period comparisons, preservation of local conditions, vanishing on
both sides and the V/T argument for injectivity remain external.
These results are auxiliary to `thm:quadratic-transfer`.

## The one-place argument

Read `AnalyticOrder.order_two` under the namespace
`TavisRudd.Papers.Sym5FanoSelmer`. Its hypotheses distinguish the
base-change value B, the automorphic value C and the function
L of the complex variable s (the untwisted L-function in the application).
The names below are relative to the same namespace. All sixteen
declarations are auxiliary. Their types and signature digests are in
`elaborated_types.json` and the machinery list of `claims.json`.

* In `sections/06c-coordinate.tex`, lines 97–115, the period, uniform
  loss and clearing exponent are fixed before the precision. In
  `Reciprocity.tests` a threshold and the losses are independent of n.
  The place and the local unit may vary with n. The singular coordinate
  is π^h P times a unit, allowing the primitive pairing normalization
  to be absorbed in the coordinate. The evaluation law multiplies it
  by 29^b before applying the character.
  In `LocalConditions.graphs` the input from nonvanishing consists
  of global classes with the prescribed coordinate at a primitive
  place, the finite condition above 29 and unramifiedness elsewhere
  outside the exceptional set and the test place. No sum identity
  occurs in graph production.
* `LocalConditions.laws` supplies the sum formula and the four local
  rules for arbitrary global classes. `LocalConditions.assemble`
  takes the maximum of the individual thresholds over the finite
  exceptional set, zero if empty. It splits the other places into
  those over 29, exceptional places away from 29 and unramified
  places. This gives the common b before n is chosen.
* `Truncation.depth` chooses en strictly greater than a+h+eb.
  `Truncation.pairing_unit` collects the units before reduction and
  `Truncation.survives` proves an equivalence. At equality the reduced
  value is zero. An upper bound on divisibility alone would require
  a corresponding inequality argument in place of the exact unit
  factorization used here.
* At lines 116–132, `OnePlace.killed` gives the exponent bound on the
  additive quotient. `SeparatingCharacter.exists_detecting` supplies
  a character into ℚ/ℤ and `SeparatingCharacter.annihilates_values`
  bounds its image. For **every** character killed by 29^n the
  hypothesis gives a finite support, local invariants summing to zero,
  the distinguished evaluation, and vanishing elsewhere. The comparison
  with ℚ₂₉/ℤ₂₉, Tate twist, integral duality, finite condition above 29,
  unramified and exceptional-place arguments are external.
  `OnePlace.zero` uses the same detecting character at all places.
  `Reciprocity.exclude` contradicts survival. This part also applies to
  either field of `sections/06e-companions.tex`, lines 162–171, once
  its own arithmetic inputs are provided.
* In `sections/06-analytic-order.tex`, lines 333–379, the good-factor
  comparison gives B ≠ 0 → C ≠ 0. Graph production from C ≠ 0
  is an arithmetic hypothesis. Artin factorization and the
  enclosures of the twists by 3, −11 and −33 feed `RationalFactor.isolate`.
  `RationalFactor.nonzero` uses just the positive lower endpoint for
  the real part, also for the second derivative bound at line 230.
  `CentralOrder.order_two` differentiates the reflection of gL near
  three. Since L vanishes there and g does not, the first derivative
  of L vanishes. The iterated derivative criterion gives exact order two.

No companion rank or dimension equality is assumed or derived. The
interval calculations, the identification of the analytic functions
and the arithmetic comparisons remain outside this deduction. The
full statement of `thm:analytic-order` retains absent coverage.

## The two mod-29 detectors

Both `thm:fano-class-29` and `thm:saturated-29` retain absent coverage.
The following auxiliary calculations isolate what can be checked
after choosing logarithms and comparison maps.

In `verification/detectors29/check29.json` at the paper root, read
zero-based (class, slot) pairs (0,0), (0,2), (1,0), (2,0), (3,0)
for each sign and prime. The file lists w before z. The matrix below
uses z then w. `Arithmetic.GraphWeights` takes these eight rows as
inputs. At 71 the correction vanishes, so the supplied tensor equations
give the negative sign. Apply the factor eight once to the unit rows
in `pencil.txt`. In particular −8(81+63) gives 8 modulo 29.

| prime | root logs (z,w) | primary lifts | minimal chart points | target logs |
| --- | --- | --- | --- | --- |
| 71 | (8,0) | (66,0) | (20,32), infinity | (3,0) |
| 971 | (28,6) | (231,528) | (216,643), (966,175) | (6,4) |

`Arithmetic.MarkedPoints` evaluates the formulas in `star.py` with
ten-bit scalar multiplication. It checks curve equations and the
order tests for the supplied generators. The z column uses the Vélu
formula at kernel abscissa −768 followed by multiplication by nine.
The w column divides coordinates by the square and cube of −21/11.
At 71 we take infinity to infinity by convention. Equal marked images
give the half-trace multiplier 30 modulo 29. The target generators
are (0,17) and (187,62). Sign, scale and generator controls distinguish
the conventions even when a nonzero determinant alone would suffice.

These are kernel evaluations of explicit formulas. The group law,
point counts, generator selection, isogeny interpretation and geometric
tensor comparisons remain external. Lean does not enumerate the fixed
lines. The independent enumeration described in the detector README
covers both cycles at 71 and only the w cycle at 971.

`Arithmetic.FrobeniusFive` computes 10044/125 ≡ 14 modulo 29 and
gives the fixed-vector, torsion and restriction arguments under the
stated comparison, exactness and corestriction hypotheses.
`PaperFacing.Saturation` uses the target minor 12. Given two linear
specializations with those values on the reductions of the specified
elements of a finite free 29-adic lattice, `Arithmetic.PairExtension`
extends the pair to a basis and splits off its span. The complement
may have positive rank. Applying this to the actual Selmer classes
still requires their construction, finite freeness and the two
specialization comparisons.

## The discrete quotient at seven

In sections/06d-leading-term.tex, lines 19–64, S is the discrete
Selmer group for D = V/T. Its subgroup B is the image of the rational
Selmer group. The integral Selmer lattice occurs as the kernel in
the description of B. The Lean variable V in `Discrete.quotient`
denotes the finite-dimensional residual Kummer space, distinct from
the rational representation called V in the paper.

* `Arithmetic.SevenQuotient` divides a representative in ℚ₇ before
  projection to ℚ₇/ℤ₇. A class killed by seven is a seventh of an
  integral numerator. Two numerators give the same class precisely
  when their residues agree. Applying this twice, `Discrete.image`
  derives divisibility and the count 49 from an additive equivalence
  B ≃ (ℚ₇/ℤ₇)².
* `PaperFacing.Discrete` takes an injective comparison from S[7] into
  the global residual classes. The conditions away from seven place
  its image in the subgroup where the Kummer injection is defined.
  The ordinary condition at seven kills the evaluation, and the
  moment vanishes on this subgroup. With the unit rows and δ = 0,
  `SelmerBasis.residual_bound` gives a kernel of dimension two.
  The injection into this kernel proves finiteness and the bound 49.
* The inclusion B[7] → S[7] is therefore bijective. For x killed by
  a power of seven, induction puts 7x in B. Choose b in B with
  7b = 7x. Then x − b lies in B[7], so x lies in B.
  `Arithmetic.PrimaryLift` also checks the obstruction in ℤ/49.
  Its subgroup killed by seven contains 7 but has no preimage of
  7 under multiplication by seven inside that subgroup.

`thm:sha-seven` retains absent coverage. The arithmetic realization
of S, the global and local comparisons, Kummer injection, unit data
and basis comparison remain inputs. The argument needs no analytic
order or height comparison and makes no assertion at 29.

## How the deductions fit together

The two arguments below use distinct primes and distinct Selmer
groups. The hypotheses in the displayed Lean types are part of each
result. The manuscript coverage labels have stayed unchanged.

### Seven

`SevenComparison.basis_and_quotient` takes a finite free integral
lattice T, a discrete group S and a map r from the scalar extension
of T to S. It uses one unit map, one pair of forms and one set of
index bounds (`SevenComparison.indexData`). The two injections into
the joint kernel have different domains, the reduction of T and
S[7]. No identification between their images is required for the
dimension bounds.

The detector rows at 23 and 97 and the defect estimate give the
specified basis of T. In that basis `LatticeImage.coordinates`
projects each rational coordinate modulo ℤ₇. This map is onto
(ℚ₇/ℤ₇)² and its kernel consists exactly of integral tensors.
Assuming r has that same kernel, the first isomorphism theorem
identifies its range. This supplies the equivalence used by
`Discrete.quotient`. The final statement gives the basis, rational
dimension two, 49 elements of S[7], surjectivity of r and a trivial
quotient.

The application requires the actual classes and detector evaluations,
freeness, the scalar-extension and kernel comparisons, the residual
injections, the unit and index calculations and the local conditions.
In particular saturation of the ordinary lattice T⁺ is an input to
the local argument at seven.

### Direct analytic argument at 29

1. `DetectorDepth.full` starts from the original residual test value
   3 at 71. Corestriction after restriction multiplies this class by
   four. Its restriction cannot vanish since 4·3 ≠ 0 modulo 29.
   At level n+1 the supplied coefficient injection takes the restricted
   class to 29ⁿ times the level class. Together with annihilation by
   29ⁿ⁺¹ this gives exact order 29ⁿ⁺¹. The action on the elliptic
   representation, the coefficient injections and their compatibility
   with these particular classes remain external.
2. `DirectOrder.order_two` requires a production theorem under
   automorphic nonvanishing and this order condition. It must provide
   a period P of valuation a and loss h fixed before varying n.
   `GraphProjection.inputs` spells out the remaining per-depth data
   at m = en. These include the primitive place, separation, descent,
   the boundary test and the rule for pushing out **any** coefficient
   functional, including its finite and unramified conditions.
3. `GraphProjection.graphs` chooses the functional by
   `CoefficientMap.extend`, then applies the pushout rule. The
   resulting singular coordinate is πʰP times one unit. The period
   multiple is derived here. The exceptional clearing exponent comes
   from the independent local pairing laws. A detecting character
   can now be chosen for the resulting class.
4. `AnalyticOrder.order_two` excludes a nonzero base-change value.
   The Artin product and three strict twist enclosures isolate the
   rational factor. Reflection with a nonvanishing completion factor
   and the second derivative enclosure give order exactly two at 3.

The production and pairing hypotheses still require the same
arithmetic realization. Lean does not construct the places, Hecke
modules, compatible levels and lattices, periods, graph classes,
local duality or reciprocity maps. The analytic comparison,
factorization, holomorphy, reflection and numerical bounds also need
independent justification for the paper's functions.

The direct argument uses one class. The split pair at 29 gives no
upper bound. At ℓ = 29 the quadratic transfer uses degree 58, which
is zero modulo 29. Its primitivity argument uses residual invariants
and a corrected class. It cannot use the degree-four calculation
by changing the multiplier.
