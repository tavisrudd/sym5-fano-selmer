# Fano Surfaces of Cubic Threefolds and a Rank-Two Selmer Group for the Symmetric Fifth Power of an Elliptic Curve

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.24802771-blue.svg)](https://doi.org/10.5281/zenodo.24802771) · Originally published 2026-12-04 ([10.5281/zenodo.24802772](https://doi.org/10.5281/zenodo.24802772))

Tavis Rudd — December 2026.

## Read the paper

[**Open the paper (PDF) →**](https://tavisrudd.github.io/sym5-fano-selmer/sym5_fano_selmer.pdf) · [Visual guide (PDF)](https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf) · [Related papers](#related-papers)

Let `E` be the elliptic curve `y^2 = x^3 - x^2 - 77x + 289` over the
rationals (conductor 176, Cremona label 176c2). The Bloch–Kato conjecture
predicts that the rank of the Selmer group of the symmetric fifth power of
`E` equals the order of vanishing of `L(Sym^5 E, s)` at its central point, and
the Beilinson–Bloch conjecture predicts that algebraic cycles on `E^5` account
for that group. Can one write down cycles that span the whole Selmer group,
and prove that nothing else is there, when its rank is greater than one?

## Visual companion

[**Can two cycles fill the whole lattice?**](https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf) · Eight plates

On the cover each point is a possible relation between two cycles
modulo seven. Follow the three tests through the proof of an integral
basis, then see where an additional hypothesis enters the argument
for a double zero. The guide uses the paper’s certified computations
as inputs.

[![Cover. On the grid of coefficient pairs modulo seven, the three sets missed at 23, 97 and 653 meet only at the origin.](visual_proof/pages/page-1.png)](https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf)

<p>
<a id="proof-thumbnails" name="proof-thumbnails"></a><a name="user-content-proof-thumbnails"></a>
<a href="https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf#page=2"><img src="visual_proof/pages/page-2.png" width="110" alt="Go to proof plate 1"></a>
<a href="https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf#page=3"><img src="visual_proof/pages/page-3.png" width="110" alt="Go to proof plate 2"></a>
<a href="https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf#page=4"><img src="visual_proof/pages/page-4.png" width="110" alt="Go to proof plate 3"></a>
<a href="https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf#page=5"><img src="visual_proof/pages/page-5.png" width="110" alt="Go to proof plate 4"></a>
<a href="https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf#page=6"><img src="visual_proof/pages/page-6.png" width="110" alt="Go to proof plate 5"></a>
<a href="https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf#page=7"><img src="visual_proof/pages/page-7.png" width="110" alt="Go to proof plate 6"></a>
<a href="https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf#page=8"><img src="visual_proof/pages/page-8.png" width="110" alt="Go to proof plate 7"></a>
<a href="https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf#page=9"><img src="visual_proof/pages/page-9.png" width="110" alt="Go to proof plate 8"></a>
</p>

<details>
<summary><strong>Show or hide all 8 plates</strong></summary>

<a id="proof-plate-1" name="proof-plate-1"></a><a name="user-content-proof-plate-1"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 1. Five marked edges give five elliptic coordinates. Swapping two degree-one factors cancels the permutation sign.](visual_proof/pages/page-2.png)](https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf#page=2)

<a id="proof-plate-2" name="proof-plate-2"></a><a name="user-content-proof-plate-2"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 2. Two Frobenius graphs leave the fifth coordinate. The three measured rows vanish on the axes and diagonal of the coefficient plane.](visual_proof/pages/page-3.png)](https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf#page=3)

<a id="proof-plate-3" name="proof-plate-3"></a><a name="user-content-proof-plate-3"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 3. Eight line embeddings each extend six ways. Two independent tests on four unit classes leave a plane.](visual_proof/pages/page-4.png)](https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf#page=4)

<a id="proof-plate-4" name="proof-plate-4"></a><a name="user-content-proof-plate-4"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 4. The certified interval about one is narrower than the denominator bound allows for any other rational. The two rank bounds meet.](visual_proof/pages/page-5.png)](https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf#page=5)

<a id="proof-plate-5" name="proof-plate-5"></a><a name="user-content-proof-plate-5"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 5. At 71 the extra tensor vanishes modulo 29. Restriction preserves the nonzero class, forcing a central zero under hypothesis (P).](visual_proof/pages/page-6.png)](https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf#page=6)

<a id="proof-plate-6" name="proof-plate-6"></a><a name="user-content-proof-plate-6"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 6. Under (D), pulling the odd test back to the even graph leaves one component. The Frobenius sizes permit only the inertia step from one to p squared.](visual_proof/pages/page-7.png)](https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf#page=7)

<a id="proof-plate-7" name="proof-plate-7"></a><a name="user-content-proof-plate-7"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 7. Under (D), cancelling the extra precision leaves a positive exponent in one local pairing. All other terms vanish, contrary to reciprocity.](visual_proof/pages/page-8.png)](https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf#page=8)

<a id="proof-plate-8" name="proof-plate-8"></a><a name="user-content-proof-plate-8"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 8. Three strictly positive twist intervals isolate the rational zero under (P) or (D). Symmetry and the derivative give order two.](visual_proof/pages/page-9.png)](https://tavisrudd.github.io/sym5-fano-selmer/visual_proof/selmer_visual_proof.pdf#page=9)

</details>

## Main results

Put `T = Sym^5 T_7(E)(-2)`, the twisted symmetric fifth power of the
seven-adic Tate module of `E`.

1. **Selmer basis.** The Fano surfaces of lines on two cubic threefolds with
   icosahedral symmetry, whose intermediate Jacobians are isogenous to `E^5`,
   give two homologically trivial cycles `A` and `B` of codimension three on
   `E^5`, defined over the rationals. Their seven-adic Abel–Jacobi classes form
   a basis over the seven-adic integers of the integral Bloch–Kato Selmer
   lattice of `T`. In particular the Bloch–Kato Selmer group of
   `T ⊗ Q_7` has dimension two.
2. **Analytic order.** `L(Sym^5 E, s)` is entire, its completed form is
   invariant under `s ↦ 6 - s`, and `40.146611 < L''(Sym^5 E, 3) < 40.146971`.
   The order at `s = 3` is zero or two. Under either set of hypotheses
   (P) or (D) in the paper it is exactly two.
3. **Independence modulo algebraic equivalence.** No nontrivial rational
   combination of `A` and `B` is algebraically equivalent to zero, over the
   algebraic closure of the rationals or over the complex numbers.
4. **Discrete Selmer group.** With the local conditions on `V/T` defined by
   image from `V = T ⊗ Q_7`, the seven-primary Bloch–Kato
   Shafarevich–Tate group vanishes. In the integral bases specified in the
   paper, the leading-term conjecture predicts a rational factor that is a
   seven-adic unit. The exact ratio of the quadratic Taylor coefficient to
   the normalized height determinant remains open.

Both main theorems are computer-assisted. The argument uses no Riemann hypothesis.

## How the proof works

The two inequalities for the Selmer rank are proved by different means.

**Lower bound.** At a prime `p` of good reduction, intersect the reduction of a
cycle on `E^5` with the graph of Frobenius on the first two factors and on
the next two, and push the result to the fifth factor. The seven-primary part
of the resulting point of `E(F_p)` is a linear functional of the Abel–Jacobi
class. It is not computed by intersecting directly. The class of the diagonal
of the Fano surface, cut down by an idempotent of the group algebra of `A_5`,
is fixed by the representation theory of `A_5`; pulling it back along the
graphs of the twisted Frobenius maps turns cup products into sums over the
lines fixed by those maps. The values of the functional on `(A, B)` at
`p = 23, 97, 653` are `(0,1)`, `(3,0)`, `(5,2)` modulo seven, and every two of
these rows are independent.

**Upper bound.** Because `5 = 7 - 2`, the residual representation `T/7T` is
the kernel of a moment map on a representation induced from a character of
the stabilizer of a line in `E[7]`. Shapiro's lemma and Kummer theory place
the reduction of the Selmer lattice in one eigenspace of `M^×/M^×7` for a
field `M` of absolute degree 48 and degree six over the octic field `K`.
The image has valuations divisible by seven at every finite place.
In this restricted eigenspace the units give four directions. The
quotient is the corresponding eigenspace of the seven-torsion of the
class group. The local condition at seven and the vanishing of the moment give two
independent equations on the units. The class-group eigenspace vanishes: a
relative class-number formula expresses a normalized `|L_K(1, ψ)|^2`, for a
Hecke character `ψ` of `K` of order six, as a rational number with
denominator at most 22,776,299, and a certified enclosure of the `L`-value
forces that rational to equal one.

**Analytic order.** The first Fano cycle gives a nonzero 29-adic class
detected at 71. It remains nonzero after adjoining the square roots of
3 and −11. We give two conditional arguments for central vanishing over
this field. Route (P) verifies admissibility at 29 and assumes Peng's
fixed-prime theorem, including its cohomological comparison. Route (D)
assumes the specified unitary classification, theta and period results,
local compatibility and geometric inputs. A nonzero central value would
give a Shimura diagonal pairing nontrivially with this class at one prime
and trivially everywhere else. Pulling an incidence class back along
the diagonal reduces the local test to one intersection number on
the rank-six variety. Global reciprocity rules out such a pairing.
On either route three nonzero twist values locate the zero on the rational
factor. Its sign and second derivative then give order two.
The seven-adic Selmer basis is independent of both assumptions.

## Related papers

**Frobenius ratios and geometric classes.** The local construction in Section 6.6
chooses Frobenius eigenvalues while controlling their ratios.
[Forced Frobenius Ratios in Conjugate-Orthogonal Weil Representations](https://github.com/tavisrudd/frobenius-avoidance)
treats the general obstruction to those choices. We give the calculation
needed here directly. The same ambient product of elliptic curves also
appears in [The Integral Hodge Conjecture in Codimension at Most Four for Products of Elliptic Curves](https://github.com/tavisrudd/elliptic-integral-hodge).
That paper concerns geometric cohomology. The cycles here have zero
geometric class, and we distinguish them by their Abel–Jacobi classes.

**How far do the two cycles travel?**
[Selmer Rank in a Symmetric Fifth-Power Family](https://github.com/tavisrudd/sym5-fano-family)
uses the two graph tests at 23 and 97 to prove a rank lower bound of
two for a density-one set of rational parameters. The upper bound and
the integral basis in this paper concern 176c2.

**What happens over larger fields?** The nonzero test at 23 also
starts [a tower of Fano cycles along 3-isogenies](https://github.com/tavisrudd/sym5-griffiths-tower).
[All-Depth Griffiths Classes and Selmer Growth](https://github.com/tavisrudd/sym5-griffiths-all-depth)
studies the resulting Galois representations under its transport
hypotheses. The [density theorem](https://github.com/tavisrudd/sym5-griffiths-density)
and [finite exceptional set theorem](https://github.com/tavisrudd/sym5-griffiths-exceptional)
ask how often this construction gives infinitely many independent
classes over the algebraic closure.

**Beyond the rank.**
[Finite Height Contributions of Two Fano Cycles](https://github.com/tavisrudd/sym5-fano-heights)
uses the same cycles. Its enclosure of their height determinant depends
on identifying the integral source and the mixed and diagonal arithmetic
frames. Comparing that enclosure with the independently computed second
derivative leaves the exact ratio open. Interpreting the quadratic Taylor
coefficient as the leading term uses (P) or (D) here.
[A Second Leading-Term Comparison](https://github.com/tavisrudd/sym5-fano-second-fibre)
carries out the comparison at a different fibre under its own local
and height assumptions.

## Proof and evidence boundary

The constructions, the graph functional and its evaluation by fixed lines, the
local conditions, the Kummer description and the class-number identity are
proved in the text, with classical results imported by citation. The theorems
also rest on exact computations (fixed-line sums, units and their residues,
an index bound by lattice enumeration) and on rigorous ball-arithmetic bounds
(the octic Hecke `L`-value, three twist values and the central derivative). Section 7 of the
manuscript says, for every computation, whether it produces a result or
verifies a witness, what is exact and what is a rigorous bound. It also
describes four controls that reach the decisive numbers by a second route: a
third independence row, a comparison of the cycles with the descent, an
evaluation of the Hecke value by a separate program (not rigorous), and a
direct intersection without cohomology in an analogous setting. No result is
formalized in a proof assistant.

## Verification

From `verification/`, with SageMath 10.9 (PARI/GP 2.17.3), check the
manifest and replay any single-output program against its archived result:

```sh
sha256sum -c SHA256SUMS
set -o pipefail
sage -python reciprocal_pair.py | cmp - reciprocal_pair.json
sage -python central_derivative.py | cmp - central_derivative.json
```

The [verification guide](verification/README.md) lists every program with
the statement it supports, its kind and its run time, and gives the replay
commands for the octic Hecke value (about two minutes with twenty jobs) and
for the four controls (up to about 50 minutes each).

To build the manuscript, run `make` from this directory; `make check` also
fails on LaTeX warnings. Run `make visual` to rebuild the guide in
isolation and compare the PDF and all nine page images byte for byte.
Run `make visual-update` to regenerate them after editing the
[guide source](visual_proof/selmer_visual_proof.tex).

## Files

- [Manuscript PDF](https://tavisrudd.github.io/sym5-fano-selmer/sym5_fano_selmer.pdf) and
  [LaTeX source](sym5_fano_selmer.tex), with sections in
  [`sections/`](sections/) and the bibliography in `refs.bib`.
- [`verification/`](verification/) contains the computational supplement:
  programs, compact witnesses and outputs, and the SHA-256 manifest.
- `flake.nix` and `flake.lock` specify the build environment.
- `.zenodo.json` contains the deposit metadata.

## AI assistance

This project was developed with extensive assistance from OpenAI Codex and
Anthropic Claude. Under the author's direction, the systems assisted with proof
exploration, literature research, exact computation, verification, and
manuscript drafting and revision. The author checked the resulting arguments,
computations, code, and cited sources, reviewed and edited all AI-assisted
material, and assumes responsibility for all content.

## Citation

Tavis Rudd, *Fano Surfaces of Cubic Threefolds and a Rank-Two Selmer Group for
the Symmetric Fifth Power of an Elliptic Curve*, December 2026, DOI
[10.5281/zenodo.24802771](https://doi.org/10.5281/zenodo.24802771). The repository
is `tavisrudd/sym5-fano-selmer` on GitHub.

## License

The manuscript and accompanying files are licensed under the Creative Commons
Attribution 4.0 International License (CC BY 4.0); see [LICENSE](LICENSE).
