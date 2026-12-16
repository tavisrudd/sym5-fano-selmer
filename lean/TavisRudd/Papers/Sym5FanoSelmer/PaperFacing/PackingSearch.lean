import Mathlib.LinearAlgebra.Matrix.PosDef
import TavisRudd.Papers.Sym5FanoSelmer.PaperFacing.PackingEstimate
import TavisRudd.Papers.Sym5FanoSelmer.Enumeration.DirectedRounding

/-!
# From the original norm bound to the signed search

The change of integral coordinates is given as a linear equivalence.
The hypotheses specify the rounding error, the transformed form and
its triangular expansion. Every original lattice point of squared
norm at most 707 satisfies the exact rational level bound used in
the enumeration theorem. Applying that theorem also requires positive
definiteness and the rounding bounds on the triangular data.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.PackingSearch

open Matrix
open TavisRudd.Papers.Sym5FanoSelmer.DirectedRounding
open TavisRudd.Papers.Sym5FanoSelmer.PackingEstimate

/-- Transfer the norm bound to the exact triangular expansion in
dimension 48. The equivalence sends reduced coordinates to original ones.
No assumption on the sign or size of a coordinate is needed. -/
theorem reduced_bound (M : Fin 48 → Fin 48 → ℝ) (B : Fin 48 → Fin 48 → ℤ)
    (he : ∀ i j, |(B i j : ℝ) - 2^20 * M i j| ≤ 51 / 100)
    (U : (Fin 48 → ℤ) ≃ₗ[ℤ] (Fin 48 → ℤ))
    (A : Matrix (Fin 48) (Fin 48) ℚ)
    (u : Fin 48 → Fin 48 → ℚ)
    (d : Fin 48 → ℚ)
    (hform : ∀ y : Fin 48 → ℤ, (corrected B (U y) : ℚ) =
      2^20 * ((fun j => (y j : ℚ)) ⬝ᵥ (A *ᵥ fun j => (y j : ℚ))))
    (hgram : ∀ y : Fin 48 → ℤ,
      (fun j => (y j : ℚ)) ⬝ᵥ (A *ᵥ fun j => (y j : ℚ)) =
        ∑ i, d i * shifted u y i ^ 2)
    (x : Fin 48 → ℤ) (hx : value M (fun i => (x i : ℝ)) ≤ 707) :
    ∑ i, d i * shifted u (U.symm x) i ^ 2 ≤ 707 := by
  have hle : (corrected B x : ℚ) ≤ 707 * 2^20 := by
    exact_mod_cast corrected_le M B he x hx
  have h := hform (U.symm x)
  rw [U.apply_symm_apply, hgram] at h
  rw [h] at hle
  linarith only [hle]

end TavisRudd.Papers.Sym5FanoSelmer.PackingSearch
