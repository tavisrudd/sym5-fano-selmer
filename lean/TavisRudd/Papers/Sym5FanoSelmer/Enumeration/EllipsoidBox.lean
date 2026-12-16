import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Coordinate bounds from the inverse Gram matrix

The i-th column of the inverse Gram matrix represents the i-th coordinate
functional for the given quadratic form. Completing the square against
that column bounds the coordinate by the radius in the dual norm. For a
lattice point we can round the bound down. No approximation of a square
root enters the result.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.EllipsoidBox

open Matrix

variable {n : ℕ}

/-- The integral half-width of a coordinate box for a rational ellipsoid.
The real square root is taken after the rational multiplication. -/
noncomputable def radius (A : Matrix (Fin n) (Fin n) ℚ) (R : ℚ) (i : Fin n) : ℤ :=
  ⌊Real.sqrt ((R * A⁻¹ i i : ℚ) : ℝ)⌋

/-- The squared coordinate of any vector in the ellipsoid is at most
the corresponding diagonal entry of the inverse times the level. -/
theorem coordinate_sq (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.PosDef)
    (R : ℚ) (y : Fin n → ℚ) (hy : y ⬝ᵥ (A *ᵥ y) ≤ R) (i : Fin n) :
    (y i)^2 ≤ R * A⁻¹ i i := by
  let x := A⁻¹ *ᵥ Pi.single i (1 : ℚ)
  let d := A⁻¹ i i
  have hd : 0 < d := hA.inv.diag_pos
  have hx : A *ᵥ x = Pi.single i 1 := by
    unfold x
    rw [mulVec_mulVec, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA.isUnit), one_mulVec]
  have h1 : y ⬝ᵥ (A *ᵥ x) = y i := by rw [hx, dotProduct_single_one]
  have h2 : x ⬝ᵥ (A *ᵥ y) = y i := by
    have ht : Aᵀ = A := isHermitian_iff_isSymm.mp hA.isHermitian
    simpa only [ht, h1] using dotProduct_transpose_mulVec A x y
  have h3 : x ⬝ᵥ (A *ᵥ x) = d := by
    rw [hx, dotProduct_single_one]
    unfold x
    rw [mulVec_single_one]
    rfl
  have h := hA.posSemidef.dotProduct_mulVec_nonneg (d • y - y i • x)
  simp only [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, h1, h2, h3] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hy hd.le)
  apply (mul_le_mul_iff_right₀ hd).mp
  linear_combination h

/-- Every integer point of the closed ellipsoid belongs to its integral box. -/
theorem mem_box (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.PosDef)
    (R : ℚ) (z : Fin n → ℤ)
    (hz : (fun j => (z j : ℚ)) ⬝ᵥ (A *ᵥ fun j => (z j : ℚ)) ≤ R) (i : Fin n) :
    |z i| ≤ radius A R i := by
  have hsq := coordinate_sq A hA R (fun j => (z j : ℚ)) hz i
  have hr : (z i : ℝ)^2 ≤ ((R * A⁻¹ i i : ℚ) : ℝ) := by exact_mod_cast hsq
  exact Int.le_floor.mpr (by simpa only [Int.cast_abs] using Real.abs_le_sqrt hr)

end TavisRudd.Papers.Sym5FanoSelmer.EllipsoidBox
