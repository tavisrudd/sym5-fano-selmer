import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error allowance and the numerical packing bound

An entrywise perturbation of a Gram matrix increases the quadratic form
by at most the dimension times the entrywise error times the sum of
squared coordinates. This follows directly from the two-variable
inequality for twice a product. We specialize to 48 coordinates and
an error of 0.51 after scaling by the factor 2²⁰.

The final index estimate takes the packing inequality and bounds for
the determinant and volume as hypotheses. The proof checks the
direction of division and the passage to an integer bound. It does
not compute any embeddings, volumes, regulators or lattice indices.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.PackingEstimate

variable {n : ℕ}

/-- Quadratic evaluation of a real array in a specified basis. -/
noncomputable def value (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * x i * x j

/-- For an entrywise error bound ε the increase is at most n ε
times the squared Euclidean norm. Symmetry is unnecessary. -/
theorem error_le (A B : Fin n → Fin n → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (he : ∀ i j, |B i j - A i j| ≤ ε) (x : Fin n → ℝ) :
    value B x - value A x ≤ n * ε * ∑ i, x i ^ 2 := by
  have pair (i j : Fin n) :
      B i j * x i * x j - A i j * x i * x j ≤ ε / 2 * (x i ^ 2 + x j ^ 2) := by
    calc
      _ = (B i j - A i j) * (x i * x j) := by ring
      _ ≤ |(B i j - A i j) * (x i * x j)| := le_abs_self _
      _ ≤ ε * (|x i| * |x j|) := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (he i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ ε * ((x i ^ 2 + x j ^ 2) / 2) := by
        apply mul_le_mul_of_nonneg_left _ hε
        nlinarith only [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      _ = _ := by ring
  unfold value
  calc
    _ = ∑ i, ∑ j, (B i j * x i * x j - A i j * x i * x j) := by
      simp only [Finset.sum_sub_distrib]
    _ ≤ ∑ i, ∑ j, ε / 2 * (x i ^ 2 + x j ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pair i j
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Interchanging the two arrays gives a bound on the absolute error.
The same allowance works for either sign of each entry error. -/
theorem absolute_error (A B : Fin n → Fin n → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (he : ∀ i j, |B i j - A i j| ≤ ε) (x : Fin n → ℝ) :
    |value B x - value A x| ≤ n * ε * ∑ i, x i ^ 2 := by
  refine abs_le.mpr ⟨?_, error_le A B ε hε he x⟩
  have h := error_le B A ε hε (fun i j => by rw [abs_sub_comm]; exact he i j) x
  rw [← neg_le_neg_iff, neg_sub, neg_neg]
  exact h

/-- The integral form obtained by subtracting 25 on the diagonal of
the rounded scaled array. -/
def corrected (B : Fin 48 → Fin 48 → ℤ) (x : Fin 48 → ℤ) : ℤ :=
  (∑ i, ∑ j, B i j * x i * x j) - 25 * ∑ i, x i ^ 2

/-- The correction absorbs all rounding error at once. In particular
every point below the original level 707 satisfies the integral bound. -/
theorem corrected_le (M : Fin 48 → Fin 48 → ℝ) (B : Fin 48 → Fin 48 → ℤ)
    (he : ∀ i j, |(B i j : ℝ) - 2^20 * M i j| ≤ 51 / 100)
    (x : Fin 48 → ℤ) (hx : value M (fun i => (x i : ℝ)) ≤ 707) :
    corrected B x ≤ 707 * 2^20 := by
  have h := error_le (fun i j => 2^20 * M i j) (fun i j => (B i j : ℝ))
    (51 / 100) (by norm_num) he (fun i => (x i : ℝ))
  have scale : value (fun i j => 2^20 * M i j) (fun i => (x i : ℝ)) =
      2^20 * value M (fun i => (x i : ℝ)) := by
    simp only [value, Finset.mul_sum, mul_assoc]
  rw [scale] at h
  have hn : 0 ≤ ∑ i, (x i : ℝ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hr : (corrected B x : ℝ) ≤ 707 * 2^20 := by
    unfold corrected
    push_cast
    unfold value at h hx
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h, hx, hn]
  exact_mod_cast hr

/-- A conservative upper endpoint for the squared determinant and
the rational lower bound for volume suffice to round the packing
inequality down to the prescribed index bound. Here D is the squared
absolute determinant of the logarithm matrix, vol is the volume of
the symmetric body and d is the index of the larger subgroup. -/
theorem index_bound (d : ℕ) (D vol : ℝ) (hD : D ≤ 1882169407600799)
    (hv : 145541563595939920671 / (2 * 10^15) ≤ vol)
    (hpack : (d : ℝ) ≤ 2^8 * (D / 290709) / vol) :
    d ≤ 22_776_299 := by
  have hpos : 0 < vol := lt_of_lt_of_le (by norm_num) hv
  have h := (le_div_iff₀ hpos).mp hpack
  have hlow := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) d)
  have hlt : (d : ℝ) < 22_776_300 := by linarith only [hlow,h,hD]
  have hnat : d < 22_776_300 := by exact_mod_cast hlt
  omega

end TavisRudd.Papers.Sym5FanoSelmer.PackingEstimate
