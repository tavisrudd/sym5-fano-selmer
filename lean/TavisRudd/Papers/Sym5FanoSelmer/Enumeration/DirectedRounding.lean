import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-sided rounding for triangular lattice enumeration

Coordinates are indexed from zero. Only indices strictly greater than
the current index enter its shift. Multiplication by a positive integer
scale and rounding the triangular coefficients changes the scaled shift
by at most half the sum of the remaining box radii. Subtracting an
integer allowance for that error before squaring gives a lower bound
on the corresponding scaled summand. Summing those lower bounds on
any final segment gives a safe test for pruning, including equality.

All comparisons are over the rationals or the integers. The result is
uniform in the dimension. The choice of the form, box and rounding data
for a particular lattice is separate.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.DirectedRounding

variable {n : ℕ}

/-- The exact triangular coordinate in the diagonal expansion of the form. -/
def shifted (u : Fin n → Fin n → ℚ) (y : Fin n → ℤ) (i : Fin n) : ℚ :=
  y i + ∑ j ∈ Finset.Ioi i, u i j * y j

/-- The truncated absolute coordinate after rounding and subtracting
the allowance for all later coordinates. -/
def excess (S : ℤ) (s : Fin n → Fin n → ℤ) (δ y : Fin n → ℤ) (i : Fin n) : ℤ :=
  max 0 (|S * y i + ∑ j ∈ Finset.Ioi i, s i j * y j| - δ i)

/-- The nonnegative integer charged at a node when the diagonal weights
are rounded down to positive integers. -/
def charge (S : ℤ) (s : Fin n → Fin n → ℤ) (δ w y : Fin n → ℤ) (i : Fin n) : ℤ :=
  w i * excess S s δ y i ^ 2

/-- Rounding each triangular coefficient within one half leaves an
error bounded by the prescribed allowance on the integer box. -/
theorem excess_le (S : ℤ) (u : Fin n → Fin n → ℚ) (s : Fin n → Fin n → ℤ)
    (δ L y : Fin n → ℤ) (i : Fin n) (hS : 1 ≤ S)
    (hs : ∀ j, i < j → |(s i j : ℚ) - S * u i j| ≤ 1 / 2)
    (hδ : (1 / 2 : ℚ) * ∑ j ∈ Finset.Ioi i, (L j : ℚ) ≤ δ i)
    (hy : ∀ j, |y j| ≤ L j) :
    (excess S s δ y i : ℚ) ≤ S * |shifted u y i| := by
  have hS' : (0 : ℚ) ≤ S := by exact_mod_cast (show 0 ≤ S by omega)
  have herr : |∑ j ∈ Finset.Ioi i, ((s i j : ℚ) - S * u i j) * y j| ≤ δ i := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ hδ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [abs_mul]
    exact mul_le_mul (hs j (Finset.mem_Ioi.mp hj)) (by exact_mod_cast hy j)
      (abs_nonneg _) (by norm_num)
  have heq :
      (S : ℚ) * y i + ∑ j ∈ Finset.Ioi i, (s i j : ℚ) * y j =
        S * shifted u y i + ∑ j ∈ Finset.Ioi i, ((s i j : ℚ) - S * u i j) * y j := by
    simp only [shifted, mul_add, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc]
    ring
  unfold excess
  push_cast
  apply max_le (mul_nonneg hS' (abs_nonneg _))
  rw [heq, sub_le_iff_le_add]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg hS']
  exact add_le_add le_rfl herr

/-- The integer summand is bounded by the corresponding scaled rational
summand. The bound allows the true triangular coordinate to vanish. -/
theorem charge_le (S V : ℤ) (u : Fin n → Fin n → ℚ) (s : Fin n → Fin n → ℤ)
    (d : Fin n → ℚ) (δ L w y : Fin n → ℤ) (i : Fin n) (hS : 1 ≤ S)
    (hs : ∀ j, i < j → |(s i j : ℚ) - S * u i j| ≤ 1 / 2)
    (hδ : (1 / 2 : ℚ) * ∑ j ∈ Finset.Ioi i, (L j : ℚ) ≤ δ i)
    (hw : 0 < w i ∧ (w i : ℚ) ≤ V * d i) (hy : ∀ j, |y j| ≤ L j) :
    (charge S s δ w y i : ℚ) ≤ V * (S : ℚ)^2 * (d i * shifted u y i ^ 2) := by
  have he := excess_le S u s δ L y i hS hs hδ hy
  have he0 : (0 : ℚ) ≤ excess S s δ y i := by
    exact_mod_cast (show 0 ≤ excess S s δ y i from le_max_left _ _)
  have hw0 : (0 : ℚ) ≤ w i := by exact_mod_cast hw.1.le
  unfold charge
  push_cast
  calc
    _ ≤ (V * d i) * ((S : ℚ) * |shifted u y i|)^2 :=
      mul_le_mul hw.2 (pow_le_pow_left₀ he0 he 2) (sq_nonneg _) (hw0.trans hw.2)
    _ = _ := by rw [mul_pow, sq_abs]; ring

/-- Every integer point of the box below the quadratic bound satisfies
all descending pruning inequalities. -/
theorem suffix_bound (S V : ℤ) (R : ℚ)
    (u : Fin n → Fin n → ℚ) (s : Fin n → Fin n → ℤ)
    (d : Fin n → ℚ) (δ L w y : Fin n → ℤ) (hS : 1 ≤ S) (hV : 1 ≤ V)
    (hs : ∀ i j, i < j → |(s i j : ℚ) - S * u i j| ≤ 1 / 2)
    (hδ : ∀ i, (1 / 2 : ℚ) * ∑ j ∈ Finset.Ioi i, (L j : ℚ) ≤ δ i)
    (hw : ∀ i, 0 < w i ∧ (w i : ℚ) ≤ V * d i) (hy : ∀ j, |y j| ≤ L j)
    (hQ : ∑ i, d i * shifted u y i ^ 2 ≤ R) (i : Fin n) :
    (charge S s δ w y i : ℚ) ≤ R * V * (S : ℚ)^2 -
      ∑ j ∈ Finset.Ioi i, (charge S s δ w y j : ℚ) := by
  have hV' : (0 : ℚ) ≤ V := by exact_mod_cast (show 0 ≤ V by omega)
  rw [le_sub_iff_add_le, ← Finset.sum_insert (f := fun j => (charge S s δ w y j : ℚ))
    (by simp : i ∉ Finset.Ioi i)]
  calc
    _ ≤ ∑ j, (charge S s δ w y j : ℚ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => ?_
      exact_mod_cast (show 0 ≤ charge S s δ w y j from mul_nonneg (hw j).1.le (sq_nonneg _))
    _ ≤ ∑ j, V * (S : ℚ)^2 * (d j * shifted u y j ^ 2) :=
      Finset.sum_le_sum fun j _ => charge_le S V u s d δ L w y j hS (hs j) (hδ j) (hw j) hy
    _ ≤ (V : ℚ) * (S : ℚ)^2 * R := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hQ (mul_nonneg hV' (sq_nonneg _))
    _ = _ := by ring

end TavisRudd.Papers.Sym5FanoSelmer.DirectedRounding
