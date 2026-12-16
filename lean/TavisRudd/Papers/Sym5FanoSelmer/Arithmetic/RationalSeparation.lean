import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rational separation at one

For a ratio of integers with positive denominator at most D, an open
interval of radius 1/D about one contains only the value one. The
application uses rational endpoints of enclosures as exact fractions.
The existence of these enclosures and the index bound are hypotheses.
The endpoint calculations use kernel-checked rational arithmetic. The
real inequalities below propagate the supplied enclosures without
recomputing the analytic quantities.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.RationalSeparation

/-- A rational number with denominator d between 1 and D that lies
strictly within 1/D of one has numerator equal to d. Neither integrality
of the quotient nor coprimality of the two integers is required. -/
theorem eq_of_gap (n d D : ℤ) (hd : 0 < d) (hb : d ≤ D)
    (h : |(n : ℚ) / d - 1| < 1 / (D : ℚ)) : n = d := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hD : (d : ℚ) ≤ D := by exact_mod_cast hb
  have h' := h.trans_le (one_div_le_one_div_of_le hd' hD)
  rw [div_sub_one (ne_of_gt hd'), abs_div, abs_of_pos hd',
    div_lt_div_iff_of_pos_right hd'] at h'
  have h'' : |n - d| < (1 : ℤ) := by exact_mod_cast h'
  obtain ⟨hl, hu⟩ := abs_lt.mp h''
  omega

/-- Equality at the boundary can occur with unequal integers. -/
theorem boundary_example :
    |(22_776_300 : ℚ) / 22_776_299 - 1| = 1 / 22_776_299 ∧
    (22_776_300 : ℤ) ≠ 22_776_299 := by
  norm_num

/-- Exact comparison of the two enclosure ratios with the separation
threshold for denominators at most 22,776,299. -/
theorem endpoint_bounds :
    -(84 / 10^10 : ℚ) < 859331516026000 / 859331523172515 - 1 ∧
    (859331530319000 / 859331523172514 - 1 : ℚ) < 84 / 10^10 ∧
    (84 / 10^10 : ℚ) < 1 / 22_776_299 := by
  norm_num

/-- If the ratio n/d of two integers lies between the stated rational
endpoints and d is positive and at most 22,776,299, then n = d. -/
theorem index_eq_of_enclosure (n d : ℤ) (hd : 0 < d) (hb : d ≤ 22_776_299)
    (hl : (859331516026000 : ℚ) / 859331523172515 < (n : ℚ) / d)
    (hu : (n : ℚ) / d < 859331530319000 / 859331523172514) : n = d := by
  apply eq_of_gap n d 22_776_299 hd hb
  obtain ⟨h₁, h₂, h₃⟩ := endpoint_bounds
  rw [abs_lt]
  norm_num at h₁ h₂ h₃ ⊢
  constructor <;> linarith

/-- Let H be the squared absolute value of the Hecke value and let B be
the positive reference quantity. If H and B are in the given real
intervals and H/B equals the ratio of integers n and d, the denominator
bound forces n = d. The decimal endpoints are written with common
denominator 10^15. -/
theorem index_eq_of_real_bounds (n d : ℤ) (hd : 0 < d) (hb : d ≤ 22_776_299)
    (H B : ℝ) (heq : H / B = (n : ℝ) / d)
    (hl : 859331516026000 / 10^15 < H) (hu : H < 859331530319000 / 10^15)
    (bl : 859331523172514 / 10^15 ≤ B) (bu : B ≤ 859331523172515 / 10^15) :
    n = d := by
  have hB : 0 < B := by linarith
  apply index_eq_of_enclosure n d hd hb
  · have low : ((859331516026000 / 859331523172515 : ℚ) : ℝ) < (((n : ℚ) / d : ℚ) : ℝ) := by
      push_cast
      rw [← heq, lt_div_iff₀ hB]
      linarith
    exact_mod_cast low
  · have high : (((n : ℚ) / d : ℚ) : ℝ) < ((859331530319000 / 859331523172514 : ℚ) : ℝ) := by
      push_cast
      rw [← heq, div_lt_iff₀ hB]
      linarith
    exact_mod_cast high

end TavisRudd.Papers.Sym5FanoSelmer.RationalSeparation
