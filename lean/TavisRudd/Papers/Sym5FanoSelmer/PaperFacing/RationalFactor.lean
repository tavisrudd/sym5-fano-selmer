import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# Isolating the rational factor

Use the four central values over the rationals, in the order of
quadratic characters 1, 3, −11, −33. The product identity, the
base-change zero and the strict interval bounds are hypotheses.
No Dirichlet coefficient or error bound is computed here.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.RationalFactor

/-- A strictly positive lower endpoint excludes zero even when
only the real part of a complex number has been enclosed. -/
theorem nonzero {z : ℂ} {a b : ℝ} (ha : 0 < a)
    (hz : z.re ∈ Set.Ioo a b) : z ≠ 0 := by
  intro h
  have pos := ha.trans hz.1
  rw [h, Complex.zero_re] at pos
  exact lt_irrefl _ pos

/-- Let B be the base-change value and L the untwisted central value.
If B vanishes, its Artin factorization and the indicated enclosures
for the other three factors force L to vanish. -/
theorem isolate {B L t₃ t₁₁ t₃₃ : ℂ}
    (factor : B = L * t₃ * t₁₁ * t₃₃) (base : B = 0)
    (h₃ : t₃.re ∈ Set.Ioo 0.945 0.947)
    (h₁₁ : t₁₁.re ∈ Set.Ioo 5.389 5.392)
    (h₃₃ : t₃₃.re ∈ Set.Ioo 0.383 0.386) : L = 0 := by
  by_contra h
  rw [factor] at base
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h (nonzero (by norm_num) h₃))
    (nonzero (by norm_num) h₁₁)) (nonzero (by norm_num) h₃₃) base

end TavisRudd.Papers.Sym5FanoSelmer.RationalFactor
