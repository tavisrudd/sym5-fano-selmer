import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# A double zero from the symmetry of a completion

Reflection about three kills the first derivative of the completed function.
At a zero of the uncompleted function the product rule then removes the
completion factor. The analytic hypotheses, the central zero and the nonzero
second derivative are inputs. No numerical enclosure is used in this deduction.
-/

open Filter Topology

namespace TavisRudd.Papers.Sym5FanoSelmer.CentralOrder

/-- Let the complex functions L and g be analytic at 3, with g nonzero there.
Assume that gL is invariant under s ↦ 6 − s in a neighbourhood of 3.
If L vanishes at 3 and its second complex derivative there is nonzero,
the analytic order of L at 3 is exactly two. -/
theorem order_two {L g : ℂ → ℂ} (hL : AnalyticAt ℂ L 3) (hg : AnalyticAt ℂ g 3)
    (hg0 : g 3 ≠ 0)
    (heven : ∀ᶠ s in 𝓝 (3 : ℂ), g (6 - s) * L (6 - s) = g s * L s)
    (hzero : L 3 = 0) (hsecond : iteratedDeriv 2 L 3 ≠ 0) :
    analyticOrderAt L 3 = 2 := by
  have prod := hg.differentiableAt.hasDerivAt.mul hL.differentiableAt.hasDerivAt
  have reflection : HasDerivAt (fun s : ℂ ↦ 6 - s) (-1) 3 :=
    (hasDerivAt_id' (3 : ℂ)).const_sub 6
  have reflected := prod.comp_of_eq 3 reflection (by norm_num)
  have symm : (g * L) =ᶠ[𝓝 (3 : ℂ)] (g * L) ∘ (fun s ↦ 6 - s) :=
    heven.mono fun _ h ↦ h.symm
  have hfirst : deriv L 3 = 0 := by
    have eq := (reflected.congr_of_eventuallyEq symm).unique prod
    rw [mul_neg_one, CharZero.neg_eq_self_iff, hzero, mul_zero, zero_add] at eq
    exact (mul_eq_zero.mp eq).resolve_left hg0
  have order := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (n := 2) hL).mpr
    (And.intro (by
      intro k hk
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · simpa only [iteratedDeriv_zero] using hzero
      · simpa only [iteratedDeriv_one] using hfirst) hsecond)
  simpa using order

end TavisRudd.Papers.Sym5FanoSelmer.CentralOrder
