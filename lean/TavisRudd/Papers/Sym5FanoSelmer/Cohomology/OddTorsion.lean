import TavisRudd.Papers.Sym5FanoSelmer.Cohomology.Restriction
import Mathlib.Algebra.Ring.Parity

/-!
# Detecting cohomology before inverting 29

A scalar acting by negation eliminates fixed vectors at every finite
level. The first cohomology restriction uses normality, independently
of whether the subgroup index is invertible on the coefficients.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.OddTorsion

open CategoryTheory

universe u

/-- A vector killed by an odd integer and fixed by negation is zero.
In particular this applies separately to every vector of a 29-primary
torsion group, even without a uniform annihilator. -/
theorem zero {A : Type*} [AddCommGroup A] {x : A} {m : ℕ}
    (odd : Odd m) (kill : m • x = 0) (fixed : -x = x) : x = 0 := by
  obtain ⟨b, rfl⟩ := odd.exists_bit1
  have two : (2 : ℕ) • x = 0 := by
    rw [two_nsmul]
    exact (congrArg (fun y => y + x) fixed.symm).trans (neg_add_cancel x)
  rw [mul_comm 2, add_smul, mul_smul, two, smul_zero, one_smul, zero_add] at kill
  exact kill

/-- For a module killed by 29^n, a normal subgroup containing an
element acting as negation detects every class in H¹. The scalar
action and the annihilator on the module are hypotheses. -/
theorem injective {k G : Type u} [CommRing k] [Group G] {A : Rep.{u} k G}
    (H : Subgroup G) [H.Normal] (n : ℕ) (kill : ∀ x : A, (29 ^ n : ℕ) • x = 0)
    (minus : ∃ z ∈ H, ∀ x : A, A.ρ z x = -x) :
    Function.Injective (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1) := by
  obtain ⟨z, hz, neg⟩ := minus
  refine Restriction.injective H ?_
  intro x fixed
  exact zero ((show Odd (29 : ℕ) by decide).pow) (kill x)
    ((neg x).symm.trans (fixed z hz))

/-- Multiplication by the index 58 is zero on every module killed by
29. The restriction argument above does not divide by this index. -/
theorem index_kills {A : Type*} [AddCommGroup A] (x : A) (kill : (29 : ℕ) • x = 0) :
    (58 : ℕ) • x = 0 := by
  rw [show 58 = 2 * 29 by rfl, mul_smul, kill, smul_zero]

end TavisRudd.Papers.Sym5FanoSelmer.OddTorsion
