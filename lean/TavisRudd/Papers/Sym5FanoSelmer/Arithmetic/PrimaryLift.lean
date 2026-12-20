import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Lifting through a divisible subgroup

The induction in the discrete Selmer argument works elementwise.
It needs neither a uniform exponent nor exactness of the torsion functor.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.PrimaryLift

variable {S : Type*} [AddCommGroup S]

/-- If the elements killed by p lie in B, the same holds for every
element killed by a power of p, provided multiplication by p covers B. -/
theorem exhaust (p : ℕ) (B : AddSubgroup S)
    (primary : ∀ x : S, ∃ n : ℕ, (p^n) • x = 0)
    (lift : ∀ b : B, ∃ c : B, p • c = b)
    (small : AddSubgroup.torsionBy S (p : ℤ) ≤ B) :
    B = ⊤ ∧ Subsingleton (S ⧸ B) := by
  have eq : B = ⊤ := by
    apply eq_top_iff.mpr
    intro x hx
    clear hx
    obtain ⟨n, hn⟩ := primary x
    induction n generalizing x with
    | zero =>
      rw [pow_zero, one_smul] at hn
      rw [hn]
      exact B.zero_mem
    | succ n ih =>
      rw [pow_succ, mul_smul] at hn
      obtain ⟨c, hc⟩ := lift ⟨p • x, ih (x := p • x) hn⟩
      have he : p • (c : S) = p • x := congrArg Subtype.val hc
      have h : x - (c : S) ∈ B := small (AddSubgroup.torsionBy.nsmul_iff.mpr
        (by rw [smul_sub, he, sub_self]))
      simpa only [sub_add_cancel] using B.add_mem h c.property
  exact ⟨eq, by rw [eq]; exact QuotientAddGroup.subsingleton_quotient_top⟩

/-- In the cyclic group of order 49 its subgroup killed by seven
contains seven but cannot divide it by seven internally. The class of
one witnesses the failure of surjectivity on seven-torsion. -/
theorem obstruction :
    let B := AddSubgroup.torsionBy (ZMod 49) ((7 : ℕ) : ℤ)
    (7 : ZMod 49) ∈ B ∧ (1 : ZMod 49) ∉ B ∧
    (∀ y : B, (7 : ℕ) • (y : ZMod 49) ≠ 7) ∧
    (∀ x : ZMod 49, (7^2 : ℕ) • x = 0) := by
  intro B
  refine ⟨AddSubgroup.torsionBy.nsmul_iff.mpr (by decide),
    fun h => (by decide : (7 : ℕ) • (1 : ZMod 49) ≠ 0)
      (AddSubgroup.torsionBy.nsmul_iff.mp h), ?_, ?_⟩
  · intro y
    rw [AddSubgroup.torsionBy.nsmul_iff.mp y.property]
    decide
  · intro x
    rw [nsmul_eq_mul, show ((↑(7^2 : ℕ)) : ZMod 49) = 0 by decide, zero_mul]

end TavisRudd.Papers.Sym5FanoSelmer.PrimaryLift
