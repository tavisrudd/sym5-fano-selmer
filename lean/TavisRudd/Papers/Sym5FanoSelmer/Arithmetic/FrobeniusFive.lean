import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum

/-!
# Detecting an integral global class before rational restriction

The Frobenius trace and the comparison of the twisted symmetric power
with its three reciprocal pairs are inputs. A nonzero determinant
rules out fixed vectors. The integral detector is used before passing
to rational global cohomology.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.FrobeniusFive

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- Recurrence for the power sums of the roots of X² + 3X + 5. -/
def power : ℕ → ℤ
  | 0 => 2
  | 1 => -3
  | n+2 => -3 * power (n+1) - 5 * power n

/-- The twisted reciprocal pairs have product five and traces
s₅/25, s₃/5 and s₁. Clear the denominator 125 before reducing. -/
theorem determinant :
    power 5 = 57 ∧ power 3 = 18 ∧
    (150 - power 5) * (30 - power 3) * (6 - power 1) = 10044 ∧
    (125 : ZMod 29) ≠ 0 ∧ (10044 : ZMod 29) = 125 * 14 := by
  decide

/-- The supplied Frobenius comparison precludes a nonzero fixed vector
in the residual representation and hence any global invariant there. -/
theorem fixed_zero {V : Type*} [AddCommGroup V] [Module (ZMod 29) V]
    [FiniteDimensional (ZMod 29) V] (F : V →ₗ[ZMod 29] V)
    (compare : 125 * (LinearMap.id - F).det = 10044)
    (x : V) (hx : F x = x) : x = 0 := by
  have h : (LinearMap.id - F).det ≠ 0 := by
    intro e
    rw [e,mul_zero] at compare
    exact (by decide : (0 : ZMod 29) ≠ 10044) compare
  have inj := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr h)).injective
  apply inj
  rw [map_zero, LinearMap.equivOfIsUnitDet_apply, LinearMap.sub_apply, LinearMap.id_apply,
    hx, sub_self]

/-- A fixed subgroup with elementwise 29-power torsion vanishes when
its elements killed by 29 have a faithful comparison with fixed vectors.
The subgroup may have unbounded exponent. -/
theorem no_invariants {V D : Type*} [AddCommGroup V] [Module (ZMod 29) V]
    [FiniteDimensional (ZMod 29) V] [AddCommGroup D] (F : V →ₗ[ZMod 29] V)
    (compare : 125 * (LinearMap.id - F).det = 10044)
    (torsion : ∀ x : D, ∃ n : ℕ, (29 ^ n : ℕ) • x = 0)
    (residual : ∀ x : D, (29 : ℕ) • x = 0 → ∃ v : V, F v = v ∧ (v = 0 → x = 0)) :
    Subsingleton D := by
  have zero (x : D) : x = 0 := by
    obtain ⟨n,hn⟩ := torsion x
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      rw [pow_succ', mul_smul] at hn
      obtain ⟨v,hv,imp⟩ := residual _ hn
      exact ih (imp (fixed_zero F compare v hv))
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

/-- An element of order 29 in a group killed by 87 survives reduction
modulo 29. The inputs come from the group and chart comparisons at 71. -/
theorem survives {E : Type*} [AddCommGroup E] (exp : ∀ y : E, (87 : ℕ) • y = 0)
    (x : E) (kill : (29 : ℕ) • x = 0) (ne : x ≠ 0) :
    addOrderOf x = 29 ∧ ∀ y : E, (29 : ℕ) • y ≠ x := by
  refine ⟨addOrderOf_eq_prime kill ne, ?_⟩
  intro y hy
  have three : (3 : ℕ) • x = 0 := by rw [← hy, ← mul_smul]; exact exp y
  have h : (30 : ℕ) • x = 0 := by
    rw [show 30 = 10 * 3 by decide, mul_smul, three, smul_zero]
  rw [show 30 = 29 + 1 by decide, add_smul, kill, one_smul, zero_add] at h
  exact ne h

/-- Exactness puts the kernel of rationalization in the image of the
fixed torsion subgroup. A nonzero integral detector then survives
restriction of the rational class when corestriction acts by four. -/
theorem restricted {D H X Y : Type*} [AddCommGroup D] [AddCommGroup H]
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Y]
    (vanish : Subsingleton D) (boundary : D →+ H)
    (rat : H →+ X) (exactness : ∀ x, rat x = 0 → ∃ y, boundary y = x)
    (res : X →+ Y) (cor : Y →+ X) (degree : ∀ x, cor (res x) = (4 : ℚ) • x)
    (test : H →+ ZMod 29) (x : H) (log : test x = 3) :
    res (rat x) ≠ 0 := by
  intro h
  have e := degree (rat x)
  rw [h,map_zero] at e
  have z := (smul_eq_zero.mp e.symm).resolve_left (by norm_num : (4 : ℚ) ≠ 0)
  obtain ⟨y,hy⟩ := exactness _ z
  rw [← hy, vanish.elim y 0, map_zero, map_zero] at log
  exact (by decide : (0 : ZMod 29) ≠ 3) log

end TavisRudd.Papers.Sym5FanoSelmer.FrobeniusFive
