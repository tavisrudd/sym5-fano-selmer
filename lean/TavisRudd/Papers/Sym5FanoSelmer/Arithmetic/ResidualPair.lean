import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Detecting a pair of classes by linear forms

Two scalar-valued linear forms on a vector space over a field give a
two-row matrix on an ordered pair of vectors. A nonzero determinant
certifies independence even when the ambient space has infinite dimension.
The evaluations of the linear forms are hypotheses.
Kernel reduction checks the stated minors and the simultaneous vanishing
test on all 49 replacements of the two distinguished entries modulo seven.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.ResidualPair

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If the two rows of evaluations on an ordered pair have nonzero
determinant, the pair is linearly independent over the ground field. -/
theorem independent_of_minor (v : Fin 2 → V) (f g : V →ₗ[K] K)
    (h : f (v 0) * g (v 1) - f (v 1) * g (v 0) ≠ 0) :
    LinearIndependent K v := by
  rw [linearIndependent_fin2]
  constructor
  · intro hv
    exact h (by simp [hv])
  · intro a ha
    apply h
    rw [← ha, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring

/-- Changing either logarithm generator rescales a row by a nonzero
scalar. Such changes preserve the nonvanishing test. -/
theorem rescale_minor_iff (a b c d s t : K) (hs : s ≠ 0) (ht : t ≠ 0) :
    (s * a) * (t * d) - (s * b) * (t * c) ≠ 0 ↔ a * d - b * c ≠ 0 := by
  rw [show (s * a) * (t * d) - (s * b) * (t * c) = s * t * (a * d - b * c) by ring]
  simp [hs, ht]

/-- Mixing the columns by an invertible two-by-two matrix preserves
the test. The matrix has rows (p,q) and (r,s), acting on the right. -/
theorem change_columns_iff (a b c d p q r s : K) (h : p * s - q * r ≠ 0) :
    (a*p + b*r) * (c*q + d*s) - (a*q + b*s) * (c*p + d*r) ≠ 0 ↔
      a*d - b*c ≠ 0 := by
  rw [show (a*p + b*r) * (c*q + d*s) - (a*q + b*s) * (c*p + d*r) =
    (a*d - b*c) * (p*s - q*r) by ring]
  simp [h]

/-- Proportional rows always give determinant zero. -/
theorem proportional_minor (a b t : K) : a * (t * b) - b * (t * a) = 0 := by
  ring

/-- Determinants for the pairs of primes (23,97), (23,653) and
(97,653), in that order, from the displayed evaluation rows. -/
theorem three_minors :
    (0 * 0 - 1 * 3 : ZMod 7) = 4 ∧
    (0 * 2 - 1 * 5 : ZMod 7) = 2 ∧
    (3 * 2 - 0 * 5 : ZMod 7) = 6 := by
  decide

/-- If the first entry at 23 and the second entry at 97 are
unspecified, all three minors vanish precisely for the values 6 and 4.
The row at 653 stays fixed at (5,2). -/
theorem simultaneous_vanishing (a b : ZMod 7) :
    (a*b - 1*3 = 0 ∧ a*2 - 1*5 = 0 ∧ 3*2 - b*5 = 0) ↔ a = 6 ∧ b = 4 := by
  revert a b
  decide

/-- Determinants for the evaluation pairs at (167,223) and (149,419).
For the latter the second entry at 419 can take any value. -/
theorem family_minors (x : ZMod 7) :
    (4 * 5 - 3 * 0 : ZMod 7) = 6 ∧ 0 * x - 5 * 1 = 2 := by
  rw [zero_mul]
  decide

/-- The rows at 23 and 97 suffice for independence modulo seven.
The hypotheses give the ordered evaluations on the same pair. -/
theorem independent_of_two_rows {W : Type*} [AddCommGroup W] [Module (ZMod 7) W]
    (v : Fin 2 → W) (f g : W →ₗ[ZMod 7] ZMod 7)
    (hf : (f (v 0), f (v 1)) = (0, 1)) (hg : (g (v 0), g (v 1)) = (3, 0)) :
    LinearIndependent (ZMod 7) v := by
  obtain ⟨h₀, h₁⟩ := Prod.mk.inj hf
  obtain ⟨h₂, h₃⟩ := Prod.mk.inj hg
  refine independent_of_minor (K := ZMod 7) v f g ?_
  rw [h₀, h₁, h₂, h₃, three_minors.1]
  decide

end TavisRudd.Papers.Sym5FanoSelmer.ResidualPair
