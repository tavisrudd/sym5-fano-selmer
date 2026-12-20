import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Separation on a possibly torsion quotient

The operator comparison needed upstairs is precisely that Z³ and Z have the
same kernel. A rational decomposition into field factors suffices when the
lattice embeds equivariantly. No flatness of the quotient is required.
-/

open scoped Pointwise

namespace TavisRudd.Papers.Sym5FanoSelmer.TorsionQuotient

variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]

/-- An injective family of scalar coordinates detects the kernel of Z already
at the first power. Constructing such coordinates for the lattice is external. -/
theorem kernel_of_coordinates {ι K : Type*} [Field K] (Z : R)
    (e : U →+ (ι → K)) (he : Function.Injective e) (z : ι → K)
    (hz : ∀ u i, e (Z • u) i = z i * e u i)
    (u : U) (h : Z • Z • Z • u = 0) : Z • u = 0 := by
  apply he
  funext i
  have h' := congrArg (fun v => e v i) h
  change e (Z • Z • Z • u) i = e 0 i at h'
  simp only [hz, map_zero, Pi.zero_apply, mul_eq_zero] at h' ⊢
  tauto

/-- On U/xU every element of the image of Z killed by Z is zero. -/
theorem separate (x Z : R) (hx : Z * x = 0)
    (hk : ∀ u : U, Z • Z • Z • u = 0 → Z • u = 0)
    (v : U ⧸ (x • (⊤ : Submodule R U))) (h : Z • Z • v = 0) :
    Z • v = 0 := by
  let N := x • (⊤ : Submodule R U)
  obtain ⟨u, rfl⟩ := N.mkQ_surjective v
  rw [← map_smul, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨w, _, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ x
    (⊤ : Submodule R U)).mp h
  have hu : Z • Z • Z • u = 0 := by rw [← hw, ← mul_smul, hx, zero_smul]
  rw [← map_smul, hk u hu, map_zero]

/-- A fixed annihilator of J converts death modulo J + ZC into a boundary
test. J here denotes the image submodule JC. The numerical loss estimate
is the supplied boundary implication for powers of the uniformizer. -/
theorem loss {C : Type*} [AddCommGroup C] [Module R C]
    (Z s p : R) (J : Submodule R C) (d : C)
    (hsep : ∀ v : C, Z • Z • v = 0 → Z • v = 0)
    (hd : Z • d = 0) (hs : ∀ j ∈ J, s • j = 0)
    (m a h₀ : ℕ) (test : ∀ k : ℕ, p ^ k • s • d = 0 → m ≤ k + h₀ + a)
    (k : ℕ) (dead : p ^ k • d ∈ J ⊔ Z • (⊤ : Submodule R C)) :
    m ≤ k + h₀ + a := by
  obtain ⟨j, hj, w, hw, eq⟩ := Submodule.mem_sup.mp dead
  obtain ⟨v, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ Z
    (⊤ : Submodule R C)).mp hw
  have key : p ^ k • s • d = Z • s • v := by
    rw [smul_comm, ← eq, smul_add, hs j hj, zero_add, smul_comm s Z]
  apply test
  rw [key]
  apply hsep
  rw [← key, smul_comm Z, smul_comm Z, hd, smul_zero, smul_zero]

/-- Multiplication by two modulo four is a square-zero block with nonzero
image in its kernel. Thus separation cannot follow from commutativity alone. -/
theorem nilpotent_obstruction :
    ∃ v : ZMod 4, (2 : ZMod 4) • (2 : ZMod 4) • v = 0 ∧ (2 : ZMod 4) • v ≠ 0 := by
  exact ⟨1, by decide, by decide⟩

end TavisRudd.Papers.Sym5FanoSelmer.TorsionQuotient
