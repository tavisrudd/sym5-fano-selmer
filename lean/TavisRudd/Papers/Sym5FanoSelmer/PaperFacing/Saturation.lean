import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.PairExtension
import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.ResidualPair
import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.GraphWeights
import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.MarkedPoints
import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.FrobeniusFive
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Two independent global reductions at 29

The rows below use the target generators after transport and half-trace.
The maps realizing the rows on global reductions are hypotheses. The
result gives a direct summand and places no upper bound on the rank.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.Saturation

open IsLocalRing TensorProduct

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local notation "κ" => ResidueField ℤ_[29]

/-- The transported minor survives modulo 29. Using the untransported
root rows instead would give a different determinant. -/
theorem minor :
    (3 : ZMod 29)*4 - 0*6 = 12 ∧ (12 : ZMod 29) ≠ 0 ∧
    (8 : ZMod 29)*6 - 0*28 ≠ 12 := by
  decide

variable (S : Type) [AddCommGroup S] [Module ℤ_[29] S]

/-- Reduction of the lattice by its residue tensor. -/
abbrev Reduction := κ ⊗[ℤ_[29]] S

/-- Transport residue scalars to the field of 29 elements. -/
noncomputable abbrev residueScalars : Module (ZMod 29) (Reduction S) :=
  Module.compHom (Reduction S) (PadicInt.residueField (p := 29)).symm.toRingHom

attribute [local instance] residueScalars

variable {S}

/-- Any two specialization maps having the target rows certify
independence in the residue tensor itself. -/
theorem independent (v : Fin 2 → S)
    (f g : Reduction S →ₗ[ZMod 29] ZMod 29)
    (a : f ((1 : κ) ⊗ₜ[ℤ_[29]] v 0) = 3) (b : f ((1 : κ) ⊗ₜ[ℤ_[29]] v 1) = 0)
    (c : g ((1 : κ) ⊗ₜ[ℤ_[29]] v 0) = 6) (d : g ((1 : κ) ⊗ₜ[ℤ_[29]] v 1) = 4) :
    LinearIndependent κ (TensorProduct.mk ℤ_[29] κ S 1 ∘ v) := by
  have hi := ResidualPair.independent_of_minor (TensorProduct.mk ℤ_[29] κ S 1 ∘ v) f g
    (by
      simp only [Function.comp_apply, TensorProduct.mk_apply, a,b,c,d]
      decide)
  let e : κ ≃+* ZMod 29 := PadicInt.residueField
  exact hi.map_of_injective_injectiveₛ (R' := κ) e (AddMonoidHom.id (Reduction S))
    e.injective Function.injective_id (by
      intro a x
      change e.symm (e a) • x = a • x
      rw [e.symm_apply_apply])

/-- The two specified integral elements start a basis and their span
is a saturated direct summand. The comparison maps must evaluate the
actual reductions of these elements in the stated order. -/
theorem saturated [Module.Finite ℤ_[29] S] [Module.Free ℤ_[29] S]
    (v : Fin 2 → S) (f g : Reduction S →ₗ[ZMod 29] ZMod 29)
    (a : f ((1 : κ) ⊗ₜ[ℤ_[29]] v 0) = 3) (b : f ((1 : κ) ⊗ₜ[ℤ_[29]] v 1) = 0)
    (c : g ((1 : κ) ⊗ₜ[ℤ_[29]] v 0) = 6) (d : g ((1 : κ) ⊗ₜ[ℤ_[29]] v 1) = 4) :
    let P := Submodule.span ℤ_[29] (Set.range v)
    (∃ (J : Type) (B : Module.Basis (Fin 2 ⊕ J) ℤ_[29] S), ∀ i, B (.inl i) = v i) ∧
    (∃ π : S →ₗ[ℤ_[29]] P, ∀ y : P, π y.val = y) ∧
    ∀ (r : ℤ_[29]), r ≠ 0 → ∀ x : S, r • x ∈ P → x ∈ P := by
  obtain ⟨J,B,hB⟩ := PairExtension.extend (R := ℤ_[29]) v (independent v f g a b c d)
  exact ⟨⟨J,B,hB⟩, PairExtension.split v B hB⟩

end TavisRudd.Papers.Sym5FanoSelmer.Saturation
