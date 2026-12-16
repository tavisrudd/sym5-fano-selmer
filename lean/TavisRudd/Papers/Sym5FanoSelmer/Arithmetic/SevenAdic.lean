import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.IntegralPair
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Field.ZMod

/-!
# Reduction of a seven-adic lattice

The residue tensor of a module over the seven-adic integers carries
scalars from the field of seven elements via the inverse of the residue
field isomorphism. This identifies the scalar convention for the detector
rows with the one in the local basis criterion. Scalar transport applies to any
module. The basis criterion assumes that the module is finite free.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.SevenAdic

open IsLocalRing TensorProduct

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "κ" => ResidueField ℤ_[7]

variable (S : Type*) [AddCommGroup S] [Module ℤ_[7] S]

/-- The reduction of a seven-adic module, expressed as the residue tensor. -/
abbrev Reduction := κ ⊗[ℤ_[7]] S

/-- Scalars modulo seven act through the inverse of the isomorphism
from the residue field of the seven-adic integers. -/
noncomputable abbrev residueScalars : Module (ZMod 7) (Reduction S) :=
  Module.compHom (Reduction S) (PadicInt.residueField (p := 7)).symm.toRingHom

attribute [local instance] residueScalars

/-- The finrank of the residue tensor is independent of which of the
two isomorphic fields is used for scalars. -/
theorem finrank_reduction :
    Module.finrank κ (Reduction S) = Module.finrank (ZMod 7) (Reduction S) := by
  let e : κ ≃+* ZMod 7 := PadicInt.residueField
  have h := rank_eq_of_equiv_equiv (R := κ) (R' := ZMod 7)
    e (AddEquiv.refl (Reduction S)) e.bijective (by
      intro a v
      change a • v = e.symm (e a) • v
      rw [e.symm_apply_apply])
  exact congrArg Cardinal.toNat h

variable {S} [Module.Finite ℤ_[7] S] [Module.Free ℤ_[7] S]

/-- In a finite free seven-adic module, if the reductions of the two
specified elements are independent over
the field of seven elements and their ambient dimension is at most
two, the elements form an ordered basis over the seven-adic integers. -/
theorem basis_of_reduction (v : Fin 2 → S)
    (hi : LinearIndependent (ZMod 7) (TensorProduct.mk ℤ_[7] κ S 1 ∘ v))
    (hd : Module.finrank (ZMod 7) (Reduction S) ≤ 2) :
    ∃ b : Module.Basis (Fin 2) ℤ_[7] S, ∀ i, b i = v i := by
  let e : κ ≃+* ZMod 7 := PadicInt.residueField
  have h := hi.map_of_injective_injectiveₛ (R' := κ) e (AddMonoidHom.id (Reduction S))
    e.injective Function.injective_id (by
      intro a x
      change e.symm (e a) • x = a • x
      rw [e.symm_apply_apply])
  refine IntegralPair.basis_of_residual_pair v (LinearMap.id (R := κ)) h ?_
  exact (finrank_reduction S).le.trans hd

end TavisRudd.Papers.Sym5FanoSelmer.SevenAdic
