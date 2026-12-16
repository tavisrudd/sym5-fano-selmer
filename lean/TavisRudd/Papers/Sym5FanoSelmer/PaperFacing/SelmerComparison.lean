import TavisRudd.Papers.Sym5FanoSelmer.PaperFacing.SelmerBasis

/-!
# From ambient classes to the integral basis

Section 5 uses independence in the reduction of ambient cohomology.
Pulling back that independence needs only the induced linear map. We
do not need its injectivity on the whole reduction. Membership,
freeness, the dimension bound and the rational comparison remain inputs.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.SelmerComparison

open IsLocalRing TensorProduct
open TavisRudd.Papers.Sym5FanoSelmer

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "F" => ZMod 7
attribute [local instance] SevenAdic.residueScalars

variable {H D : Type*} [AddCommGroup H] [Module ℤ_[7] H]
  [AddCommGroup D] [Module ℚ_[7] D]

/-- The basis maps to the original ordered pair in the ambient module.
The dimension statement concerns the target of the comparison. -/
theorem basis_of_ambient_classes
    (S : Submodule ℤ_[7] H) [Module.Finite ℤ_[7] S] [Module.Free ℤ_[7] S]
    (c : Fin 2 → H) (hc : ∀ i, c i ∈ S)
    (hi : LinearIndependent F (SelmerBasis.reduced c))
    (hd : Module.finrank F (SevenAdic.Reduction S) ≤ 2)
    (e : (ℚ_[7] ⊗[ℤ_[7]] S) ≃ₗ[ℚ_[7]] D) :
    (∃ b : Module.Basis (Fin 2) ℤ_[7] S, ∀ i, (b i : H) = c i) ∧
      Module.finrank ℚ_[7] D = 2 := by
  let v : Fin 2 → S := fun i => ⟨c i, hc i⟩
  let f : SevenAdic.Reduction S →ₗ[F] SevenAdic.Reduction H :=
    (S.subtype.baseChange (ResidueField ℤ_[7])).toAddMonoidHom.toZModLinearMap 7
  have hm : f ∘ SelmerBasis.reduced v = SelmerBasis.reduced c := by
    funext i
    change (S.subtype.baseChange (ResidueField ℤ_[7])) (1 ⊗ₜ[ℤ_[7]] v i) =
      1 ⊗ₜ[ℤ_[7]] c i
    rw [LinearMap.baseChange_tmul]
    rfl
  have hind : LinearIndependent F (SelmerBasis.reduced v) :=
    LinearIndependent.of_comp f (by rw [hm]; exact hi)
  obtain ⟨b, hb⟩ := SevenAdic.basis_of_reduction v hind hd
  refine ⟨⟨b, fun i => ?_⟩, e.finrank_eq.symm.trans (SelmerBasis.rational_dimension b)⟩
  rw [hb i]

/-- It suffices to know the two transported evaluations in ambient
cohomology. Existence of those evaluations with these values is assumed. -/
theorem basis_of_ambient_detectors
    (S : Submodule ℤ_[7] H) [Module.Finite ℤ_[7] S] [Module.Free ℤ_[7] S]
    (c : Fin 2 → H) (hc : ∀ i, c i ∈ S)
    (a b : SevenAdic.Reduction H →ₗ[F] F)
    (ha : (a (SelmerBasis.reduced c 0), a (SelmerBasis.reduced c 1)) = DetectorRows.row23)
    (hb : (b (SelmerBasis.reduced c 0), b (SelmerBasis.reduced c 1)) = DetectorRows.row97)
    (hd : Module.finrank F (SevenAdic.Reduction S) ≤ 2)
    (e : (ℚ_[7] ⊗[ℤ_[7]] S) ≃ₗ[ℚ_[7]] D) :
    (∃ u : Module.Basis (Fin 2) ℤ_[7] S, ∀ i, (u i : H) = c i) ∧
      Module.finrank ℚ_[7] D = 2 :=
  basis_of_ambient_classes S c hc
    (SelmerBasis.independent_of_transport _ a b ha hb) hd e

end TavisRudd.Papers.Sym5FanoSelmer.SelmerComparison
