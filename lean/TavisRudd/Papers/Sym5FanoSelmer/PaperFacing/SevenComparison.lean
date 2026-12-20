import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.LatticeImage
import TavisRudd.Papers.Sym5FanoSelmer.PaperFacing.Discrete

/-!
# Integral basis and discrete quotient at seven

Use one quotient map from the rationalized lattice, one pair of
unit equations and a single index estimate for both deductions.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.SevenComparison

open scoped TensorProduct
open SelmerBasis Discrete

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "F" => ZMod 7
attribute [local instance] SevenAdic.residueScalars

variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {T : Type*} [AddCommGroup T] [Module ℤ_[7] T] [Module.Finite ℤ_[7] T] [Module.Free ℤ_[7] T]
    {S : Type*} [AddCommGroup S]

/-- One index comparison bounds the defect for both residual injections.
The denominator divides a prime-to-seven index and the real enclosures
separate the numerator from every other candidate. -/
def indexData (δ : ℕ) : Prop :=
  ∃ (n d m : ℕ) (H B : ℝ), 0 < d ∧ d ≤ 22_776_299 ∧ d ∣ m ∧ ¬ 7 ∣ m ∧
    δ ≤ padicValNat 7 n ∧ H / B = (n : ℝ) / d ∧
    859331516026000 / 10^15 < H ∧ H < 859331530319000 / 10^15 ∧
    859331523172514 / 10^15 ≤ B ∧ B ≤ 859331523172515 / 10^15

/-- Given the detector and index comparisons for T and the residual
comparisons for S, the two specified elements form an integral basis
and the discrete quotient is trivial. The comparison r must have
kernel exactly the integral lattice in its scalar extension. -/
theorem basis_and_quotient {A : Type*} [AddCommGroup A]
    (v : Fin 2 → T)
    (a b : SevenAdic.Reduction T →ₗ[F] F)
    (ha : (a (reduced v 0), a (reduced v 1)) = DetectorRows.row23)
    (hb : (b (reduced v 0), b (reduced v 1)) = DetectorRows.row97)
    (u : UnitKernel.Coordinates →ₗ[F] V) (f : V →ₗ[F] (F × F))
    (hu : Function.Injective u) (hf : f.comp u = UnitKernel.rows)
    (i : SevenAdic.Reduction T →ₗ[F] LinearMap.ker f) (hi : Function.Injective i)
    (index : indexData (Module.finrank F (V ⧸ LinearMap.range u)))
    (r : (ℚ_[7] ⊗[ℤ_[7]] T) →+ S)
    (kernel : ∀ x, r x = 0 ↔ ∃ t : T, (1 : ℚ_[7]) ⊗ₜ[ℤ_[7]] t = x)
    (primary : ∀ x : S, ∃ n : ℕ, (7^n : ℕ) • x = 0)
    (comparison : killed S →+ A) (hg : Function.Injective comparison)
    (away : AddSubgroup A) (localAway : ∀ x, comparison x ∈ away)
    (ordinary : A → Prop) (localSeven : ∀ x, ordinary (comparison x))
    (kummer : away →+ V) (hk : Function.Injective kummer)
    (evaluation : ∀ a : away, ordinary a.val → (f (kummer a)).1 = 0)
    (moment : ∀ a : away, (f (kummer a)).2 = 0) :
    (∃ basis : Module.Basis (Fin 2) ℤ_[7] T, ∀ j, basis j = v j) ∧
    Module.finrank ℚ_[7] (ℚ_[7] ⊗[ℤ_[7]] T) = 2 ∧
    Nat.card (killed S) = 49 ∧ r.range = ⊤ ∧ Subsingleton (S ⧸ r.range) := by
  obtain ⟨n, d, m, H, B, hd, hbound, hdiv, hm, hδ, heq, hl, hh, bl, bu⟩ := index
  obtain ⟨⟨basis, hv⟩, rank⟩ := basis_of_detector_and_index_data v a b ha hb u f hu hf i hi
    n d m hd hbound hdiv hm hδ H B heq hl hh bl bu
  obtain ⟨e⟩ := LatticeImage.coordinates basis r kernel
  have zero := defect_eq_zero _ n d m hd hbound hdiv hm hδ H B heq hl hh bl bu
  obtain ⟨size, _, full, trivial⟩ := Discrete.quotient r.range e primary u f hu hf zero
    comparison hg away localAway ordinary localSeven kummer hk evaluation moment
  exact ⟨⟨basis, hv⟩, rank, size, full, trivial⟩

end TavisRudd.Papers.Sym5FanoSelmer.SevenComparison
