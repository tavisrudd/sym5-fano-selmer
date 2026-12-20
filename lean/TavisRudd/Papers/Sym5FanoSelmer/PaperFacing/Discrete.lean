import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.PrimaryLift
import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.SevenQuotient
import TavisRudd.Papers.Sym5FanoSelmer.PaperFacing.SelmerBasis
import Mathlib.FieldTheory.Finiteness

/-!
# The discrete seven-primary quotient criterion

S denotes the discrete group, B its rational image. The arithmetic
inputs are the comparison from S[7] to global residual classes, the
Kummer injection with its local consequences, the unit calculation
and the identification of B from the integral basis.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.Discrete

open SevenQuotient

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "F" => ZMod 7

/-- The subgroup of a discrete additive group annihilated by seven. -/
abbrev killed (S : Type*) [AddCommGroup S] := AddSubgroup.torsionBy S ((7 : ℕ) : ℤ)

variable {S : Type*} [AddCommGroup S]

/-- In coordinates furnished by the rational image comparison, divide
each coordinate and count its seven-torsion independently. -/
theorem image (B : AddSubgroup S) (e : B ≃+ Coordinate × Coordinate) :
    (∀ b : B, ∃ c : B, (7 : ℕ) • c = b) ∧ Nat.card (killed B) = 49 := by
  constructor
  · intro b
    obtain ⟨u, hu⟩ := divisible (e b).1
    obtain ⟨v, hv⟩ := divisible (e b).2
    refine ⟨e.symm (u,v), e.injective ?_⟩
    rw [map_nsmul, e.apply_symm_apply]
    exact Prod.ext hu hv
  · let f : killed B → killed Coordinate × killed Coordinate := fun b =>
      have h : (7 : ℕ) • e b = 0 := by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp b.property, map_zero]
      (⟨(e b).1, AddSubgroup.torsionBy.nsmul_iff.mpr (congrArg Prod.fst h)⟩,
       ⟨(e b).2, AddSubgroup.torsionBy.nsmul_iff.mpr (congrArg Prod.snd h)⟩)
    have hf : Function.Bijective f := by
      constructor
      · intro b c h
        exact Subtype.ext (e.injective (Prod.ext
          (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h)))
      · rintro ⟨u,v⟩
        have h : (7 : ℕ) • e.symm (u.val,v.val) = 0 := by
          rw [← map_nsmul, show (7 : ℕ) • (u.val,v.val) = 0 from Prod.ext
            (AddSubgroup.torsionBy.nsmul_iff.mp u.property)
            (AddSubgroup.torsionBy.nsmul_iff.mp v.property), map_zero]
        refine ⟨⟨_, AddSubgroup.torsionBy.nsmul_iff.mpr h⟩, ?_⟩
        exact Prod.ext (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (u.val,v.val))))
          (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (u.val,v.val))))
    rw [Nat.card_eq_of_bijective f hf, Nat.card_prod]
    exact congrArg₂ (· * ·) SevenQuotient.count SevenQuotient.count

/-- At the upper bound the natural inclusion of B[7] into S[7] is
bijective. Dividing in B then exhausts all of S. -/
theorem finish (B : AddSubgroup S) (e : B ≃+ Coordinate × Coordinate)
    (primary : ∀ x : S, ∃ n : ℕ, (7^n : ℕ) • x = 0)
    [Finite (killed S)] (bound : Nat.card (killed S) ≤ 49) :
    Nat.card (killed S) = 49 ∧ killed S ≤ B ∧ B = ⊤ ∧ Subsingleton (S ⧸ B) := by
  obtain ⟨lift, size⟩ := image B e
  let i : killed B → killed S := fun b =>
    ⟨b.val.val, AddSubgroup.torsionBy.nsmul_iff.mpr
      (congrArg Subtype.val (AddSubgroup.torsionBy.nsmul_iff.mp b.property))⟩
  have hi : Function.Injective i := by
    intro x y h
    have he : (i x).val = (i y).val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext he)
  have bij := hi.bijective_of_nat_card_le (bound.trans_eq size.symm)
  have small : killed S ≤ B := by
    intro x hx
    obtain ⟨b, hb⟩ := bij.2 ⟨x,hx⟩
    exact (show b.val.val = x from congrArg Subtype.val hb) ▸ b.val.property
  exact ⟨(Nat.card_eq_of_bijective i bij).symm.trans size, small,
    PrimaryLift.exhaust 7 B primary lift small⟩

variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Apply the two-form bound to the actual discrete seven-torsion.
The injection into a finite kernel also proves finiteness, which is
necessary before using its natural cardinality. -/
theorem upper (u : UnitKernel.Coordinates →ₗ[F] V) (f : V →ₗ[F] (F × F))
    (hu : Function.Injective u) (hf : f.comp u = UnitKernel.rows)
    (hδ : Module.finrank F (V ⧸ LinearMap.range u) = 0)
    (j : killed S →+ LinearMap.ker f) (hj : Function.Injective j) :
    Finite (killed S) ∧ Nat.card (killed S) ≤ 49 := by
  letI : Module F (killed S) := AddSubgroup.torsionBy.zmodModule
  let i := j.toZModLinearMap 7
  have hi : Function.Injective i := hj
  have hk : Nat.card (LinearMap.ker f) = 49 := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod,
      (SelmerBasis.residual_bound u f hu hf hδ i hi).1]
    decide
  letI : Finite (LinearMap.ker f) := Nat.finite_of_card_ne_zero (by rw [hk]; decide)
  exact ⟨Finite.of_injective i hi, (Nat.card_le_card_of_injective i hi).trans_eq hk⟩

/-- Conditional discrete quotient criterion. The global comparison
lands in residual classes A. Away from seven the local conditions
give the valuation test for the Kummer map into the residual space V.
At seven the ordinary condition kills the first form. For the second
form it suffices that the moment vanish on the subgroup away.
The basis comparison identifies the rational image B separately
from the discrete group S. -/
theorem quotient {A : Type*} [AddCommGroup A]
    (B : AddSubgroup S) (basis : B ≃+ Coordinate × Coordinate)
    (primary : ∀ x : S, ∃ n : ℕ, (7^n : ℕ) • x = 0)
    (u : UnitKernel.Coordinates →ₗ[F] V) (f : V →ₗ[F] (F × F))
    (hu : Function.Injective u) (hf : f.comp u = UnitKernel.rows)
    (hδ : Module.finrank F (V ⧸ LinearMap.range u) = 0)
    (comparison : killed S →+ A) (hg : Function.Injective comparison)
    (away : AddSubgroup A) (localAway : ∀ x, comparison x ∈ away)
    (ordinary : A → Prop) (localSeven : ∀ x, ordinary (comparison x))
    (kummer : away →+ V) (hk : Function.Injective kummer)
    (evaluation : ∀ a : away, ordinary a.val → (f (kummer a)).1 = 0)
    (moment : ∀ a : away, (f (kummer a)).2 = 0) :
    Nat.card (killed S) = 49 ∧ killed S ≤ B ∧ B = ⊤ ∧ Subsingleton (S ⧸ B) := by
  let g := comparison.codRestrict away localAway
  let k := kummer.comp g
  have h : ∀ x, k x ∈ LinearMap.ker f := fun x =>
    LinearMap.mem_ker.mpr (Prod.ext (evaluation (g x) (localSeven x)) (moment (g x)))
  let j := k.codRestrict (LinearMap.ker f).toAddSubgroup h
  have hj : Function.Injective j := fun _ _ he =>
    hg (congrArg Subtype.val (hk (congrArg Subtype.val he)))
  obtain ⟨fin, bound⟩ := upper u f hu hf hδ j hj
  exact finish B basis primary bound

end TavisRudd.Papers.Sym5FanoSelmer.Discrete
