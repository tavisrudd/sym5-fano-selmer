import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.NormNum

/-!
# The seven-divisible coefficient group

Compute the torsion of a single copy by reducing the numerator of a
fraction with denominator seven. No classification of divisible groups
or arithmetic identification of the global image is used here.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.SevenQuotient

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "IntegralSub" => Subring.toAddSubgroup (PadicInt.subring 7)

/-- One coordinate of the rational image modulo its integral lattice. -/
abbrev Coordinate := ℚ_[7] ⧸ IntegralSub

/-- Projection to the additive quotient. -/
noncomputable def project : ℚ_[7] →+ Coordinate := QuotientAddGroup.mk' IntegralSub

/-- Seven times a projected fraction recovers the projected numerator. -/
theorem cancel (a : ℚ_[7]) : (7 : ℕ) • project (a / 7) = project a := by
  rw [← map_nsmul, nsmul_eq_mul]
  simp only [Nat.cast_ofNat]
  rw [mul_comm, div_mul_cancel₀ _ (by norm_num : (7 : ℚ_[7]) ≠ 0)]

/-- Dividing a representative supplies a preimage under multiplication by seven. -/
theorem divisible (x : Coordinate) : ∃ y : Coordinate, (7 : ℕ) • y = x := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective IntegralSub x
  exact ⟨project (a / 7), cancel a⟩

/-- Projected sevenths agree precisely for equal residues of their numerators. -/
theorem same (a b : ℤ_[7]) :
    project ((a : ℚ_[7]) / 7) = project ((b : ℚ_[7]) / 7) ↔
      PadicInt.toZMod a = PadicInt.toZMod b := by
  change ((↑a / 7 : ℚ_[7]) : Coordinate) = ((↑b / 7 : ℚ_[7]) : Coordinate) ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem, ← sub_div, ← PadicInt.coe_sub,
    ← sub_eq_zero (a := PadicInt.toZMod a), ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have hn : (7 : ℚ_[7]) ≠ 0 := by norm_num
  constructor
  · intro h
    refine ⟨⟨_, h⟩, PadicInt.ext ?_⟩
    change (↑(a-b) : ℚ_[7]) = (7 : ℚ_[7]) * (↑(a-b) / 7)
    rw [mul_comm, div_mul_cancel₀ _ hn]
  · rintro ⟨c, hc⟩
    rw [hc, PadicInt.coe_mul, PadicInt.coe_natCast]
    simp only [Nat.cast_ofNat]
    rw [mul_comm, mul_div_cancel_right₀ _ hn]
    exact c.property

/-- Every element killed by seven is a projected seventh with integral numerator. -/
theorem count : Nat.card (AddSubgroup.torsionBy Coordinate ((7 : ℕ) : ℤ)) = 7 := by
  choose l hl using ZMod.ringHom_surjective (PadicInt.toZMod : ℤ_[7] →+* ZMod 7)
  let f : ZMod 7 → AddSubgroup.torsionBy Coordinate ((7 : ℕ) : ℤ) := fun i =>
    ⟨project ((l i : ℚ_[7]) / 7), AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [cancel]
      exact (QuotientAddGroup.eq_zero_iff (N := IntegralSub) _).mpr (l i).property)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      simpa only [hl] using (same (l i) (l j)).mp (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective IntegralSub x
      have h := AddSubgroup.torsionBy.nsmul_iff.mp hx
      rw [← map_nsmul] at h
      let b : ℤ_[7] := ⟨(7 : ℕ) • a,
        (QuotientAddGroup.eq_zero_iff (N := IntegralSub) ((7 : ℕ) • a)).mp h⟩
      refine ⟨PadicInt.toZMod b, Subtype.ext ?_⟩
      change project ((l (PadicInt.toZMod b) : ℚ_[7]) / 7) = project a
      rw [(same _ b).mpr (hl _)]
      change project (((7 : ℕ) • a) / 7) = project a
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      rw [mul_comm, mul_div_cancel_right₀ _ (by norm_num : (7 : ℚ_[7]) ≠ 0)]
  exact (Nat.card_congr (Equiv.ofBijective f hf).symm).trans (Nat.card_zmod 7)

end TavisRudd.Papers.Sym5FanoSelmer.SevenQuotient
