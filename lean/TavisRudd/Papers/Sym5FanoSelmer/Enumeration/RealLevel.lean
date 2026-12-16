import TavisRudd.Papers.Sym5FanoSelmer.Enumeration.DirectedEnumeration

/-!
# Integer search at a real level

For a real cutoff, the box widths and the total budget need one floor
operation each. After those parameters have been supplied, the recursion
makes only integer comparisons. Since the suffix charge is integral,
flooring the budget retains every tie. The proof applies the rational
estimates at the attained value of the form and then increases the
level to the specified real cutoff.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.RealLevel

open Matrix
open TavisRudd.Papers.Sym5FanoSelmer.DirectedRounding
open TavisRudd.Papers.Sym5FanoSelmer.DescendingSearch

variable {n : ℕ}

/-- Half-width of the coordinate interval at a real cutoff. -/
noncomputable def width (A : Matrix (Fin n) (Fin n) ℚ) (R : ℝ) (i : Fin n) : ℤ :=
  ⌊Real.sqrt (R * (A⁻¹ i i : ℝ))⌋

/-- Integer expenditure for a suffix, including its first coordinate. -/
def spent (S : ℤ) (s : Fin n → Fin n → ℤ) (δ w : Fin n → ℤ)
    (i : Fin n) (y : Fin n → ℤ) : ℤ :=
  charge S s δ w y i + ∑ j ∈ Finset.Ioi i, charge S s δ w y j

/-- The executable search with a single integer budget. -/
def search (L : Fin n → ℤ) (T S : ℤ) (s : Fin n → Fin n → ℤ)
    (δ w : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  candidates L (fun i y => spent S s δ w i y ≤ T) n

/-- An integer budget obtained by flooring the real threshold accepts
exactly the partial vectors passing the original pruning test. -/
theorem spent_iff (B : ℝ) (S : ℤ) (s : Fin n → Fin n → ℤ) (δ w : Fin n → ℤ)
    (i : Fin n) (y : Fin n → ℤ) :
    spent S s δ w i y ≤ ⌊B⌋ ↔
      (charge S s δ w y i : ℝ) ≤ B - ∑ j ∈ Finset.Ioi i, (charge S s δ w y j : ℝ) := by
  rw [Int.le_floor, le_sub_iff_add_le]
  unfold spent
  push_cast
  rfl

/-- The suffix expenditure does not depend on the unassigned prefix. -/
theorem spent_suffix (S : ℤ) (s : Fin n → Fin n → ℤ) (δ w : Fin n → ℤ)
    (i : Fin n) (z y : Fin n → ℤ) (h : ∀ j, i ≤ j → z j = y j) :
    spent S s δ w i z = spent S s δ w i y := by
  have hc := TavisRudd.Papers.Sym5FanoSelmer.DirectedEnumeration.charge_suffix S s δ w i z y h
  unfold spent
  rw [hc i le_rfl]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => hc j (Finset.mem_Ioi.mp hj).le)

/-- Every integer point below a real level lies in the computed box,
satisfies all pruning inequalities and occurs in the finite search.
The Gram expansion is required on integer arguments only. -/
theorem reaches_ellipsoid (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.PosDef)
    (R : ℝ) (S V : ℤ) (u : Fin n → Fin n → ℚ) (s : Fin n → Fin n → ℤ)
    (d : Fin n → ℚ) (δ w : Fin n → ℤ)
    (hgram : ∀ x : Fin n → ℤ,
      (fun j => (x j : ℚ)) ⬝ᵥ (A *ᵥ fun j => (x j : ℚ)) =
        ∑ i, d i * shifted u x i ^ 2)
    (hS : 1 ≤ S) (hV : 1 ≤ V)
    (hs : ∀ i j, i < j → |(s i j : ℚ) - S * u i j| ≤ 1 / 2)
    (hδ : ∀ i, (1 / 2 : ℚ) * ∑ j ∈ Finset.Ioi i, (width A R j : ℚ) ≤ δ i)
    (hw : ∀ i, 0 < w i ∧ (w i : ℚ) ≤ V * d i)
    (y : Fin n → ℤ) (hy : ((∑ i, d i * shifted u y i ^ 2 : ℚ) : ℝ) ≤ R) :
    (∀ i, |y i| ≤ width A R i) ∧
      (∀ i, (charge S s δ w y i : ℝ) ≤ R * V * (S : ℝ)^2 -
        ∑ j ∈ Finset.Ioi i, (charge S s δ w y j : ℝ)) ∧
      y ∈ search (width A R) ⌊R * V * (S : ℝ)^2⌋ S s δ w := by
  let q := ∑ i, d i * shifted u y i ^ 2
  have hb : ∀ i, |y i| ≤ width A R i := by
    intro i
    have hsq := TavisRudd.Papers.Sym5FanoSelmer.EllipsoidBox.coordinate_sq A hA q
      (fun j => (y j : ℚ)) (hgram y).le i
    have hd : (0 : ℝ) < (A⁻¹ i i : ℝ) := by exact_mod_cast (hA.inv.diag_pos (i := i))
    have ht : (y i : ℝ)^2 ≤ (q : ℝ) * (A⁻¹ i i : ℝ) := by exact_mod_cast hsq
    have hr := ht.trans (mul_le_mul_of_nonneg_right hy hd.le)
    exact Int.le_floor.mpr (by simpa only [Int.cast_abs] using Real.abs_le_sqrt hr)
  have hV' : (0 : ℝ) ≤ V := by exact_mod_cast (show 0 ≤ V by omega)
  have ht : ∀ i, (charge S s δ w y i : ℝ) ≤ R * V * (S : ℝ)^2 -
      ∑ j ∈ Finset.Ioi i, (charge S s δ w y j : ℝ) := by
    intro i
    have hq := suffix_bound S V q u s d δ (width A R) w y hS hV hs hδ hw hb le_rfl i
    rw [le_sub_iff_add_le] at hq ⊢
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy hV')
      (sq_nonneg (S : ℝ)))
    exact_mod_cast hq
  refine ⟨hb, ht, ?_⟩
  unfold search
  apply reached _ _ y hb
  intro i z hz
  rw [spent_suffix S s δ w i z y hz, spent_iff]
  exact ht i

end TavisRudd.Papers.Sym5FanoSelmer.RealLevel
