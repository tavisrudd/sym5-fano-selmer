import TavisRudd.Papers.Sym5FanoSelmer.Enumeration.RealLevel

/-!
# Sign symmetry of the descending search

As long as all later coordinates are zero, the next coordinate must be
nonnegative. After the first nonzero coordinate both signs are allowed.
This selects the origin and the representative of each other pair with
positive last nonzero coordinate. The integer suffix charges agree for
opposite vectors. Reflecting the survivors therefore restores coverage.

The result concerns sets of vectors before any modular filters. It makes
no assertion about the number of calls in a particular implementation.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.SignedSearch

open TavisRudd.Papers.Sym5FanoSelmer.DirectedRounding
open TavisRudd.Papers.Sym5FanoSelmer.RealLevel
open TavisRudd.Papers.Sym5FanoSelmer.DescendingSearch

variable {n : ℕ}

/-- At coordinate i restrict the sign exactly when the later suffix vanishes. -/
def allowed (i : Fin n) (y : Fin n → ℤ) : Bool :=
  decide ((∀ j, i < j → y j = 0) → 0 ≤ y i)

/-- One of the two orientations passes the sign test at every step. -/
theorem either_sign (y : Fin n → ℤ) :
    (∀ i, allowed i y = true) ∨ (∀ i, allowed i (-y) = true) := by
  simp only [allowed, decide_eq_true_eq, Pi.neg_apply, neg_eq_zero, neg_nonneg]
  by_cases h : ∀ i, (∀ j, i < j → y j = 0) → 0 ≤ y i
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨k,hk,hn⟩ := h
  intro i hi
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact (hn.ne (hi k hik)).elim
  · exact hn.le
  · exact (hk i hki).le

/-- Negating the whole vector preserves the integer expenditure on every suffix. -/
theorem spent_neg (S : ℤ) (s : Fin n → Fin n → ℤ) (δ w : Fin n → ℤ)
    (i : Fin n) (y : Fin n → ℤ) :
    spent S s δ w i (-y) = spent S s δ w i y := by
  have hc : ∀ j, charge S s δ w (-y) j = charge S s δ w y j := by
    intro j
    simp only [charge, excess, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
      ← neg_add, abs_neg]
  unfold spent
  simp only [hc]

/-- Run the integer test and the sign test together on each partial vector. -/
def representatives (L : Fin n → ℤ) (T S : ℤ) (s : Fin n → Fin n → ℤ)
    (δ w : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  candidates L (fun i y => allowed i y = true ∧ spent S s δ w i y ≤ T) n

/-- Restore both signs, with zero occurring just once in the set. -/
def reflected (L : Fin n → ℤ) (T S : ℤ) (s : Fin n → Fin n → ℤ)
    (δ w : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  let v := representatives L T S s δ w
  v ∪ v.image (fun y => -y)

/-- A vector satisfying both tests at each suffix occurs as a representative. -/
theorem representative_mem (L : Fin n → ℤ) (T S : ℤ) (s : Fin n → Fin n → ℤ)
    (δ w y : Fin n → ℤ) (hb : ∀ i, |y i| ≤ L i)
    (ht : ∀ i, spent S s δ w i y ≤ T) (ha : ∀ i, allowed i y = true) :
    y ∈ representatives L T S s δ w := by
  unfold representatives
  apply reached _ _ y hb
  intro i z hz
  refine ⟨?_, by rw [spent_suffix S s δ w i z y hz]; exact ht i⟩
  simp only [allowed, decide_eq_true_eq]
  intro h
  rw [hz i le_rfl]
  have hi := ha i
  simp only [allowed, decide_eq_true_eq] at hi
  exact hi fun j hj => (hz j hj.le).symm.trans (h j hj)

/-- The signed search with reflection reaches every point in the box
whose suffix expenditures do not exceed the budget. -/
theorem reflected_mem (L : Fin n → ℤ) (T S : ℤ) (s : Fin n → Fin n → ℤ)
    (δ w y : Fin n → ℤ) (hb : ∀ i, |y i| ≤ L i)
    (ht : ∀ i, spent S s δ w i y ≤ T) :
    y ∈ reflected L T S s δ w := by
  apply Finset.mem_union.mpr
  rcases either_sign y with ha | ha
  · exact Or.inl (representative_mem L T S s δ w y hb ht ha)
  · right
    refine Finset.mem_image.mpr ⟨-y, ?_, neg_neg y⟩
    exact representative_mem L T S s δ w (-y)
      (fun i => by simpa using hb i) (fun i => by rw [spent_neg]; exact ht i) ha

/-- Combine the real pruning inequalities with sign reduction.
The first two conclusions of the real-level enumeration theorem
suffice, so there is no assumption about which sign reaches a leaf. -/
theorem reflected_of_bounds (L : Fin n → ℤ) (B : ℝ) (S : ℤ)
    (s : Fin n → Fin n → ℤ) (δ w y : Fin n → ℤ) (hb : ∀ i, |y i| ≤ L i)
    (ht : ∀ i, (charge S s δ w y i : ℝ) ≤ B -
      ∑ j ∈ Finset.Ioi i, (charge S s δ w y j : ℝ)) :
    y ∈ reflected L ⌊B⌋ S s δ w := by
  exact reflected_mem L _ S s δ w y hb fun i => (spent_iff B S s δ w i y).mpr (ht i)

/-- The product of the two linear evaluations in a norm filter is
unchanged by reflection. One test suffices for both signs. -/
theorem norm_test_neg {K : Type*} [CommRing K] (f g : (Fin n → ℤ) →+ K)
    (y : Fin n → ℤ) : f (-y) * g (-y) = f y * g y := by
  rw [map_neg, map_neg, neg_mul_neg]

end TavisRudd.Papers.Sym5FanoSelmer.SignedSearch
