import TavisRudd.Papers.Sym5FanoSelmer.Enumeration.EllipsoidBox
import TavisRudd.Papers.Sym5FanoSelmer.Enumeration.DescendingSearch
import TavisRudd.Papers.Sym5FanoSelmer.Enumeration.DirectedRounding

/-!
# Completeness of directed Fincke–Pohst enumeration

A positive definite rational Gram matrix determines the coordinate box.
A triangular expression for the same form gives the one-sided integer
charges. The test uses only the current and later coordinates. Combining
the box and charge bounds with the descending search invariant proves
that every lattice point in the closed ellipsoid occurs in the output.

The executable search takes integral box widths and a rational threshold.
How a particular certificate supplies the Gram matrix and rounded entries,
and whether another implementation avoids machine overflow, are separate
verification questions. A surviving vector can lie outside the ellipsoid.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.DirectedEnumeration

open Matrix
open TavisRudd.Papers.Sym5FanoSelmer.DirectedRounding
open TavisRudd.Papers.Sym5FanoSelmer.EllipsoidBox
open TavisRudd.Papers.Sym5FanoSelmer.DescendingSearch

variable {n : ℕ}

/-- Retain equality with the remaining budget. All charges are computed
in the integers, then compared using the rational threshold. -/
def passes (S V : ℤ) (R : ℚ) (s : Fin n → Fin n → ℤ) (δ w : Fin n → ℤ)
    (i : Fin n) (y : Fin n → ℤ) : Bool :=
  decide ((charge S s δ w y i : ℚ) ≤ R * V * (S : ℚ)^2 -
    ∑ j ∈ Finset.Ioi i, (charge S s δ w y j : ℚ))

/-- The set reached by all n descending steps with the rounded costs. -/
def enumeration (L : Fin n → ℤ) (S V : ℤ) (R : ℚ) (s : Fin n → Fin n → ℤ)
    (δ w : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  candidates L (fun i y => passes S V R s δ w i y = true) n

/-- Every charge on a suffix depends only on the coordinates of that suffix. -/
theorem charge_suffix (S : ℤ) (s : Fin n → Fin n → ℤ) (δ w : Fin n → ℤ)
    (i : Fin n) (z y : Fin n → ℤ) (h : ∀ j, i ≤ j → z j = y j) :
    ∀ j, i ≤ j → charge S s δ w z j = charge S s δ w y j := by
  intro j hj
  have hs : ∑ k ∈ Finset.Ioi j, s j k * z k = ∑ k ∈ Finset.Ioi j, s j k * y k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [h k (hj.trans (Finset.mem_Ioi.mp hk).le)]
  unfold charge excess
  rw [h j hj, hs]

/-- A test at a given index is insensitive to all lower coordinates. -/
theorem passes_suffix (S V : ℤ) (R : ℚ) (s : Fin n → Fin n → ℤ)
    (δ w : Fin n → ℤ) (i : Fin n) (z y : Fin n → ℤ)
    (h : ∀ j, i ≤ j → z j = y j) :
    passes S V R s δ w i z = passes S V R s δ w i y := by
  have hc := charge_suffix S s δ w i z y h
  have ht : ∑ j ∈ Finset.Ioi i, (charge S s δ w z j : ℚ) =
      ∑ j ∈ Finset.Ioi i, (charge S s δ w y j : ℚ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hc j (Finset.mem_Ioi.mp hj).le]
  unfold passes
  simp only [hc i le_rfl, ht]

/-- With the displayed Gram expansion and rounding bounds, the closed
ellipsoid is contained in the output. The coordinate and pruning
bounds are retained explicitly. No positivity hypothesis on the level
is needed once a point below that level is given. -/
theorem reaches_ellipsoid (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.PosDef)
    (R : ℚ) (S V : ℤ) (u : Fin n → Fin n → ℚ) (s : Fin n → Fin n → ℤ)
    (d : Fin n → ℚ) (δ w : Fin n → ℤ)
    (hgram : ∀ x : Fin n → ℤ,
      (fun j => (x j : ℚ)) ⬝ᵥ (A *ᵥ fun j => (x j : ℚ)) =
        ∑ i, d i * shifted u x i ^ 2)
    (hS : 1 ≤ S) (hV : 1 ≤ V)
    (hs : ∀ i j, i < j → |(s i j : ℚ) - S * u i j| ≤ 1 / 2)
    (hδ : ∀ i, (1 / 2 : ℚ) * ∑ j ∈ Finset.Ioi i, (radius A R j : ℚ) ≤ δ i)
    (hw : ∀ i, 0 < w i ∧ (w i : ℚ) ≤ V * d i)
    (y : Fin n → ℤ) (hy : ∑ i, d i * shifted u y i ^ 2 ≤ R) :
    (∀ i, |y i| ≤ radius A R i) ∧
      (∀ i, (charge S s δ w y i : ℚ) ≤ R * V * (S : ℚ)^2 -
        ∑ j ∈ Finset.Ioi i, (charge S s δ w y j : ℚ)) ∧
      y ∈ enumeration (radius A R) S V R s δ w := by
  have hb := mem_box A hA R y (by rw [hgram]; exact hy)
  have ht := suffix_bound S V R u s d δ (radius A R) w y hS hV hs hδ hw hb hy
  refine ⟨hb, ht, ?_⟩
  unfold enumeration
  apply reached _ _ y hb
  intro i z hz
  rw [passes_suffix S V R s δ w i z y hz]
  exact decide_eq_true (ht i)

end TavisRudd.Papers.Sym5FanoSelmer.DirectedEnumeration
