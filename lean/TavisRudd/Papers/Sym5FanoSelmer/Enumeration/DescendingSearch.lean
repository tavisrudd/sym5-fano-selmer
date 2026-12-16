import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Basic

/-!
# Descending enumeration with a test on each suffix

An integer box and a decidable test determine a finite search. Each
step extends an already chosen suffix by the next lower coordinate
and tests the extended suffix. Unassigned coordinates start at zero.
A vector survives if it lies inside the box and each of its suffixes
passes the test regardless of the unassigned prefix. The search itself
uses only integer intervals and the given test.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.DescendingSearch

variable {n : ℕ} (L : Fin n → ℤ) (ok : Fin n → (Fin n → ℤ) → Prop)
  [∀ i, DecidablePred (ok i)]

/-- Extend every partial vector in the current finite set by all possible
values of its next coordinate, retaining only those passing the test. -/
def extend (i : Fin n) (s : Finset (Fin n → ℤ)) : Finset (Fin n → ℤ) :=
  (s.biUnion fun x => (Finset.Icc (-(L i)) (L i)).image
    (fun z => Function.update x i z)).filter (ok i)

/-- The set reached after a prescribed number of steps, starting with
the zero vector and descending from coordinate n−1 to coordinate zero.
A request for more than n steps gives the empty set. -/
def candidates : ℕ → Finset (Fin n → ℤ)
  | 0 => {fun _ => 0}
  | k + 1 => if h : k < n then
      extend L ok ⟨n - (k+1), by omega⟩ (candidates k) else ∅

/-- If the box and every suffix test accept the desired vector, the
search after k steps contains a partial vector agreeing with it on the
last k coordinates. -/
theorem suffix_reached (y : Fin n → ℤ) (hbox : ∀ i, |y i| ≤ L i)
    (hop : ∀ i (z : Fin n → ℤ), (∀ j, i ≤ j → z j = y j) → ok i z)
    (k : ℕ) (hk : k ≤ n) :
    ∃ x ∈ candidates L ok k, ∀ j : Fin n, n - k ≤ j.val → x j = y j := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0, by simp [candidates], ?_⟩
    intro j hj
    omega
  | succ k ih =>
    obtain ⟨x,hx,he⟩ := ih (by omega)
    let i : Fin n := ⟨n - (k+1), by omega⟩
    let z := Function.update x i (y i)
    have hz : ∀ j : Fin n, n - (k+1) ≤ j.val → z j = y j := by
      intro j hj
      by_cases hji : j = i
      · subst j
        exact Function.update_self i _ _
      · unfold z
        rw [Function.update_of_ne hji]
        apply he j
        have hi : i.val = n - (k+1) := rfl
        omega
    refine ⟨z, ?_, hz⟩
    rw [candidates, dif_pos (show k < n by omega)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr
      ⟨y i,Finset.mem_Icc.mpr (abs_le.mp (hbox i)),rfl⟩⟩,hop i z (fun j hj => hz j hj)⟩

/-- After n steps every admissible vector has been reached. This includes
the empty vector in dimension zero. -/
theorem reached (y : Fin n → ℤ) (hbox : ∀ i, |y i| ≤ L i)
    (hop : ∀ i (z : Fin n → ℤ), (∀ j, i ≤ j → z j = y j) → ok i z) :
    y ∈ candidates L ok n := by
  obtain ⟨x,hx,he⟩ := suffix_reached L ok y hbox hop n le_rfl
  have hxy : x = y := funext fun j => he j (by omega)
  exact hxy ▸ hx

end TavisRudd.Papers.Sym5FanoSelmer.DescendingSearch
