import TavisRudd.Papers.Sym5FanoSelmer.PaperFacing.Reciprocity
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Local conditions and a uniform clearing exponent

The type G n represents global classes at depth n. Each class has a
singular coordinate at each place and admits local tests for the finite
and unramified conditions. A distinguished place must also have primitive
unramified coordinate for the class paired against it. These predicates
and the pairing laws are parameters. This module assembles the tests
from separate local conditions and a global sum formula.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.LocalConditions

variable {O V : Type*} [CommRing O] {π : O} {e : ℕ}
    {G : ℕ → Type*} (S : Finset V) (above : V → Prop) (primitive : ℕ → V → Prop)
    (finite unramified : ∀ n, V → G n → Prop)
    (coord : ∀ n, V → G n → O ⧸ Ideal.span {π ^ (e * n)})

/-- At sufficiently large depths with a + h < en there is a global
class with singular coordinate π^h P times a unit at a primitive place
outside S and away from 29. It is finite above 29 and unramified at
the other places outside S. The place, unit and class may depend on n.
This condition makes no reference to characters or reciprocity. -/
def graphs (P : O) (a h : ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → a + h < e * n →
    ∃ (w : V) (v : Oˣ) (x : G n),
      w ∉ S ∧ ¬ above w ∧ primitive n w ∧
      coord n w x = Ideal.Quotient.mk (Ideal.span {π ^ (e * n)}) (π ^ h * P * ↑v) ∧
      (∀ z, above z → finite n z x) ∧
      ∀ z, z ≠ w → z ∉ S → ¬ above z → unramified n z x

/-- For every global class, clearing exponent b and character χ killed
by 29^n, inv gives the local invariants after pairing with the class
multiplied by 29^b. Assume separately finite support with sum zero,
evaluation at primitive places, finite and unramified vanishing, and a
threshold at each exceptional place away from 29 independent of n.
The same local rules and global sum hold whether or not a graph exists. -/
def laws
    (inv : ∀ n, G n → ℕ → ((O ⧸ Ideal.span {π ^ (e * n)}) →+ AddCircle (1 : ℚ)) →
      V → AddCircle (1 : ℚ))
    (bound : V → ℕ) : Prop :=
  ∀ (n : ℕ) (x : G n) (b : ℕ)
    (χ : (O ⧸ Ideal.span {π ^ (e * n)}) →+ AddCircle (1 : ℚ)),
    (∀ y, (29 : ℕ) ^ n • χ y = 0) →
    (∃ s : Finset V, (∀ z ∉ s, inv n x b χ z = 0) ∧ (∑ z ∈ s, inv n x b χ z) = 0) ∧
    (∀ w, w ∉ S → ¬ above w → primitive n w → inv n x b χ w = χ (coord n w x * 29 ^ b)) ∧
    (∀ z, above z → finite n z x → inv n x b χ z = 0) ∧
    (∀ z, z ∈ S → ¬ above z → bound z ≤ b → inv n x b χ z = 0) ∧
    ∀ z, z ∉ S → ¬ above z → unramified n z x → inv n x b χ z = 0

/-- Given the pairing laws for all global classes and the production of
graphs with period P and fixed losses a and h, one exponent works in
the one-place tests at every required depth. It is the maximum of the
individual exceptional thresholds on S, with empty maximum zero. -/
theorem assemble
    {inv : ∀ n, G n → ℕ → ((O ⧸ Ideal.span {π ^ (e * n)}) →+ AddCircle (1 : ℚ)) →
      V → AddCircle (1 : ℚ)}
    {bound : V → ℕ}
    (pairing : laws S above primitive finite unramified coord inv bound)
    {P : O} {a h : ℕ}
    (classes : graphs S above primitive finite unramified coord P a h) :
    Reciprocity.tests V π P e a h (S.sup bound) := by
  obtain ⟨n₀, supply⟩ := classes
  refine ⟨n₀, ?_⟩
  intro n hn deep
  obtain ⟨w, v, x, hw, haway, hwprim, hcoord, hfin, hunr⟩ := supply n hn deep
  refine ⟨w, v, ?_⟩
  intro χ killed
  obtain ⟨⟨s, outside, total⟩, evaluate, atPrime, exceptional, good⟩ :=
    pairing n x (S.sup bound) χ killed
  refine ⟨s, inv n x (S.sup bound) χ, outside, total, ?_, ?_⟩
  · rw [evaluate w hw haway hwprim, hcoord, mul_right_comm (π ^ h * P),
      map_mul _ (π ^ h * P * ↑v), map_pow, map_ofNat]
  intro z hz
  by_cases hp : above z
  · exact atPrime z hp (hfin z hp)
  by_cases hs : z ∈ S
  · exact exceptional z hs hp (Finset.le_sup hs)
  exact good z hs hp (hunr z hz hs hp)

end TavisRudd.Papers.Sym5FanoSelmer.LocalConditions
