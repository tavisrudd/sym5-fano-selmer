import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Divisibility.Units

/-!
# Exact loss in a truncated coefficient ring

A unit times a power of a nonzero nonunit survives reduction precisely
below the exponent defining the quotient. For a uniformizer π, write e
for the ramification index, a for the period valuation, h for the
coefficient loss and b for the exponent clearing exceptional places.
The statements separate the arithmetic identification of these losses
from the choice of depth.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.Truncation

variable {O : Type*} [CommRing O] [IsDomain O] {π : O}

/-- In a domain, reduction of π^k times a unit modulo π^m is nonzero
exactly when k < m. This includes the zero ring at m = 0 and shows why
the boundary k = m gives no detector. -/
theorem survives (hπ : π ≠ 0) (hn : ¬ IsUnit π) (k m : ℕ) (u : Oˣ) :
    Ideal.Quotient.mk (Ideal.span {π ^ m}) (π ^ k * ↑u) ≠ 0 ↔ k < m := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    u.isUnit.dvd_mul_right, pow_dvd_pow_iff hπ hn, not_le]

/-- If P and p are units times π^a and π^e respectively, multiplying
the prescribed value π^h P by p^b and a local unit costs a+h+eb in all.
The equality holds before reduction and hence at every precision. -/
theorem pairing_unit (p P : O) (e a h b : ℕ)
    (hp : ∃ u : Oˣ, p = π ^ e * ↑u) (hP : ∃ u : Oˣ, P = π ^ a * ↑u)
    (v : Oˣ) :
    ∃ u : Oˣ, (π ^ h * P) * p ^ b * ↑v = π ^ (a + h + e * b) * ↑u := by
  obtain ⟨s, rfl⟩ := hp
  obtain ⟨t, rfl⟩ := hP
  refine ⟨t * s ^ b * v, ?_⟩
  simp only [pow_add, pow_mul, mul_pow, Units.val_mul, Units.val_pow_eq_pow_val]
  ring

/-- For fixed losses choose a positive depth above any prescribed minimum.
The place of a later local test may depend on this depth. -/
theorem depth (e a h b n₀ : ℕ) (he : 0 < e) :
    ∃ n : ℕ, n₀ < n ∧ a + h + e * b < e * n := by
  let n := n₀ + (a + h + e * b) + 1
  have hn : n ≤ e * n := Nat.le_mul_of_pos_left n he
  exact ⟨n, by unfold n; omega, by unfold n at *; omega⟩

end TavisRudd.Papers.Sym5FanoSelmer.Truncation
