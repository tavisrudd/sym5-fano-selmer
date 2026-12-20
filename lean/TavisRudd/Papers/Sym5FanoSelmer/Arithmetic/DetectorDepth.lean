import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement

/-!
# Depth of the restricted detector

The index n below represents level n+1. This is the original class
detected at 71, without any division by a power of 29.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.DetectorDepth

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- The test value three survives restriction of degree four. Injective
coefficient inclusions and compatibility with multiplication then give
full order at every positive level. The maps and their comparison with
the original class are arithmetic inputs. -/
theorem full {H A : Type*} [AddCommGroup H] [AddCommGroup A]
    (x : H) (test : H →+ ZMod 29) (value : test x = 3)
    (res : H →+ A) (cor : A →+ H) (degree : cor (res x) = (4 : ℕ) • x)
    {D : ℕ → Type*} [∀ n, AddCommGroup (D n)]
    (z : ∀ n, D n) (inc : ∀ n, A →+ D n) (inj : ∀ n, Function.Injective (inc n))
    (compatible : ∀ n, inc n (res x) = (29^n : ℕ) • z n)
    (kill : ∀ n, (29^(n+1) : ℕ) • z n = 0) :
    ∀ n, addOrderOf (z n) = 29^(n+1) := by
  have nz : res x ≠ 0 := by
    intro h
    have he := congrArg test degree
    rw [h, map_zero, map_zero, map_nsmul, value] at he
    exact (by decide : (0 : ZMod 29) ≠ (4 : ℕ) • (3 : ZMod 29)) he
  intro n
  apply addOrderOf_eq_prime_pow _ (kill n)
  intro eq
  exact nz (inj n (by rw [compatible, eq, map_zero]))

end TavisRudd.Papers.Sym5FanoSelmer.DetectorDepth
