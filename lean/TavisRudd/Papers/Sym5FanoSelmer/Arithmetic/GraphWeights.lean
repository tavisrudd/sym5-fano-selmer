import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# The two measured rows at 29

The five columns below are the unreduced logarithms at the selected
slots of the four conjugacy representatives in detectors29/check29.json.
The counts and the tensor interpretation are inputs. The kernel checks
the normalization and arithmetic of each marked evaluation.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.GraphWeights

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- Denominator of the five-slot formula. -/
def denominator (q : ZMod 29) : ZMod 29 := 3*q^2 + 4*q + 3

/-- Polynomial multiplying the residual tensor in the two-slot calculation. -/
def correction (q : ZMod 29) : ZMod 29 := 5*q^2 + 6*q + 5

/-- The five-slot numerator, including the vanishing first coefficient. -/
def numerator (q u v a b w : ZMod 29) : ZMod 29 :=
  0*u + (q-1)^2*v + correction q*a - correction q*b + (-14*q^2-20*q-14)*w

/-- The supplied conjugate sum and oriented normalization give opposite
signs at 71. Four is the cup scale and two is the inverse-surface factor. -/
theorem sign (D B average oriented : ZMod 29)
    (measured : 60 * average = -6 * ((71 : ZMod 29)-1)^2 * D + correction 71 * B)
    (normal : 10 * oriented = ((71 : ZMod 29)-1)^2 * D) :
    4 * 2 * average = -8 * oriented := by
  have h : correction 71 = 0 := by decide
  rw [h,zero_mul,add_zero] at measured
  have e : 60 * average = 60 * (-oriented) := by
    rw [measured, mul_assoc, ← normal]
    ring
  rw [mul_left_cancel₀ (by decide : (60 : ZMod 29) ≠ 0) e]
  ring

/-- The two denominators and the normalized polynomial rows. The unit
rows in the certificate become these rows after multiplying by eight. -/
theorem weights (u v a b w : ZMod 29) :
    denominator 71 = 11 ∧ denominator 971 = 9 ∧
    8 * denominator 71 = 1 ∧ 13 * denominator 971 = 1 ∧
    8 * numerator 71 u v a b w = 8 * (-v-w) ∧
    13 * numerator 971 u v a b w = 8 * (10*v+8*a-8*b+15*w) := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_⟩
  · have t : correction 71 = 0 := by decide
    have c : ((71 : ZMod 29)-1)^2 = -1 := by decide
    have d : -14*(71 : ZMod 29)^2-20*71-14 = -1 := by decide
    unfold numerator
    rw [t,c,d]
    ring
  · have c : 13*((971 : ZMod 29)-1)^2 = 8*10 := by decide
    have d : 13*(-14*(971 : ZMod 29)^2-20*971-14) = 8*15 := by decide
    have t : 13 * correction 971 = 8*8 := by decide
    unfold numerator
    calc
      _ = 13*((971 : ZMod 29)-1)^2*v + (13*correction 971)*a -
          (13*correction 971)*b + (13*(-14*971^2-20*971-14))*w := by ring
      _ = _ := by rw [c,t,d]; ring

/-- At 71 the two marked z rows are followed by the two w rows.
The short formula uses the second and fifth slots. -/
theorem rows71 :
    (-8 : ZMod 29)*(81+63) = 8 ∧ (8 : ZMod 29)*(81+63) = 21 ∧
    8 * numerator 71 48 81 69 84 63 = 8 ∧
    8 * numerator 71 33 81 3 18 63 = 8 ∧
    8 * numerator 71 15 12 16 11 46 = 0 ∧
    8 * numerator 71 84 12 76 71 46 = 0 := by
  decide

/-- The two signs of each marking at 971 give the same root logarithm. -/
theorem rows971 :
    13 * numerator 971 528 192 30 783 153 = 28 ∧
    13 * numerator 971 621 192 174 927 153 = 28 ∧
    13 * numerator 971 105 552 626 388 335 = 6 ∧
    13 * numerator 971 447 552 569 331 335 = 6 := by
  decide

/-- The primary projections kill the prime-to-29 component and act as
identity modulo 29. The displayed lifts use the full root generators. -/
theorem lifts :
    87 = 3*29 ∧ 957 = 33*29 ∧ 30 % 3 = 0 ∧ 30 % 29 = 1 ∧
    726 % 33 = 0 ∧ 726 % 29 = 1 ∧
    30*8 % 87 = 66 ∧ 726*28 % 957 = 231 ∧ 726*6 % 957 = 528 ∧
    87 % (29^2) ≠ 0 ∧ 957 % (29^2) ≠ 0 := by
  decide

end TavisRudd.Papers.Sym5FanoSelmer.GraphWeights
