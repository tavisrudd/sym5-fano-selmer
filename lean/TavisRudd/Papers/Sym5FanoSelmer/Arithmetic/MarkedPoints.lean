import Mathlib.Data.Nat.Basic

/-!
# Affine transport checks for the two graph rows

Coordinates are least nonnegative residues. The extra point none denotes
infinity. These evaluations check the short and minimal chart formulas
on the displayed inputs. The group orders, interpretation as elliptic
curve operations and comparison of the graph with a cycle are separate.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints

/-- Field subtraction on representatives at a positive prime. -/
def sub (p x y : ℕ) : ℕ := (x + p - y % p) % p

/-- Fermat inverse at a nonzero denominator in the prime field. -/
def inv (p x : ℕ) : ℕ := (x % p) ^ (p-2) % p

/-- Affine chord and tangent formula for y² = x³ + b x² + a x + c.
Equal abscissas with opposite ordinates give infinity. -/
def add (p b a : ℕ) : Option (ℕ × ℕ) → Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none, Q => Q
  | P, none => P
  | some (x,y), some (u,v) =>
    if x = u ∧ (y+v) % p = 0 then none else
    let m := if x = u then (3*x*x+2*b*x+a)*inv p (2*y) % p
      else sub p v y * inv p (sub p u x) % p
    let X := sub p (m*m) (b+x+u)
    some (X, sub p (m*sub p x X) y)

/-- Binary multiplication using the low bits of the scalar. Ten bits
suffice for every scalar in the two certificates. -/
def bits (p b a : ℕ) (P : Option (ℕ × ℕ)) : ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _ => none
  | n+1, k =>
    let Q := bits p b a P n (k/2)
    let D := add p b a Q Q
    if k % 2 = 0 then D else add p b a D P

/-- Evaluate the degree-three Vélu formula at parameter −11 with kernel
abscissa −768. The ordinate uses the derivative of the abscissa. -/
def velu (p a c x y : ℕ) : ℕ × ℕ :=
  let r := sub p 0 768
  let k := 2*(3*r*r+a)
  let h := 4*(r^3+a*r+c)
  let t := inv p (sub p x r)
  ((x+k*t+h*t^2) % p, y*sub p 1 (k*t^2+2*h*t^3) % p)

/-- Transport the reciprocal chart by division by the square and cube
of −21/11. Its inverse is −11/21. -/
def reciprocal (p x y : ℕ) : ℕ × ℕ :=
  let t := sub p 0 11 * inv p 21
  (x*t^2 % p, y*t^3 % p)

/-- Move from the quotient to the minimal model of 176c2. -/
def minimal (p x y : ℕ) : ℕ × ℕ :=
  ((x+192)*inv p (24^2) % p, y*inv p (24^3) % p)

/-- The nonzero 3-division abscissa satisfies the division polynomial,
and the ordinate square is nonzero. The degree-three kernel therefore
has two opposite finite points over the algebraic closure. -/
def kernelTest (p a c : ℕ) : Prop :=
  let r := sub p 0 768
  (3*r^4 + 6*a*r^2 + 12*c*r) % p = a^2 % p ∧ (r^3+a*r+c) % p ≠ 0

/-- Linear coefficient of the Vélu quotient. -/
def linear (p a : ℕ) : ℕ := sub p a (10*(3*(sub p 0 768)^2+a))

/-- Both root generators at each prime are tested with their own
equation. The zero logarithm at 71 gives infinity. -/
theorem root_points :
    bits 71 0 5 (some (1,13)) 10 66 = some (18,11) ∧
    bits 71 0 26 (some (0,34)) 10 0 = none ∧
    bits 971 0 155 (some (1,39)) 10 231 = some (669,703) ∧
    bits 971 0 820 (some (1,135)) 10 528 = some (552,383) := by
  decide +kernel

/-- The two graph contractions give a factor of nine after applying
the isogeny. The reciprocal image uses the signed scale directly. -/
theorem transport :
    kernelTest 71 5 21 ∧ kernelTest 971 155 394 ∧
    velu 71 5 21 18 11 = (57,23) ∧ velu 971 155 394 669 703 = (896,536) ∧
    bits 71 0 (linear 71 5) (some (57,23)) 10 9 = some (39,38) ∧
    bits 971 0 (linear 971 155) (some (896,536)) 10 9 = some (907,298) ∧
    reciprocal 971 552 383 = (812,439) := by
  unfold kernelTest
  decide +kernel

/-- Since both markings have the same image, the half-trace is
multiplication by 15 times two on each quotient point. -/
theorem averages :
    bits 71 0 (linear 71 5) (some (39,38)) 10 (15*2) = some (39,38) ∧
    bits 971 0 (linear 971 155) (some (907,298)) 10 (15*2) = some (907,298) ∧
    bits 971 0 (linear 971 155) (some (812,439)) 10 (15*2) = some (812,439) ∧
    minimal 71 39 38 = (20,32) ∧ minimal 971 907 298 = (216,643) ∧
    minimal 971 812 439 = (966,175) := by
  decide +kernel

/-- On the minimal chart the generators are killed by 29. The first
image is its generator's third multiple. At 971 the logs are six and four. -/
theorem target_logs :
    bits 71 70 65 (some (0,17)) 10 29 = none ∧
    bits 71 70 65 (some (20,32)) 10 29 = none ∧
    bits 71 70 65 (some (0,17)) 10 3 = some (20,32) ∧
    bits 71 70 65 (some (0,17)) 10 0 = none ∧
    bits 971 970 894 (some (187,62)) 10 29 = none ∧
    bits 971 970 894 (some (187,62)) 10 6 = some (216,643) ∧
    bits 971 970 894 (some (187,62)) 10 4 = some (966,175) := by
  decide +kernel

/-- Reversing the sign, omitting the degree factors or doubling the
generator changes the 71 comparison, even if the determinant stays nonzero. -/
theorem controls :
    minimal 71 57 23 ≠ (20,32) ∧
    bits 71 70 65 (some (0,17)) 10 26 ≠ some (20,32) ∧
    bits 71 70 65 (bits 71 70 65 (some (0,17)) 10 2) 10 3 ≠ some (20,32) := by
  decide +kernel

/-- Membership in the affine chart with the specified coefficients. -/
def onChart (p b a c x y : ℕ) : Prop :=
  y^2 % p = (x^3+b*x^2+a*x+c) % p

/-- For a claimed root group order n, multiply by n and by n divided
by each distinct prime factor. The only factors are 3, 29 and, for
the second prime, 11. This tests the supplied generators. -/
def full (p a c x y n : ℕ) : Prop :=
  onChart p 0 a c x y ∧
  bits p 0 a (some (x,y)) 10 n = none ∧
  bits p 0 a (some (x,y)) 10 (n/3) ≠ none ∧
  bits p 0 a (some (x,y)) 10 (n/29) ≠ none ∧
  (n = 957 → bits p 0 a (some (x,y)) 10 (n/11) ≠ none)

/-- Each generator lies on its own root chart and passes the full-order
test. The nonzero projected points also satisfy their root equations. -/
theorem generators :
    full 71 5 21 1 13 87 ∧ full 71 26 20 0 34 87 ∧
    full 971 155 394 1 39 957 ∧ full 971 820 897 1 135 957 ∧
    onChart 71 0 5 21 18 11 ∧ onChart 971 0 155 394 669 703 ∧
    onChart 971 0 820 897 552 383 := by
  unfold full onChart
  decide +kernel

/-- The constant coefficient in the normalized Vélu quotient. -/
def constantTerm (p a c : ℕ) : ℕ :=
  let r := sub p 0 768
  sub p c (14*(5*r^3+3*a*r+2*c))

/-- Both intermediate isogeny values and the transported values lie
on the quotient equations. Target points use y² = x³ − x² − 77x + 289. -/
theorem charts :
    onChart 71 0 (linear 71 5) (constantTerm 71 5 21) 57 23 ∧
    onChart 71 0 (linear 71 5) (constantTerm 71 5 21) 39 38 ∧
    onChart 971 0 (linear 971 155) (constantTerm 971 155 394) 896 536 ∧
    onChart 971 0 (linear 971 155) (constantTerm 971 155 394) 907 298 ∧
    onChart 971 0 (linear 971 155) (constantTerm 971 155 394) 812 439 ∧
    onChart 71 70 65 289 0 17 ∧ onChart 71 70 65 289 20 32 ∧
    onChart 971 970 894 289 187 62 ∧ onChart 971 970 894 289 216 643 ∧
    onChart 971 970 894 289 966 175 := by
  unfold onChart
  decide +kernel

end TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints
