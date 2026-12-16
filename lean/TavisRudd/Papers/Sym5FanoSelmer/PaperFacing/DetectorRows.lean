import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The three rows of logarithms modulo seven

For each of 23, 97 and 653, the two sources z and w each have two markings.
The five coordinates of a marking are the two logarithms for the element of
order two, one for each of the two elements of order five and one for the
element of order three. The positive marking precedes its negative.

The raw logarithms, detector coefficients, transport logarithms and degrees
are inputs. The calculations here do not verify line enumerations, discrete
logarithms, the span of the detector forms or their geometric interpretation.
Kernel reduction checks all twelve evaluations, six half-sums and six
transports. The invariance under changing a detector by a multiple of the
relation holds symbolically for every vector satisfying the relation.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.DetectorRows

/-- Ordered coordinates over the field of seven elements for a detector or a raw logarithm. -/
abbrev Five := ZMod 7 × ZMod 7 × ZMod 7 × ZMod 7 × ZMod 7

/-- Ordered pair of raw logarithms for opposite markings on the same source. -/
abbrev Markings := Five × Five

/-- Detector coefficients for primes congruent to two modulo seven. -/
def h2 : Five := (5, 5, 2, 0, 1)

/-- Detector coefficients for primes congruent to six modulo seven. -/
def h6 : Five := (0, 2, 2, 5, 3)

/-- The relation vector for primes congruent to two modulo seven. -/
def relation : Five := (1, 3, 3, 3, 0)

/-- Coordinate pairing of a coefficient row with a vector of raw logarithms. -/
def dot (h r : Five) : ZMod 7 :=
  h.1 * r.1 + h.2.1 * r.2.1 + h.2.2.1 * r.2.2.1 +
    h.2.2.2.1 * r.2.2.2.1 + h.2.2.2.2 * r.2.2.2.2

/-- For every row and every raw vector annihilated by the relation, adding
any multiple of the relation to the row preserves the normalized value. -/
theorem detector_invariant (h r : Five) (t : ZMod 7) (hr : dot relation r = 0) :
    8 * dot (h + t • relation) r = 8 * dot h r := by
  have hadd : dot (h + t • relation) r = dot h r + t * dot relation r := by
    simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hadd, hr, mul_zero, add_zero]

/-- Raw logarithms for z at 23 in marking order 9, −9. -/
def z23 : Markings := ((3,4,5,4,4), (1,4,3,2,4))

/-- Raw logarithms for w at 23 in marking order 3, −3. -/
def w23 : Markings := ((3,3,5,5,6), (0,3,2,2,6))

/-- Raw logarithms for z at 97 in marking order 38, −38. -/
def z97 : Markings := ((0,0,5,4,1), (0,0,3,2,1))

/-- Raw logarithms for w at 97 in marking order 39, −39. -/
def w97 : Markings := ((0,0,5,1,2), (0,0,6,2,2))

/-- Raw logarithms for z at 653 in marking order 51, −51. -/
def z653 : Markings := ((6,0,0,5,6), (1,0,2,0,6))

/-- Raw logarithms for w at 653 in marking order 231, −231. -/
def w653 : Markings := ((6,0,1,4,5), (1,0,3,6,5))

/-- Both markings annihilate the relation vector. -/
def satisfiesRelation (s : Markings) : Prop :=
  dot relation s.1 = 0 ∧ dot relation s.2 = 0

/-- The residue classes select the two detectors. All eight raw logarithm
vectors at the two primes congruent to two satisfy the required relation. -/
theorem relation_checks :
    23 % 7 = 2 ∧ 97 % 7 = 6 ∧ 653 % 7 = 2 ∧
    satisfiesRelation z23 ∧ satisfiesRelation w23 ∧
    satisfiesRelation z653 ∧ satisfiesRelation w653 := by
  unfold satisfiesRelation
  decide

/-- The normalized detector values on the two markings, in the same order. -/
def marked (h : Five) (s : Markings) : ZMod 7 × ZMod 7 :=
  (8 * dot h s.1, 8 * dot h s.2)

/-- Both markings of each source give the same specified root logarithm. -/
theorem marked_values :
    marked h2 z23 = (0,0) ∧ marked h2 w23 = (4,4) ∧
    marked h6 z97 = (5,5) ∧ marked h6 w97 = (0,0) ∧
    marked h2 z653 = (1,1) ∧ marked h2 w653 = (2,2) := by
  decide

/-- The logarithm of the half-sum uses four as the inverse of two modulo seven. -/
def rootLog (h : Five) (s : Markings) : ZMod 7 :=
  4 * ((marked h s).1 + (marked h s).2)

/-- The inverse of two and the six root logarithms after averaging. -/
theorem half_sums :
    (2 : ZMod 7) * 4 = 1 ∧
    rootLog h2 z23 = 0 ∧ rootLog h2 w23 = 4 ∧
    rootLog h6 z97 = 5 ∧ rootLog h6 w97 = 0 ∧
    rootLog h2 z653 = 1 ∧ rootLog h2 w653 = 2 := by
  decide

/-- Transport the z and w logarithms in that order. The multipliers μz
and μw are logarithms of the images of the respective points of logarithm
one in the seven-torsion subgroup. The squared degrees are nine and one. -/
def transport (h : Five) (z w : Markings) (μz μw : ZMod 7) : ZMod 7 × ZMod 7 :=
  (9 * μz * rootLog h z, μw * rootLog h w)

/-- Transport at 23 with image logarithms four and two. -/
def row23 := transport h2 z23 w23 4 2

/-- Transport at 97 with image logarithms one and two. -/
def row97 := transport h6 z97 w97 1 2

/-- Transport at 653 with image logarithms six and one. -/
def row653 := transport h2 z653 w653 6 1

/-- The transported logarithms at 23 in source order z, w. -/
theorem row23_eq : row23 = (0,1) := by decide

/-- The transported logarithms at 97 in source order z, w. -/
theorem row97_eq : row97 = (3,0) := by decide

/-- The transported logarithms at 653 in source order z, w. -/
theorem row653_eq : row653 = (5,2) := by decide

/-- Replacing the z multiplier at 97 by two changes the row, yet its
determinant with the row at 23 remains nonzero. Rank alone cannot certify
the choice of the multiplier. -/
theorem changed_transport :
    let alt := transport h6 z97 w97 2 2
    alt = (6,0) ∧ alt ≠ row97 ∧
    row23.1 * row97.2 - row23.2 * row97.1 ≠ 0 ∧
    row23.1 * alt.2 - row23.2 * alt.1 ≠ 0 := by
  decide

end TavisRudd.Papers.Sym5FanoSelmer.DetectorRows
