module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # Silverman's 1986 conjecture: `0%` of elliptic curves ordered by height have an integral point

Target (docket `#507 SilvermanElliptic`; framework of M. Bhargava–A. Shankar, *Binary quartic
forms having bounded invariants, and the boundedness of the average rank of elliptic curves*,
`arXiv:1006.1002`, where elliptic curves over `ℚ` are the short Weierstrass models
`E_{A,B} : y² = x³ + A x + B` with `(A, B) ∈ ℤ²`, `4A³ + 27B² ≠ 0`, ordered by naive height
`H(E_{A,B}) = max(4|A|³, 27B²)`; here we use the box `|A| ≤ X^{1/3}`, `|B| ≤ X^{1/2}` exactly as in
the problem specification): there is an absolute constant `C > 0` such that for every real
`X ≥ 1`, the number of pairs `(A, B)` in the box whose curve `E_{A,B}` has an integral point is at
most `C · X^{3/4}`.  Since the box contains `4 X^{5/6} + O(X^{1/2})` curves, this says `0%` of
curves have an integral point, with power saving `X^{-1/12}`.

Notation dictionary:
* `curvesUpTo X = 𝓔(X) = {(A, B) ∈ ℤ² : 4A³ + 27B² ≠ 0, |A| ≤ X^{1/3}, |B| ≤ X^{1/2}}`.
* `HasIntegralPoint A B`: `∃ (x, y) ∈ ℤ², y² = x³ + A x + B`.
* `integralCurvesUpTo X = 𝓔_int(X) = {(A, B) ∈ 𝓔(X) : HasIntegralPoint A B}`.
* Exponents `X^{1/3}`, `X^{1/2}`, `X^{3/4}` are real powers (`Real.rpow`) of `X ≥ 1`.
* The target also asserts finiteness of `𝓔_int(X)`, so `Set.ncard` carries no junk value.
-/

namespace SilvermanElliptic

/-- The curve `E_{A,B} : y² = x³ + A x + B` has an integral point `(x, y) ∈ ℤ²`. -/
def HasIntegralPoint (A B : ℤ) : Prop :=
  ∃ x y : ℤ, y ^ 2 = x ^ 3 + A * x + B

/-- `𝓔(X)`: nonsingular short Weierstrass pairs `(A, B) ∈ ℤ²` with `4A³ + 27B² ≠ 0`,
`|A| ≤ X^{1/3}` and `|B| ≤ X^{1/2}`. -/
def curvesUpTo (X : ℝ) : Set (ℤ × ℤ) :=
  {p | 4 * p.1 ^ 3 + 27 * p.2 ^ 2 ≠ 0 ∧
    |(p.1 : ℝ)| ≤ X ^ ((1 : ℝ) / 3) ∧ |(p.2 : ℝ)| ≤ X ^ ((1 : ℝ) / 2)}

/-- `𝓔_int(X)`: the pairs `(A, B) ∈ 𝓔(X)` whose curve `E_{A,B}` has an integral point. -/
def integralCurvesUpTo (X : ℝ) : Set (ℤ × ℤ) :=
  {p | p ∈ curvesUpTo X ∧ HasIntegralPoint p.1 p.2}

/-- Silverman's conjecture with power saving: there is an absolute constant `C > 0` such that for
all real `X ≥ 1`, `𝓔_int(X)` is finite and `#𝓔_int(X) ≤ C · X^{3/4}`. -/
theorem main_target :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      (integralCurvesUpTo X).Finite ∧
        ((integralCurvesUpTo X).ncard : ℝ) ≤ C * X ^ ((3 : ℝ) / 4) := by
  sorry

end SilvermanElliptic
