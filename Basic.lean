module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

/-! # Basic: shared definitions for the `O(X^{3/4})` bound on elliptic curves with an integral point

The first three definitions reproduce verbatim the target notions of the problem statement
(short Weierstrass curves `E_{A,B} : y² = x³ + A x + B` in the box `|A| ≤ X^{1/3}`, `|B| ≤ X^{1/2}`).
The remaining ones fix the vocabulary of the proof:

* `coreCurves`, `midCurves`: curves with an integral point of abscissa `x ≤ 2 X^{1/6}`, resp.
  `2 X^{1/6} < x ≤ X^{1/2}` (the shallow ranges of §2, Lemma 2.1 and Proposition 2.2);
* `deepCurves`: curves all of whose integral points have `x > X^{1/2}` (the deep tail of §§5–6);
* `divisorCurves`: the divisor locus `𝒟(X)` of Proposition 5.1(1);
* binary quartic forms `F = Σ aᵢ x^{4-i} yⁱ` as coefficient vectors `a : Fin 5 → ℤ`, with
  `qeval`, the invariants `qI = I(F)`, `qJ = J(F)`, `qD = 4 I³ - J² = 27 Δ(F)`, the Hessian-type
  covariant `qK = 𝒦_F = (∂_{xy}F)² - (∂_{xx}F)(∂_{yy}F)`, the substitution `qcomp`
  (`F ↦ F(p x + q y, r x + w y)`), and the `2`-descent quartic `descentForm` of (5.1);
* `shellForm`: the dyadic shells of Proposition 6.1.
-/

@[expose] public section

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

/-! ## The four pieces of `𝓔_int(X)` -/

/-- Curves in `𝓔(X)` with an integral point of abscissa `x ≤ 2 X^{1/6}` (core range). -/
def coreCurves (X : ℝ) : Set (ℤ × ℤ) :=
  {p | p ∈ curvesUpTo X ∧ ∃ x y : ℤ, (x : ℝ) ≤ 2 * X ^ ((1 : ℝ) / 6) ∧
    y ^ 2 = x ^ 3 + p.1 * x + p.2}

/-- Curves in `𝓔(X)` with an integral point of abscissa `2 X^{1/6} < x ≤ X^{1/2}`
(intermediate range, Lemma 2.1). -/
def midCurves (X : ℝ) : Set (ℤ × ℤ) :=
  {p | p ∈ curvesUpTo X ∧ ∃ x y : ℤ, 2 * X ^ ((1 : ℝ) / 6) < (x : ℝ) ∧
    (x : ℝ) ≤ X ^ ((1 : ℝ) / 2) ∧ y ^ 2 = x ^ 3 + p.1 * x + p.2}

/-- `𝓔_int^{> X^{1/2}}(X)`: curves with an integral point, all of whose integral points have
abscissa `x > X^{1/2}` (deep tail, §§5–6). -/
def deepCurves (X : ℝ) : Set (ℤ × ℤ) :=
  {p | p ∈ integralCurvesUpTo X ∧ ∀ x y : ℤ, y ^ 2 = x ^ 3 + p.1 * x + p.2 →
    X ^ ((1 : ℝ) / 2) < (x : ℝ)}

/-- The divisor locus `𝒟(X) = {(A, B) ∈ 𝓔(X) : ∃ u ∈ ℤ \ {0}, 3 A u² + 9 B u = A²}`
(Proposition 5.1(1)). -/
def divisorCurves (X : ℝ) : Set (ℤ × ℤ) :=
  {p | p ∈ curvesUpTo X ∧ ∃ u : ℤ, u ≠ 0 ∧ 3 * p.1 * u ^ 2 + 9 * p.2 * u = p.1 ^ 2}

/-! ## Binary quartic forms `F(x, y) = a₀ x⁴ + a₁ x³ y + a₂ x² y² + a₃ x y³ + a₄ y⁴` -/

/-- Evaluation `F(x, y)` of the binary quartic form with coefficient vector `a`. -/
def qeval (a : Fin 5 → ℤ) (x y : ℤ) : ℤ :=
  a 0 * x ^ 4 + a 1 * x ^ 3 * y + a 2 * x ^ 2 * y ^ 2 + a 3 * x * y ^ 3 + a 4 * y ^ 4

/-- The invariant `I(F) = 12 a₀ a₄ - 3 a₁ a₃ + a₂²`. -/
def qI (a : Fin 5 → ℤ) : ℤ :=
  12 * a 0 * a 4 - 3 * a 1 * a 3 + a 2 ^ 2

/-- The invariant `J(F) = 72 a₀ a₂ a₄ + 9 a₁ a₂ a₃ - 27 a₀ a₃² - 27 a₁² a₄ - 2 a₂³`. -/
def qJ (a : Fin 5 → ℤ) : ℤ :=
  72 * a 0 * a 2 * a 4 + 9 * a 1 * a 2 * a 3 - 27 * a 0 * a 3 ^ 2 - 27 * a 1 ^ 2 * a 4 -
    2 * a 2 ^ 3

/-- `4 I(F)³ - J(F)² = 27 Δ(F)`, where `Δ(F)` is the discriminant of `F`. -/
def qD (a : Fin 5 → ℤ) : ℤ :=
  4 * qI a ^ 3 - qJ a ^ 2

/-- The covariant `𝒦_F(x, y) = (∂_{xy} F)² - (∂_{xx} F)(∂_{yy} F)`. -/
def qK (a : Fin 5 → ℤ) (x y : ℤ) : ℤ :=
  (3 * a 1 * x ^ 2 + 4 * a 2 * x * y + 3 * a 3 * y ^ 2) ^ 2 -
    (12 * a 0 * x ^ 2 + 6 * a 1 * x * y + 2 * a 2 * y ^ 2) *
      (2 * a 2 * x ^ 2 + 6 * a 3 * x * y + 12 * a 4 * y ^ 2)

/-- Coefficients of the substituted form `F(p x + q y, r x + w y)`: the coefficient of
`x^{4-k} y^k` is `Σᵢ aᵢ Σⱼ C(4-i, j) C(i, k-j) p^{4-i-j} q^j r^{i-(k-j)} w^{k-j}`. -/
def qcomp (a : Fin 5 → ℤ) (p q r w : ℤ) : Fin 5 → ℤ := fun k =>
  ∑ i : Fin 5, a i * ∑ j ∈ Finset.range (k.val + 1),
    (((4 - i.val).choose j * i.val.choose (k.val - j) : ℕ) : ℤ) *
      p ^ (4 - i.val - j) * q ^ j * r ^ (i.val - (k.val - j)) * w ^ (k.val - j)

/-- The monic `2`-descent quartic (5.1) attached to an integral point `(x, y)` of `E_{A,B}`:
`F̃(X₁, X₂) = X₁⁴ - 6 x X₁² X₂² + 8 y X₁ X₂³ - (4 A + 3 x²) X₂⁴`. -/
def descentForm (A x y : ℤ) : Fin 5 → ℤ :=
  ![1, 0, -6 * x, 8 * y, -(4 * A + 3 * x ^ 2)]

/-- Skewed size `U_sk = max(s⁻¹ |x₁|, s |x₂|)` of an integer vector at skewness `s`. -/
noncomputable def skewSize (s : ℝ) (x₁ x₂ : ℤ) : ℝ :=
  max (|(x₁ : ℝ)| / s) (s * |(x₂ : ℝ)|)

/-- The dyadic shell of Proposition 6.1: `a` is an integral quartic with `a₀ ≠ 0` representing `1`
at some `(x₁, x₂)`, with skewed coefficient bounds `|aᵢ| ≤ 400 X^{1/6} s^{2i-4}` for some skewness
`s ∈ [s₀, 2 s₀)`, and skewed size `U_sk(x₁, x₂) ∈ [W, 2W)`. -/
def shellForm (X s₀ W : ℝ) (a : Fin 5 → ℤ) : Prop :=
  ∃ (x₁ x₂ : ℤ) (s : ℝ), s₀ ≤ s ∧ s < 2 * s₀ ∧ a 0 ≠ 0 ∧ qeval a x₁ x₂ = 1 ∧
    (∀ i : Fin 5, |(a i : ℝ)| ≤ 400 * X ^ ((1 : ℝ) / 6) * s ^ (2 * (i.val : ℤ) - 4)) ∧
    W ≤ skewSize s x₁ x₂ ∧ skewSize s x₁ x₂ < 2 * W

end SilvermanElliptic
