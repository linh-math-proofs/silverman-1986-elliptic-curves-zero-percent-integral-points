# Review guide: Elliptic curves of bounded height with an integral point: a three-term asymptotic with period constants

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-24-000253](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000253&version=1)
- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25552531](https://doi.org/10.5281/zenodo.25552531)
- **Pinned toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577fe`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check the proof modules.** The checked theorem is an implication: `SilvermanElliptic.main_target` takes the explicit hypothesis [`SharpMordell.SharpMordellLineHeight`](Challenge.lean#L179) as a `Prop` argument, and Lean's kernel checks only that it implies the conclusion. Reading it as an unconditional result additionally requires establishing, as a mathematical obligation outside Lean, that this exact Lean formulation is true (for example, that it follows from the cited published theorem it restates); Lean, Comparator, and the anti-cheating scan do not check this.

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 195 | `ae05bd69fc2e7b174bfda89b1bc68e89b98d6c68bf08745529c8ee59e15c9446` |
| [`comparator.json`](comparator.json) | 6 | `68172b6a3efc4c064fe4b901b93836feb33f0dc00977d2855662f18e06a686da` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `SilvermanElliptic.main_target`
- **Explicit hypotheses (assumed, not proved):** [`SharpMordell.SharpMordellLineHeight`](Challenge.lean#L179)
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Computability.Ackermann
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Geometrically.Integral

@[expose] public section

/-! # Silverman's 1986 conjecture: `0%` of elliptic curves ordered by height have an integral point

Target (docket `#507 SilvermanElliptic`; framework of M. Bhargava–A. Shankar, *Binary quartic
forms having bounded invariants, and the boundedness of the average rank of elliptic curves*,
`arXiv:1006.1002`, where elliptic curves over `ℚ` are the short Weierstrass models
`E_{A,B} : y² = x³ + A x + B` with `(A, B) ∈ ℤ²`, `4A³ + 27B² ≠ 0`, ordered by naive height
`H(E_{A,B}) = max(4|A|³, 27B²)`; here we use the box `|A| ≤ X^{1/3}`, `|B| ≤ X^{1/2}` exactly as in
the problem specification): assuming the sharp Mordell line-height bound
`SharpMordell.SharpMordellLineHeight` (the `LineHeightWith` component of the sharp Mordell height
theorem of Alpöge, Anonymous & Claude (2026)), there is an absolute constant `C > 0` such that for
every real `X ≥ 1`, the number of pairs `(A, B)` in the box whose curve `E_{A,B}` has an integral
point is at most `C · X^{3/4}`.  Since the box contains `4 X^{5/6} + O(X^{1/2})` curves, this says
`0%` of curves have an integral point, with power saving `X^{-1/12}`.

This file is fully standalone with zero custom axioms: the external sharp Mordell line-height
hypothesis from Alpöge, Anonymous & Claude (2026) is stated explicitly in `SilvermanElliptic.SharpMordell`
and passed as the argument `hAl : SharpMordell.SharpMordellLineHeight` to `main_target`.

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

namespace SharpMordell

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain Polynomial
  IntermediateField

/-- Alpöge's `MilnorWood.diffHeight`: the logarithmic height of the vector of all pairwise
differences `y_i - y_j`. -/
noncomputable def diffHeight {F : Type} [instF : Field F] [instNF : NumberField F] {d : ℕ}
    (y : Fin d → F) : ℝ :=
  Height.logHeight fun p : Fin d × Fin d => y p.1 - y p.2

/-- Alpöge's `SmoothCurve.constants`: the structure map `R → K(X)` into the function field. -/
noncomputable def constants {R : Type} [instR : CommRing R] {X : Scheme.{0}} [instX : IsIntegral X]
    (t : X ⟶ Spec (.of R)) : R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

/-- Alpöge's `SmoothCurve.localRing`: the image of the stalk at `x` in the function field. -/
noncomputable def localRing {X : Scheme.{0}} [instX : IsIntegral X] (x : X) :
    Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

/-- Alpöge's `SmoothCurve F`: a smooth proper geometrically integral curve over `F`. -/
structure SmoothCurve (F : Type) [instF : Field F] : Type 1 where
  /-- The underlying scheme. -/
  X : Scheme.{0}
  /-- The structure morphism. -/
  hom : X ⟶ Spec (.of F)
  /-- Smooth of relative dimension `1`. -/
  [smooth : SmoothOfRelativeDimension 1 hom]
  /-- Proper. -/
  [proper : IsProper hom]
  /-- Geometrically integral. -/
  [integral : GeometricallyIntegral hom]

/-- A smooth curve over a field is an integral scheme (Alpöge's `IsIntegral C.X` instance). -/
theorem SmoothCurve.isIntegral {F : Type} [instF : Field F] (C : SmoothCurve F) :
    IsIntegral C.X :=
  haveI := C.integral
  GeometricallyIntegral.isIntegral_of_subsingleton C.hom

/-- Alpöge's `SmoothCurve.field`: the function field of the curve. -/
abbrev SmoothCurve.field {F : Type} [instF : Field F] (C : SmoothCurve F) : Type :=
  haveI := C.isIntegral
  C.X.functionField

/-- Alpöge's `SmoothCurve.Point`: an `F`-rational point (section of the structure map). -/
def SmoothCurve.Point {F : Type} [instF : Field F] (C : SmoothCurve F) : Type :=
  {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

/-- Alpöge's `Point.centre`: the scheme point underlying a rational point. -/
noncomputable def SmoothCurve.Point.centre {F : Type} [instF : Field F] {C : SmoothCurve F}
    (x : C.Point) : C.X :=
  x.1 (IsLocalRing.closedPoint F)

/-- Alpöge's `VanishesAt x f`: the rational function `f` vanishes at `x`. -/
def VanishesAt {X : Scheme.{0}} [instX : IsIntegral X] (x : X) (f : X.functionField) : Prop :=
  ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), algebraMap _ X.functionField a = f

/-- Alpöge's `HasEtaleReduction C T O`: `C` has a smooth proper model over `O` in which the
closure of `T` is étale over `O`. -/
def HasEtaleReduction {F : Type} [instF : Field F] (C : SmoothCurve F) (T : Set C.X)
    (O : ValuationSubring F) : Prop :=
  ∃ (𝒳 Z : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (z : Z ⟶ 𝒳), Smooth t ∧ IsProper t ∧
    IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype)) ∧ IsClosedImmersion z ∧
      Etale (z ≫ t) ∧ i ⁻¹' Set.range z = T

/-- Alpöge's `Pair F`: a curve with a rational point `x` and a finite set `Δ` of closed points
not containing `x`. -/
structure Pair (F : Type) [instF : Field F] : Type 1 where
  /-- The curve. -/
  C : SmoothCurve F
  /-- The marked rational point. -/
  x : C.Point
  /-- The finite set of closed points. -/
  Δ : Finset C.X
  /-- Points of `Δ` are closed. -/
  closed : ∀ y ∈ Δ, IsClosed {y}
  /-- `x` is not in `Δ`. -/
  off : x.centre ∉ Δ

/-- Alpöge's `Pair.IsGoodAt O`: étale reduction of `{x} ∪ Δ` at `O`. -/
def Pair.IsGoodAt {F : Type} [instF : Field F] (P : Pair F) (O : ValuationSubring F) : Prop :=
  HasEtaleReduction P.C (insert P.x.centre P.Δ) O

/-- Alpöge's `Pair.IsPolynomial u f`: `u` is a coordinate with pole at `x` and `Δ` is cut out
by the monic polynomial `f` in `u`. -/
def Pair.IsPolynomial {F : Type} [instF : Field F] (P : Pair F) (u : P.C.field) (f : F[X]) :
    Prop :=
  haveI := P.C.isIntegral
  letI : Algebra F P.C.field := (constants P.C.hom).toAlgebra
  F⟮u⟯ = ⊤ ∧ u ∉ localRing P.x.centre ∧ f.Monic ∧
    ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, VanishesAt y (aeval u p)

/-- Alpöge's `Pair.IsGoodOutside S`: good étale reduction at every prime outside `S`. -/
def Pair.IsGoodOutside {F : Type} [instF : Field F] [instNF : NumberField F] (P : Pair F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ l ∉ S, P.IsGoodAt (l.valuation F).valuationSubring

/-- Alpöge's `bound S a b B = a ∑_{l ∈ S} log N(l) + b log |disc F| + B`. -/
noncomputable def bound {F : Type} [instF : Field F] [instNF : NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (a b B : ℝ) : ℝ :=
  a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B

/-- Alpöge's `LineHeightWith n r a b B` (verbatim). -/
def LineHeightWith (n r : ℕ) (a b B : ℝ) : Prop :=
  ∀ (F E : Type) [instF : Field F] [instNF : NumberField F] [instE : Field E]
    [instNE : NumberField E] [instA : Algebra F E] (P : Pair F) u f (α : Fin n → E) S,
    finrank ℚ F ≤ r → P.IsPolynomial u f →
      f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i)) → P.IsGoodOutside S →
        diffHeight α / finrank F E ≤ bound S a b B

/-- The `LineHeightWith` component of Alpöge, Anonymous & Claude (2026)
(`Alpoge.SharpMordellConjecture.statement`, first conjunct of `HeightAckermannBounds`,
with constants `1 + 1/(s+1)` and `ack 16 (s + 5)`). -/
def SharpMordellLineHeight : Prop :=
  ∀ s : ℕ, ∀ n ≤ s,
    LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))

end SharpMordell

/-- Silverman's conjecture with power saving, conditional on the explicit `LineHeightWith`
component of the sharp Mordell height theorem of Alpöge, Anonymous & Claude (2026):
given `hAl : SharpMordell.SharpMordellLineHeight`, there is an absolute constant `C > 0` such that
for all real `X ≥ 1`, `𝓔_int(X)` is finite and `#𝓔_int(X) ≤ C · X^{3/4}`. -/
theorem main_target (hAl : SharpMordell.SharpMordellLineHeight) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      (integralCurvesUpTo X).Finite ∧
        ((integralCurvesUpTo X).ncard : ℝ) ≤ C * X ^ ((3 : ℝ) / 4) := by
  sorry

end SilvermanElliptic
```

## 2. Dictionary to the paper and mechanization boundary

| Lean | Paper |
|---|---|
| `SilvermanElliptic.curvesUpTo` | E(X) |
| `SilvermanElliptic.integralCurvesUpTo` | E_int(X) |
| `SilvermanElliptic.main_target` | final clause of Theorem 1.1 (uniform bound #E_int(X) ≤ C X^{3/4} for all X ≥ 1, plus finiteness of E_int(X)), under SharpMordellLineHeight instead of Hypothesis H; a uniform form of the upper bound in Le26 Theorem D |
| `SilvermanElliptic.coreCurves` | curves with an integral point of abscissa ≤ 2X^{1/6} (crude version of the range of Proposition 3.2) |
| `SilvermanElliptic.midCurves` | curves with an integral point of abscissa in (2X^{1/6}, X^{1/2}] (crude version of Proposition 3.2 and Lemma 3.1) |
| `SilvermanElliptic.divisorCurves` | divisor locus D(X), Proposition 7.1(a) |
| `SilvermanElliptic.deepCurves` | curves all of whose integral points have x > X^{1/2} (Proposition 7.5) |
| `SilvermanElliptic.descentForm` | 2-descent quartic of Proposition 7.1(b) |
| `SilvermanElliptic.deepGeneric_count` | O(X^{3/4}) bound for deepCurves \ divisorCurves (weaker than Proposition 7.5's O_ε(X^{5/8+ε}); proved via O(X^{7/10}) shell bounds) |
| `SilvermanElliptic.SharpMordell.SharpMordellLineHeight` | explicit hypothesis hAl of main_target (not an axiom): the LineHeightWith component of Alpöge et al. (2026) for all n ≤ s over number fields of degree ≤ s; broader than Hypothesis H |
| `SilvermanElliptic.line_diffHeight_bound` | height bound for the roots of a monic separable polynomial with good reduction outside S, deduced from SharpMordellLineHeight (the role Hypothesis H plays in the note, without irreducibility) |
| `SilvermanElliptic.height_cap` | Proposition 7.3 (skewed height cap), at s_* = 49 with exponent 7/24 + 1/100, for integral quartics with a_0 ≠ 0 and Δ(F) ≠ 0 (irreducibility not assumed) |

- **Formalized scope:** Lean proves SilvermanElliptic.main_target: assuming the explicit hypothesis SharpMordellLineHeight (stated in Challenge.lean; the LineHeightWith component of Alpöge's sharp height bound), there is C > 0 such that for every real X ≥ 1 the set E_int(X) is finite and #E_int(X) ≤ C·X^{3/4}. Comparator's permitted axioms are propext, Quot.sound and Classical.choice; there are no custom axioms. This is a uniform form of the upper bound in Le26 Theorem D, and the final clause of Theorem 1.1 of the accompanying note under a broader height hypothesis. The three-term asymptotic is not formalized.
- **Mechanization boundary:** Mechanized: SilvermanElliptic.main_target, which takes hAl : SilvermanElliptic.SharpMordell.SharpMordellLineHeight as an explicit hypothesis of the checked theorem and proves that there is C > 0 such that for every real X ≥ 1 the set E_int(X) is finite and #E_int(X) ≤ C X^{3/4}. SharpMordellLineHeight is a proposition defined in Challenge.lean with the same definitional content as the LineHeightWith component (first conjunct of HeightAckermannBounds) of Alpoge.SharpMordellConjecture.statement (Alpöge, Anonymous and Claude, Formal proofs of 41 statements, https://alpo.ge/). It is not an axiom, and this repository neither imports Alpöge's development nor derives the hypothesis from it (the AlpogeBridge module named in the SharpMordellDefs.lean docstring is not part of this repository), so the result is verified conditionally on this hypothesis. Comparator's permitted axioms are exactly three: propext; Quot.sound; Classical.choice. Prose only: the exact three-term asymptotic #E_int(X) = c_Silv X^{3/4} − c_2^* X^{2/3} log X + c_3^* X^{2/3} + O(X^{2/3−1/432}), the constants c_Silv, c_2^*, c_3^*, the density expansion, and the sharper deep-tail bound O_ε(X^{5/8+ε}). Imported in the prose manuscript: Hypothesis H (Alpöge et al. 2026), Landau's inequality, standard divisor and exponential-sum lemmas (Fejér kernel, Kusmin–Landau, van der Corput).
- **Statement divergences from source paper:** Height hypothesis: Theorem 1.1 assumes Hypothesis H, a height inequality for monic irreducible integral quartics over Q. main_target instead assumes the broader SharpMordellLineHeight (Alpöge's LineHeightWith for every degree n ≤ s over number fields of degree ≤ s) and applies it, through line_diffHeight_bound, at n = 4 and F = Q to a monic separable quartic without requiring irreducibility. The conclusion agrees with the uniform-bound clause of Theorem 1.1, but the verified proof does not show that Hypothesis H alone suffices. Statement and proof: Lean formalizes only the uniform bound #E_int(X) ≤ C X^{3/4}. It bounds the range x ≤ X^{1/2} by direct crude counts (core x ≤ 2X^{1/6} and intermediate 2X^{1/6} < x ≤ X^{1/2}) instead of the first-moment evaluation (Proposition 3.2), and it does not formalize the deficit reduction, pinch-window bound, pair and collinear-triple asymptotics, inclusion–exclusion bridge or non-collinear triple bound (Sections 4–6), so none of the constants c_Silv, c_2^*, c_3^* is formalized. For the deep tail, Deep.lean proves #(deepCurves X \ divisorCurves X) = O(X^{3/4}) via O(X^{7/10}) shell bounds at s_* = 49, not the paper's sharper O_ε(X^{5/8+ε}) bound of Proposition 7.5. Lean uses only the no-integer-root half of the irreducibility argument. Reduction and shell constants are explicit in Lean (e.g. |a_i| ≤ 400 X^{1/6} s^{2i−4}).

## 3. Proof architecture and module map

Fix β = 1/150, W_1 = X^{1/3+β}, U_0 = 8X^{1/210}·X^{1/6}. (1) The first moment S_+(X;W_1) of integral points with |x| ≤ W_1, y > 0 is evaluated by lattice counting in fibres over x, giving c_Silv X^{3/4} + O(X^{2/3−β/2}). (2) The overcount S_+ − #E_int^{≤W} is monotone in W; its increase from U_0 to W_1 is bounded by pairs with one point beyond U_0, controlled by fibre counts plus, in the pinch window x_1 ≈ x_2 ≈ X^{1/3}, Fejér detection of the chord integrality conditions and a Wronskian-based van der Corput bound, giving X^{13/21+16β/3}. (3) At U_0 an exact inclusion–exclusion inequality sandwiches the overcount between M_+ − M_3^col and the same minus non-collinear triples. M_+ is counted by the chord bijection (x_1,q,g,m_2,m_1) with Möbius/parity weight σ_*(k), lattice-to-area via clipped variation, the Jacobian identity Area = ½X^{1/3}W, and a hyperbola asymptotic for Σσ_*, giving c_2^* X^{2/3} log X + c_{2,0} X^{2/3}. Collinear triples are lattice points in a 4D region whose volume equals c_col by an S_3-invariance of the chord measure on E_{a,b}(R)^2. Non-collinear triples are O(X^{2/3−1/432}) by an ellipse identity and six chord congruences. (4) Abscissae in (W_1, X^{1/2}] are counted crudely. (5) For curves whose points all exceed X^{1/2}, the point of least abscissa gives the irreducible 2-descent quartic (off rational 2-torsion and the divisor locus); a skewed GL_2(Z) reduction gives a form representing 1 at a primitive vector of skewed size U with x ≪ H_0^2 U^4; Hypothesis H caps U ≪ X^{11/24+ε}; and a dyadic count of (form, vector) pairs, using divisors of a_0 x_1^4 − 1 in the large-U regime, gives O(X^{5/8+ε}).

Total Lean source: **21 modules** (**9,549 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Basic.lean`](Basic.lean) | 114 | Basic: shared definitions for the `O(X^{3/4})` bound on elliptic curves with an integral point — `HasIntegralPoint` (L28), `curvesUpTo` (L33), `integralCurvesUpTo` (L38), `coreCurves` (L44), `midCurves` (L50), `deepCurves` (L56), +10 more |
| [`Challenge.lean`](Challenge.lean) | 195 | Silverman's 1986 conjecture: `0%` of elliptic curves ordered by height have an integral point — `HasIntegralPoint` (L52), `curvesUpTo` (L57), `integralCurvesUpTo` (L62), `diffHeight` (L72), `constants` (L77), `localRing` (L82), +15 more |
| [`CoreCount.lean`](CoreCount.lean) | 283 | CoreCount: curves with an integral point of abscissa `x ≤ 2 X^{1/6}` (core range of — `coreCurves_count` (L166) |
| [`Deep.lean`](Deep.lean) | 274 | Deep: the generic deep tail `𝓔_int^{> X^{1/2}}(X) \ 𝒟(X)` has `O(X^{3/4})` elements — `deepGeneric_count` (L221) |
| [`DeepCount.lean`](DeepCount.lean) | 268 | DeepCount: Proposition 6.1 — dyadic decomposition in skewness `s` and skewed size `U_sk` — `deep_count` (L127) |
| [`Descent.lean`](Descent.lean) | 236 | Descent: the `\|x_*\|`-minimal integral `2`-descent (Proposition 5.1(2)) — minimal integral — `deep_exists_min_point` (L14), `descent_real_root` (L28), `descent_no_int_root` (L134) |
| [`DivisorBound.lean`](DivisorBound.lean) | 76 | DivisorBound: the divisor bound `τ(m) ≤ C_ε m^ε` (Lemma 1.1(3), (1.11)) — `card_divisors_le_rpow` (L41) |
| [`DivisorLocus.lean`](DivisorLocus.lean) | 155 | DivisorLocus: the divisor locus `𝒟(X)` has `O(X^{3/4})` elements (Proposition 5.1(1)) — `divisorCurves_count` (L27) |
| [`HeightCap.lean`](HeightCap.lean) | 1805 | HeightCap: the `LineHeightWith` height cap of Proposition 5.3(2) — `height_cap` (L1167) |
| [`LatticeReduction.lean`](LatticeReduction.lean) | 291 | LatticeReduction: Gauss reduction of a unimodular planar lattice (Proposition 5.3(1)) — — `lattice_reduction` (L156) |
| [`MidCount.lean`](MidCount.lean) | 562 | MidCount: curves with an integral point of abscissa `2 X^{1/6} < x ≤ X^{1/2}` — `midCurves_count` (L370) |
| [`Prelims.lean`](Prelims.lean) | 105 | Prelims: finiteness and size of the box `𝓔(X)`, the four-piece cover of `𝓔_int(X)`, and the — `curvesUpTo_finite` (L14), `curvesUpTo_mono` (L42), `integralCurves_subset_union` (L50), `bound_of_eventually` (L69) |
| [`ProjLineHeight.lean`](ProjLineHeight.lean) | 2483 | Section 1: Projective Line `ℙ¹_R` and Standard Affine Charts — `P1Graded` (L17), `projLine` (L26), `degZeroEquiv` (L30), `degZeroEquiv_apply_val` (L55), `projLineToSpec` (L59), `X0_mem_deg1` (L62), +83 more |
| [`QuarticAlgebra.lean`](QuarticAlgebra.lean) | 428 | QuarticAlgebra: polynomial identities for binary quartic forms — substitution covariance — `qeval_qcomp` (L61), `qI_qcomp` (L194), `qJ_qcomp` (L207), `qD_qcomp` (L220), `qK_qcomp` (L226), `qeval_descentForm_one_zero` (L243), +7 more |
| [`QuotientBound.lean`](QuotientBound.lean) | 273 | QuotientBound: skewed Dedekind–Gauss quotients (Lemma 5.2(2)) — two forms representing `1` at — `quotient_bound` (L88) |
| [`RealNormalForm.lean`](RealNormalForm.lean) | 212 | RealNormalForm: `SL₂^±(ℝ)`-normal form `H (x³ y - I/(3H²) x y³ - J/(27H³) y⁴)` of a real — `rqeval` (L14), `real_normal_form` (L92) |
| [`Reduction.lean`](Reduction.lean) | 459 | Reduction: self-contained real-root `GL₂(ℤ)` reduction (Proposition 5.3(1)) — every — `gl2_reduction` (L346) |
| [`SharpMordellDefs.lean`](SharpMordellDefs.lean) | 152 | SharpMordellDefs: the `LineHeightWith` component of Alpöge's sharp Mordell theorem — `diffHeight` (L40), `constants` (L45), `localRing` (L50), `SmoothCurve` (L55), `SmoothCurve.isIntegral` (L68), `SmoothCurve.field` (L74), +11 more |
| [`ShellLarge.lean`](ShellLarge.lean) | 641 | ShellLarge: Regime E of Proposition 6.1 — shells with `W ≥ 10⁶ X^{1/6}` (so `q₀ = q₁ = 0` and — `shell_large_count` (L269) |
| [`ShellSmall.lean`](ShellSmall.lean) | 474 | ShellSmall: Regime A1 of Proposition 6.1 — shells with `U_sk ∈ [W, 2W)`, — `shell_small_count` (L368) |
| [`Solution.lean`](Solution.lean) | 63 | Solution: `0%` of elliptic curves ordered by height have an integral point — `main_target` (L31) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=21 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **Palomar Registry:** Independently verified and registered as [`PALOMAR-2026-12-24-000253`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000253&version=1).
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`fc4f59e577`), `plausible` (`054b228ce0`), `LeanSearchClient` (`4fb58e749e`), `importGraph` (`8370c640af`), `proofwidgets` (`2f0f3520da`), `aesop` (`66ff77cf0c`), `Qq` (`ff055a2fcc`), `batteries` (`b4b25a3886`), `Cli` (`50810f72af`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.36.0` kernel.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.
- For an unconditional reading only: the truth of the explicit hypothesis [`SharpMordell.SharpMordellLineHeight`](Challenge.lean#L179) as formulated in [`Challenge.lean`](Challenge.lean).

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms SilvermanElliptic.main_target'
```
