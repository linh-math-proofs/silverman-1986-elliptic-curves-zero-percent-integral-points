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
