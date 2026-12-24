module

public import Mathlib
public import Basic
public import Prelims
public import CoreCount
public import MidCount
public import DivisorLocus
public import Deep
public import SharpMordellDefs

/-! # Solution: `0%` of elliptic curves ordered by height have an integral point

Assembly of the sharp bound (1.8) `#𝓔_int(X) ≤ C X^{3/4}` from the four-piece cover
`𝓔_int(X) ⊆ core ∪ intermediate ∪ 𝒟(X) ∪ (deep tail \ 𝒟(X))`:
* `CoreCount`, `MidCount`: integral points of abscissa `x ≤ X^{1/2}` (§2, Lemma 2.1, Prop. 2.2);
* `DivisorLocus`: the divisor locus (Prop. 5.1(1));
* `Deep`: the deep tail (Props. 5.1(2), 5.3, 6.1), taking the single external input
  `SharpMordell.SharpMordellLineHeight` (the `LineHeightWith` component of the sharp Mordell
  height theorem of Alpöge, Anonymous & Claude (2026)) as an explicit hypothesis.
-/

@[expose] public section

namespace SilvermanElliptic

/-- Silverman's conjecture with power saving, conditional on the explicit `LineHeightWith`
component of the sharp Mordell height theorem of Alpöge, Anonymous & Claude (2026):
given `hAl : SharpMordell.SharpMordellLineHeight`, there is an absolute constant `C > 0` such that
for all real `X ≥ 1`, `𝓔_int(X)` is finite and `#𝓔_int(X) ≤ C · X^{3/4}`. -/
theorem main_target (hAl : SharpMordell.SharpMordellLineHeight) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      (integralCurvesUpTo X).Finite ∧
        ((integralCurvesUpTo X).ncard : ℝ) ≤ C * X ^ ((3 : ℝ) / 4) := by
  obtain ⟨C₁, hC₁, h₁⟩ := bound_of_eventually coreCurves (fun _ _ hp => hp.1) coreCurves_count
  obtain ⟨C₂, hC₂, h₂⟩ := bound_of_eventually midCurves (fun _ _ hp => hp.1) midCurves_count
  obtain ⟨C₃, hC₃, h₃⟩ :=
    bound_of_eventually divisorCurves (fun _ _ hp => hp.1) divisorCurves_count
  obtain ⟨C₄, hC₄, h₄⟩ := bound_of_eventually (fun X => deepCurves X \ divisorCurves X)
    (fun _ _ hp => hp.1.1.1) (deepGeneric_count hAl)
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, fun X hX => ?_⟩
  refine ⟨(curvesUpTo_finite X).subset fun _ hp => hp.1, ?_⟩
  have hfin : (coreCurves X ∪ midCurves X ∪ divisorCurves X ∪
      (deepCurves X \ divisorCurves X)).Finite :=
    (curvesUpTo_finite X).subset fun p hp => by
      rcases hp with ((hp | hp) | hp) | hp
      · exact hp.1
      · exact hp.1
      · exact hp.1
      · exact hp.1.1.1
  have hle : (integralCurvesUpTo X).ncard ≤
      (coreCurves X).ncard + (midCurves X).ncard + (divisorCurves X).ncard +
        (deepCurves X \ divisorCurves X).ncard :=
    (Set.ncard_le_ncard (integralCurves_subset_union X) hfin).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right
        ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)) _))
  have hle' : ((integralCurvesUpTo X).ncard : ℝ) ≤
      (coreCurves X).ncard + (midCurves X).ncard + (divisorCurves X).ncard +
        (deepCurves X \ divisorCurves X).ncard := by exact_mod_cast hle
  have := h₁ X hX; have := h₂ X hX; have := h₃ X hX; have := h₄ X hX
  nlinarith

end SilvermanElliptic
