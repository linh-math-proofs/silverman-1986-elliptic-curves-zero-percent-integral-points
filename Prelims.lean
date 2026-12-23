module

public import Mathlib
public import Basic

/-! # Prelims: finiteness and size of the box `𝓔(X)`, the four-piece cover of `𝓔_int(X)`, and the
extension of an eventual `O(X^{3/4})` bound to all `X ≥ 1` (§2, small-`X` reduction) -/

@[expose] public section

namespace SilvermanElliptic

/-- `𝓔(X)` is finite (it lies in the box `[-X^{1/3}, X^{1/3}] × [-X^{1/2}, X^{1/2}]`). -/
theorem curvesUpTo_finite (X : ℝ) : (curvesUpTo X).Finite := by
  let N : ℤ := ⌈X ^ ((1 : ℝ) / 3)⌉
  let M : ℤ := ⌈X ^ ((1 : ℝ) / 2)⌉
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-M) M)).subset ?_
  intro p hp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 : -(N : ℝ) ≤ (p.1 : ℝ) := by
      have hceil : X ^ ((1 : ℝ) / 3) ≤ (N : ℝ) := Int.le_ceil _
      have habs := (abs_le.mp hp.2.1).1
      linarith
    exact_mod_cast h1
  · have h1 : (p.1 : ℝ) ≤ (N : ℝ) := by
      have hceil : X ^ ((1 : ℝ) / 3) ≤ (N : ℝ) := Int.le_ceil _
      have habs := (abs_le.mp hp.2.1).2
      linarith
    exact_mod_cast h1
  · have h2 : -(M : ℝ) ≤ (p.2 : ℝ) := by
      have hceil : X ^ ((1 : ℝ) / 2) ≤ (M : ℝ) := Int.le_ceil _
      have habs := (abs_le.mp hp.2.2).1
      linarith
    exact_mod_cast h2
  · have h2 : (p.2 : ℝ) ≤ (M : ℝ) := by
      have hceil : X ^ ((1 : ℝ) / 2) ≤ (M : ℝ) := Int.le_ceil _
      have habs := (abs_le.mp hp.2.2).2
      linarith
    exact_mod_cast h2

/-- `𝓔(X)` is monotone in `X ≥ 0`. -/
theorem curvesUpTo_mono {X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) : curvesUpTo X ⊆ curvesUpTo Y := by
  intro p hp
  refine ⟨hp.1, hp.2.1.trans ?_, hp.2.2.trans ?_⟩
  · exact Real.rpow_le_rpow hX hXY (by norm_num)
  · exact Real.rpow_le_rpow hX hXY (by norm_num)

/-- Cover of `𝓔_int(X)` by the core range, the intermediate range, the divisor locus `𝒟(X)`, and the
generic deep tail `𝓔_int^{> X^{1/2}}(X) \ 𝒟(X)`. -/
theorem integralCurves_subset_union (X : ℝ) :
    integralCurvesUpTo X ⊆
      coreCurves X ∪ midCurves X ∪ divisorCurves X ∪ (deepCurves X \ divisorCurves X) := by
  intro p hp
  by_cases hsmall : ∃ x y : ℤ, y ^ 2 = x ^ 3 + p.1 * x + p.2 ∧ (x : ℝ) ≤ X ^ ((1 : ℝ) / 2)
  · rcases hsmall with ⟨x, y, hxy, hx⟩
    by_cases hcore : (x : ℝ) ≤ 2 * X ^ ((1 : ℝ) / 6)
    · left; left; left
      exact ⟨hp.1, x, y, hcore, hxy⟩
    · left; left; right
      exact ⟨hp.1, x, y, lt_of_not_ge hcore, hx, hxy⟩
  · push Not at hsmall
    by_cases hdiv : p ∈ divisorCurves X
    · left; right; exact hdiv
    · right
      exact ⟨⟨hp, hsmall⟩, hdiv⟩

/-- An eventual bound `#S(X) ≤ C X^{3/4}` (`X ≥ X₀`) for a family `S(X) ⊆ 𝓔(X)` extends to all
`X ≥ 1` with a larger positive constant, since `#𝓔(X) ≤ #𝓔(X₀)` is bounded for `1 ≤ X ≤ X₀`. -/
theorem bound_of_eventually (S : ℝ → Set (ℤ × ℤ)) (hS : ∀ X, S X ⊆ curvesUpTo X)
    (h : ∃ C X₀ : ℝ, ∀ X ≥ X₀, ((S X).ncard : ℝ) ≤ C * X ^ ((3 : ℝ) / 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ((S X).ncard : ℝ) ≤ C * X ^ ((3 : ℝ) / 4) := by
  rcases h with ⟨C, X₀, hC⟩
  let X₁ : ℝ := max X₀ 1
  let N : ℝ := ((curvesUpTo X₁).ncard : ℝ)
  refine ⟨max C 0 + N + 1, by positivity, ?_⟩
  intro X hX
  have hXpos : 0 ≤ X := by linarith
  have hpow_ge : 1 ≤ X ^ ((3 : ℝ) / 4) := Real.one_le_rpow hX (by norm_num)
  have hpow_nonneg : 0 ≤ X ^ ((3 : ℝ) / 4) := by linarith
  by_cases hlarge : X₁ ≤ X
  · have hX₀ : X₀ ≤ X := (le_max_left X₀ 1).trans hlarge
    calc ((S X).ncard : ℝ)
        ≤ C * X ^ ((3 : ℝ) / 4) := hC X hX₀
      _ ≤ max C 0 * X ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) hpow_nonneg
      _ ≤ (max C 0 + N + 1) * X ^ ((3 : ℝ) / 4) := by
          refine mul_le_mul_of_nonneg_right ?_ hpow_nonneg
          have hN : 0 ≤ N := Nat.cast_nonneg _
          linarith
  · have hle : X ≤ X₁ := le_of_not_ge hlarge
    have hsub : S X ⊆ curvesUpTo X₁ := (hS X).trans (curvesUpTo_mono hXpos hle)
    have hcard : (S X).ncard ≤ (curvesUpTo X₁).ncard :=
      Set.ncard_le_ncard hsub (curvesUpTo_finite X₁)
    have hcardR : ((S X).ncard : ℝ) ≤ N := Nat.cast_le.mpr hcard
    have hC' : N ≤ max C 0 + N + 1 := by
      have hmax : 0 ≤ max C 0 := le_max_right C 0
      linarith
    calc ((S X).ncard : ℝ)
        ≤ N := hcardR
      _ ≤ max C 0 + N + 1 := hC'
      _ = (max C 0 + N + 1) * 1 := (mul_one _).symm
      _ ≤ (max C 0 + N + 1) * X ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)

end SilvermanElliptic
