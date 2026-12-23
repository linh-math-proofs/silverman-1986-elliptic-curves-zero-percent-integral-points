module

public import Mathlib
public import Basic

/-! # CoreCount: curves with an integral point of abscissa `x ≤ 2 X^{1/6}` (core range of
Proposition 2.2): at most `O(X^{3/4})` of them

This module proves the upper bound `#{ (A, B) ∈ 𝓔(X) : ∃ (x, y) ∈ E_{A,B}(ℤ), x ≤ 2 X^{1/6} }
≤ 45 X^{3/4}` for all `X ≥ 1` (equation (2.2) and the core range of Proposition 2.2).
-/

@[expose] public section

namespace SilvermanElliptic

/-- Lower bound on the abscissa of any integral point on `E_{A,B}` in the box `𝓔(X)`
(equation (2.2)): if `|A| ≤ X^{1/3}`, `|B| ≤ X^{1/2}`, and `y² = x³ + A x + B`, then
`x > -2 X^{1/6}`. -/
private lemma core_x_lower_bound {X : ℝ} (hX : 1 ≤ X) {A B x y : ℤ}
    (hA : |(A : ℝ)| ≤ X ^ ((1 : ℝ) / 3))
    (hB : |(B : ℝ)| ≤ X ^ ((1 : ℝ) / 2))
    (hy : y ^ 2 = x ^ 3 + A * x + B) :
    -2 * X ^ ((1 : ℝ) / 6) < (x : ℝ) := by
  by_contra hle
  push Not at hle
  have hXpos : 0 < X := by linarith
  set r1 : ℝ := X ^ ((1 : ℝ) / 6)
  set r2 : ℝ := X ^ ((1 : ℝ) / 3)
  set r3 : ℝ := X ^ ((1 : ℝ) / 2)
  have hr1_pos : 0 < r1 := Real.rpow_pos_of_pos hXpos _
  have hr2_pos : 0 < r2 := Real.rpow_pos_of_pos hXpos _
  have hr3_pos : 0 < r3 := Real.rpow_pos_of_pos hXpos _
  have hr1_sq : r1 ^ 2 = r2 := by
    change (X ^ ((1 : ℝ) / 6)) ^ 2 = X ^ ((1 : ℝ) / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    norm_num
  have hr1_r2 : r1 * r2 = r3 := by
    change X ^ ((1 : ℝ) / 6) * X ^ ((1 : ℝ) / 3) = X ^ ((1 : ℝ) / 2)
    rw [← Real.rpow_add hXpos]
    norm_num
  set t : ℝ := -(x : ℝ)
  have ht : 2 * r1 ≤ t := by linarith
  have ht_pos : 0 < t := by linarith
  have ht_sq : 4 * r2 ≤ t ^ 2 := by
    calc 4 * r2 = (2 * r1) ^ 2 := by rw [← hr1_sq]; ring
      _ ≤ t ^ 2 := by gcongr
  have hAx : (A : ℝ) * (x : ℝ) ≤ r2 * t := by
    calc (A : ℝ) * (x : ℝ) = -(A : ℝ) * t := by simp [t]
      _ ≤ |(A : ℝ)| * t := by
          have : -(A : ℝ) ≤ |(A : ℝ)| := neg_le_abs _
          nlinarith
      _ ≤ r2 * t := by gcongr
  have hB' : (B : ℝ) ≤ r3 := (le_abs_self _).trans hB
  have hy_real : (y : ℝ) ^ 2 = (x : ℝ) ^ 3 + (A : ℝ) * (x : ℝ) + (B : ℝ) := by
    exact_mod_cast hy
  have hx3 : (x : ℝ) ^ 3 = -t ^ 3 := by
    change (x : ℝ) ^ 3 = -(-(x : ℝ)) ^ 3
    ring
  have h_neg : (x : ℝ) ^ 3 + (A : ℝ) * (x : ℝ) + (B : ℝ) < 0 := by
    calc (x : ℝ) ^ 3 + (A : ℝ) * (x : ℝ) + (B : ℝ)
        ≤ -t * (t ^ 2 - r2) + r3 := by linarith
      _ ≤ -2 * r1 * (3 * r2) + r3 := by nlinarith
      _ = -5 * r3 := by linarith [hr1_r2]
      _ < 0 := by linarith
  nlinarith [sq_nonneg (y : ℝ)]

/-- For fixed `(x, A)` with `c = x³ + A x`, the nonnegative integers `y` satisfying
`|y² - c| ≤ X^{1/2}` number at most `3 X^{1/4}` for all `X ≥ 1`. -/
private noncomputable def yCandidates (X : ℝ) (x A : ℤ) : Finset ℤ :=
  let c : ℤ := x ^ 3 + A * x
  let r3 : ℝ := X ^ ((1 : ℝ) / 2)
  let U : ℤ := ⌊Real.sqrt (max 0 ((c : ℝ) + r3))⌋
  (Finset.Icc 0 U).filter fun y => |((y ^ 2 - c : ℤ) : ℝ)| ≤ r3

private lemma mem_yCandidates {X : ℝ} {x A y : ℤ}
    (hy0 : 0 ≤ y)
    (hB : |((y ^ 2 - (x ^ 3 + A * x) : ℤ) : ℝ)| ≤ X ^ ((1 : ℝ) / 2)) :
    y ∈ yCandidates X x A := by
  simp only [yCandidates, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨hy0, ?_⟩, hB⟩
  apply Int.le_floor.mpr
  have hle : (y : ℝ) ^ 2 ≤ ((x ^ 3 + A * x : ℤ) : ℝ) + X ^ ((1 : ℝ) / 2) := by
    have := (abs_le.mp hB).2
    push_cast at this ⊢
    linarith
  have hle' : (y : ℝ) ^ 2 ≤ max 0 (((x ^ 3 + A * x : ℤ) : ℝ) + X ^ ((1 : ℝ) / 2)) :=
    hle.trans (le_max_right _ _)
  have hy0r : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy0
  calc (y : ℝ) = Real.sqrt ((y : ℝ) ^ 2) := (Real.sqrt_sq hy0r).symm
    _ ≤ Real.sqrt (max 0 (((x ^ 3 + A * x : ℤ) : ℝ) + X ^ ((1 : ℝ) / 2))) :=
        Real.sqrt_le_sqrt hle'

private lemma card_yCandidates_le {X : ℝ} (hX : 1 ≤ X) (x A : ℤ) :
    ((yCandidates X x A).card : ℝ) ≤ 3 * X ^ ((1 : ℝ) / 4) := by
  have hXpos : 0 < X := by linarith
  set r3 : ℝ := X ^ ((1 : ℝ) / 2)
  set r4 : ℝ := X ^ ((1 : ℝ) / 4)
  have hr3_nonneg : 0 ≤ r3 := Real.rpow_nonneg hXpos.le _
  have hr4_ge_one : 1 ≤ r4 := Real.one_le_rpow hX (by norm_num)
  have hr4_sq : r4 ^ 2 = r3 := by
    change (X ^ ((1 : ℝ) / 4)) ^ 2 = X ^ ((1 : ℝ) / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    norm_num
  set S : Finset ℤ := yCandidates X x A
  by_cases hS : S.Nonempty
  · set m : ℤ := S.min' hS
    set M : ℤ := S.max' hS
    have hm : m ∈ S := Finset.min'_mem S hS
    have hM : M ∈ S := Finset.max'_mem S hS
    have hm_data := Finset.mem_filter.mp hm
    have hM_data := Finset.mem_filter.mp hM
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hm_data.1).1
    have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hM_data.1).1
    have hm_le_M : m ≤ M := Finset.min'_le S M hM
    have h_sub : S ⊆ Finset.Icc m M := fun y hy =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S y hy, Finset.le_max' S y hy⟩
    have h_card_int : (S.card : ℝ) ≤ (M : ℝ) - (m : ℝ) + 1 := by
      have hc : S.card ≤ (Finset.Icc m M).card := Finset.card_le_card h_sub
      have hIcc : ((Finset.Icc m M).card : ℝ) = (M : ℝ) - (m : ℝ) + 1 := by
        rw [Int.card_Icc]
        have : (0 : ℤ) ≤ M + 1 - m := by omega
        exact_mod_cast (Int.toNat_of_nonneg this) |>.trans (by ring)
      calc (S.card : ℝ) ≤ ((Finset.Icc m M).card : ℝ) := by exact_mod_cast hc
        _ = (M : ℝ) - (m : ℝ) + 1 := hIcc
    have hm_low : ((x ^ 3 + A * x : ℤ) : ℝ) - r3 ≤ (m : ℝ) ^ 2 := by
      have := (abs_le.mp hm_data.2).1
      push_cast at this ⊢
      linarith
    have hM_high : (M : ℝ) ^ 2 ≤ ((x ^ 3 + A * x : ℤ) : ℝ) + r3 := by
      have := (abs_le.mp hM_data.2).2
      push_cast at this ⊢
      linarith
    have hdiff_sq : ((M : ℝ) - (m : ℝ)) ^ 2 ≤ (2 * r4) ^ 2 := by
      have h1 : ((M : ℝ) - (m : ℝ)) ^ 2 ≤ (M : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
        have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm_le_M
        nlinarith
      have h2 : (M : ℝ) ^ 2 - (m : ℝ) ^ 2 ≤ 2 * r3 := by linarith
      have h3 : (2 * r4) ^ 2 = 4 * r3 := by rw [← hr4_sq]; ring
      linarith
    have hdiff_le : (M : ℝ) - (m : ℝ) ≤ 2 * r4 := by
      nlinarith [sub_nonneg.mpr (by exact_mod_cast hm_le_M : (m : ℝ) ≤ (M : ℝ))]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    push_cast
    linarith

/-- Symmetric integer box `[-⌊u⌋, ⌊u⌋]` has cardinality at most `2 u + 1`. -/
private lemma card_sym_Icc_le {u : ℝ} (hu : 0 ≤ u) :
    ((Finset.Icc (-⌊u⌋) ⌊u⌋).card : ℝ) ≤ 2 * u + 1 := by
  have hfl : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu
  have hfl_le : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
  have hcard : ((Finset.Icc (-⌊u⌋) ⌊u⌋).card : ℝ) = 2 * (⌊u⌋ : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hnonneg : (0 : ℤ) ≤ ⌊u⌋ + 1 - -⌊u⌋ := by omega
    have hcast : ((⌊u⌋ + 1 - -⌊u⌋).toNat : ℝ) = ((⌊u⌋ + 1 - -⌊u⌋ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    rw [hcast]
    push_cast
    ring
  linarith

/-- `#{(A, B) ∈ 𝓔(X) : ∃ (x, y) ∈ E_{A,B}(ℤ), x ≤ 2 X^{1/6}} = O(X^{3/4})`. -/
theorem coreCurves_count :
    ∃ C X₀ : ℝ, ∀ X ≥ X₀, ((coreCurves X).ncard : ℝ) ≤ C * X ^ ((3 : ℝ) / 4) := by
  refine ⟨45, 1, fun X hX => ?_⟩
  have hXpos : 0 < X := by linarith
  set r1 : ℝ := X ^ ((1 : ℝ) / 6)
  set r2 : ℝ := X ^ ((1 : ℝ) / 3)
  set r3 : ℝ := X ^ ((1 : ℝ) / 2)
  set r4 : ℝ := X ^ ((1 : ℝ) / 4)
  have hr1_ge : 1 ≤ r1 := Real.one_le_rpow hX (by norm_num)
  have hr2_ge : 1 ≤ r2 := Real.one_le_rpow hX (by norm_num)
  have hr4_ge : 1 ≤ r4 := Real.one_le_rpow hX (by norm_num)
  set Ix : Finset ℤ := Finset.Icc (-⌊2 * r1⌋) ⌊2 * r1⌋
  set IA : Finset ℤ := Finset.Icc (-⌊r2⌋) ⌊r2⌋
  set S : Finset ((ℤ × ℤ) × ℤ) :=
    (Ix ×ˢ IA).biUnion fun p => (yCandidates X p.1 p.2).image fun y => (p, y)
  have h_ncard_le : ((coreCurves X).ncard : ℝ) ≤ (S.card : ℝ) := by
    classical
    let f : ℤ × ℤ → (ℤ × ℤ) × ℤ := fun c =>
      if h : ∃ x y : ℤ, (x : ℝ) ≤ 2 * r1 ∧ y ^ 2 = x ^ 3 + c.1 * x + c.2 then
        let x := h.choose
        let y := h.choose_spec.choose
        ((x, c.1), |y|)
      else ((0, 0), 0)
    have hmaps : Set.MapsTo f (coreCurves X) (S : Set ((ℤ × ℤ) × ℤ)) := by
      intro c hc
      rcases hc with ⟨⟨_, hA, hB⟩, h_ex⟩
      simp only [f, Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_product, Finset.mem_image]
      split_ifs with h
      case pos =>
        set x := h.choose
        set y := h.choose_spec.choose
        have hx_le : (x : ℝ) ≤ 2 * r1 := h.choose_spec.choose_spec.1
        have hy_eq : y ^ 2 = x ^ 3 + c.1 * x + c.2 := h.choose_spec.choose_spec.2
        have hx_gt : -2 * r1 < (x : ℝ) := core_x_lower_bound hX hA hB hy_eq
        have hx_mem : x ∈ Ix := by
          simp only [Ix, Finset.mem_Icc]
          refine ⟨?_, Int.le_floor.mpr hx_le⟩
          have : -x ≤ ⌊2 * r1⌋ := Int.le_floor.mpr (by push_cast; linarith)
          omega
        have hA_mem : c.1 ∈ IA := by
          simp only [IA, Finset.mem_Icc]
          have hA_abs := abs_le.mp hA
          refine ⟨?_, Int.le_floor.mpr hA_abs.2⟩
          have : -c.1 ≤ ⌊r2⌋ := Int.le_floor.mpr (by push_cast; linarith)
          omega
        refine ⟨(x, c.1), ⟨hx_mem, hA_mem⟩, |y|, ?_, rfl⟩
        apply mem_yCandidates (abs_nonneg y)
        have : |y| ^ 2 - (x ^ 3 + c.1 * x) = c.2 := by
          rw [sq_abs, hy_eq]; ring
        rw [this]
        exact hB
      case neg => exact absurd h_ex h
    have hinj : Set.InjOn f (coreCurves X) := by
      intro c₁ hc₁ c₂ hc₂ heq
      rcases hc₁ with ⟨_, h₁⟩
      rcases hc₂ with ⟨_, h₂⟩
      dsimp only [f] at heq
      have hy_sq_eq : ∀ (h₁' : ∃ x y : ℤ, (x : ℝ) ≤ 2 * r1 ∧ y ^ 2 = x ^ 3 + c₁.1 * x + c₁.2)
          (h₂' : ∃ x y : ℤ, (x : ℝ) ≤ 2 * r1 ∧ y ^ 2 = x ^ 3 + c₂.1 * x + c₂.2),
          ((h₁'.choose, c₁.1), |h₁'.choose_spec.choose|) =
            ((h₂'.choose, c₂.1), |h₂'.choose_spec.choose|) →
          c₁ = c₂ := by
        intro h₁' h₂' heq'
        simp only [Prod.mk.injEq] at heq'
        rcases heq' with ⟨⟨hx_eq, hA_eq⟩, hy_abs_eq⟩
        have hy₁ := h₁'.choose_spec.choose_spec.2
        have hy₂ := h₂'.choose_spec.choose_spec.2
        have hsq : h₁'.choose_spec.choose ^ 2 = h₂'.choose_spec.choose ^ 2 := by
          rw [← sq_abs h₁'.choose_spec.choose, ← sq_abs h₂'.choose_spec.choose, hy_abs_eq]
        have hB_eq : c₁.2 = c₂.2 := by
          have h1' : c₁.2 = h₁'.choose_spec.choose ^ 2 - h₁'.choose ^ 3 - c₁.1 * h₁'.choose := by
            linarith
          have h2' : c₂.2 = h₂'.choose_spec.choose ^ 2 - h₂'.choose ^ 3 - c₂.1 * h₂'.choose := by
            linarith
          rw [h1', h2', hsq, hx_eq, hA_eq]
        exact Prod.ext hA_eq hB_eq
      split_ifs at heq
      · exact hy_sq_eq _ _ heq
      · exact absurd h₁ ‹_›
    have hcard : (coreCurves X).ncard ≤ (S : Set ((ℤ × ℤ) × ℤ)).ncard :=
      Set.ncard_le_ncard_of_injOn f hmaps hinj S.finite_toSet
    rw [Set.ncard_coe_finset] at hcard
    exact_mod_cast hcard
  have hS_card : (S.card : ℝ) ≤ (Ix.card : ℝ) * (IA.card : ℝ) * (3 * r4) := by
    have h1 : S.card ≤ ∑ p ∈ Ix ×ˢ IA, ((yCandidates X p.1 p.2).image fun y => (p, y)).card :=
      Finset.card_biUnion_le
    have h2 : (∑ p ∈ Ix ×ˢ IA, (((yCandidates X p.1 p.2).image fun y => (p, y)).card : ℝ)) ≤
        ∑ p ∈ Ix ×ˢ IA, ((yCandidates X p.1 p.2).card : ℝ) := by
      gcongr with p _
      exact Finset.card_image_le
    have h3 : (∑ p ∈ Ix ×ˢ IA, ((yCandidates X p.1 p.2).card : ℝ)) ≤
        ∑ _p ∈ Ix ×ˢ IA, (3 * r4) := by
      gcongr with p _
      exact card_yCandidates_le hX p.1 p.2
    have h4 : (∑ _p ∈ Ix ×ˢ IA, (3 * r4)) = (Ix.card : ℝ) * (IA.card : ℝ) * (3 * r4) := by
      simp [Finset.card_product]
    have h1r : (S.card : ℝ) ≤
        ∑ p ∈ Ix ×ˢ IA, (((yCandidates X p.1 p.2).image fun y => (p, y)).card : ℝ) := by
      exact_mod_cast h1
    linarith [h1r, h2, h3, h4]
  have hIx : (Ix.card : ℝ) ≤ 5 * r1 := by
    have := card_sym_Icc_le (by linarith : 0 ≤ 2 * r1)
    linarith
  have hIA : (IA.card : ℝ) ≤ 3 * r2 := by
    have := card_sym_Icc_le (by linarith : 0 ≤ r2)
    linarith
  have hr_prod : r1 * r2 * r4 = X ^ ((3 : ℝ) / 4) := by
    rw [show r1 = X ^ ((1 : ℝ) / 6) from rfl, show r2 = X ^ ((1 : ℝ) / 3) from rfl,
      show r4 = X ^ ((1 : ℝ) / 4) from rfl, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
    norm_num
  calc ((coreCurves X).ncard : ℝ)
      ≤ (S.card : ℝ) := h_ncard_le
    _ ≤ (Ix.card : ℝ) * (IA.card : ℝ) * (3 * r4) := hS_card
    _ ≤ (5 * r1) * (3 * r2) * (3 * r4) := by gcongr
    _ = 45 * (r1 * r2 * r4) := by ring
    _ = 45 * X ^ ((3 : ℝ) / 4) := by rw [hr_prod]

end SilvermanElliptic
