module

public import Mathlib
public import Basic
public import SharpMordellDefs
public import QuarticAlgebra
public import Descent
public import Reduction
public import HeightCap
public import DeepCount

/-! # Deep: the generic deep tail `𝓔_int^{> X^{1/2}}(X) \ 𝒟(X)` has `O(X^{3/4})` elements
(Propositions 5.1–5.3 and 6.1) -/

@[expose] public section

namespace SilvermanElliptic

/-- Finiteness of `𝓔(X)` by embedding into an integer box. -/
private lemma curvesUpTo_finite' (X : ℝ) : (curvesUpTo X).Finite := by
  let bA : ℤ := ⌈X ^ ((1 : ℝ) / 3)⌉
  let bB : ℤ := ⌈X ^ ((1 : ℝ) / 2)⌉
  refine (Set.Finite.prod (Set.finite_Icc (-bA) bA) (Set.finite_Icc (-bB) bB)).subset ?_
  intro p hp
  constructor
  · have hA := abs_le.mp hp.2.1
    refine ⟨?_, ?_⟩
    · have : (-bA : ℝ) ≤ (p.1 : ℝ) := by
        calc (-bA : ℝ) = -(⌈X ^ ((1 : ℝ) / 3)⌉ : ℝ) := by rfl
          _ ≤ -X ^ ((1 : ℝ) / 3) := neg_le_neg (Int.le_ceil _)
          _ ≤ (p.1 : ℝ) := hA.1
      exact_mod_cast this
    · have : (p.1 : ℝ) ≤ (bA : ℝ) := hA.2.trans (Int.le_ceil _)
      exact_mod_cast this
  · have hB := abs_le.mp hp.2.2
    refine ⟨?_, ?_⟩
    · have : (-bB : ℝ) ≤ (p.2 : ℝ) := by
        calc (-bB : ℝ) = -(⌈X ^ ((1 : ℝ) / 2)⌉ : ℝ) := by rfl
          _ ≤ -X ^ ((1 : ℝ) / 2) := neg_le_neg (Int.le_ceil _)
          _ ≤ (p.2 : ℝ) := hB.1
      exact_mod_cast this
    · have : (p.2 : ℝ) ≤ (bB : ℝ) := hB.2.trans (Int.le_ceil _)
      exact_mod_cast this

/-- Reduction data attached to a single curve in the generic deep tail: a reduced quartic form `a`
whose invariants recover `(A, B)`, together with the witness and bounds required by Proposition 6.1. -/
private lemma deep_reduce_one {C₀ X : ℝ} (hC₀ : 0 < C₀)
    (hCap : ∀ (a : Fin 5 → ℤ) (x₁ x₂ : ℤ) (σ B : ℝ), 0 < σ → 0 < B → a 0 ≠ 0 →
      qD a ≠ 0 → qeval a x₁ x₂ = 1 →
      (∀ i : Fin 5, |(a i : ℝ)| ≤ B * σ ^ (2 * (i.val : ℤ) - 4)) →
      skewSize σ x₁ x₂ ≤ C₀ * B * |(qD a : ℝ)| ^ ((7 : ℝ) / 24 + 1 / 100))
    (hX : (10 : ℝ) ^ 36 ≤ X) {p : ℤ × ℤ} (hp : p ∈ deepCurves X \ divisorCurves X) :
    ∃ a : Fin 5 → ℤ, qI a = -48 * p.1 ∧ qJ a = -1728 * p.2 ∧
      ∃ (x₁ x₂ : ℤ) (s : ℝ), 9 / 10 ≤ s ∧ a 0 ≠ 0 ∧ qeval a x₁ x₂ = 1 ∧
        (∀ i : Fin 5, |(a i : ℝ)| ≤ 400 * X ^ ((1 : ℝ) / 6) * s ^ (2 * (i.val : ℤ) - 4)) ∧
        X ^ ((1 : ℝ) / 6) ≤ 10 ^ 6 * skewSize s x₁ x₂ ^ 4 ∧
        skewSize s x₁ x₂ ≤
          (C₀ * 400 * (4 * 10 ^ 6) ^ ((7 : ℝ) / 24 + 1 / 100)) * X ^ ((11 : ℝ) / 24 + 1 / 100) := by
  have hX_pos : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX
  have hX1 : (1 : ℝ) ≤ X := le_trans (by norm_num) hX
  have hAB : (p.1, p.2) ∈ curvesUpTo X := hp.1.1.1
  have hnotD : (p.1, p.2) ∉ divisorCurves X := hp.2
  have hdisc : 4 * p.1 ^ 3 + 27 * p.2 ^ 2 ≠ 0 := hAB.1
  obtain ⟨x, y, hpt, _hy0, hmin⟩ := deep_exists_min_point hp.1
  have hx_gt : X ^ ((1 : ℝ) / 2) < (x : ℝ) := hp.1.2 x y hpt
  let c : Fin 5 → ℤ := descentForm p.1 x y
  have hc0 : c 0 = 1 := rfl
  have hIc : qI c = -48 * p.1 := qI_descentForm p.1 x y
  have hJc : qJ c = -1728 * p.2 := qJ_descentForm hpt
  have hDc : qD c = -110592 * (4 * p.1 ^ 3 + 27 * p.2 ^ 2) := qD_descentForm hpt
  have hDc_ne : qD c ≠ 0 := by
    rw [hDc]
    exact mul_ne_zero (by norm_num) hdisc
  have hroot : ∀ t : ℤ, qeval c t 1 ≠ 0 := by
    intro t
    rw [show qeval c t 1 = t ^ 4 - 6 * x * t ^ 2 + 8 * y * t - (4 * p.1 + 3 * x ^ 2) from
      qeval_descentForm_root p.1 x y t]
    exact descent_no_int_root hX hAB hnotD hpt hmin hx_gt t
  obtain ⟨θ, hθ0⟩ := descent_real_root (y := y) hX1 hAB.2.1 hx_gt
  have hθ : (c 0 : ℝ) * θ ^ 4 + c 1 * θ ^ 3 + c 2 * θ ^ 2 + c 3 * θ + c 4 = 0 := by
    dsimp [c, descentForm]
    push_cast
    linarith only [hθ0]
  have hX16_pos : (0 : ℝ) < X ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hX_pos _
  let H : ℝ := 10 * X ^ ((1 : ℝ) / 6)
  have hH_pos : 0 < H := by positivity
  have hH2 : H ^ 2 = 100 * X ^ ((1 : ℝ) / 3) := by
    dsimp [H]
    rw [mul_pow, ← Real.rpow_natCast (X ^ ((1 : ℝ) / 6)) 2, ← Real.rpow_mul hX_pos.le]
    norm_num
  have hH3 : H ^ 3 = 1000 * X ^ ((1 : ℝ) / 2) := by
    dsimp [H]
    rw [mul_pow, ← Real.rpow_natCast (X ^ ((1 : ℝ) / 6)) 3, ← Real.rpow_mul hX_pos.le]
    norm_num
  have hIH : |(qI c : ℝ)| ≤ H ^ 2 := by
    rw [hIc, hH2]
    push_cast
    rw [abs_mul, show |(-48 : ℝ)| = 48 by norm_num]
    linarith [hAB.2.1, Real.rpow_nonneg hX_pos.le ((1 : ℝ) / 3)]
  have hJH : |(qJ c : ℝ)| ≤ 2 * H ^ 3 := by
    rw [hJc, hH3]
    push_cast
    rw [abs_mul, show |(-1728 : ℝ)| = 1728 by norm_num]
    linarith [hAB.2.2, Real.rpow_nonneg hX_pos.le ((1 : ℝ) / 2)]
  obtain ⟨a, p₀, q₀, r₀, w₀, s, hdet, hc_eq, hs, ha_bound⟩ :=
    gl2_reduction c hH_pos hIH hJH hDc_ne hθ
  have hd2 : (p₀ * w₀ - q₀ * r₀) ^ 2 = 1 := by
    rcases hdet with h | h <;> simp [h]
  have hd4 : (p₀ * w₀ - q₀ * r₀) ^ 4 = 1 := by
    rw [show (p₀ * w₀ - q₀ * r₀) ^ 4 = ((p₀ * w₀ - q₀ * r₀) ^ 2) ^ 2 by ring, hd2]; norm_num
  have hd6 : (p₀ * w₀ - q₀ * r₀) ^ 6 = 1 := by
    rw [show (p₀ * w₀ - q₀ * r₀) ^ 6 = ((p₀ * w₀ - q₀ * r₀) ^ 2) ^ 3 by ring, hd2]; norm_num
  have hd12 : (p₀ * w₀ - q₀ * r₀) ^ 12 = 1 := by
    rw [show (p₀ * w₀ - q₀ * r₀) ^ 12 = ((p₀ * w₀ - q₀ * r₀) ^ 2) ^ 6 by ring, hd2]; norm_num
  have hIa : qI a = -48 * p.1 := by
    have h := qI_qcomp a p₀ q₀ r₀ w₀
    rw [← hc_eq, hIc, hd4, one_mul] at h
    exact h.symm
  have hJa : qJ a = -1728 * p.2 := by
    have h := qJ_qcomp a p₀ q₀ r₀ w₀
    rw [← hc_eq, hJc, hd6, one_mul] at h
    exact h.symm
  have hDa : qD a = qD c := by
    have h := qD_qcomp a p₀ q₀ r₀ w₀
    rw [← hc_eq, hd12, one_mul] at h
    exact h.symm
  have hDa_ne : qD a ≠ 0 := by rwa [hDa]
  have ha_eval : qeval a p₀ r₀ = 1 := by
    have h := qeval_qcomp a p₀ q₀ r₀ w₀ 1 0
    simp only [mul_one, mul_zero, add_zero] at h
    rw [← hc_eq] at h
    rw [← h]
    exact qeval_descentForm_one_zero p.1 x y
  have ha0 : a 0 ≠ 0 := leading_ne_zero_of_no_root c a p₀ q₀ r₀ w₀ hdet hc_eq hc0 hroot
  have hs_pos : 0 < s := by linarith
  have ha_400 : ∀ i : Fin 5,
      |(a i : ℝ)| ≤ 400 * X ^ ((1 : ℝ) / 6) * s ^ (2 * (i.val : ℤ) - 4) := by
    intro i
    have hi := ha_bound i
    have : 40 * H = 400 * X ^ ((1 : ℝ) / 6) := by dsimp [H]; ring
    rwa [this] at hi
  -- Lower bound on skewed size from the covariant 𝒦
  have hK_eq : qK a p₀ r₀ = 144 * x := by
    have h := qK_qcomp a p₀ q₀ r₀ w₀ 1 0
    simp only [mul_one, mul_zero, add_zero] at h
    rw [← hc_eq, hd2, one_mul] at h
    rw [← h]
    exact qK_descentForm p.1 x y
  have hK_bound := qK_skew_bound a hs_pos (by positivity : (0 : ℝ) ≤ 400 * X ^ ((1 : ℝ) / 6))
    ha_400 p₀ r₀
  have hx_pos : (0 : ℝ) < (x : ℝ) := lt_trans (Real.rpow_pos_of_pos hX_pos _) hx_gt
  have hX13_sq : (X ^ ((1 : ℝ) / 6)) ^ 2 = X ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 6)) 2, ← Real.rpow_mul hX_pos.le]
    norm_num
  have hX_split : X ^ ((1 : ℝ) / 2) = X ^ ((1 : ℝ) / 3) * X ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_add hX_pos]
    norm_num
  have hU_low : X ^ ((1 : ℝ) / 6) ≤ 10 ^ 6 * skewSize s p₀ r₀ ^ 4 := by
    have h1 : 144 * (x : ℝ) = |(qK a p₀ r₀ : ℝ)| := by
      rw [hK_eq]
      push_cast
      rw [abs_of_pos (by linarith)]
    have h2 : 144 * X ^ ((1 : ℝ) / 2) < 500 * (400 * X ^ ((1 : ℝ) / 6)) ^ 2 *
        skewSize s p₀ r₀ ^ 4 := by
      linarith [h1, hK_bound, hx_gt]
    have h3 : 500 * (400 * X ^ ((1 : ℝ) / 6)) ^ 2 = 8 * 10 ^ 7 * X ^ ((1 : ℝ) / 3) := by
      rw [mul_pow, hX13_sq]
      ring
    rw [h3, hX_split] at h2
    have hX13_pos : (0 : ℝ) < X ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hX_pos _
    have h4 : 144 * X ^ ((1 : ℝ) / 6) < 8 * 10 ^ 7 * skewSize s p₀ r₀ ^ 4 := by
      nlinarith only [h2, hX13_pos]
    have hU4_nn : 0 ≤ skewSize s p₀ r₀ ^ 4 := by positivity
    linarith only [h4, hU4_nn]
  -- Upper bound on skewed size from the height cap
  let e : ℝ := (7 : ℝ) / 24 + 1 / 100
  have he_pos : 0 ≤ e := by dsimp [e]; norm_num
  have hA3 : |(p.1 : ℝ)| ^ 3 ≤ X := by
    have h := pow_le_pow_left₀ (abs_nonneg (p.1 : ℝ)) hAB.2.1 3
    rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hX_pos.le] at h
    norm_num at h
    exact h
  have hB2 : |(p.2 : ℝ)| ^ 2 ≤ X := by
    have h := pow_le_pow_left₀ (abs_nonneg (p.2 : ℝ)) hAB.2.2 2
    rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hX_pos.le] at h
    norm_num at h
    rwa [sq_abs]
  have hDa_bound : |(qD a : ℝ)| ≤ (4 * 10 ^ 6) * X := by
    rw [hDa, hDc]
    push_cast
    rw [abs_mul, show |(-110592 : ℝ)| = 110592 by norm_num]
    have htri : |4 * (p.1 : ℝ) ^ 3 + 27 * (p.2 : ℝ) ^ 2| ≤
        4 * |(p.1 : ℝ)| ^ 3 + 27 * |(p.2 : ℝ)| ^ 2 := by
      calc |4 * (p.1 : ℝ) ^ 3 + 27 * (p.2 : ℝ) ^ 2|
          ≤ |4 * (p.1 : ℝ) ^ 3| + |27 * (p.2 : ℝ) ^ 2| := abs_add_le _ _
        _ = 4 * |(p.1 : ℝ)| ^ 3 + 27 * |(p.2 : ℝ)| ^ 2 := by
            rw [abs_mul, abs_mul, abs_pow, abs_pow,
              show |(4 : ℝ)| = 4 by norm_num, show |(27 : ℝ)| = 27 by norm_num]
    linarith only [htri, hA3, hB2, hX_pos]
  have hDa_pow : |(qD a : ℝ)| ^ e ≤ (4 * 10 ^ 6) ^ e * X ^ e := by
    calc |(qD a : ℝ)| ^ e
        ≤ ((4 * 10 ^ 6) * X) ^ e := Real.rpow_le_rpow (abs_nonneg _) hDa_bound he_pos
      _ = (4 * 10 ^ 6) ^ e * X ^ e := Real.mul_rpow (by norm_num) hX_pos.le
  have hU_hi_raw := hCap a p₀ r₀ s (400 * X ^ ((1 : ℝ) / 6)) hs_pos (by positivity)
    ha0 hDa_ne ha_eval ha_400
  have hU_hi : skewSize s p₀ r₀ ≤
      (C₀ * 400 * (4 * 10 ^ 6) ^ e) * X ^ ((11 : ℝ) / 24 + 1 / 100) := by
    calc skewSize s p₀ r₀
        ≤ C₀ * (400 * X ^ ((1 : ℝ) / 6)) * |(qD a : ℝ)| ^ e := hU_hi_raw
      _ ≤ C₀ * (400 * X ^ ((1 : ℝ) / 6)) * ((4 * 10 ^ 6) ^ e * X ^ e) :=
          mul_le_mul_of_nonneg_left hDa_pow (by positivity)
      _ = (C₀ * 400 * (4 * 10 ^ 6) ^ e) * (X ^ ((1 : ℝ) / 6) * X ^ e) := by ring
      _ = (C₀ * 400 * (4 * 10 ^ 6) ^ e) * X ^ ((11 : ℝ) / 24 + 1 / 100) := by
          rw [← Real.rpow_add hX_pos]
          congr 2
          dsimp [e]
          norm_num
  exact ⟨a, hIa, hJa, p₀, r₀, s, hs, ha0, ha_eval, ha_400, hU_low, hU_hi⟩

/-- `#(𝓔_int^{> X^{1/2}}(X) \ 𝒟(X)) = O(X^{3/4})`, assuming the `LineHeightWith` input. -/
theorem deepGeneric_count (hAlpoge : SharpMordell.SharpMordellLineHeight) :
    ∃ C X₀ : ℝ, ∀ X ≥ X₀,
      (((deepCurves X) \ (divisorCurves X)).ncard : ℝ) ≤ C * X ^ ((3 : ℝ) / 4) := by
  classical
  obtain ⟨C₀, hC₀, hCap⟩ := height_cap hAlpoge
  let Ccap : ℝ := C₀ * 400 * (4 * 10 ^ 6) ^ ((7 : ℝ) / 24 + 1 / 100)
  have hCcap : 0 < Ccap := by positivity
  obtain ⟨C, X₀, _hC, hCount⟩ := deep_count hCcap
  refine ⟨C, max ((10 : ℝ) ^ 36) X₀, fun X hX => ?_⟩
  have hX36 : (10 : ℝ) ^ 36 ≤ X := le_trans (le_max_left _ _) hX
  have hXX₀ : X₀ ≤ X := le_trans (le_max_right _ _) hX
  let S : Set (ℤ × ℤ) := deepCurves X \ divisorCurves X
  have hSfin : S.Finite := (curvesUpTo_finite' X).subset (fun p hp => hp.1.1.1)
  have hred : ∀ p ∈ S, ∃ a : Fin 5 → ℤ, qI a = -48 * p.1 ∧ qJ a = -1728 * p.2 ∧
      ∃ (x₁ x₂ : ℤ) (s : ℝ), 9 / 10 ≤ s ∧ a 0 ≠ 0 ∧ qeval a x₁ x₂ = 1 ∧
        (∀ i : Fin 5, |(a i : ℝ)| ≤ 400 * X ^ ((1 : ℝ) / 6) * s ^ (2 * (i.val : ℤ) - 4)) ∧
        X ^ ((1 : ℝ) / 6) ≤ 10 ^ 6 * skewSize s x₁ x₂ ^ 4 ∧
        skewSize s x₁ x₂ ≤ Ccap * X ^ ((11 : ℝ) / 24 + 1 / 100) :=
    fun p hp => deep_reduce_one hC₀ hCap hX36 hp
  let Φ : ℤ × ℤ → Fin 5 → ℤ := fun p =>
    if hp : p ∈ S then Classical.choose (hred p hp) else 0
  have hΦ_spec : ∀ p (hp : p ∈ S),
      qI (Φ p) = -48 * p.1 ∧ qJ (Φ p) = -1728 * p.2 ∧
      ∃ (x₁ x₂ : ℤ) (s : ℝ), 9 / 10 ≤ s ∧ Φ p 0 ≠ 0 ∧ qeval (Φ p) x₁ x₂ = 1 ∧
        (∀ i : Fin 5, |(Φ p i : ℝ)| ≤ 400 * X ^ ((1 : ℝ) / 6) * s ^ (2 * (i.val : ℤ) - 4)) ∧
        X ^ ((1 : ℝ) / 6) ≤ 10 ^ 6 * skewSize s x₁ x₂ ^ 4 ∧
        skewSize s x₁ x₂ ≤ Ccap * X ^ ((11 : ℝ) / 24 + 1 / 100) := by
    intro p hp
    simp only [Φ, hp, ↓reduceDIte]
    exact Classical.choose_spec (hred p hp)
  have hΦ_inj : Set.InjOn Φ S := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := hΦ_spec p₁ hp₁
    have h2 := hΦ_spec p₂ hp₂
    have hIeq : -48 * p₁.1 = -48 * p₂.1 := by rw [← h1.1, ← h2.1, heq]
    have hJeq : -1728 * p₁.2 = -1728 * p₂.2 := by rw [← h1.2.1, ← h2.2.1, heq]
    exact Prod.ext (by linarith) (by linarith)
  let T : Finset (Fin 5 → ℤ) := hSfin.toFinset.image Φ
  have hT_cond : ∀ a ∈ T, ∃ (x₁ x₂ : ℤ) (s : ℝ), 9 / 10 ≤ s ∧ a 0 ≠ 0 ∧ qeval a x₁ x₂ = 1 ∧
      (∀ i : Fin 5, |(a i : ℝ)| ≤ 400 * X ^ ((1 : ℝ) / 6) * s ^ (2 * (i.val : ℤ) - 4)) ∧
      X ^ ((1 : ℝ) / 6) ≤ 10 ^ 6 * skewSize s x₁ x₂ ^ 4 ∧
      skewSize s x₁ x₂ ≤ Ccap * X ^ ((11 : ℝ) / 24 + 1 / 100) := by
    intro a ha
    obtain ⟨p, hp_fs, rfl⟩ := Finset.mem_image.mp ha
    exact (hΦ_spec p (hSfin.mem_toFinset.mp hp_fs)).2.2
  have hcard : S.ncard = T.card := by
    rw [Set.ncard_eq_toFinset_card S hSfin]
    exact (Finset.card_image_of_injOn (by
      intro p₁ hp₁ p₂ hp₂ heq
      exact hΦ_inj (hSfin.mem_toFinset.mp hp₁) (hSfin.mem_toFinset.mp hp₂) heq)).symm
  rw [show ((deepCurves X) \ (divisorCurves X)).ncard = T.card from hcard]
  exact hCount X hXX₀ T hT_cond

end SilvermanElliptic
