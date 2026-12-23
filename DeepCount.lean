module

public import Mathlib
public import Basic
public import ShellSmall
public import ShellLarge

/-! # DeepCount: Proposition 6.1 — dyadic decomposition in skewness `s` and skewed size `U_sk`
and summation of the shell bounds to `O(X^{3/4})` -/

@[expose] public section

namespace SilvermanElliptic

/-- For `1 ≤ t ≤ B`, the dyadic index `k = ⌊log₂ t⌋` satisfies `k ≤ ⌊log₂ B⌋`
and `2^k ≤ t < 2 · 2^k`. -/
private lemma dyadic_index {t B : ℝ} (ht : 1 ≤ t) (htB : t ≤ B) :
    let k := Nat.floor (Real.logb 2 t)
    k ≤ Nat.floor (Real.logb 2 B) ∧
      (2 : ℝ) ^ k ≤ t ∧ t < 2 * (2 : ℝ) ^ k := by
  have ht_pos : 0 < t := by linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num) ht
  have hlog_le : Real.logb 2 t ≤ Real.logb 2 B :=
    Real.logb_le_logb_of_le (by norm_num) ht_pos htB
  refine ⟨Nat.floor_mono hlog_le, ?_, ?_⟩
  · have h1 : ((Nat.floor (Real.logb 2 t) : ℕ) : ℝ) ≤ Real.logb 2 t :=
      Nat.floor_le hlog_nonneg
    calc
      (2 : ℝ) ^ Nat.floor (Real.logb 2 t)
          = (2 : ℝ) ^ ((Nat.floor (Real.logb 2 t) : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ Real.logb 2 t :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = t := Real.rpow_logb (by norm_num) (by norm_num) ht_pos
  · have h2 : Real.logb 2 t < ((Nat.floor (Real.logb 2 t) : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    calc
      t = (2 : ℝ) ^ Real.logb 2 t := (Real.rpow_logb (by norm_num) (by norm_num) ht_pos).symm
      _ < (2 : ℝ) ^ (((Nat.floor (Real.logb 2 t) : ℕ) : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2
      _ = (2 : ℝ) ^ ((Nat.floor (Real.logb 2 t) : ℕ) : ℝ) * (2 : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_add (by norm_num)]
      _ = 2 * (2 : ℝ) ^ Nat.floor (Real.logb 2 t) := by
          rw [Real.rpow_natCast, Real.rpow_one, mul_comm]

/-- A simple `O(X^{1/40})` upper bound for the number of dyadic shells `⌊log₂(K X)⌋ + 1`. -/
private lemma nat_floor_logb_add_one_le {K X : ℝ} (hK : 0 < K) (hX : 1 ≤ X) (hKX : 1 ≤ K * X) :
    ((Nat.floor (Real.logb 2 (K * X)) + 1 : ℕ) : ℝ) ≤
      (max 0 ((Real.log K + Real.log 2) / Real.log 2) + 40 / Real.log 2) *
        X ^ ((1 : ℝ) / 40) := by
  have hX_pos : 0 < X := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_nonneg : 0 ≤ Real.logb 2 (K * X) := Real.logb_nonneg (by norm_num) hKX
  have hfloor : ((Nat.floor (Real.logb 2 (K * X)) + 1 : ℕ) : ℝ) ≤
      Real.logb 2 (K * X) + 1 := by
    push_cast
    linarith [Nat.floor_le hlog_nonneg]
  have hlogX : Real.log X ≤ 40 * X ^ ((1 : ℝ) / 40) := by
    have h := Real.log_le_rpow_div hX_pos.le (by norm_num : (0 : ℝ) < 1 / 40)
    linarith
  have hXrpow_ge : 1 ≤ X ^ ((1 : ℝ) / 40) :=
    Real.one_le_rpow hX (by norm_num)
  have hconst_nonneg : 0 ≤ max 0 ((Real.log K + Real.log 2) / Real.log 2) :=
    le_max_left _ _
  calc
    ((Nat.floor (Real.logb 2 (K * X)) + 1 : ℕ) : ℝ)
        ≤ Real.logb 2 (K * X) + 1 := hfloor
    _ = Real.log (K * X) / Real.log 2 + 1 := by rw [Real.logb]
    _ = (Real.log K + Real.log X) / Real.log 2 + 1 := by
        rw [Real.log_mul hK.ne' hX_pos.ne']
    _ = (Real.log K + Real.log 2) / Real.log 2 + Real.log X / Real.log 2 := by
        field_simp [hlog2_pos.ne']; ring
    _ ≤ max 0 ((Real.log K + Real.log 2) / Real.log 2) +
          (40 * X ^ ((1 : ℝ) / 40)) / Real.log 2 := by
        have h1 : (Real.log K + Real.log 2) / Real.log 2 ≤
            max 0 ((Real.log K + Real.log 2) / Real.log 2) := le_max_right _ _
        have h2 : Real.log X / Real.log 2 ≤ (40 * X ^ ((1 : ℝ) / 40)) / Real.log 2 :=
          div_le_div_of_nonneg_right hlogX hlog2_pos.le
        linarith
    _ ≤ max 0 ((Real.log K + Real.log 2) / Real.log 2) * X ^ ((1 : ℝ) / 40) +
          (40 / Real.log 2) * X ^ ((1 : ℝ) / 40) := by
        have h1 : max 0 ((Real.log K + Real.log 2) / Real.log 2) ≤
            max 0 ((Real.log K + Real.log 2) / Real.log 2) * X ^ ((1 : ℝ) / 40) := by
          nlinarith
        have h2 : (40 * X ^ ((1 : ℝ) / 40)) / Real.log 2 =
            (40 / Real.log 2) * X ^ ((1 : ℝ) / 40) := by ring
        linarith
    _ = (max 0 ((Real.log K + Real.log 2) / Real.log 2) + 40 / Real.log 2) *
          X ^ ((1 : ℝ) / 40) := by ring

/-- From `a₀ ≠ 0` and `|a₀| ≤ 400 X^{1/6} s^{-4}` with `s ≥ 9/10` and `X ≥ 1`,
we have `s / (9/10) ≤ 500 X`. -/
private lemma skewness_ratio_le {a₀ : ℤ} {s X : ℝ}
    (hs : 9 / 10 ≤ s) (hX : 1 ≤ X) (ha₀ : a₀ ≠ 0)
    (hbound : |(a₀ : ℝ)| ≤ 400 * X ^ ((1 : ℝ) / 6) * s ^ (2 * ((0 : ℕ) : ℤ) - 4)) :
    s / (9 / 10 : ℝ) ≤ 500 * X := by
  have hs_pos : 0 < s := by linarith
  have hs4_pos : 0 < s ^ 4 := by positivity
  have ha₀_ge : (1 : ℝ) ≤ |(a₀ : ℝ)| := by
    have h : (1 : ℤ) ≤ |a₀| := Int.one_le_abs ha₀
    exact_mod_cast h
  have hpow : s ^ (2 * ((0 : ℕ) : ℤ) - 4) = (s ^ 4)⁻¹ := by
    norm_num [zpow_neg]
  have hs4_le : s ^ 4 ≤ 400 * X ^ ((1 : ℝ) / 6) := by
    have h1 : (1 : ℝ) ≤ 400 * X ^ ((1 : ℝ) / 6) * (s ^ 4)⁻¹ := by
      rw [← hpow]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hs4_pos.le
    rw [one_mul, mul_assoc, inv_mul_cancel₀ hs4_pos.ne', mul_one] at h2
    exact h2
  have hXrpow : X ^ ((1 : ℝ) / 6) ≤ X := by
    calc
      X ^ ((1 : ℝ) / 6) ≤ X ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
      _ = X := Real.rpow_one X
  have hs_le : s ≤ 400 * X := by
    by_cases h1 : s ≤ 1
    · linarith
    · push Not at h1
      have hss4 : s ≤ s ^ 4 := by
        simpa [pow_one] using pow_le_pow_right₀ h1.le (by decide : 1 ≤ 4)
      linarith
  linarith

/-- Proposition 6.1 (counting form): a finite set of integral quartics, each with `a₀ ≠ 0`,
representing `1` at a vector of skewed size `U` with `X^{1/6} ≤ 10⁶ U⁴` and
`U ≤ C_cap X^{11/24 + 1/100}`, and with skewed coefficients `|aᵢ| ≤ 400 X^{1/6} s^{2i-4}`
(`s ≥ 9/10`), has `O(X^{3/4})` elements. -/
theorem deep_count {Ccap : ℝ} (hCcap : 0 < Ccap) :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ X ≥ X₀, ∀ T : Finset (Fin 5 → ℤ),
      (∀ a ∈ T, ∃ (x₁ x₂ : ℤ) (s : ℝ), 9 / 10 ≤ s ∧ a 0 ≠ 0 ∧ qeval a x₁ x₂ = 1 ∧
        (∀ i : Fin 5, |(a i : ℝ)| ≤ 400 * X ^ ((1 : ℝ) / 6) * s ^ (2 * (i.val : ℤ) - 4)) ∧
        X ^ ((1 : ℝ) / 6) ≤ 10 ^ 6 * skewSize s x₁ x₂ ^ 4 ∧
        skewSize s x₁ x₂ ≤ Ccap * X ^ ((11 : ℝ) / 24 + 1 / 100)) →
      (T.card : ℝ) ≤ C * X ^ ((3 : ℝ) / 4) := by
  classical
  obtain ⟨C_A, X_A, hCA, hsmall⟩ := shell_small_count
  obtain ⟨C_E, X_E, hCE, hlarge⟩ := shell_large_count hCcap
  let M : ℝ := max C_A C_E
  let cS : ℝ := max 0 ((Real.log 500 + Real.log 2) / Real.log 2) + 40 / Real.log 2
  let cU : ℝ := max 0 ((Real.log Ccap + Real.log 2) / Real.log 2) + 40 / Real.log 2
  have hM : 0 < M := lt_of_lt_of_le hCA (le_max_left _ _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcS : 0 < cS := by
    have h1 : 0 ≤ max 0 ((Real.log 500 + Real.log 2) / Real.log 2) := le_max_left _ _
    have h2 : 0 < 40 / Real.log 2 := by positivity
    linarith
  have hcU : 0 < cU := by
    have h1 : 0 ≤ max 0 ((Real.log Ccap + Real.log 2) / Real.log 2) := le_max_left _ _
    have h2 : 0 < 40 / Real.log 2 := by positivity
    linarith
  refine ⟨cS * cU * M, max (max X_A X_E) (max ((10 : ℝ) ^ 36) (1 / Ccap)), by positivity, ?_⟩
  intro X hX T hT
  have hXA : X_A ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXE : X_E ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX36 : (10 : ℝ) ^ 36 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXC : 1 / Ccap ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX1 : 1 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hCX1 : 1 ≤ Ccap * X := by
    have h := mul_le_mul_of_nonneg_left hXC hCcap.le
    rw [mul_one_div_cancel hCcap.ne'] at h
    exact h
  have hX6_ge : (10 : ℝ) ^ 6 ≤ X ^ ((1 : ℝ) / 6) := by
    have h := Real.rpow_le_rpow (by positivity) hX36 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have heq : ((10 : ℝ) ^ 36) ^ ((1 : ℝ) / 6) = (10 : ℝ) ^ 6 := by
      rw [← Real.rpow_natCast (10 : ℝ) 36, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    linarith
  let L : ℕ := Nat.floor (Real.logb 2 (500 * X))
  let R : ℕ := Nat.floor (Real.logb 2 (Ccap * X))
  let cover : Finset (ℕ × ℕ) := (Finset.range (L + 1)) ×ˢ (Finset.range (R + 1))
  let Tlr : ℕ × ℕ → Finset (Fin 5 → ℤ) := fun p =>
    T.filter (fun a =>
      shellForm X ((9 / 10 : ℝ) * (2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) a ∧
      X ^ ((1 : ℝ) / 6) ≤ 10 ^ 6 * (2 * (2 : ℝ) ^ p.2) ^ 4 ∧
      (2 : ℝ) ^ p.2 ≤ Ccap * X ^ ((11 : ℝ) / 24 + 1 / 100))
  have hsub : T ⊆ cover.biUnion Tlr := by
    intro a ha
    obtain ⟨x₁, x₂, s, hs, ha₀, hqeval, hcoeff, hUlow, hUhigh⟩ := hT a ha
    set U : ℝ := skewSize s x₁ x₂
    have hs_pos : 0 < s := by linarith
    have hU_nonneg : 0 ≤ U := le_trans (by positivity) (le_max_left _ _)
    have hU_ge1 : 1 ≤ U := by
      have hU4 : (1 : ℝ) ≤ U ^ 4 := by linarith
      by_contra hlt
      push Not at hlt
      have : U ^ 4 < 1 := pow_lt_one₀ hU_nonneg hlt (by norm_num)
      linarith
    have hs_ratio_ge1 : 1 ≤ s / (9 / 10 : ℝ) := by linarith
    have hs_ratio_le : s / (9 / 10 : ℝ) ≤ 500 * X :=
      skewness_ratio_le hs hX1 ha₀ (hcoeff 0)
    have hU_le : U ≤ Ccap * X := by
      have hXexp : X ^ ((11 : ℝ) / 24 + 1 / 100) ≤ X := by
        calc
          X ^ ((11 : ℝ) / 24 + 1 / 100) ≤ X ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          _ = X := Real.rpow_one X
      nlinarith
    obtain ⟨hl_le, h2l_le, hlt_2l⟩ := dyadic_index hs_ratio_ge1 hs_ratio_le
    obtain ⟨hr_le, h2r_le, hlt_2r⟩ := dyadic_index hU_ge1 hU_le
    set l : ℕ := Nat.floor (Real.logb 2 (s / (9 / 10 : ℝ)))
    set r : ℕ := Nat.floor (Real.logb 2 U)
    refine Finset.mem_biUnion.mpr ⟨(l, r), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl_le),
         Finset.mem_range.mpr (Nat.lt_succ_of_le hr_le)⟩
    · refine Finset.mem_filter.mpr ⟨ha, ?_, ?_, ?_⟩
      · refine ⟨x₁, x₂, s, ?_, ?_, ha₀, hqeval, hcoeff, h2r_le, hlt_2r⟩
        · linarith
        · linarith
      · have hU4_le : U ^ 4 ≤ (2 * (2 : ℝ) ^ r) ^ 4 :=
          pow_le_pow_left₀ hU_nonneg hlt_2r.le 4
        linarith
      · exact le_trans h2r_le hUhigh
  have hcell : ∀ p ∈ cover, ((Tlr p).card : ℝ) ≤ M * X ^ ((7 : ℝ) / 10) := by
    intro p _
    by_cases hempty : Tlr p = ∅
    · rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · obtain ⟨a0, ha0⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have ha0_cond := (Finset.mem_filter.mp ha0).2
      have hshell_all : ∀ a ∈ Tlr p,
          shellForm X ((9 / 10 : ℝ) * (2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) a :=
        fun a ha => (Finset.mem_filter.mp ha).2.1
      have hs₀_ge : (9 : ℝ) / 10 ≤ (9 / 10 : ℝ) * (2 : ℝ) ^ p.1 := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ p.1 := one_le_pow₀ (by norm_num)
        linarith
      by_cases hW : (2 : ℝ) ^ p.2 < 10 ^ 6 * X ^ ((1 : ℝ) / 6)
      · have hbound := hsmall X hXA ((9 / 10 : ℝ) * (2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2)
          hs₀_ge ha0_cond.2.1 hW (Tlr p) hshell_all
        have hM_ge : C_A ≤ M := le_max_left _ _
        exact le_trans hbound (mul_le_mul_of_nonneg_right hM_ge (by positivity))
      · push Not at hW
        have hbound := hlarge X hXE ((9 / 10 : ℝ) * (2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2)
          hs₀_ge hW ha0_cond.2.2 (Tlr p) hshell_all
        have hM_ge : C_E ≤ M := le_max_right _ _
        exact le_trans hbound (mul_le_mul_of_nonneg_right hM_ge (by positivity))
  have hcard_le : (T.card : ℝ) ≤ (cover.card : ℝ) * (M * X ^ ((7 : ℝ) / 10)) := by
    have hnat : T.card ≤ ∑ p ∈ cover, (Tlr p).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    calc
      (T.card : ℝ) ≤ ∑ p ∈ cover, ((Tlr p).card : ℝ) := by exact_mod_cast hnat
      _ ≤ ∑ _p ∈ cover, (M * X ^ ((7 : ℝ) / 10)) := Finset.sum_le_sum hcell
      _ = (cover.card : ℝ) * (M * X ^ ((7 : ℝ) / 10)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hL_bound : ((L + 1 : ℕ) : ℝ) ≤ cS * X ^ ((1 : ℝ) / 40) :=
    nat_floor_logb_add_one_le (by norm_num) hX1 (by linarith)
  have hR_bound : ((R + 1 : ℕ) : ℝ) ≤ cU * X ^ ((1 : ℝ) / 40) :=
    nat_floor_logb_add_one_le hCcap hX1 hCX1
  have hcover_card : (cover.card : ℝ) ≤ cS * cU * X ^ ((1 : ℝ) / 20) := by
    have hcard_eq : (cover.card : ℝ) = ((L + 1 : ℕ) : ℝ) * ((R + 1 : ℕ) : ℝ) := by
      simp only [cover, Finset.card_product, Finset.card_range, Nat.cast_mul]
    rw [hcard_eq]
    calc
      ((L + 1 : ℕ) : ℝ) * ((R + 1 : ℕ) : ℝ)
          ≤ (cS * X ^ ((1 : ℝ) / 40)) * (cU * X ^ ((1 : ℝ) / 40)) :=
            mul_le_mul hL_bound hR_bound (by positivity) (by positivity)
      _ = cS * cU * (X ^ ((1 : ℝ) / 40) * X ^ ((1 : ℝ) / 40)) := by ring
      _ = cS * cU * X ^ ((1 : ℝ) / 20) := by
            rw [← Real.rpow_add hX_pos]; norm_num
  calc
    (T.card : ℝ) ≤ (cover.card : ℝ) * (M * X ^ ((7 : ℝ) / 10)) := hcard_le
    _ ≤ (cS * cU * X ^ ((1 : ℝ) / 20)) * (M * X ^ ((7 : ℝ) / 10)) :=
          mul_le_mul_of_nonneg_right hcover_card (by positivity)
    _ = cS * cU * M * (X ^ ((1 : ℝ) / 20) * X ^ ((7 : ℝ) / 10)) := by ring
    _ = cS * cU * M * X ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hX_pos]; norm_num

end SilvermanElliptic
