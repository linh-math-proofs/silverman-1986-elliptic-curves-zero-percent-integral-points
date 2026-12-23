module

public import Mathlib
public import Basic
public import QuotientBound
public import DivisorBound

/-! # ShellLarge: Regime E of Proposition 6.1 — shells with `W ≥ 10⁶ X^{1/6}` (so `q₀ = q₁ = 0` and
`x₂ ∣ a₀ x₁⁴ - 1`) contain `O(X^{7/10})` forms -/

@[expose] public section

namespace SilvermanElliptic

/-- For any integer `z` with `|(z : ℝ)| ≤ R` (`0 ≤ R`), `z` lies in `Icc (-⌊R⌋) ⌊R⌋`. -/
private lemma mem_Icc_floor_of_abs_le {z : ℤ} {R : ℝ} (h : |(z : ℝ)| ≤ R) :
    z ∈ Finset.Icc (-⌊R⌋) ⌊R⌋ := by
  have hz := abs_le.mp h
  refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr hz.2⟩
  have h1 : ((-z : ℤ) : ℝ) ≤ R := by push_cast; linarith
  exact neg_le.mp (Int.le_floor.mpr h1)

/-- The cardinality of `Icc (-⌊R⌋) ⌊R⌋` is at most `2 * R + 1` for `0 ≤ R`. -/
private lemma card_Icc_floor_le {R : ℝ} (hR : 0 ≤ R) :
    ((Finset.Icc (-⌊R⌋) ⌊R⌋).card : ℝ) ≤ 2 * R + 1 := by
  have hfl : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr hR
  have hcard : (Finset.Icc (-⌊R⌋) ⌊R⌋).card = (2 * ⌊R⌋ + 1).toNat := by
    rw [Int.card_Icc]; ring_nf
  have hle : (⌊R⌋ : ℝ) ≤ R := Int.floor_le R
  have hnn : 0 ≤ 2 * ⌊R⌋ + 1 := by omega
  calc
    ((Finset.Icc (-⌊R⌋) ⌊R⌋).card : ℝ) = ((2 * ⌊R⌋ + 1).toNat : ℝ) := by rw [hcard]
    _ = ((2 * ⌊R⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
    _ = 2 * (⌊R⌋ : ℝ) + 1 := by push_cast; ring
    _ ≤ 2 * R + 1 := by linarith

/-- Compare `zpow` on `s ∈ [s₀, 2 s₀)` with `s₀` for the five quartic exponents `2i - 4`. -/
private lemma zpow_shell_le {s₀ s : ℝ} (hs₀ : 0 < s₀) (hlo : s₀ ≤ s) (hhi : s < 2 * s₀)
    (i : Fin 5) :
    s ^ (2 * (i.val : ℤ) - 4) ≤ 16 * s₀ ^ (2 * (i.val : ℤ) - 4) := by
  have hs : 0 < s := lt_of_lt_of_le hs₀ hlo
  fin_cases i
  · change s ^ (-4 : ℤ) ≤ 16 * s₀ ^ (-4 : ℤ)
    have h1 : s ^ (-4 : ℤ) ≤ s₀ ^ (-4 : ℤ) := by
      rw [zpow_neg, zpow_neg, show s ^ (4 : ℤ) = s ^ 4 by norm_cast,
        show s₀ ^ (4 : ℤ) = s₀ ^ 4 by norm_cast]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hs₀.le hlo 4)
    have h2 : 0 ≤ s₀ ^ (-4 : ℤ) := by positivity
    linarith
  · change s ^ (-2 : ℤ) ≤ 16 * s₀ ^ (-2 : ℤ)
    have h1 : s ^ (-2 : ℤ) ≤ s₀ ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_neg, show s ^ (2 : ℤ) = s ^ 2 by norm_cast,
        show s₀ ^ (2 : ℤ) = s₀ ^ 2 by norm_cast]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hs₀.le hlo 2)
    have h2 : 0 ≤ s₀ ^ (-2 : ℤ) := by positivity
    linarith
  · norm_num
  · change s ^ (2 : ℤ) ≤ 16 * s₀ ^ (2 : ℤ)
    rw [show s ^ (2 : ℤ) = s ^ 2 by norm_cast, show s₀ ^ (2 : ℤ) = s₀ ^ 2 by norm_cast]
    nlinarith
  · change s ^ (4 : ℤ) ≤ 16 * s₀ ^ (4 : ℤ)
    rw [show s ^ (4 : ℤ) = s ^ 4 by norm_cast, show s₀ ^ (4 : ℤ) = s₀ ^ 4 by norm_cast]
    have h1 : s ^ 4 ≤ (2 * s₀) ^ 4 := pow_le_pow_left₀ hs.le hhi.le 4
    linarith

/-- Extract rescaled shell bounds at the base skewness `s₀` from `shellForm X s₀ W a`. -/
private lemma shell_at_base {X s₀ W : ℝ} {a : Fin 5 → ℤ}
    (hs₀ : 0 < s₀) (hX : 0 ≤ X) (h : shellForm X s₀ W a) :
    ∃ x₁ x₂ : ℤ,
      a 0 ≠ 0 ∧ qeval a x₁ x₂ = 1 ∧
      |(a 0 : ℝ)| ≤ 400 * X ^ ((1 : ℝ) / 6) * s₀ ^ (-4 : ℤ) ∧
      (∀ i : Fin 5,
        |(a i : ℝ)| ≤ 6400 * X ^ ((1 : ℝ) / 6) * s₀ ^ (2 * (i.val : ℤ) - 4)) ∧
      W / 2 ≤ skewSize s₀ x₁ x₂ ∧
      |(x₁ : ℝ)| < 4 * s₀ * W ∧
      |(x₂ : ℝ)| < 2 * W / s₀ := by
  obtain ⟨x₁, x₂, s, hlo, hhi, ha0, hev, hcoef, hWlo, hWhi⟩ := h
  have hs : 0 < s := lt_of_lt_of_le hs₀ hlo
  have hBnn : 0 ≤ 400 * X ^ ((1 : ℝ) / 6) := by positivity
  refine ⟨x₁, x₂, ha0, hev, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := hcoef 0
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_sub] at h0
    have hz : s ^ (-4 : ℤ) ≤ s₀ ^ (-4 : ℤ) := by
      rw [zpow_neg, zpow_neg, show s ^ (4 : ℤ) = s ^ 4 by norm_cast,
        show s₀ ^ (4 : ℤ) = s₀ ^ 4 by norm_cast]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hs₀.le hlo 4)
    exact h0.trans (mul_le_mul_of_nonneg_left hz hBnn)
  · intro i
    have hi := hcoef i
    have hz := zpow_shell_le hs₀ hlo hhi i
    calc
      |(a i : ℝ)| ≤ 400 * X ^ ((1 : ℝ) / 6) * s ^ (2 * (i.val : ℤ) - 4) := hi
      _ ≤ 400 * X ^ ((1 : ℝ) / 6) * (16 * s₀ ^ (2 * (i.val : ℤ) - 4)) :=
        mul_le_mul_of_nonneg_left hz hBnn
      _ = 6400 * X ^ ((1 : ℝ) / 6) * s₀ ^ (2 * (i.val : ℤ) - 4) := by ring
  · have hsk : skewSize s x₁ x₂ ≤ 2 * skewSize s₀ x₁ x₂ := by
      unfold skewSize
      apply max_le
      · have h1 : |(x₁ : ℝ)| / s ≤ |(x₁ : ℝ)| / s₀ :=
          div_le_div_of_nonneg_left (abs_nonneg _) hs₀ hlo
        have h2 : |(x₁ : ℝ)| / s₀ ≤ max (|(x₁ : ℝ)| / s₀) (s₀ * |(x₂ : ℝ)|) := le_max_left _ _
        have h3 : 0 ≤ max (|(x₁ : ℝ)| / s₀) (s₀ * |(x₂ : ℝ)|) := le_trans (by positivity) h2
        linarith
      · have h1 : s * |(x₂ : ℝ)| ≤ 2 * s₀ * |(x₂ : ℝ)| :=
          mul_le_mul_of_nonneg_right hhi.le (abs_nonneg _)
        have h2 : s₀ * |(x₂ : ℝ)| ≤ max (|(x₁ : ℝ)| / s₀) (s₀ * |(x₂ : ℝ)|) := le_max_right _ _
        linarith
    linarith
  · have h1 : |(x₁ : ℝ)| / s < 2 * W := lt_of_le_of_lt (le_max_left _ _) hWhi
    have h2 : |(x₁ : ℝ)| < 2 * W * s := (div_lt_iff₀ hs).mp h1
    have hWpos : 0 < W := by linarith [div_nonneg (abs_nonneg (x₁ : ℝ)) hs.le]
    nlinarith
  · have h1 : s * |(x₂ : ℝ)| < 2 * W := lt_of_le_of_lt (le_max_right _ _) hWhi
    have h2 : s₀ * |(x₂ : ℝ)| < 2 * W :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hlo (abs_nonneg _)) h1
    exact (lt_div_iff₀' hs₀).mpr h2

/-- If `qeval a x₁ x₂ = 1`, then `x₂ ∣ a 0 * x₁ ^ 4 - 1`. -/
private lemma dvd_leading_sub_one {a : Fin 5 → ℤ} {x₁ x₂ : ℤ} (h : qeval a x₁ x₂ = 1) :
    x₂ ∣ a 0 * x₁ ^ 4 - 1 := by
  refine ⟨-(a 1 * x₁ ^ 3 + a 2 * x₁ ^ 2 * x₂ + a 3 * x₁ * x₂ ^ 2 + a 4 * x₂ ^ 3), ?_⟩
  unfold qeval at h
  linarith

/-- For a nonzero integer `M`, every integer divisor of `M` lies in the signed divisor finset of
`M.natAbs`, which has cardinality at most `2 * M.natAbs.divisors.card`. -/
private lemma mem_signedDivisors_of_dvd {M d : ℤ} (hM : M ≠ 0) (hd : d ∣ M) :
    d ∈ M.natAbs.divisors.biUnion (fun k : ℕ => ({(k : ℤ), -(k : ℤ)} : Finset ℤ)) := by
  refine Finset.mem_biUnion.mpr ⟨d.natAbs, ?_, ?_⟩
  · exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd, Int.natAbs_ne_zero.mpr hM⟩
  · rcases Int.natAbs_eq d with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))

private lemma card_signedDivisors_le (M : ℤ) :
    (M.natAbs.divisors.biUnion
      (fun k : ℕ => ({(k : ℤ), -(k : ℤ)} : Finset ℤ))).card ≤
      2 * M.natAbs.divisors.card := by
  calc
    (M.natAbs.divisors.biUnion
        (fun k : ℕ => ({(k : ℤ), -(k : ℤ)} : Finset ℤ))).card
      ≤ ∑ k ∈ M.natAbs.divisors, ({(k : ℤ), -(k : ℤ)} : Finset ℤ).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ M.natAbs.divisors, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = 2 * M.natAbs.divisors.card := by simp [mul_comm]

/-- For two forms sharing a witness pair `(x₁, x₂)` in a Regime E shell (`W ≥ 10⁶ X^{1/6}`),
`quotient_bound` forces `q₀ = q₁ = 0` and bounds `|q₂| ≤ s₀`, `|q₃| ≤ s₀³`, so the fiber has at
most `20 s₀⁴` forms. -/
private lemma fiber_card_le {X s₀ W : ℝ} (hX : 1 ≤ X) (hs₀ : 9 / 10 ≤ s₀)
    (hW : 10 ^ 6 * X ^ ((1 : ℝ) / 6) ≤ W)
    {a : Fin 5 → ℤ} {x₁ x₂ : ℤ} {S : Finset (Fin 5 → ℤ)}
    (ha_ev : qeval a x₁ x₂ = 1)
    (ha_c : ∀ i : Fin 5,
      |(a i : ℝ)| ≤ 6400 * X ^ ((1 : ℝ) / 6) * s₀ ^ (2 * (i.val : ℤ) - 4))
    (hsk : W / 2 ≤ skewSize s₀ x₁ x₂)
    (hS : ∀ b ∈ S, qeval b x₁ x₂ = 1 ∧
      ∀ i : Fin 5,
        |(b i : ℝ)| ≤ 6400 * X ^ ((1 : ℝ) / 6) * s₀ ^ (2 * (i.val : ℤ) - 4)) :
    (S.card : ℝ) ≤ 20 * s₀ ^ 4 := by
  have hs₀_pos : 0 < s₀ := by linarith
  have hXpos : 0 < X := by linarith
  have hWpos : 0 < W := lt_of_lt_of_le (by positivity) hW
  have hratio : 2 * (8 * (6400 * X ^ ((1 : ℝ) / 6))) / W ≤ (102400 : ℝ) / 10 ^ 6 := by
    have h1 : 102400 * X ^ ((1 : ℝ) / 6) ≤ (102400 / 10 ^ 6) * W := by
      have : (102400 : ℝ) / 10 ^ 6 * (10 ^ 6 * X ^ ((1 : ℝ) / 6)) =
          102400 * X ^ ((1 : ℝ) / 6) := by ring
      linarith
    exact (div_le_iff₀ hWpos).mpr (by linarith)
  let box : Finset (ℤ × ℤ) :=
    Finset.Icc (-⌊s₀⌋) ⌊s₀⌋ ×ˢ Finset.Icc (-⌊s₀ ^ 3⌋) ⌊s₀ ^ 3⌋
  classical
  have hq_spec : ∀ b ∈ S, ∃ q : Fin 4 → ℤ,
      b 0 = a 0 ∧ b 1 = a 1 ∧
      b 2 = a 2 + x₂ * q 2 ∧
      b 3 = a 3 + x₂ * q 3 - x₁ * q 2 ∧
      b 4 = a 4 - x₁ * q 3 ∧
      |(q 2 : ℝ)| ≤ s₀ ∧ |(q 3 : ℝ)| ≤ s₀ ^ 3 := by
    intro b hb
    obtain ⟨hb_ev, hb_c⟩ := hS b hb
    obtain ⟨q, h0, h1, h2, h3, h4, hqbd⟩ :=
      quotient_bound a b x₁ x₂ ha_ev hb_ev hs₀_pos ha_c hb_c
    have hq_le : ∀ j : Fin 4,
        |(q j : ℝ)| ≤ (102400 : ℝ) / 10 ^ 6 * s₀ ^ (2 * (j.val : ℤ) - 3) := by
      intro j
      have hj := hqbd j
      have hmul : |(q j : ℝ)| * (W / 2) ≤
          8 * (6400 * X ^ ((1 : ℝ) / 6)) * s₀ ^ (2 * (j.val : ℤ) - 3) :=
        (mul_le_mul_of_nonneg_left hsk (abs_nonneg _)).trans hj
      have hdiv : |(q j : ℝ)| ≤
          (2 * (8 * (6400 * X ^ ((1 : ℝ) / 6))) / W) * s₀ ^ (2 * (j.val : ℤ) - 3) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hWpos]
        linarith
      exact hdiv.trans (mul_le_mul_of_nonneg_right hratio (by positivity))
    have hq0 : q 0 = 0 := by
      have h := hq_le 0
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_sub] at h
      have hs3 : (9 / 10 : ℝ) ^ 3 ≤ s₀ ^ 3 := by gcongr
      have hlt : |(q 0 : ℝ)| < 1 := by
        rw [zpow_neg, show s₀ ^ (3 : ℤ) = s₀ ^ 3 by norm_cast] at h
        have hinv : (s₀ ^ 3)⁻¹ ≤ ((9 / 10 : ℝ) ^ 3)⁻¹ := inv_anti₀ (by norm_num) hs3
        nlinarith
      exact Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
    have hq1 : q 1 = 0 := by
      have h := hq_le 1
      simp only [Fin.val_one, Nat.cast_one, mul_one] at h
      have hlt : |(q 1 : ℝ)| < 1 := by
        have h' : s₀ ^ (2 - 3 : ℤ) = s₀⁻¹ := by norm_num [zpow_neg]
        rw [h'] at h
        have hinv : s₀⁻¹ ≤ (9 / 10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hs₀
        nlinarith
      exact Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
    have hq2 : |(q 2 : ℝ)| ≤ s₀ := by
      have h := hq_le 2
      have h' : s₀ ^ (2 * ((2 : Fin 4).val : ℤ) - 3) = s₀ := by norm_num
      rw [h'] at h; linarith
    have hq3 : |(q 3 : ℝ)| ≤ s₀ ^ 3 := by
      have h := hq_le 3
      have h' : s₀ ^ (2 * ((3 : Fin 4).val : ℤ) - 3) = s₀ ^ 3 := by norm_num
      rw [h'] at h
      have : 0 ≤ s₀ ^ 3 := by positivity
      linarith
    refine ⟨q, by simp [hq0] at h0; omega, by simp [hq0, hq1] at h1; omega,
      by simp [hq1] at h2; omega, by omega, by omega, hq2, hq3⟩
  let qmap : (Fin 5 → ℤ) → ℤ × ℤ := fun b =>
    if hb : b ∈ S then
      let q := (hq_spec b hb).choose
      (q 2, q 3)
    else (0, 0)
  have hcard : S.card ≤ box.card := by
    refine Finset.card_le_card_of_injOn qmap ?_ ?_
    · intro b hb
      simp only [Finset.mem_coe] at hb ⊢
      have hspec := (hq_spec b hb).choose_spec
      simp only [qmap, hb, ↓reduceDIte]
      exact Finset.mem_product.mpr
        ⟨mem_Icc_floor_of_abs_le hspec.2.2.2.2.2.1,
          mem_Icc_floor_of_abs_le hspec.2.2.2.2.2.2⟩
    · intro b hb c hc heq
      simp only [Finset.mem_coe] at hb hc
      have hsb := (hq_spec b hb).choose_spec
      have hsc := (hq_spec c hc).choose_spec
      simp only [qmap, hb, hc, ↓reduceDIte, Prod.mk.injEq] at heq
      funext i
      fin_cases i
      · exact hsb.1.trans hsc.1.symm
      · exact hsb.2.1.trans hsc.2.1.symm
      · change b 2 = c 2; rw [hsb.2.2.1, hsc.2.2.1, heq.1]
      · change b 3 = c 3; rw [hsb.2.2.2.1, hsc.2.2.2.1, heq.1, heq.2]
      · change b 4 = c 4; rw [hsb.2.2.2.2.1, hsc.2.2.2.2.1, heq.2]
  have hbox : (box.card : ℝ) ≤ 20 * s₀ ^ 4 := by
    rw [Finset.card_product, Nat.cast_mul]
    have h1 := card_Icc_floor_le (R := s₀) hs₀_pos.le
    have h2 := card_Icc_floor_le (R := s₀ ^ 3) (by positivity)
    have h1' : (2 * s₀ + 1 : ℝ) ≤ 4 * s₀ := by linarith
    have h2' : (2 * s₀ ^ 3 + 1 : ℝ) ≤ 4 * s₀ ^ 3 := by
      have : (9 / 10 : ℝ) ^ 3 ≤ s₀ ^ 3 := by gcongr
      linarith
    calc
      ((Finset.Icc (-⌊s₀⌋) ⌊s₀⌋).card : ℝ) * ((Finset.Icc (-⌊s₀ ^ 3⌋) ⌊s₀ ^ 3⌋).card : ℝ)
        ≤ (2 * s₀ + 1) * (2 * s₀ ^ 3 + 1) := by gcongr
      _ ≤ (4 * s₀) * (4 * s₀ ^ 3) := by gcongr
      _ = 16 * s₀ ^ 4 := by ring
      _ ≤ 20 * s₀ ^ 4 := by
        have hnn : 0 ≤ s₀ ^ 4 := by positivity
        linarith
  exact (by exact_mod_cast hcard : (S.card : ℝ) ≤ box.card).trans hbox

/-- Regime E: on a shell with `10⁶ X^{1/6} ≤ W ≤ C_cap X^{11/24 + 1/100}`, at most `C X^{7/10}` forms. -/
theorem shell_large_count {Ccap : ℝ} (hCcap : 0 < Ccap) :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ X ≥ X₀, ∀ s₀ W : ℝ, 9 / 10 ≤ s₀ →
      10 ^ 6 * X ^ ((1 : ℝ) / 6) ≤ W → W ≤ Ccap * X ^ ((11 : ℝ) / 24 + 1 / 100) →
      ∀ T : Finset (Fin 5 → ℤ), (∀ a ∈ T, shellForm X s₀ W a) →
        (T.card : ℝ) ≤ C * X ^ ((7 : ℝ) / 10) := by
  obtain ⟨Cη, hCη_pos, hdiv⟩ := card_divisors_le_rpow (ε := (1 : ℝ) / 1000) (by norm_num)
  let M : ℝ := 102400 * Ccap ^ 4 + 1
  let X₀ : ℝ := M ^ 2
  let C : ℝ := (1200 * Cη + 360) * 2000 * Ccap
  refine ⟨C, X₀, by positivity, ?_⟩
  intro X hX s₀ W hs₀ hWlo hWhi T hT
  have hM_ge_one : 1 ≤ M := by dsimp [M]; linarith [pow_nonneg hCcap.le 4]
  have hX_ge_one : 1 ≤ X := by
    have : 1 ≤ M ^ 2 := by nlinarith
    linarith
  have hXpos : 0 < X := by linarith
  have hs₀_pos : 0 < s₀ := by linarith
  have hWpos : 0 < W := lt_of_lt_of_le (by positivity) hWlo
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  let B₀ : ℝ := 400 * X ^ ((1 : ℝ) / 6)
  have hB₀_pos : 0 < B₀ := by positivity
  -- Choose a witness pair `(x₁, x₂)` for every form `a ∈ T`.
  classical
  let witness : (Fin 5 → ℤ) → ℤ × ℤ := fun a =>
    if h : a ∈ T then
      let h' := shell_at_base hs₀_pos hXpos.le (hT a h)
      (h'.choose, h'.choose_spec.choose)
    else (0, 0)
  have hwit : ∀ a ∈ T,
      a 0 ≠ 0 ∧ qeval a (witness a).1 (witness a).2 = 1 ∧
      |(a 0 : ℝ)| ≤ B₀ * s₀ ^ (-4 : ℤ) ∧
      (∀ i : Fin 5,
        |(a i : ℝ)| ≤ 6400 * X ^ ((1 : ℝ) / 6) * s₀ ^ (2 * (i.val : ℤ) - 4)) ∧
      W / 2 ≤ skewSize s₀ (witness a).1 (witness a).2 ∧
      |((witness a).1 : ℝ)| < 4 * s₀ * W ∧
      |((witness a).2 : ℝ)| < 2 * W / s₀ := by
    intro a ha
    have hspec := (shell_at_base hs₀_pos hXpos.le (hT a ha)).choose_spec.choose_spec
    simpa [witness, ha, B₀] using hspec
  -- From any element of `T`, deduce `s₀⁴ ≤ B₀`.
  have hs₀4 : s₀ ^ 4 ≤ B₀ := by
    obtain ⟨a₀, ha₀⟩ := hTne
    have h1 := (hwit a₀ ha₀).1
    have h2 := (hwit a₀ ha₀).2.2.1
    have ha1 : (1 : ℝ) ≤ |(a₀ 0 : ℝ)| := by exact_mod_cast Int.one_le_abs h1
    have h3 : (1 : ℝ) ≤ B₀ * s₀ ^ (-4 : ℤ) := ha1.trans h2
    rw [zpow_neg, show (s₀ ^ (4 : ℤ)) = s₀ ^ 4 by norm_cast] at h3
    have h4 : 0 < s₀ ^ 4 := by positivity
    linarith [(le_mul_inv_iff₀ h4).mp h3]
  -- Partition `T` by witness pair.
  let P : Finset (ℤ × ℤ) := T.image witness
  have hT_card_le : (T.card : ℝ) ≤ (P.card : ℝ) * (20 * s₀ ^ 4) := by
    have hsum : T.card ≤ ∑ p ∈ P, (T.filter (fun a => witness a = p)).card := by
      have hsub : T ⊆ P.biUnion (fun p => T.filter (fun a => witness a = p)) := by
        intro a ha
        exact Finset.mem_biUnion.mpr ⟨witness a, Finset.mem_image_of_mem witness ha,
          Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hfib : ∀ p ∈ P, ((T.filter (fun a => witness a = p)).card : ℝ) ≤ 20 * s₀ ^ 4 := by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      have hwa := hwit a ha
      refine fiber_card_le hX_ge_one hs₀ hWlo hwa.2.1 hwa.2.2.2.1 hwa.2.2.2.2.1 ?_
      intro b hb
      obtain ⟨hbT, hbw⟩ := Finset.mem_filter.mp hb
      have hwb := hwit b hbT
      rw [hbw] at hwb
      exact ⟨hwb.2.1, hwb.2.2.2.1⟩
    calc
      (T.card : ℝ) ≤ ∑ p ∈ P, ((T.filter (fun a => witness a = p)).card : ℝ) := by
        exact_mod_cast hsum
      _ ≤ ∑ _p ∈ P, (20 * s₀ ^ 4 : ℝ) := Finset.sum_le_sum hfib
      _ = (P.card : ℝ) * (20 * s₀ ^ 4) := by simp
  -- Bound `P.card` by mapping each pair `(x₁, x₂) ∈ P` to `(a₀, x₁, x₂)`.
  let A_box : Finset ℤ := Finset.Icc (-⌊B₀ * s₀ ^ (-4 : ℤ)⌋) ⌊B₀ * s₀ ^ (-4 : ℤ)⌋
  let X1_box : Finset ℤ := Finset.Icc (-⌊4 * s₀ * W⌋) ⌊4 * s₀ * W⌋
  let X2_box : Finset ℤ := Finset.Icc (-⌊2 * W / s₀⌋) ⌊2 * W / s₀⌋
  let S_nz : Finset (ℤ × ℤ × ℤ) :=
    (A_box ×ˢ X1_box).biUnion fun ax =>
      let M₀ : ℤ := ax.1 * ax.2 ^ 4 - 1
      if M₀ = 0 then ∅
      else (M₀.natAbs.divisors.biUnion
        (fun k : ℕ => ({(k : ℤ), -(k : ℤ)} : Finset ℤ))).image (fun x₂ => (ax.1, ax.2, x₂))
  let S_z : Finset (ℤ × ℤ × ℤ) :=
    ({(1 : ℤ)} : Finset ℤ) ×ˢ ({(1 : ℤ), -1} : Finset ℤ) ×ˢ X2_box
  have hP_le : P.card ≤ S_nz.card + S_z.card := by
    let rep : ℤ × ℤ → ℤ × ℤ × ℤ := fun p =>
      if hp : p ∈ P then
        let a := (Finset.mem_image.mp hp).choose
        (a 0, p.1, p.2)
      else (0, 0, 0)
    have hsub : P.image rep ⊆ S_nz ∪ S_z := by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      let a := (Finset.mem_image.mp hp).choose
      have ha_spec := (Finset.mem_image.mp hp).choose_spec
      have haT : a ∈ T := ha_spec.1
      have hwa_eq : witness a = p := ha_spec.2
      have hwa := hwit a haT
      rw [hwa_eq] at hwa
      have hrep_eq : rep p = (a 0, p.1, p.2) := by simp [rep, hp, a]
      rw [hrep_eq]
      have hdvd : p.2 ∣ a 0 * p.1 ^ 4 - 1 := dvd_leading_sub_one hwa.2.1
      by_cases hM₀ : a 0 * p.1 ^ 4 - 1 = 0
      · apply Finset.mem_union_right
        have hmul1 : a 0 * p.1 ^ 4 = 1 := by linarith
        have hx1_dvd : p.1 ^ 4 ∣ (1 : ℤ) := ⟨a 0, by linarith⟩
        have hx1_abs : p.1.natAbs = 1 := by
          have h1 : p.1.natAbs ^ 4 ∣ 1 := by
            have := Int.natAbs_dvd_natAbs.mpr hx1_dvd
            simpa [Int.natAbs_pow] using this
          have h2 : p.1.natAbs ^ 4 = 1 := Nat.eq_one_of_dvd_one h1
          have h3 : p.1.natAbs ≤ 1 := by
            by_contra hc
            have : 2 ≤ p.1.natAbs := by omega
            have : 2 ^ 4 ≤ p.1.natAbs ^ 4 := Nat.pow_le_pow_left this 4
            omega
          have h4 : p.1.natAbs ≠ 0 := by intro hz; simp [hz] at h2
          omega
        have hx1_pm : p.1 = 1 ∨ p.1 = -1 := by
          rcases Int.natAbs_eq p.1 with h | h <;> rw [hx1_abs] at h <;> omega
        have ha0_one : a 0 = 1 := by
          rcases hx1_pm with h | h <;> rw [h] at hmul1 <;> linarith
        have hx2_mem : p.2 ∈ X2_box := mem_Icc_floor_of_abs_le hwa.2.2.2.2.2.2.le
        refine Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr ha0_one, ?_⟩
        refine Finset.mem_product.mpr ⟨?_, hx2_mem⟩
        rcases hx1_pm with h | h <;> simp [h]
      · apply Finset.mem_union_left
        refine Finset.mem_biUnion.mpr ⟨(a 0, p.1), ?_, ?_⟩
        · exact Finset.mem_product.mpr
            ⟨mem_Icc_floor_of_abs_le hwa.2.2.1,
              mem_Icc_floor_of_abs_le hwa.2.2.2.2.2.1.le⟩
        · simp only [hM₀, ↓reduceIte]
          exact Finset.mem_image.mpr ⟨p.2, mem_signedDivisors_of_dvd hM₀ hdvd, rfl⟩
    have hinj : Set.InjOn rep (P : Set (ℤ × ℤ)) := by
      intro p hp q hq heq
      simp only [Finset.mem_coe] at hp hq
      have h1 : (rep p).2 = (rep q).2 := congrArg Prod.snd heq
      simp only [rep, hp, hq, ↓reduceDIte] at h1
      exact h1
    calc
      P.card = (P.image rep).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (S_nz ∪ S_z).card := Finset.card_le_card hsub
      _ ≤ S_nz.card + S_z.card := Finset.card_union_le _ _
  -- Bound `|M₀| ≤ X³` for every `(a₀, x₁) ∈ A_box ×ˢ X1_box`.
  have hX3 : 102400 * Ccap ^ 4 * X ^ ((2 : ℝ) + 1 / 25) + 1 ≤ X ^ (3 : ℝ) := by
    have hX_half : M ≤ X ^ ((1 : ℝ) / 2) := by
      have h1 : (M ^ 2) ^ ((1 : ℝ) / 2) ≤ X ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hX (by norm_num)
      have h2 : (M ^ 2) ^ ((1 : ℝ) / 2) = M := by
        rw [← Real.rpow_natCast M 2, ← Real.rpow_mul (by positivity)]
        norm_num
      linarith
    have hX_24 : M ≤ X ^ ((24 : ℝ) / 25) :=
      hX_half.trans (Real.rpow_le_rpow_of_exponent_le hX_ge_one (by norm_num))
    have hX_204 : 1 ≤ X ^ ((2 : ℝ) + 1 / 25) := Real.one_le_rpow hX_ge_one (by norm_num)
    calc
      102400 * Ccap ^ 4 * X ^ ((2 : ℝ) + 1 / 25) + 1
        ≤ 102400 * Ccap ^ 4 * X ^ ((2 : ℝ) + 1 / 25) + X ^ ((2 : ℝ) + 1 / 25) := by linarith
      _ = M * X ^ ((2 : ℝ) + 1 / 25) := by dsimp [M]; ring
      _ ≤ X ^ ((24 : ℝ) / 25) * X ^ ((2 : ℝ) + 1 / 25) :=
        mul_le_mul_of_nonneg_right hX_24 (by positivity)
      _ = X ^ ((24 : ℝ) / 25 + ((2 : ℝ) + 1 / 25)) := (Real.rpow_add hXpos _ _).symm
      _ = X ^ (3 : ℝ) := by norm_num
  have hSnz_card : (S_nz.card : ℝ) ≤
      (2 * B₀ * s₀ ^ (-4 : ℤ) + 1) * (8 * s₀ * W + 1) * (2 * Cη * X ^ ((3 : ℝ) / 1000)) := by
    have hterm : ∀ ax ∈ A_box ×ˢ X1_box,
        (((let M₀ : ℤ := ax.1 * ax.2 ^ 4 - 1
          if M₀ = 0 then ∅
          else (M₀.natAbs.divisors.biUnion
            (fun k : ℕ => ({(k : ℤ), -(k : ℤ)} : Finset ℤ))).image
              (fun x₂ => (ax.1, ax.2, x₂))).card : ℕ) : ℝ) ≤
          2 * Cη * X ^ ((3 : ℝ) / 1000) := by
      intro ax hax
      obtain ⟨ha_mem, hx1_mem⟩ := Finset.mem_product.mp hax
      have ha_abs : |(ax.1 : ℝ)| ≤ B₀ * s₀ ^ (-4 : ℤ) := by
        have h := Finset.mem_Icc.mp ha_mem
        refine abs_le.mpr ⟨?_, ?_⟩
        · have : (-(⌊B₀ * s₀ ^ (-4 : ℤ)⌋ : ℝ)) ≤ (ax.1 : ℝ) := by exact_mod_cast h.1
          linarith [Int.floor_le (B₀ * s₀ ^ (-4 : ℤ))]
        · have : (ax.1 : ℝ) ≤ (⌊B₀ * s₀ ^ (-4 : ℤ)⌋ : ℝ) := by exact_mod_cast h.2
          linarith [Int.floor_le (B₀ * s₀ ^ (-4 : ℤ))]
      have hx1_abs : |(ax.2 : ℝ)| ≤ 4 * s₀ * W := by
        have h := Finset.mem_Icc.mp hx1_mem
        refine abs_le.mpr ⟨?_, ?_⟩
        · have : (-(⌊4 * s₀ * W⌋ : ℝ)) ≤ (ax.2 : ℝ) := by exact_mod_cast h.1
          linarith [Int.floor_le (4 * s₀ * W)]
        · have : (ax.2 : ℝ) ≤ (⌊4 * s₀ * W⌋ : ℝ) := by exact_mod_cast h.2
          linarith [Int.floor_le (4 * s₀ * W)]
      dsimp only
      split_ifs with hM₀
      · simp only [Finset.card_empty, Nat.cast_zero]; positivity
      · have hM_le : ((ax.1 * ax.2 ^ 4 - 1).natAbs : ℝ) ≤ X ^ (3 : ℝ) := by
          have heq : ((ax.1 * ax.2 ^ 4 - 1).natAbs : ℝ) = |(ax.1 : ℝ) * (ax.2 : ℝ) ^ 4 - 1| := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
          rw [heq]
          have htri : |(ax.1 : ℝ) * (ax.2 : ℝ) ^ 4 - 1| ≤ |(ax.1 : ℝ)| * |(ax.2 : ℝ)| ^ 4 + 1 := by
            calc
              |(ax.1 : ℝ) * (ax.2 : ℝ) ^ 4 - 1|
                ≤ |(ax.1 : ℝ) * (ax.2 : ℝ) ^ 4| + |(1 : ℝ)| := abs_sub _ _
              _ = |(ax.1 : ℝ)| * |(ax.2 : ℝ)| ^ 4 + 1 := by simp [abs_mul, abs_pow]
          have hprod : |(ax.1 : ℝ)| * |(ax.2 : ℝ)| ^ 4 ≤ 256 * B₀ * W ^ 4 := by
            calc
              |(ax.1 : ℝ)| * |(ax.2 : ℝ)| ^ 4
                ≤ (B₀ * s₀ ^ (-4 : ℤ)) * (4 * s₀ * W) ^ 4 := by gcongr
              _ = 256 * B₀ * W ^ 4 * (s₀ ^ (-4 : ℤ) * s₀ ^ 4) := by ring
              _ = 256 * B₀ * W ^ 4 := by
                rw [zpow_neg, show (s₀ ^ (4 : ℤ)) = s₀ ^ 4 by norm_cast,
                  inv_mul_cancel₀ (by positivity), mul_one]
          have hW4 : W ^ 4 ≤ Ccap ^ 4 * X ^ (4 * ((11 : ℝ) / 24 + 1 / 100)) := by
            calc
              W ^ 4 ≤ (Ccap * X ^ ((11 : ℝ) / 24 + 1 / 100)) ^ 4 := by gcongr
              _ = Ccap ^ 4 * (X ^ ((11 : ℝ) / 24 + 1 / 100)) ^ 4 := by ring
              _ = Ccap ^ 4 * X ^ (4 * ((11 : ℝ) / 24 + 1 / 100)) := by
                rw [← Real.rpow_natCast (X ^ _) 4, ← Real.rpow_mul hXpos.le]
                congr 2; ring
          have hBW : 256 * B₀ * W ^ 4 ≤ 102400 * Ccap ^ 4 * X ^ ((2 : ℝ) + 1 / 25) := by
            calc
              256 * B₀ * W ^ 4
                ≤ 256 * (400 * X ^ ((1 : ℝ) / 6)) *
                    (Ccap ^ 4 * X ^ (4 * ((11 : ℝ) / 24 + 1 / 100))) := by
                  dsimp [B₀]; gcongr
              _ = 102400 * Ccap ^ 4 *
                    (X ^ ((1 : ℝ) / 6) * X ^ (4 * ((11 : ℝ) / 24 + 1 / 100))) := by ring
              _ = 102400 * Ccap ^ 4 * X ^ ((2 : ℝ) + 1 / 25) := by
                rw [← Real.rpow_add hXpos]; congr 2; norm_num
          linarith
        refine (by exact_mod_cast (Finset.card_image_le.trans (card_signedDivisors_le _)) :
          (((ax.1 * ax.2 ^ 4 - 1).natAbs.divisors.biUnion
            (fun k : ℕ => ({(k : ℤ), -(k : ℤ)} : Finset ℤ))).image
              (fun x₂ => (ax.1, ax.2, x₂))).card ≤
            2 * ((ax.1 * ax.2 ^ 4 - 1).natAbs.divisors.card : ℝ)).trans ?_
        have hd := hdiv (ax.1 * ax.2 ^ 4 - 1).natAbs
        have hrp : ((ax.1 * ax.2 ^ 4 - 1).natAbs : ℝ) ^ ((1 : ℝ) / 1000) ≤
            X ^ ((3 : ℝ) / 1000) := by
          calc
            ((ax.1 * ax.2 ^ 4 - 1).natAbs : ℝ) ^ ((1 : ℝ) / 1000)
              ≤ (X ^ (3 : ℝ)) ^ ((1 : ℝ) / 1000) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hM_le (by norm_num)
            _ = X ^ ((3 : ℝ) / 1000) := by
              rw [← Real.rpow_mul hXpos.le]; norm_num
        calc
          2 * ((ax.1 * ax.2 ^ 4 - 1).natAbs.divisors.card : ℝ)
            ≤ 2 * (Cη * ((ax.1 * ax.2 ^ 4 - 1).natAbs : ℝ) ^ ((1 : ℝ) / 1000)) := by gcongr
          _ ≤ 2 * (Cη * X ^ ((3 : ℝ) / 1000)) := by gcongr
          _ = 2 * Cη * X ^ ((3 : ℝ) / 1000) := by ring
    have hbi : (S_nz.card : ℝ) ≤
        ∑ ax ∈ A_box ×ˢ X1_box, (2 * Cη * X ^ ((3 : ℝ) / 1000) : ℝ) := by
      have h1 : S_nz.card ≤ ∑ ax ∈ A_box ×ˢ X1_box,
          (let M₀ : ℤ := ax.1 * ax.2 ^ 4 - 1
          if M₀ = 0 then ∅
          else (M₀.natAbs.divisors.biUnion
            (fun k : ℕ => ({(k : ℤ), -(k : ℤ)} : Finset ℤ))).image
              (fun x₂ => (ax.1, ax.2, x₂))).card := Finset.card_biUnion_le
      exact (by exact_mod_cast h1 : (S_nz.card : ℝ) ≤ _).trans (Finset.sum_le_sum hterm)
    have hA : (A_box.card : ℝ) ≤ 2 * B₀ * s₀ ^ (-4 : ℤ) + 1 := by
      simpa only [mul_assoc] using card_Icc_floor_le (R := B₀ * s₀ ^ (-4 : ℤ)) (by positivity)
    have hX1 : (X1_box.card : ℝ) ≤ 8 * s₀ * W + 1 := by
      have := card_Icc_floor_le (R := 4 * s₀ * W) (by positivity)
      linarith
    calc
      (S_nz.card : ℝ) ≤ ((A_box ×ˢ X1_box).card : ℝ) * (2 * Cη * X ^ ((3 : ℝ) / 1000)) := by
        simpa using hbi
      _ = (A_box.card : ℝ) * (X1_box.card : ℝ) * (2 * Cη * X ^ ((3 : ℝ) / 1000)) := by
        rw [Finset.card_product, Nat.cast_mul]
      _ ≤ (2 * B₀ * s₀ ^ (-4 : ℤ) + 1) * (8 * s₀ * W + 1) * (2 * Cη * X ^ ((3 : ℝ) / 1000)) := by
        gcongr
  have hSz_card : (S_z.card : ℝ) ≤ 2 * (4 * W / s₀ + 1) := by
    have h1 : S_z.card ≤ 2 * X2_box.card := by
      simp only [S_z, Finset.card_product, Finset.card_singleton, one_mul]
      exact Nat.mul_le_mul_right _ Finset.card_le_two
    have h2 : (X2_box.card : ℝ) ≤ 4 * W / s₀ + 1 := by
      have h := card_Icc_floor_le (R := 2 * W / s₀) (by positivity)
      have heq : 2 * (2 * W / s₀) + 1 = 4 * W / s₀ + 1 := by ring
      linarith
    exact (by exact_mod_cast h1 : (S_z.card : ℝ) ≤ 2 * X2_box.card).trans (by linarith)
  -- Assemble the final bound.
  have hterm_nz : (2 * B₀ * s₀ ^ (-4 : ℤ) + 1) * (8 * s₀ * W + 1) *
      (2 * Cη * X ^ ((3 : ℝ) / 1000)) * (20 * s₀ ^ 4) ≤
      1200 * Cη * B₀ * s₀ * W * X ^ ((3 : ℝ) / 1000) := by
    have h1 : 2 * B₀ * s₀ ^ (-4 : ℤ) + 1 ≤ 3 * B₀ * s₀ ^ (-4 : ℤ) := by
      have hinv : 1 ≤ B₀ * s₀ ^ (-4 : ℤ) := by
        rw [zpow_neg, show s₀ ^ (4 : ℤ) = s₀ ^ 4 by norm_cast]
        exact (le_mul_inv_iff₀ (by positivity : 0 < s₀ ^ 4)).mpr (by linarith)
      linarith
    have hW1 : 1 ≤ W := by
      have : 1 ≤ X ^ ((1 : ℝ) / 6) := Real.one_le_rpow hX_ge_one (by norm_num)
      linarith
    have h2 : 8 * s₀ * W + 1 ≤ 10 * s₀ * W := by nlinarith
    calc
      (2 * B₀ * s₀ ^ (-4 : ℤ) + 1) * (8 * s₀ * W + 1) *
          (2 * Cη * X ^ ((3 : ℝ) / 1000)) * (20 * s₀ ^ 4)
        ≤ (3 * B₀ * s₀ ^ (-4 : ℤ)) * (10 * s₀ * W) *
            (2 * Cη * X ^ ((3 : ℝ) / 1000)) * (20 * s₀ ^ 4) := by gcongr
      _ = 1200 * Cη * B₀ * s₀ * W * X ^ ((3 : ℝ) / 1000) * (s₀ ^ (-4 : ℤ) * s₀ ^ 4) := by ring
      _ = 1200 * Cη * B₀ * s₀ * W * X ^ ((3 : ℝ) / 1000) := by
        rw [zpow_neg, show s₀ ^ (4 : ℤ) = s₀ ^ 4 by norm_cast,
          inv_mul_cancel₀ (by positivity), mul_one]
  have hterm_z : 2 * (4 * W / s₀ + 1) * (20 * s₀ ^ 4) ≤
      360 * B₀ * s₀ * W * X ^ ((3 : ℝ) / 1000) := by
    have hW1 : 1 ≤ W := by
      have : 1 ≤ X ^ ((1 : ℝ) / 6) := Real.one_le_rpow hX_ge_one (by norm_num)
      linarith only [hWlo, this]
    have hXeta : 1 ≤ X ^ ((3 : ℝ) / 1000) := Real.one_le_rpow hX_ge_one (by norm_num)
    have hs2_lo : (9 / 10 : ℝ) ^ 2 ≤ s₀ ^ 2 := by nlinarith only [hs₀]
    have h_s2 : s₀ ^ 2 ≤ 2 * B₀ := by
      have hmul : s₀ ^ 2 * (9 / 10 : ℝ) ^ 2 ≤ s₀ ^ 2 * s₀ ^ 2 :=
        mul_le_mul_of_nonneg_left hs2_lo (sq_nonneg s₀)
      have heq : s₀ ^ 2 * s₀ ^ 2 = s₀ ^ 4 := by ring
      linarith only [hmul, heq, hs₀4, hB₀_pos]
    have h1 : 4 * W * s₀ ^ 3 ≤ 8 * B₀ * s₀ * W := by
      have hmul : s₀ ^ 2 * (4 * s₀ * W) ≤ (2 * B₀) * (4 * s₀ * W) :=
        mul_le_mul_of_nonneg_right h_s2 (by positivity)
      linarith only [hmul]
    have h2 : s₀ ^ 4 ≤ B₀ * s₀ * W := by
      have hsW : 1 ≤ s₀ * W := by
        have hW2 : (10 : ℝ) ^ 6 ≤ W := by
          have : 1 ≤ X ^ ((1 : ℝ) / 6) := Real.one_le_rpow hX_ge_one (by norm_num)
          linarith only [hWlo, this]
        nlinarith only [hs₀, hW2]
      calc
        s₀ ^ 4 ≤ B₀ := hs₀4
        _ ≤ B₀ * (s₀ * W) := le_mul_of_one_le_right hB₀_pos.le hsW
        _ = B₀ * s₀ * W := by ring
    have h3 : 2 * (4 * W / s₀ + 1) * (20 * s₀ ^ 4) = 40 * (4 * W * s₀ ^ 3 + s₀ ^ 4) := by
      field_simp; ring
    rw [h3]
    calc
      40 * (4 * W * s₀ ^ 3 + s₀ ^ 4) ≤ 360 * B₀ * s₀ * W := by linarith only [h1, h2]
      _ ≤ 360 * B₀ * s₀ * W * X ^ ((3 : ℝ) / 1000) :=
        le_mul_of_one_le_right (by positivity) hXeta
  have hmain_exp : B₀ * s₀ * W * X ^ ((3 : ℝ) / 1000) ≤ 2000 * Ccap * X ^ ((7 : ℝ) / 10) := by
    have hs₀_bd : s₀ ≤ 5 * X ^ ((1 : ℝ) / 24) := by
      have h1 : s₀ ^ 4 ≤ (5 * X ^ ((1 : ℝ) / 24)) ^ 4 := by
        calc
          s₀ ^ 4 ≤ B₀ := hs₀4
          _ = 400 * X ^ ((1 : ℝ) / 6) := rfl
          _ ≤ 625 * X ^ ((1 : ℝ) / 6) := by linarith [Real.rpow_nonneg hXpos.le ((1 : ℝ) / 6)]
          _ = (5 * X ^ ((1 : ℝ) / 24)) ^ 4 := by
            rw [mul_pow, ← Real.rpow_natCast (X ^ _) 4, ← Real.rpow_mul hXpos.le]
            norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h1
    have hpow : X ^ ((1 : ℝ) / 6) * X ^ ((1 : ℝ) / 24) *
        X ^ ((11 : ℝ) / 24 + 1 / 100) * X ^ ((3 : ℝ) / 1000) ≤ X ^ ((7 : ℝ) / 10) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge_one (by norm_num)
    calc
      B₀ * s₀ * W * X ^ ((3 : ℝ) / 1000)
        ≤ (400 * X ^ ((1 : ℝ) / 6)) * (5 * X ^ ((1 : ℝ) / 24)) *
            (Ccap * X ^ ((11 : ℝ) / 24 + 1 / 100)) * X ^ ((3 : ℝ) / 1000) := by
          dsimp [B₀]; gcongr
      _ = 2000 * Ccap * (X ^ ((1 : ℝ) / 6) * X ^ ((1 : ℝ) / 24) *
            X ^ ((11 : ℝ) / 24 + 1 / 100) * X ^ ((3 : ℝ) / 1000)) := by ring
      _ ≤ 2000 * Ccap * X ^ ((7 : ℝ) / 10) := by gcongr
  calc
    (T.card : ℝ) ≤ (P.card : ℝ) * (20 * s₀ ^ 4) := hT_card_le
    _ ≤ ((S_nz.card : ℝ) + (S_z.card : ℝ)) * (20 * s₀ ^ 4) := by
      have : (P.card : ℝ) ≤ (S_nz.card : ℝ) + (S_z.card : ℝ) := by exact_mod_cast hP_le
      gcongr
    _ ≤ ((2 * B₀ * s₀ ^ (-4 : ℤ) + 1) * (8 * s₀ * W + 1) * (2 * Cη * X ^ ((3 : ℝ) / 1000)) +
          2 * (4 * W / s₀ + 1)) * (20 * s₀ ^ 4) := by gcongr
    _ = (2 * B₀ * s₀ ^ (-4 : ℤ) + 1) * (8 * s₀ * W + 1) *
          (2 * Cη * X ^ ((3 : ℝ) / 1000)) * (20 * s₀ ^ 4) +
        2 * (4 * W / s₀ + 1) * (20 * s₀ ^ 4) := by ring
    _ ≤ 1200 * Cη * B₀ * s₀ * W * X ^ ((3 : ℝ) / 1000) +
        360 * B₀ * s₀ * W * X ^ ((3 : ℝ) / 1000) := add_le_add hterm_nz hterm_z
    _ = (1200 * Cη + 360) * (B₀ * s₀ * W * X ^ ((3 : ℝ) / 1000)) := by ring
    _ ≤ (1200 * Cη + 360) * (2000 * Ccap * X ^ ((7 : ℝ) / 10)) := by gcongr
    _ = C * X ^ ((7 : ℝ) / 10) := by dsimp [C]; ring

end SilvermanElliptic
