module

public import Mathlib
public import Basic

/-! # QuotientBound: skewed Dedekind–Gauss quotients (Lemma 5.2(2)) — two forms representing `1` at
the same primitive vector differ by `(x₂ x - x₁ y) · (q₀ x³ + q₁ x² y + q₂ x y² + q₃ y³)` with small `qⱼ` -/

@[expose] public section

namespace SilvermanElliptic

private lemma exists_quotient_of_qeval_eq_zero (a b : Fin 5 → ℤ) (x₁ x₂ : ℤ)
    (ha : qeval a x₁ x₂ = 1) (hb : qeval b x₁ x₂ = 1) :
    ∃ q : Fin 4 → ℤ,
      b 0 - a 0 = x₂ * q 0 ∧ b 1 - a 1 = x₂ * q 1 - x₁ * q 0 ∧
      b 2 - a 2 = x₂ * q 2 - x₁ * q 1 ∧ b 3 - a 3 = x₂ * q 3 - x₁ * q 2 ∧
      b 4 - a 4 = -(x₁ * q 3) := by
  have hd : (b 0 - a 0) * x₁ ^ 4 + (b 1 - a 1) * x₁ ^ 3 * x₂ + (b 2 - a 2) * x₁ ^ 2 * x₂ ^ 2 +
      (b 3 - a 3) * x₁ * x₂ ^ 3 + (b 4 - a 4) * x₂ ^ 4 = 0 := by
    have h1 := sub_eq_zero.mpr (hb.trans ha.symm)
    unfold qeval at h1
    linarith
  by_cases hx₂ : x₂ = 0
  · subst hx₂
    have ha0 : a 0 * x₁ ^ 4 = 1 := by
      unfold qeval at ha
      linarith
    have hx₁_sq : x₁ ^ 2 = 1 := by
      have hdiv : x₁ ∣ 1 := ⟨a 0 * x₁ ^ 3, by linarith⟩
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdiv) with rfl | rfl <;> norm_num
    have hd0 : b 0 - a 0 = 0 := by
      have h0 : (b 0 - a 0) * x₁ ^ 4 = 0 := by linarith
      have h4 : x₁ ^ 4 = 1 := by nlinarith [hx₁_sq]
      rw [h4, mul_one] at h0
      exact h0
    refine ⟨![-(b 1 - a 1) * x₁, -(b 2 - a 2) * x₁, -(b 3 - a 3) * x₁, -(b 4 - a 4) * x₁],
      ?_, ?_, ?_, ?_, ?_⟩
    · simp [hd0]
    · dsimp; ring_nf; rw [hx₁_sq]; ring
    · dsimp; ring_nf; rw [hx₁_sq]; ring
    · dsimp; ring_nf; rw [hx₁_sq]; ring
    · dsimp; ring_nf; rw [hx₁_sq]; ring
  · have hcop : IsCoprime x₂ x₁ :=
      ⟨a 4 * x₂ ^ 3, a 0 * x₁ ^ 3 + a 1 * x₁ ^ 2 * x₂ + a 2 * x₁ * x₂ ^ 2 + a 3 * x₂ ^ 3, by
        unfold qeval at ha; linarith⟩
    have dvd0 : x₂ ∣ (b 0 - a 0) :=
      (hcop.pow_right (n := 4)).dvd_of_dvd_mul_right
        ⟨-((b 1 - a 1) * x₁ ^ 3 + (b 2 - a 2) * x₁ ^ 2 * x₂ + (b 3 - a 3) * x₁ * x₂ ^ 2 +
            (b 4 - a 4) * x₂ ^ 3), by linarith⟩
    obtain ⟨q0, hq0⟩ := dvd0
    have hd1 : (b 1 - a 1 + x₁ * q0) * x₁ ^ 3 + (b 2 - a 2) * x₁ ^ 2 * x₂ +
        (b 3 - a 3) * x₁ * x₂ ^ 2 + (b 4 - a 4) * x₂ ^ 3 = 0 := by
      have hmul : x₂ * ((b 1 - a 1 + x₁ * q0) * x₁ ^ 3 + (b 2 - a 2) * x₁ ^ 2 * x₂ +
          (b 3 - a 3) * x₁ * x₂ ^ 2 + (b 4 - a 4) * x₂ ^ 3) = 0 := by
        rw [hq0] at hd; linarith
      exact (mul_eq_zero.mp hmul).resolve_left hx₂
    have dvd1 : x₂ ∣ (b 1 - a 1 + x₁ * q0) :=
      (hcop.pow_right (n := 3)).dvd_of_dvd_mul_right
        ⟨-((b 2 - a 2) * x₁ ^ 2 + (b 3 - a 3) * x₁ * x₂ + (b 4 - a 4) * x₂ ^ 2), by linarith⟩
    obtain ⟨q1, hq1⟩ := dvd1
    have hd2 : (b 2 - a 2 + x₁ * q1) * x₁ ^ 2 + (b 3 - a 3) * x₁ * x₂ +
        (b 4 - a 4) * x₂ ^ 2 = 0 := by
      have hmul : x₂ * ((b 2 - a 2 + x₁ * q1) * x₁ ^ 2 + (b 3 - a 3) * x₁ * x₂ +
          (b 4 - a 4) * x₂ ^ 2) = 0 := by
        linear_combination hd1 - hq1 * x₁ ^ 3
      exact (mul_eq_zero.mp hmul).resolve_left hx₂
    have dvd2 : x₂ ∣ (b 2 - a 2 + x₁ * q1) :=
      (hcop.pow_right (n := 2)).dvd_of_dvd_mul_right
        ⟨-((b 3 - a 3) * x₁ + (b 4 - a 4) * x₂), by linarith⟩
    obtain ⟨q2, hq2⟩ := dvd2
    have hd3 : (b 3 - a 3 + x₁ * q2) * x₁ + (b 4 - a 4) * x₂ = 0 := by
      have hmul : x₂ * ((b 3 - a 3 + x₁ * q2) * x₁ + (b 4 - a 4) * x₂) = 0 := by
        linear_combination hd2 - hq2 * x₁ ^ 2
      exact (mul_eq_zero.mp hmul).resolve_left hx₂
    have dvd3 : x₂ ∣ (b 3 - a 3 + x₁ * q2) :=
      hcop.dvd_of_dvd_mul_right ⟨-(b 4 - a 4), by linarith⟩
    obtain ⟨q3, hq3⟩ := dvd3
    have hd4 : b 4 - a 4 + x₁ * q3 = 0 := by
      have hmul : x₂ * (b 4 - a 4 + x₁ * q3) = 0 := by
        linear_combination hd3 - hq3 * x₁
      exact (mul_eq_zero.mp hmul).resolve_left hx₂
    exact ⟨![q0, q1, q2, q3], hq0, by dsimp; linarith, by dsimp; linarith, by dsimp; linarith,
      by dsimp; linarith⟩

/-- Lemma 5.2(2): if `F(x₁, x₂) = F'(x₁, x₂) = 1` and both have skewed coefficients bounded by
`B s^{2i-4}`, then `F' - F = (x₂ x - x₁ y) Σ qⱼ x^{3-j} yʲ` with `|qⱼ| U_sk ≤ 8 B s^{2j-3}`. -/
theorem quotient_bound (a b : Fin 5 → ℤ) (x₁ x₂ : ℤ) (ha : qeval a x₁ x₂ = 1)
    (hb : qeval b x₁ x₂ = 1) {B s : ℝ} (hs : 0 < s)
    (hBa : ∀ i : Fin 5, |(a i : ℝ)| ≤ B * s ^ (2 * (i.val : ℤ) - 4))
    (hBb : ∀ i : Fin 5, |(b i : ℝ)| ≤ B * s ^ (2 * (i.val : ℤ) - 4)) :
    ∃ q : Fin 4 → ℤ,
      b 0 - a 0 = x₂ * q 0 ∧ b 1 - a 1 = x₂ * q 1 - x₁ * q 0 ∧
      b 2 - a 2 = x₂ * q 2 - x₁ * q 1 ∧ b 3 - a 3 = x₂ * q 3 - x₁ * q 2 ∧
      b 4 - a 4 = -(x₁ * q 3) ∧
      ∀ j : Fin 4, |(q j : ℝ)| * skewSize s x₁ x₂ ≤ 8 * B * s ^ (2 * (j.val : ℤ) - 3) := by
  obtain ⟨q, h0, h1, h2, h3, h4⟩ := exists_quotient_of_qeval_eq_zero a b x₁ x₂ ha hb
  refine ⟨q, h0, h1, h2, h3, h4, ?_⟩
  have hB : 0 ≤ B := by
    have h0a := hBa 0
    norm_num at h0a
    have hpos : 0 < s ^ (-4 : ℤ) := zpow_pos hs _
    have hnonneg : 0 ≤ B * s ^ (-4 : ℤ) := (abs_nonneg _).trans h0a
    nlinarith
  have hd : ∀ i : Fin 5, |((b i - a i : ℤ) : ℝ)| ≤ 2 * B * s ^ (2 * (i.val : ℤ) - 4) := by
    intro i
    push_cast
    calc |(b i : ℝ) - (a i : ℝ)| ≤ |(b i : ℝ)| + |(a i : ℝ)| := abs_sub _ _
      _ ≤ B * s ^ (2 * (i.val : ℤ) - 4) + B * s ^ (2 * (i.val : ℤ) - 4) :=
          add_le_add (hBb i) (hBa i)
      _ = 2 * B * s ^ (2 * (i.val : ℤ) - 4) := by ring
  have hd0 : |((b 0 - a 0 : ℤ) : ℝ)| ≤ 2 * B / s ^ 4 := by
    have := hd 0; norm_num at this; simpa [div_eq_mul_inv, zpow_neg] using this
  have hd1 : |((b 1 - a 1 : ℤ) : ℝ)| ≤ 2 * B / s ^ 2 := by
    have := hd 1; norm_num at this; simpa [div_eq_mul_inv, zpow_neg] using this
  have hd2 : |((b 2 - a 2 : ℤ) : ℝ)| ≤ 2 * B := by
    have := hd 2; norm_num at this; push_cast; exact this
  have hd3 : |((b 3 - a 3 : ℤ) : ℝ)| ≤ 2 * B * s ^ 2 := by
    have := hd 3; norm_num at this; push_cast; exact this
  have hd4 : |((b 4 - a 4 : ℤ) : ℝ)| ≤ 2 * B * s ^ 4 := by
    have := hd 4; norm_num at this; push_cast; exact this
  have h0R : (b 0 - a 0 : ℝ) = (x₂ : ℝ) * (q 0 : ℝ) := by exact_mod_cast h0
  have h1R : (b 1 - a 1 : ℝ) = (x₂ : ℝ) * (q 1 : ℝ) - (x₁ : ℝ) * (q 0 : ℝ) := by exact_mod_cast h1
  have h2R : (b 2 - a 2 : ℝ) = (x₂ : ℝ) * (q 2 : ℝ) - (x₁ : ℝ) * (q 1 : ℝ) := by exact_mod_cast h2
  have h3R : (b 3 - a 3 : ℝ) = (x₂ : ℝ) * (q 3 : ℝ) - (x₁ : ℝ) * (q 2 : ℝ) := by exact_mod_cast h3
  have h4R : (b 4 - a 4 : ℝ) = -((x₁ : ℝ) * (q 3 : ℝ)) := by exact_mod_cast h4
  have hne : s ≠ 0 := hs.ne'
  rcases le_total (|(x₁ : ℝ)| / s) (s * |(x₂ : ℝ)|) with hU | hU
  · have hskew : skewSize s x₁ x₂ = s * |(x₂ : ℝ)| := max_eq_right hU
    have hq0 : |(q 0 : ℝ)| * (s * |(x₂ : ℝ)|) ≤ 2 * B / s ^ 3 := by
      have heq : |(q 0 : ℝ)| * (s * |(x₂ : ℝ)|) = s * |((b 0 - a 0 : ℤ) : ℝ)| := by
        push_cast; rw [h0R, abs_mul]; ring
      rw [heq]
      calc s * |((b 0 - a 0 : ℤ) : ℝ)| ≤ s * (2 * B / s ^ 4) := by gcongr
        _ = 2 * B / s ^ 3 := by field_simp
    have hq1 : |(q 1 : ℝ)| * (s * |(x₂ : ℝ)|) ≤ 4 * B / s := by
      have hsub : |(x₂ : ℝ) * (q 1 : ℝ)| ≤ |((b 1 - a 1 : ℤ) : ℝ)| + |(x₁ : ℝ)| * |(q 0 : ℝ)| := by
        have : (x₂ : ℝ) * (q 1 : ℝ) = ((b 1 - a 1 : ℤ) : ℝ) + (x₁ : ℝ) * (q 0 : ℝ) := by
          push_cast; linarith
        rw [this]; exact (abs_add_le _ _).trans (by rw [abs_mul])
      rw [abs_mul] at hsub
      have hmul : s * (|(x₂ : ℝ)| * |(q 1 : ℝ)|) ≤
          s * |((b 1 - a 1 : ℤ) : ℝ)| + s ^ 2 * (|(q 0 : ℝ)| * (|(x₁ : ℝ)| / s)) := by
        have := mul_le_mul_of_nonneg_left hsub hs.le
        have heq : s * (|(x₁ : ℝ)| * |(q 0 : ℝ)|) = s ^ 2 * (|(q 0 : ℝ)| * (|(x₁ : ℝ)| / s)) := by
          field_simp
        linarith
      have hprev : |(q 0 : ℝ)| * (|(x₁ : ℝ)| / s) ≤ 2 * B / s ^ 3 :=
        (mul_le_mul_of_nonneg_left hU (abs_nonneg _)).trans hq0
      calc |(q 1 : ℝ)| * (s * |(x₂ : ℝ)|) = s * (|(x₂ : ℝ)| * |(q 1 : ℝ)|) := by ring
        _ ≤ s * |((b 1 - a 1 : ℤ) : ℝ)| + s ^ 2 * (|(q 0 : ℝ)| * (|(x₁ : ℝ)| / s)) := hmul
        _ ≤ s * (2 * B / s ^ 2) + s ^ 2 * (2 * B / s ^ 3) := by gcongr
        _ = 4 * B / s := by field_simp; ring
    have hq2 : |(q 2 : ℝ)| * (s * |(x₂ : ℝ)|) ≤ 6 * B * s := by
      have hsub : |(x₂ : ℝ) * (q 2 : ℝ)| ≤ |((b 2 - a 2 : ℤ) : ℝ)| + |(x₁ : ℝ)| * |(q 1 : ℝ)| := by
        have : (x₂ : ℝ) * (q 2 : ℝ) = ((b 2 - a 2 : ℤ) : ℝ) + (x₁ : ℝ) * (q 1 : ℝ) := by
          push_cast; linarith
        rw [this]; exact (abs_add_le _ _).trans (by rw [abs_mul])
      rw [abs_mul] at hsub
      have hmul : s * (|(x₂ : ℝ)| * |(q 2 : ℝ)|) ≤
          s * |((b 2 - a 2 : ℤ) : ℝ)| + s ^ 2 * (|(q 1 : ℝ)| * (|(x₁ : ℝ)| / s)) := by
        have := mul_le_mul_of_nonneg_left hsub hs.le
        have heq : s * (|(x₁ : ℝ)| * |(q 1 : ℝ)|) = s ^ 2 * (|(q 1 : ℝ)| * (|(x₁ : ℝ)| / s)) := by
          field_simp
        linarith
      have hprev : |(q 1 : ℝ)| * (|(x₁ : ℝ)| / s) ≤ 4 * B / s :=
        (mul_le_mul_of_nonneg_left hU (abs_nonneg _)).trans hq1
      calc |(q 2 : ℝ)| * (s * |(x₂ : ℝ)|) = s * (|(x₂ : ℝ)| * |(q 2 : ℝ)|) := by ring
        _ ≤ s * |((b 2 - a 2 : ℤ) : ℝ)| + s ^ 2 * (|(q 1 : ℝ)| * (|(x₁ : ℝ)| / s)) := hmul
        _ ≤ s * (2 * B) + s ^ 2 * (4 * B / s) := by gcongr
        _ = 6 * B * s := by field_simp; ring
    have hq3 : |(q 3 : ℝ)| * (s * |(x₂ : ℝ)|) ≤ 8 * B * s ^ 3 := by
      have hsub : |(x₂ : ℝ) * (q 3 : ℝ)| ≤ |((b 3 - a 3 : ℤ) : ℝ)| + |(x₁ : ℝ)| * |(q 2 : ℝ)| := by
        have : (x₂ : ℝ) * (q 3 : ℝ) = ((b 3 - a 3 : ℤ) : ℝ) + (x₁ : ℝ) * (q 2 : ℝ) := by
          push_cast; linarith
        rw [this]; exact (abs_add_le _ _).trans (by rw [abs_mul])
      rw [abs_mul] at hsub
      have hmul : s * (|(x₂ : ℝ)| * |(q 3 : ℝ)|) ≤
          s * |((b 3 - a 3 : ℤ) : ℝ)| + s ^ 2 * (|(q 2 : ℝ)| * (|(x₁ : ℝ)| / s)) := by
        have := mul_le_mul_of_nonneg_left hsub hs.le
        have heq : s * (|(x₁ : ℝ)| * |(q 2 : ℝ)|) = s ^ 2 * (|(q 2 : ℝ)| * (|(x₁ : ℝ)| / s)) := by
          field_simp
        linarith
      have hprev : |(q 2 : ℝ)| * (|(x₁ : ℝ)| / s) ≤ 6 * B * s :=
        (mul_le_mul_of_nonneg_left hU (abs_nonneg _)).trans hq2
      calc |(q 3 : ℝ)| * (s * |(x₂ : ℝ)|) = s * (|(x₂ : ℝ)| * |(q 3 : ℝ)|) := by ring
        _ ≤ s * |((b 3 - a 3 : ℤ) : ℝ)| + s ^ 2 * (|(q 2 : ℝ)| * (|(x₁ : ℝ)| / s)) := hmul
        _ ≤ s * (2 * B * s ^ 2) + s ^ 2 * (6 * B * s) := by gcongr
        _ = 8 * B * s ^ 3 := by ring
    intro j
    rw [hskew]
    fin_cases j
    · norm_num
      exact hq0.trans (by rw [← div_eq_mul_inv]; gcongr; norm_num)
    · norm_num
      exact hq1.trans (by rw [← div_eq_mul_inv]; gcongr; norm_num)
    · norm_num
      exact hq2.trans (by gcongr; norm_num)
    · norm_num; exact hq3
  · have hskew : skewSize s x₁ x₂ = |(x₁ : ℝ)| / s := max_eq_left hU
    have hq3 : |(q 3 : ℝ)| * (|(x₁ : ℝ)| / s) ≤ 2 * B * s ^ 3 := by
      have heq : |(q 3 : ℝ)| * (|(x₁ : ℝ)| / s) = |((b 4 - a 4 : ℤ) : ℝ)| / s := by
        push_cast; rw [h4R, abs_neg, abs_mul]; ring
      rw [heq]
      calc |((b 4 - a 4 : ℤ) : ℝ)| / s ≤ (2 * B * s ^ 4) / s := by gcongr
        _ = 2 * B * s ^ 3 := by field_simp
    have hq2 : |(q 2 : ℝ)| * (|(x₁ : ℝ)| / s) ≤ 4 * B * s := by
      have hsub : |(x₁ : ℝ) * (q 2 : ℝ)| ≤ |(x₂ : ℝ)| * |(q 3 : ℝ)| + |((b 3 - a 3 : ℤ) : ℝ)| := by
        have : (x₁ : ℝ) * (q 2 : ℝ) = (x₂ : ℝ) * (q 3 : ℝ) - ((b 3 - a 3 : ℤ) : ℝ) := by
          push_cast; linarith
        rw [this]; exact (abs_sub _ _).trans (by rw [abs_mul])
      rw [abs_mul] at hsub
      have hmul : (|(x₁ : ℝ)| * |(q 2 : ℝ)|) / s ≤
          (|(q 3 : ℝ)| * (s * |(x₂ : ℝ)|)) / s ^ 2 + |((b 3 - a 3 : ℤ) : ℝ)| / s := by
        have hdiv := div_le_div_of_nonneg_right hsub hs.le
        rw [add_div] at hdiv
        have heq : (|(x₂ : ℝ)| * |(q 3 : ℝ)|) / s = (|(q 3 : ℝ)| * (s * |(x₂ : ℝ)|)) / s ^ 2 := by
          field_simp
        linarith
      have hprev : |(q 3 : ℝ)| * (s * |(x₂ : ℝ)|) ≤ 2 * B * s ^ 3 :=
        (mul_le_mul_of_nonneg_left hU (abs_nonneg _)).trans hq3
      calc |(q 2 : ℝ)| * (|(x₁ : ℝ)| / s) = (|(x₁ : ℝ)| * |(q 2 : ℝ)|) / s := by ring
        _ ≤ (|(q 3 : ℝ)| * (s * |(x₂ : ℝ)|)) / s ^ 2 + |((b 3 - a 3 : ℤ) : ℝ)| / s := hmul
        _ ≤ (2 * B * s ^ 3) / s ^ 2 + (2 * B * s ^ 2) / s := by gcongr
        _ = 4 * B * s := by field_simp; ring
    have hq1 : |(q 1 : ℝ)| * (|(x₁ : ℝ)| / s) ≤ 6 * B / s := by
      have hsub : |(x₁ : ℝ) * (q 1 : ℝ)| ≤ |(x₂ : ℝ)| * |(q 2 : ℝ)| + |((b 2 - a 2 : ℤ) : ℝ)| := by
        have : (x₁ : ℝ) * (q 1 : ℝ) = (x₂ : ℝ) * (q 2 : ℝ) - ((b 2 - a 2 : ℤ) : ℝ) := by
          push_cast; linarith
        rw [this]; exact (abs_sub _ _).trans (by rw [abs_mul])
      rw [abs_mul] at hsub
      have hmul : (|(x₁ : ℝ)| * |(q 1 : ℝ)|) / s ≤
          (|(q 2 : ℝ)| * (s * |(x₂ : ℝ)|)) / s ^ 2 + |((b 2 - a 2 : ℤ) : ℝ)| / s := by
        have hdiv := div_le_div_of_nonneg_right hsub hs.le
        rw [add_div] at hdiv
        have heq : (|(x₂ : ℝ)| * |(q 2 : ℝ)|) / s = (|(q 2 : ℝ)| * (s * |(x₂ : ℝ)|)) / s ^ 2 := by
          field_simp
        linarith
      have hprev : |(q 2 : ℝ)| * (s * |(x₂ : ℝ)|) ≤ 4 * B * s :=
        (mul_le_mul_of_nonneg_left hU (abs_nonneg _)).trans hq2
      calc |(q 1 : ℝ)| * (|(x₁ : ℝ)| / s) = (|(x₁ : ℝ)| * |(q 1 : ℝ)|) / s := by ring
        _ ≤ (|(q 2 : ℝ)| * (s * |(x₂ : ℝ)|)) / s ^ 2 + |((b 2 - a 2 : ℤ) : ℝ)| / s := hmul
        _ ≤ (4 * B * s) / s ^ 2 + (2 * B) / s := by gcongr
        _ = 6 * B / s := by field_simp; ring
    have hq0 : |(q 0 : ℝ)| * (|(x₁ : ℝ)| / s) ≤ 8 * B / s ^ 3 := by
      have hsub : |(x₁ : ℝ) * (q 0 : ℝ)| ≤ |(x₂ : ℝ)| * |(q 1 : ℝ)| + |((b 1 - a 1 : ℤ) : ℝ)| := by
        have : (x₁ : ℝ) * (q 0 : ℝ) = (x₂ : ℝ) * (q 1 : ℝ) - ((b 1 - a 1 : ℤ) : ℝ) := by
          push_cast; linarith
        rw [this]; exact (abs_sub _ _).trans (by rw [abs_mul])
      rw [abs_mul] at hsub
      have hmul : (|(x₁ : ℝ)| * |(q 0 : ℝ)|) / s ≤
          (|(q 1 : ℝ)| * (s * |(x₂ : ℝ)|)) / s ^ 2 + |((b 1 - a 1 : ℤ) : ℝ)| / s := by
        have hdiv := div_le_div_of_nonneg_right hsub hs.le
        rw [add_div] at hdiv
        have heq : (|(x₂ : ℝ)| * |(q 1 : ℝ)|) / s = (|(q 1 : ℝ)| * (s * |(x₂ : ℝ)|)) / s ^ 2 := by
          field_simp
        linarith
      have hprev : |(q 1 : ℝ)| * (s * |(x₂ : ℝ)|) ≤ 6 * B / s :=
        (mul_le_mul_of_nonneg_left hU (abs_nonneg _)).trans hq1
      calc |(q 0 : ℝ)| * (|(x₁ : ℝ)| / s) = (|(x₁ : ℝ)| * |(q 0 : ℝ)|) / s := by ring
        _ ≤ (|(q 1 : ℝ)| * (s * |(x₂ : ℝ)|)) / s ^ 2 + |((b 1 - a 1 : ℤ) : ℝ)| / s := hmul
        _ ≤ (6 * B / s) / s ^ 2 + (2 * B / s ^ 2) / s := by gcongr
        _ = 8 * B / s ^ 3 := by field_simp; ring
    intro j
    rw [hskew]
    fin_cases j
    · norm_num; simpa [div_eq_mul_inv] using hq0
    · norm_num
      exact hq1.trans (by rw [← div_eq_mul_inv]; gcongr; norm_num)
    · norm_num; exact hq2.trans (by gcongr; norm_num)
    · norm_num; exact hq3.trans (by gcongr; norm_num)

end SilvermanElliptic
