module

public import Mathlib
public import Basic
public import QuotientBound

/-! # ShellSmall: Regime A1 of Proposition 6.1 — shells with `U_sk ∈ [W, 2W)`,
`W < 10⁶ X^{1/6}` contain `O(X^{7/10})` forms -/

@[expose] public section

namespace SilvermanElliptic

/-- Cardinality of a symmetric integer interval `[-⌊u⌋₊, ⌊u⌋₊]` is at most `2u + 1`. -/
private lemma card_Icc_floor_le (u : ℝ) (hu : 0 ≤ u) :
    ((Finset.Icc (-(Nat.floor u : ℤ)) (Nat.floor u : ℤ)).card : ℝ) ≤ 2 * u + 1 := by
  have hcard : (Finset.Icc (-(Nat.floor u : ℤ)) (Nat.floor u : ℤ)).card = 2 * Nat.floor u + 1 := by
    rw [Int.card_Icc]
    omega
  rw [hcard]
  push_cast
  have hfl : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu
  linarith

/-- If `|z| ≤ u` with `u ≥ 0`, then `z ∈ [-⌊u⌋₊, ⌊u⌋₊]`. -/
private lemma mem_Icc_floor_of_abs_le {z : ℤ} {u : ℝ} (hz : |(z : ℝ)| ≤ u) :
    z ∈ Finset.Icc (-(Nat.floor u : ℤ)) (Nat.floor u : ℤ) := by
  have hnat : z.natAbs ≤ Nat.floor u := by
    refine Nat.le_floor ?_
    have : ((z.natAbs : ℝ)) = |(z : ℝ)| := by
      have h : ((z.natAbs : ℤ) : ℝ) = (|z| : ℝ) := by exact_mod_cast Int.natCast_natAbs z
      simp only [Int.cast_natCast] at h; exact h
    linarith
  rw [Finset.mem_Icc]
  omega

/-- Compare `s ^ (2i - 4)` with `16 * s₀ ^ (2i - 4)` for `s ∈ [s₀, 2s₀)` and `i : Fin 5`. -/
private lemma zpow_shell_le {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ s) (hs₂ : s < 2 * s₀)
    (i : Fin 5) : s ^ (2 * (i.val : ℤ) - 4) ≤ 16 * s₀ ^ (2 * (i.val : ℤ) - 4) := by
  have hs : 0 < s := lt_of_lt_of_le hs₀ hs₁
  fin_cases i
  · change s ^ (-4 : ℤ) ≤ 16 * s₀ ^ (-4 : ℤ)
    have h1 : s₀ ^ 4 ≤ s ^ 4 := by gcongr
    have h2 : s ^ (-4 : ℤ) ≤ s₀ ^ (-4 : ℤ) := by
      rw [zpow_neg, zpow_neg]
      exact inv_anti₀ (by positivity) h1
    have h3 : 0 < s₀ ^ (-4 : ℤ) := zpow_pos hs₀ _
    linarith
  · change s ^ (-2 : ℤ) ≤ 16 * s₀ ^ (-2 : ℤ)
    have h1 : s₀ ^ 2 ≤ s ^ 2 := by gcongr
    have h2 : s ^ (-2 : ℤ) ≤ s₀ ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_neg]
      exact inv_anti₀ (by positivity) h1
    have h3 : 0 < s₀ ^ (-2 : ℤ) := zpow_pos hs₀ _
    linarith
  · change s ^ (0 : ℤ) ≤ 16 * s₀ ^ (0 : ℤ)
    norm_num
  · change s ^ (2 : ℤ) ≤ 16 * s₀ ^ (2 : ℤ)
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
    have h1 : s ^ 2 ≤ (2 * s₀) ^ 2 := by gcongr
    have h2 : 0 ≤ s₀ ^ 2 := by positivity
    nlinarith
  · change s ^ (4 : ℤ) ≤ 16 * s₀ ^ (4 : ℤ)
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
    have h1 : s ^ 4 ≤ (2 * s₀) ^ 4 := by gcongr
    have h2 : 0 ≤ s₀ ^ 4 := by positivity
    nlinarith

/-- Lower bound on `skewSize` when replacing `s ∈ [s₀, 2s₀)` by `s₀`. -/
private lemma skewSize_half_le {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ s) (hs₂ : s < 2 * s₀)
    (x₁ x₂ : ℤ) : skewSize s x₁ x₂ / 2 ≤ skewSize s₀ x₁ x₂ := by
  have hs : 0 < s := lt_of_lt_of_le hs₀ hs₁
  unfold skewSize
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  apply max_le
  · have h1 : |(x₁ : ℝ)| / s ≤ |(x₁ : ℝ)| / s₀ := by gcongr
    have h2 : 0 ≤ |(x₁ : ℝ)| / s₀ := by positivity
    calc |(x₁ : ℝ)| / s ≤ |(x₁ : ℝ)| / s₀ := h1
      _ ≤ 2 * (|(x₁ : ℝ)| / s₀) := by linarith
      _ ≤ max (|(x₁ : ℝ)| / s₀) (s₀ * |(x₂ : ℝ)|) * 2 := by
          linarith [le_max_left (|(x₁ : ℝ)| / s₀) (s₀ * |(x₂ : ℝ)|)]
  · have h1 : s * |(x₂ : ℝ)| ≤ 2 * (s₀ * |(x₂ : ℝ)|) := by
      have h2 : 0 ≤ |(x₂ : ℝ)| := abs_nonneg _
      nlinarith
    calc s * |(x₂ : ℝ)| ≤ 2 * (s₀ * |(x₂ : ℝ)|) := h1
      _ ≤ max (|(x₁ : ℝ)| / s₀) (s₀ * |(x₂ : ℝ)|) * 2 := by
          linarith [le_max_right (|(x₁ : ℝ)| / s₀) (s₀ * |(x₂ : ℝ)|)]

/-- Fiber bound via `QuotientBound.quotient_bound`: for fixed `(x₁, x₂)` with
`W / 2 ≤ skewSize s₀ x₁ x₂`, the number of forms in `T` with `qeval a x₁ x₂ = 1` and
`|aᵢ| ≤ 16 B₀ s₀^{2i-4}` is at most `∏ j, (2 βⱼ + 1)`. -/
private lemma fiber_card_le {X s₀ W : ℝ} (hX : 0 ≤ X) (hs₀ : 0 < s₀) (hW : 0 < W)
    (x₁ x₂ : ℤ) (hskew : W / 2 ≤ skewSize s₀ x₁ x₂) (F : Finset (Fin 5 → ℤ))
    (hF : ∀ a ∈ F, qeval a x₁ x₂ = 1 ∧
      ∀ i : Fin 5, |(a i : ℝ)| ≤ 16 * (400 * X ^ ((1 : ℝ) / 6)) * s₀ ^ (2 * (i.val : ℤ) - 4)) :
    (F.card : ℝ) ≤ ∏ j : Fin 4,
      (2 * (256 * (400 * X ^ ((1 : ℝ) / 6)) * s₀ ^ (2 * (j.val : ℤ) - 3) / W) + 1) := by
  by_cases hne : F.Nonempty
  · obtain ⟨a0, ha0⟩ := hne
    set B₀ : ℝ := 400 * X ^ ((1 : ℝ) / 6)
    have hB₀ : 0 ≤ B₀ := mul_nonneg (by norm_num) (Real.rpow_nonneg hX _)
    set β : Fin 4 → ℝ := fun j => 256 * B₀ * s₀ ^ (2 * (j.val : ℤ) - 3) / W
    have hβ : ∀ j, 0 ≤ β j := fun j => by
      dsimp only [β]
      exact div_nonneg (mul_nonneg (by linarith) (zpow_nonneg hs₀.le _)) hW.le
    set boxQ : Finset (Fin 4 → ℤ) :=
      Fintype.piFinset (fun j : Fin 4 => Finset.Icc (-(Nat.floor (β j) : ℤ)) (Nat.floor (β j) : ℤ))
    have hq_exists : ∀ b ∈ F, ∃ q : Fin 4 → ℤ,
        b 0 - a0 0 = x₂ * q 0 ∧ b 1 - a0 1 = x₂ * q 1 - x₁ * q 0 ∧
        b 2 - a0 2 = x₂ * q 2 - x₁ * q 1 ∧ b 3 - a0 3 = x₂ * q 3 - x₁ * q 2 ∧
        b 4 - a0 4 = -(x₁ * q 3) ∧
        ∀ j : Fin 4, |(q j : ℝ)| ≤ β j := by
      intro b hb
      obtain ⟨q, h0, h1, h2, h3, h4, hqb⟩ :=
        quotient_bound a0 b x₁ x₂ (hF a0 ha0).1 (hF b hb).1 hs₀ (hF a0 ha0).2 (hF b hb).2
      refine ⟨q, h0, h1, h2, h3, h4, fun j => ?_⟩
      have hbd := hqb j
      have hW2 : 0 < W / 2 := by linarith
      have hle : |(q j : ℝ)| * (W / 2) ≤ |(q j : ℝ)| * skewSize s₀ x₁ x₂ :=
        mul_le_mul_of_nonneg_left hskew (abs_nonneg _)
      have hle2 : |(q j : ℝ)| * (W / 2) ≤ 8 * (16 * B₀) * s₀ ^ (2 * (j.val : ℤ) - 3) :=
        le_trans hle hbd
      dsimp only [β]
      rw [le_div_iff₀ hW]
      linarith
    classical
    let f : (Fin 5 → ℤ) → (Fin 4 → ℤ) := fun b =>
      if h : b ∈ F then Classical.choose (hq_exists b h) else 0
    have hcard : F.card ≤ boxQ.card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro b hb
        have hbF : b ∈ F := Finset.mem_coe.mp hb
        change f b ∈ boxQ
        have hfb : f b = Classical.choose (hq_exists b hbF) := by
          dsimp only [f]; exact dite_eq_left hbF
        rw [hfb]
        simp only [boxQ, Fintype.mem_piFinset]
        intro j
        exact mem_Icc_floor_of_abs_le ((Classical.choose_spec (hq_exists b hbF)).2.2.2.2.2 j)
      · intro b₁ hb₁ b₂ hb₂ heq
        have hb₁F : b₁ ∈ F := Finset.mem_coe.mp hb₁
        have hb₂F : b₂ ∈ F := Finset.mem_coe.mp hb₂
        have hf1 : f b₁ = Classical.choose (hq_exists b₁ hb₁F) := by
          dsimp only [f]; exact dite_eq_left hb₁F
        have hf2 : f b₂ = Classical.choose (hq_exists b₂ hb₂F) := by
          dsimp only [f]; exact dite_eq_left hb₂F
        rw [hf1, hf2] at heq
        have hs₁ := Classical.choose_spec (hq_exists b₁ hb₁F)
        have hs₂ := Classical.choose_spec (hq_exists b₂ hb₂F)
        rw [heq] at hs₁
        funext i
        fin_cases i
        · change b₁ 0 = b₂ 0; linarith [hs₁.1, hs₂.1]
        · change b₁ 1 = b₂ 1; linarith [hs₁.2.1, hs₂.2.1]
        · change b₁ 2 = b₂ 2; linarith [hs₁.2.2.1, hs₂.2.2.1]
        · change b₁ 3 = b₂ 3; linarith [hs₁.2.2.2.1, hs₂.2.2.2.1]
        · change b₁ 4 = b₂ 4; linarith [hs₁.2.2.2.2.1, hs₂.2.2.2.2.1]
    calc (F.card : ℝ) ≤ (boxQ.card : ℝ) := by exact_mod_cast hcard
      _ = ∏ j : Fin 4,
            ((Finset.Icc (-(Nat.floor (β j) : ℤ)) (Nat.floor (β j) : ℤ)).card : ℝ) := by
          simp only [boxQ, Fintype.card_piFinset, Nat.cast_prod]
      _ ≤ ∏ j : Fin 4, (2 * β j + 1) := by
          gcongr with j _
          exact card_Icc_floor_le (β j) (hβ j)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    refine Finset.prod_nonneg fun j _ => ?_
    have : 0 ≤ X ^ ((1 : ℝ) / 6) := Real.rpow_nonneg hX _
    have : 0 ≤ s₀ ^ (2 * (j.val : ℤ) - 3) := zpow_nonneg hs₀.le _
    positivity

/-- Algebraic bound on the expanded box-times-fiber product in Regime A1. -/
private lemma regime_a1_arith {X s₀ W : ℝ} (hX : 1 ≤ X) (hs₀_lo : 9 / 10 ≤ s₀)
    (hs₀_hi : s₀ ^ 4 ≤ 400 * X ^ ((1 : ℝ) / 6))
    (hW_lo : X ^ ((1 : ℝ) / 6) ≤ 10 ^ 6 * (2 * W) ^ 4)
    (hW_hi : W < 10 ^ 6 * X ^ ((1 : ℝ) / 6)) (hW_pos : 0 < W) :
    (8 * s₀ * W + 1) * (4 * W / s₀ + 1) *
      ∏ j : Fin 4, (2 * (256 * (400 * X ^ ((1 : ℝ) / 6)) * s₀ ^ (2 * (j.val : ℤ) - 3) / W) + 1)
      ≤ (10 ^ 32 : ℝ) * X ^ ((7 : ℝ) / 10) := by
  have hXpos : 0 < X := by linarith
  have hs₀_pos : 0 < s₀ := by linarith
  have hs₀_ub : s₀ ≤ 5 * X ^ ((1 : ℝ) / 24) := by
    have h4 : s₀ ^ 4 ≤ (5 * X ^ ((1 : ℝ) / 24)) ^ 4 := by
      have hr : (X ^ ((1 : ℝ) / 24)) ^ 4 = X ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
      have hXp : 0 ≤ X ^ ((1 : ℝ) / 6) := Real.rpow_nonneg hXpos.le _
      linarith [mul_pow (5 : ℝ) (X ^ ((1 : ℝ) / 24)) 4, hr]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
  have hW_lb : X ^ ((1 : ℝ) / 24) / 64 ≤ W := by
    have h4 : (X ^ ((1 : ℝ) / 24) / 64) ^ 4 ≤ W ^ 4 := by
      have hr : (X ^ ((1 : ℝ) / 24)) ^ 4 = X ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
      have hWp : 0 ≤ W ^ 4 := by positivity
      have hcalc : (X ^ ((1 : ℝ) / 24) / 64) ^ 4 = X ^ ((1 : ℝ) / 6) / 64 ^ 4 := by
        rw [div_pow, hr]
      rw [hcalc]
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hW_pos.le h4
  have hX24_ge : 1 ≤ X ^ ((1 : ℝ) / 24) := Real.one_le_rpow hX (by norm_num)
  have hbox1 : 8 * s₀ * W + 1 ≤ 80 * s₀ * W := by
    have hsw : (9 : ℝ) / 640 ≤ s₀ * W := by
      calc (9 : ℝ) / 640 = (9 / 10) * (1 / 64) := by norm_num
        _ ≤ s₀ * (X ^ ((1 : ℝ) / 24) / 64) := by gcongr
        _ ≤ s₀ * W := by gcongr
    linarith
  have hbox2 : 4 * W / s₀ + 1 ≤ 324 * W / s₀ := by
    have hws : (1 : ℝ) / 320 ≤ W / s₀ := by
      rw [le_div_iff₀ hs₀_pos]
      have : (1 / 320) * (5 * X ^ ((1 : ℝ) / 24)) = X ^ ((1 : ℝ) / 24) / 64 := by ring
      calc (1 / 320 : ℝ) * s₀ ≤ (1 / 320) * (5 * X ^ ((1 : ℝ) / 24)) := by gcongr
        _ = X ^ ((1 : ℝ) / 24) / 64 := this
        _ ≤ W := hW_lb
    have h1 : 1 ≤ 320 * (W / s₀) := by linarith
    calc 4 * W / s₀ + 1 = 4 * (W / s₀) + 1 := by ring
      _ ≤ 4 * (W / s₀) + 320 * (W / s₀) := by linarith
      _ = 324 * W / s₀ := by ring
  set K : ℝ := 204800
  set R : ℝ := K * X ^ ((1 : ℝ) / 6) / W
  have hR_pos : 0 < R := by positivity
  have hR_lb : (1 : ℝ) / 5 ≤ R := by
    dsimp only [R, K]
    rw [le_div_iff₀ hW_pos]
    linarith
  have hprod_eq :
      ∏ j : Fin 4, (2 * (256 * (400 * X ^ ((1 : ℝ) / 6)) * s₀ ^ (2 * (j.val : ℤ) - 3) / W) + 1)
        = (R / s₀ ^ 3 + 1) * (R / s₀ + 1) * (R * s₀ + 1) * (R * s₀ ^ 3 + 1) := by
    rw [Fin.prod_univ_four]
    change (2 * (256 * (400 * X ^ ((1 : ℝ) / 6)) * s₀ ^ (-3 : ℤ) / W) + 1) *
        (2 * (256 * (400 * X ^ ((1 : ℝ) / 6)) * s₀ ^ (-1 : ℤ) / W) + 1) *
        (2 * (256 * (400 * X ^ ((1 : ℝ) / 6)) * s₀ ^ (1 : ℤ) / W) + 1) *
        (2 * (256 * (400 * X ^ ((1 : ℝ) / 6)) * s₀ ^ (3 : ℤ) / W) + 1)
      = (R / s₀ ^ 3 + 1) * (R / s₀ + 1) * (R * s₀ + 1) * (R * s₀ ^ 3 + 1)
    have e0 : s₀ ^ (-3 : ℤ) = (s₀ ^ 3)⁻¹ := by rw [zpow_neg]; norm_cast
    have e1 : s₀ ^ (-1 : ℤ) = s₀⁻¹ := by rw [zpow_neg_one]
    have e2 : s₀ ^ (1 : ℤ) = s₀ := by rw [zpow_one]
    have e3 : s₀ ^ (3 : ℤ) = s₀ ^ 3 := by norm_cast
    rw [e0, e1, e2, e3]
    dsimp only [R, K]
    ring
  rw [hprod_eq]
  have hf2 : R * s₀ + 1 ≤ 11 * (R * s₀) := by
    have : (1 : ℝ) / 10 ≤ R * s₀ := by
      calc (1 : ℝ) / 10 ≤ (1 / 5) * (9 / 10) := by norm_num
        _ ≤ R * s₀ := by gcongr
    linarith
  have hf3 : R * s₀ ^ 3 + 1 ≤ 11 * (R * s₀ ^ 3) := by
    have hs3 : (9 / 10 : ℝ) ^ 3 ≤ s₀ ^ 3 := by gcongr
    have : (1 : ℝ) / 10 ≤ R * s₀ ^ 3 := by
      calc (1 : ℝ) / 10 ≤ (1 / 5) * (9 / 10) ^ 3 := by norm_num
        _ ≤ R * s₀ ^ 3 := by gcongr
    linarith
  have hstep1 :
      (8 * s₀ * W + 1) * (4 * W / s₀ + 1) *
        ((R / s₀ ^ 3 + 1) * (R / s₀ + 1) * (R * s₀ + 1) * (R * s₀ ^ 3 + 1))
      ≤ (3136320 : ℝ) * (K ^ 4 * X ^ ((2 : ℝ) / 3) / W ^ 2 +
          K ^ 3 * X ^ ((1 : ℝ) / 2) * s₀ ^ 3 / W +
          K ^ 3 * X ^ ((1 : ℝ) / 2) * s₀ / W +
          K ^ 2 * X ^ ((1 : ℝ) / 3) * s₀ ^ 4) := by
    have h12 : (8 * s₀ * W + 1) * (4 * W / s₀ + 1) ≤ 25920 * W ^ 2 := by
      calc (8 * s₀ * W + 1) * (4 * W / s₀ + 1)
          ≤ (80 * s₀ * W) * (324 * W / s₀) := by gcongr
        _ = 25920 * W ^ 2 := by field_simp; ring
    have h34 : (R / s₀ ^ 3 + 1) * (R / s₀ + 1) * (R * s₀ + 1) * (R * s₀ ^ 3 + 1)
        ≤ 121 * R ^ 2 * s₀ ^ 4 * (R / s₀ ^ 3 + 1) * (R / s₀ + 1) := by
      have hp1 : (R * s₀ + 1) * (R * s₀ ^ 3 + 1) ≤ (11 * (R * s₀)) * (11 * (R * s₀ ^ 3)) := by
        gcongr
      calc (R / s₀ ^ 3 + 1) * (R / s₀ + 1) * (R * s₀ + 1) * (R * s₀ ^ 3 + 1)
          = (R / s₀ ^ 3 + 1) * (R / s₀ + 1) * ((R * s₀ + 1) * (R * s₀ ^ 3 + 1)) := by ring
        _ ≤ (R / s₀ ^ 3 + 1) * (R / s₀ + 1) * ((11 * (R * s₀)) * (11 * (R * s₀ ^ 3))) := by
            gcongr
        _ = 121 * R ^ 2 * s₀ ^ 4 * (R / s₀ ^ 3 + 1) * (R / s₀ + 1) := by ring
    have hmul : (8 * s₀ * W + 1) * (4 * W / s₀ + 1) *
          ((R / s₀ ^ 3 + 1) * (R / s₀ + 1) * (R * s₀ + 1) * (R * s₀ ^ 3 + 1))
        ≤ 3136320 * (W ^ 2 * R ^ 2 * s₀ ^ 4 * (R / s₀ ^ 3 + 1) * (R / s₀ + 1)) := by
      calc _ ≤ (25920 * W ^ 2) * (121 * R ^ 2 * s₀ ^ 4 * (R / s₀ ^ 3 + 1) * (R / s₀ + 1)) := by
              gcongr
        _ = 3136320 * (W ^ 2 * R ^ 2 * s₀ ^ 4 * (R / s₀ ^ 3 + 1) * (R / s₀ + 1)) := by ring
    have hexp : W ^ 2 * R ^ 2 * s₀ ^ 4 * (R / s₀ ^ 3 + 1) * (R / s₀ + 1)
        = K ^ 4 * X ^ ((2 : ℝ) / 3) / W ^ 2 +
          K ^ 3 * X ^ ((1 : ℝ) / 2) * s₀ ^ 3 / W +
          K ^ 3 * X ^ ((1 : ℝ) / 2) * s₀ / W +
          K ^ 2 * X ^ ((1 : ℝ) / 3) * s₀ ^ 4 := by
      have hX2 : (X ^ ((1 : ℝ) / 6)) ^ 2 = X ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
      have hX3 : (X ^ ((1 : ℝ) / 6)) ^ 3 = X ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
      have hX4 : (X ^ ((1 : ℝ) / 6)) ^ 4 = X ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
      rw [← hX2, ← hX3, ← hX4]
      dsimp only [R]
      field_simp
      ring
    rwa [hexp] at hmul
  have hX_12_le_10 : X ^ ((7 : ℝ) / 12) ≤ X ^ ((7 : ℝ) / 10) :=
    Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hX_6_le_12 : X ^ ((1 : ℝ) / 2) ≤ X ^ ((7 : ℝ) / 12) :=
    Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have ht1 : K ^ 4 * X ^ ((2 : ℝ) / 3) / W ^ 2 ≤ K ^ 4 * 4096 * X ^ ((7 : ℝ) / 12) := by
    have hW2 : (X ^ ((1 : ℝ) / 24) / 64) ^ 2 ≤ W ^ 2 := by gcongr
    have hcalc : X ^ ((2 : ℝ) / 3) / (X ^ ((1 : ℝ) / 24) / 64) ^ 2 = 4096 * X ^ ((7 : ℝ) / 12) := by
      have hr : (X ^ ((1 : ℝ) / 24)) ^ 2 = X ^ ((1 : ℝ) / 12) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
      rw [div_pow, hr]
      have hdiv : X ^ ((2 : ℝ) / 3) / X ^ ((1 : ℝ) / 12) = X ^ ((7 : ℝ) / 12) := by
        rw [← Real.rpow_sub hXpos]; norm_num
      rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, hdiv]
      norm_num
    calc K ^ 4 * X ^ ((2 : ℝ) / 3) / W ^ 2
        ≤ K ^ 4 * X ^ ((2 : ℝ) / 3) / (X ^ ((1 : ℝ) / 24) / 64) ^ 2 := by gcongr
      _ = K ^ 4 * (X ^ ((2 : ℝ) / 3) / (X ^ ((1 : ℝ) / 24) / 64) ^ 2) := by ring
      _ = K ^ 4 * 4096 * X ^ ((7 : ℝ) / 12) := by rw [hcalc]; ring
  have ht2 : K ^ 3 * X ^ ((1 : ℝ) / 2) * s₀ ^ 3 / W ≤ K ^ 3 * 8000 * X ^ ((7 : ℝ) / 12) := by
    have hs3 : s₀ ^ 3 ≤ (5 * X ^ ((1 : ℝ) / 24)) ^ 3 := by gcongr
    have hcalc : X ^ ((1 : ℝ) / 2) * (5 * X ^ ((1 : ℝ) / 24)) ^ 3 / (X ^ ((1 : ℝ) / 24) / 64)
        = 8000 * X ^ ((7 : ℝ) / 12) := by
      rw [mul_pow]
      have hXp : X ^ ((1 : ℝ) / 24) ≠ 0 := (Real.rpow_pos_of_pos hXpos _).ne'
      have hr : X ^ ((1 : ℝ) / 2) * (X ^ ((1 : ℝ) / 24)) ^ 2 = X ^ ((7 : ℝ) / 12) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le, ← Real.rpow_add hXpos]; norm_num
      calc X ^ ((1 : ℝ) / 2) * (5 ^ 3 * (X ^ ((1 : ℝ) / 24)) ^ 3) / (X ^ ((1 : ℝ) / 24) / 64)
          = 8000 * (X ^ ((1 : ℝ) / 2) * (X ^ ((1 : ℝ) / 24)) ^ 2) := by field_simp [hXp]; ring
        _ = 8000 * X ^ ((7 : ℝ) / 12) := by rw [hr]
    calc K ^ 3 * X ^ ((1 : ℝ) / 2) * s₀ ^ 3 / W
        ≤ K ^ 3 * X ^ ((1 : ℝ) / 2) * (5 * X ^ ((1 : ℝ) / 24)) ^ 3 / (X ^ ((1 : ℝ) / 24) / 64) := by
          gcongr
      _ = K ^ 3 * (X ^ ((1 : ℝ) / 2) * (5 * X ^ ((1 : ℝ) / 24)) ^ 3 / (X ^ ((1 : ℝ) / 24) / 64)) := by
          ring
      _ = K ^ 3 * 8000 * X ^ ((7 : ℝ) / 12) := by rw [hcalc]; ring
  have ht3 : K ^ 3 * X ^ ((1 : ℝ) / 2) * s₀ / W ≤ K ^ 3 * 320 * X ^ ((7 : ℝ) / 12) := by
    have hcalc : X ^ ((1 : ℝ) / 2) * (5 * X ^ ((1 : ℝ) / 24)) / (X ^ ((1 : ℝ) / 24) / 64)
        = 320 * X ^ ((1 : ℝ) / 2) := by
      have hXp : X ^ ((1 : ℝ) / 24) ≠ 0 := (Real.rpow_pos_of_pos hXpos _).ne'
      field_simp [hXp]; ring
    calc K ^ 3 * X ^ ((1 : ℝ) / 2) * s₀ / W
        ≤ K ^ 3 * X ^ ((1 : ℝ) / 2) * (5 * X ^ ((1 : ℝ) / 24)) / (X ^ ((1 : ℝ) / 24) / 64) := by
          gcongr
      _ = K ^ 3 * (X ^ ((1 : ℝ) / 2) * (5 * X ^ ((1 : ℝ) / 24)) / (X ^ ((1 : ℝ) / 24) / 64)) := by
          ring
      _ = K ^ 3 * 320 * X ^ ((1 : ℝ) / 2) := by rw [hcalc]; ring
      _ ≤ K ^ 3 * 320 * X ^ ((7 : ℝ) / 12) := by gcongr
  have ht4 : K ^ 2 * X ^ ((1 : ℝ) / 3) * s₀ ^ 4 ≤ K ^ 2 * 400 * X ^ ((7 : ℝ) / 12) := by
    have hr : X ^ ((1 : ℝ) / 3) * X ^ ((1 : ℝ) / 6) = X ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hXpos]; norm_num
    calc K ^ 2 * X ^ ((1 : ℝ) / 3) * s₀ ^ 4
        ≤ K ^ 2 * X ^ ((1 : ℝ) / 3) * (400 * X ^ ((1 : ℝ) / 6)) := by gcongr
      _ = K ^ 2 * 400 * (X ^ ((1 : ℝ) / 3) * X ^ ((1 : ℝ) / 6)) := by ring
      _ = K ^ 2 * 400 * X ^ ((1 : ℝ) / 2) := by rw [hr]
      _ ≤ K ^ 2 * 400 * X ^ ((7 : ℝ) / 12) := by gcongr
  have hconst : (3136320 : ℝ) * (K ^ 4 * 4096 + K ^ 3 * 8000 + K ^ 3 * 320 + K ^ 2 * 400)
      ≤ (10 ^ 32 : ℝ) := by
    dsimp only [K]; norm_num
  calc _ ≤ (3136320 : ℝ) * (K ^ 4 * X ^ ((2 : ℝ) / 3) / W ^ 2 +
            K ^ 3 * X ^ ((1 : ℝ) / 2) * s₀ ^ 3 / W +
            K ^ 3 * X ^ ((1 : ℝ) / 2) * s₀ / W +
            K ^ 2 * X ^ ((1 : ℝ) / 3) * s₀ ^ 4) := hstep1
    _ ≤ (3136320 : ℝ) * (K ^ 4 * 4096 * X ^ ((7 : ℝ) / 12) +
            K ^ 3 * 8000 * X ^ ((7 : ℝ) / 12) +
            K ^ 3 * 320 * X ^ ((7 : ℝ) / 12) +
            K ^ 2 * 400 * X ^ ((7 : ℝ) / 12)) := by
          gcongr
    _ = ((3136320 : ℝ) * (K ^ 4 * 4096 + K ^ 3 * 8000 + K ^ 3 * 320 + K ^ 2 * 400)) *
          X ^ ((7 : ℝ) / 12) := by ring
    _ ≤ (10 ^ 32 : ℝ) * X ^ ((7 : ℝ) / 12) := by
          gcongr
    _ ≤ (10 ^ 32 : ℝ) * X ^ ((7 : ℝ) / 10) := by gcongr

/-- Regime A1: on a shell with `W < 10⁶ X^{1/6}` and `X^{1/6} ≤ 10⁶ (2W)⁴`, at most `C X^{7/10}` forms. -/
theorem shell_small_count :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ X ≥ X₀, ∀ s₀ W : ℝ, 9 / 10 ≤ s₀ →
      X ^ ((1 : ℝ) / 6) ≤ 10 ^ 6 * (2 * W) ^ 4 → W < 10 ^ 6 * X ^ ((1 : ℝ) / 6) →
      ∀ T : Finset (Fin 5 → ℤ), (∀ a ∈ T, shellForm X s₀ W a) →
        (T.card : ℝ) ≤ C * X ^ ((7 : ℝ) / 10) := by
  refine ⟨10 ^ 32, 1, by norm_num, ?_⟩
  intro X hX s₀ W hs₀_lo hW_lo hW_hi T hT
  have hXpos : 0 < X := by linarith
  have hs₀_pos : 0 < s₀ := by linarith
  by_cases hne : T.Nonempty
  · obtain ⟨a_init, ha_init⟩ := hne
    obtain ⟨x₁0, x₂0, s_init, hs_init1, hs_init2, ha0_ne, -, hBa_init, hsk_init_lo, hsk_init_hi⟩ :=
      hT a_init ha_init
    have hs_init_pos : 0 < s_init := lt_of_lt_of_le hs₀_pos hs_init1
    have hW_pos : 0 < W := by
      have h0 : 0 ≤ skewSize s_init x₁0 x₂0 := by
        unfold skewSize; exact le_trans (by positivity) (le_max_left _ _)
      linarith
    have hs₀_hi : s₀ ^ 4 ≤ 400 * X ^ ((1 : ℝ) / 6) := by
      have h1 : (1 : ℝ) ≤ |(a_init 0 : ℝ)| := by
        have : (1 : ℤ) ≤ |a_init 0| := Int.one_le_abs ha0_ne
        exact_mod_cast this
      have h2 := hBa_init 0
      simp only [Fin.val_zero] at h2
      change |(a_init 0 : ℝ)| ≤ 400 * X ^ ((1 : ℝ) / 6) * s_init ^ (-4 : ℤ) at h2
      have h3 : s_init ^ (-4 : ℤ) ≤ s₀ ^ (-4 : ℤ) := by
        rw [zpow_neg, zpow_neg]
        exact inv_anti₀ (by positivity) (by
          have : s₀ ^ 4 ≤ s_init ^ 4 := pow_le_pow_left₀ hs₀_pos.le hs_init1 4
          exact_mod_cast this)
      have h4 : (1 : ℝ) ≤ 400 * X ^ ((1 : ℝ) / 6) * s₀ ^ (-4 : ℤ) :=
        le_trans h1 (le_trans h2 (by gcongr))
      rw [zpow_neg] at h4
      have hs4 : 0 < s₀ ^ 4 := by positivity
      calc s₀ ^ 4 = 1 * s₀ ^ 4 := by ring
        _ ≤ (400 * X ^ ((1 : ℝ) / 6) * (s₀ ^ (4 : ℤ))⁻¹) * s₀ ^ 4 := by gcongr
        _ = 400 * X ^ ((1 : ℝ) / 6) := by
            have : s₀ ^ (4 : ℤ) = s₀ ^ 4 := by norm_cast
            rw [this]; field_simp
    set box1 : Finset ℤ := Finset.Icc (-(Nat.floor (4 * s₀ * W) : ℤ)) (Nat.floor (4 * s₀ * W) : ℤ)
    set box2 : Finset ℤ := Finset.Icc (-(Nat.floor (2 * W / s₀) : ℤ)) (Nat.floor (2 * W / s₀) : ℤ)
    set box : Finset (ℤ × ℤ) := (box1 ×ˢ box2).filter (fun p => W / 2 ≤ skewSize s₀ p.1 p.2)
    let fiber : ℤ × ℤ → Finset (Fin 5 → ℤ) := fun p =>
      T.filter (fun a => qeval a p.1 p.2 = 1 ∧
        ∀ i : Fin 5, |(a i : ℝ)| ≤ 16 * (400 * X ^ ((1 : ℝ) / 6)) * s₀ ^ (2 * (i.val : ℤ) - 4))
    have hcov : T ⊆ box.biUnion fiber := by
      intro a ha
      obtain ⟨x₁, x₂, s, hs1, hs2, -, heval, hBa, hsk_lo, hsk_hi⟩ := hT a ha
      have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs1
      have hskew : W / 2 ≤ skewSize s₀ x₁ x₂ :=
        le_trans (by linarith) (skewSize_half_le hs₀_pos hs1 hs2 x₁ x₂)
      have hx1 : |(x₁ : ℝ)| ≤ 4 * s₀ * W := by
        have h1 : |(x₁ : ℝ)| / s < 2 * W :=
          lt_of_le_of_lt (le_max_left _ _) hsk_hi
        have h2 : |(x₁ : ℝ)| < 2 * s * W := by
          have := (div_lt_iff₀ hs_pos).mp h1; linarith
        nlinarith
      have hx2 : |(x₂ : ℝ)| ≤ 2 * W / s₀ := by
        have h1 : s * |(x₂ : ℝ)| < 2 * W :=
          lt_of_le_of_lt (le_max_right _ _) hsk_hi
        have h2 : s₀ * |(x₂ : ℝ)| < 2 * W := by
          have : s₀ * |(x₂ : ℝ)| ≤ s * |(x₂ : ℝ)| := by gcongr
          linarith
        exact ((lt_div_iff₀' hs₀_pos).mpr h2).le
      rw [Finset.mem_biUnion]
      refine ⟨(x₁, x₂), ?_, ?_⟩
      · simp only [box, Finset.mem_filter, Finset.mem_product, box1, box2]
        exact ⟨⟨mem_Icc_floor_of_abs_le hx1, mem_Icc_floor_of_abs_le hx2⟩, hskew⟩
      · simp only [fiber, Finset.mem_filter]
        refine ⟨ha, heval, fun i => ?_⟩
        calc |(a i : ℝ)| ≤ 400 * X ^ ((1 : ℝ) / 6) * s ^ (2 * (i.val : ℤ) - 4) := hBa i
          _ ≤ 400 * X ^ ((1 : ℝ) / 6) * (16 * s₀ ^ (2 * (i.val : ℤ) - 4)) := by
              gcongr; exact zpow_shell_le hs₀_pos hs1 hs2 i
          _ = 16 * (400 * X ^ ((1 : ℝ) / 6)) * s₀ ^ (2 * (i.val : ℤ) - 4) := by ring
    set M : ℝ := ∏ j : Fin 4,
      (2 * (256 * (400 * X ^ ((1 : ℝ) / 6)) * s₀ ^ (2 * (j.val : ℤ) - 3) / W) + 1)
    have hM_nn : 0 ≤ M := Finset.prod_nonneg fun j _ => by positivity
    have hTcard : (T.card : ℝ) ≤ (box.card : ℝ) * M := by
      have h1 : T.card ≤ ∑ p ∈ box, (fiber p).card :=
        le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
      have h2 : ((∑ p ∈ box, (fiber p).card : ℕ) : ℝ) ≤ ∑ _p ∈ box, M := by
        push_cast
        refine Finset.sum_le_sum fun p hp => ?_
        have hsk : W / 2 ≤ skewSize s₀ p.1 p.2 := (Finset.mem_filter.mp hp).2
        exact fiber_card_le hXpos.le hs₀_pos hW_pos p.1 p.2 hsk (fiber p)
          (fun a ha => (Finset.mem_filter.mp ha).2)
      calc (T.card : ℝ) ≤ ((∑ p ∈ box, (fiber p).card : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ ∑ _p ∈ box, M := h2
        _ = (box.card : ℝ) * M := by simp
    have hbox_card : (box.card : ℝ) ≤ (8 * s₀ * W + 1) * (4 * W / s₀ + 1) := by
      have h1 : box.card ≤ (box1 ×ˢ box2).card := Finset.card_filter_le _ _
      calc (box.card : ℝ) ≤ ((box1 ×ˢ box2).card : ℝ) := by exact_mod_cast h1
        _ = (box1.card : ℝ) * (box2.card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
        _ ≤ (2 * (4 * s₀ * W) + 1) * (2 * (2 * W / s₀) + 1) := by
            gcongr
            · exact card_Icc_floor_le (4 * s₀ * W) (by positivity)
            · exact card_Icc_floor_le (2 * W / s₀) (by positivity)
        _ = (8 * s₀ * W + 1) * (4 * W / s₀ + 1) := by ring
    calc (T.card : ℝ) ≤ (box.card : ℝ) * M := hTcard
      _ ≤ (8 * s₀ * W + 1) * (4 * W / s₀ + 1) * M := by gcongr
      _ ≤ (10 ^ 32 : ℝ) * X ^ ((7 : ℝ) / 10) :=
          regime_a1_arith hX hs₀_lo hs₀_hi hW_lo hW_hi hW_pos
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

end SilvermanElliptic
