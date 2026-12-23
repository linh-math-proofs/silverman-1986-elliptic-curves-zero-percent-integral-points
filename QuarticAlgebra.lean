module

public import Mathlib
public import Basic

/-! # QuarticAlgebra: polynomial identities for binary quartic forms — substitution covariance
of `I`, `J`, `Δ`, `𝒦`, the invariants (5.2) of the descent quartic, the skewed bound on `𝒦`
(Proposition 5.3(1)), and `a₀ ≠ 0` for a reduced form of a quartic without rational root -/

@[expose] public section

namespace SilvermanElliptic

private lemma qcomp_zero (a : Fin 5 → ℤ) (p q r w : ℤ) :
    qcomp a p q r w 0 =
      a 0 * p ^ 4 + a 1 * p ^ 3 * r + a 2 * p ^ 2 * r ^ 2 + a 3 * p * r ^ 3 + a 4 * r ^ 4 := by
  simp only [qcomp, Fin.sum_univ_five]
  norm_num [Finset.sum_range_succ, Nat.choose]
  ring

private lemma qcomp_one (a : Fin 5 → ℤ) (p q r w : ℤ) :
    qcomp a p q r w 1 =
      a 0 * (4 * p ^ 3 * q) +
      a 1 * (3 * p ^ 2 * q * r + p ^ 3 * w) +
      a 2 * (2 * p * q * r ^ 2 + 2 * p ^ 2 * r * w) +
      a 3 * (q * r ^ 3 + 3 * p * r ^ 2 * w) +
      a 4 * (4 * r ^ 3 * w) := by
  simp only [qcomp, Fin.sum_univ_five]
  norm_num [Finset.sum_range_succ, Nat.choose]
  ring

private lemma qcomp_two (a : Fin 5 → ℤ) (p q r w : ℤ) :
    qcomp a p q r w 2 =
      a 0 * (6 * p ^ 2 * q ^ 2) +
      a 1 * (3 * p * q ^ 2 * r + 3 * p ^ 2 * q * w) +
      a 2 * (q ^ 2 * r ^ 2 + 4 * p * q * r * w + p ^ 2 * w ^ 2) +
      a 3 * (3 * q * r ^ 2 * w + 3 * p * r * w ^ 2) +
      a 4 * (6 * r ^ 2 * w ^ 2) := by
  simp only [qcomp, Fin.sum_univ_five]
  norm_num [Finset.sum_range_succ, Nat.choose]
  ring

private lemma qcomp_three (a : Fin 5 → ℤ) (p q r w : ℤ) :
    qcomp a p q r w 3 =
      a 0 * (4 * p * q ^ 3) +
      a 1 * (q ^ 3 * r + 3 * p * q ^ 2 * w) +
      a 2 * (2 * q ^ 2 * r * w + 2 * p * q * w ^ 2) +
      a 3 * (3 * q * r * w ^ 2 + p * w ^ 3) +
      a 4 * (4 * r * w ^ 3) := by
  simp only [qcomp, Fin.sum_univ_five]
  norm_num [Finset.sum_range_succ, Nat.choose]
  ring

private lemma qcomp_four (a : Fin 5 → ℤ) (p q r w : ℤ) :
    qcomp a p q r w 4 =
      a 0 * q ^ 4 + a 1 * q ^ 3 * w + a 2 * q ^ 2 * w ^ 2 + a 3 * q * w ^ 3 + a 4 * w ^ 4 := by
  simp only [qcomp, Fin.sum_univ_five]
  norm_num [Finset.sum_range_succ, Nat.choose]
  ring

theorem qeval_qcomp (a : Fin 5 → ℤ) (p q r w x y : ℤ) :
    qeval (qcomp a p q r w) x y = qeval a (p * x + q * y) (r * x + w * y) := by
  simp only [qeval, qcomp_zero, qcomp_one, qcomp_two, qcomp_three, qcomp_four]
  ring

private lemma qcomp_qcomp (a : Fin 5 → ℤ) (p₁ q₁ r₁ w₁ p₂ q₂ r₂ w₂ : ℤ) :
    qcomp (qcomp a p₁ q₁ r₁ w₁) p₂ q₂ r₂ w₂ =
      qcomp a (p₁ * p₂ + q₁ * r₂) (p₁ * q₂ + q₁ * w₂)
              (r₁ * p₂ + w₁ * r₂) (r₁ * q₂ + w₁ * w₂) := by
  ext k
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      qcomp_zero, qcomp_one, qcomp_two, qcomp_three, qcomp_four] <;>
    ring

/-! ### Elementary covariance helpers for `I`, `J`, `𝒦` -/

private lemma qI_comp_swap (a : Fin 5 → ℤ) : qI (qcomp a 0 1 1 0) = qI a := by
  simp only [qI, qcomp_zero, qcomp_one, qcomp_two, qcomp_three, qcomp_four]
  ring

private lemma qI_comp_scale (a : Fin 5 → ℤ) (p w : ℤ) :
    qI (qcomp a p 0 0 w) = (p * w) ^ 4 * qI a := by
  simp only [qI, qcomp_zero, qcomp_one, qcomp_two, qcomp_three, qcomp_four]
  ring

private lemma qI_comp_shearU (a : Fin 5 → ℤ) (q : ℤ) :
    qI (qcomp a 1 q 0 1) = qI a := by
  simp only [qI, qcomp_zero, qcomp_one, qcomp_two, qcomp_three, qcomp_four]
  ring

private lemma qI_comp_shearL (a : Fin 5 → ℤ) (r : ℤ) :
    qI (qcomp a 1 0 r 1) = qI a := by
  rw [show qcomp a 1 0 r 1 = qcomp (qcomp (qcomp a 0 1 1 0) 1 r 0 1) 0 1 1 0 by
    rw [qcomp_qcomp, qcomp_qcomp]; congr 1 <;> ring]
  rw [qI_comp_swap, qI_comp_shearU, qI_comp_swap]

private lemma qJ_comp_swap (a : Fin 5 → ℤ) : qJ (qcomp a 0 1 1 0) = qJ a := by
  simp only [qJ, qcomp_zero, qcomp_one, qcomp_two, qcomp_three, qcomp_four]
  ring

private lemma qJ_comp_scale (a : Fin 5 → ℤ) (p w : ℤ) :
    qJ (qcomp a p 0 0 w) = (p * w) ^ 6 * qJ a := by
  simp only [qJ, qcomp_zero, qcomp_one, qcomp_two, qcomp_three, qcomp_four]
  ring

private lemma qJ_comp_shearU (a : Fin 5 → ℤ) (q : ℤ) :
    qJ (qcomp a 1 q 0 1) = qJ a := by
  simp only [qJ, qcomp_zero, qcomp_one, qcomp_two, qcomp_three, qcomp_four]
  ring

private lemma qJ_comp_shearL (a : Fin 5 → ℤ) (r : ℤ) :
    qJ (qcomp a 1 0 r 1) = qJ a := by
  rw [show qcomp a 1 0 r 1 = qcomp (qcomp (qcomp a 0 1 1 0) 1 r 0 1) 0 1 1 0 by
    rw [qcomp_qcomp, qcomp_qcomp]; congr 1 <;> ring]
  rw [qJ_comp_swap, qJ_comp_shearU, qJ_comp_swap]

private lemma qK_comp_swap (a : Fin 5 → ℤ) (x y : ℤ) :
    qK (qcomp a 0 1 1 0) x y = qK a y x := by
  simp only [qK, qcomp_zero, qcomp_one, qcomp_two, qcomp_three, qcomp_four]
  ring

private lemma qK_comp_scale (a : Fin 5 → ℤ) (p w x y : ℤ) :
    qK (qcomp a p 0 0 w) x y = (p * w) ^ 2 * qK a (p * x) (w * y) := by
  simp only [qK, qcomp_zero, qcomp_one, qcomp_two, qcomp_three, qcomp_four]
  ring

private lemma qK_comp_shearU (a : Fin 5 → ℤ) (q x y : ℤ) :
    qK (qcomp a 1 q 0 1) x y = qK a (x + q * y) y := by
  simp only [qK, qcomp_zero, qcomp_one, qcomp_two, qcomp_three, qcomp_four]
  ring

private lemma qK_comp_shearL (a : Fin 5 → ℤ) (r x y : ℤ) :
    qK (qcomp a 1 0 r 1) x y = qK a x (r * x + y) := by
  rw [show qcomp a 1 0 r 1 = qcomp (qcomp (qcomp a 0 1 1 0) 1 r 0 1) 0 1 1 0 by
    rw [qcomp_qcomp, qcomp_qcomp]; congr 1 <;> ring]
  rw [qK_comp_swap, qK_comp_shearU, qK_comp_swap]
  congr 1; ring

private lemma bruhat_eq (a : Fin 5 → ℤ) (p q r w : ℤ) :
    qcomp (qcomp a p q r w) 1 0 0 p =
      qcomp (qcomp (qcomp (qcomp a p 0 0 1) 1 0 r 1) 1 0 0 (p * w - q * r)) 1 q 0 1 := by
  simp only [qcomp_qcomp]
  congr 1 <;> ring

private lemma qI_qcomp_of_p_ne_zero (a : Fin 5 → ℤ) (p q r w : ℤ) (hp : p ≠ 0) :
    qI (qcomp a p q r w) = (p * w - q * r) ^ 4 * qI a := by
  have h := congr_arg qI (bruhat_eq a p q r w)
  rw [qI_comp_scale, qI_comp_shearU, qI_comp_scale, qI_comp_shearL, qI_comp_scale] at h
  have h1 : p ^ 4 * qI (qcomp a p q r w) = p ^ 4 * ((p * w - q * r) ^ 4 * qI a) := by
    calc p ^ 4 * qI (qcomp a p q r w)
        = (1 * p) ^ 4 * qI (qcomp a p q r w) := by ring
      _ = (1 * (p * w - q * r)) ^ 4 * ((p * 1) ^ 4 * qI a) := h
      _ = p ^ 4 * ((p * w - q * r) ^ 4 * qI a) := by ring
  exact mul_left_cancel₀ (pow_ne_zero 4 hp) h1

private lemma qJ_qcomp_of_p_ne_zero (a : Fin 5 → ℤ) (p q r w : ℤ) (hp : p ≠ 0) :
    qJ (qcomp a p q r w) = (p * w - q * r) ^ 6 * qJ a := by
  have h := congr_arg qJ (bruhat_eq a p q r w)
  rw [qJ_comp_scale, qJ_comp_shearU, qJ_comp_scale, qJ_comp_shearL, qJ_comp_scale] at h
  have h1 : p ^ 6 * qJ (qcomp a p q r w) = p ^ 6 * ((p * w - q * r) ^ 6 * qJ a) := by
    calc p ^ 6 * qJ (qcomp a p q r w)
        = (1 * p) ^ 6 * qJ (qcomp a p q r w) := by ring
      _ = (1 * (p * w - q * r)) ^ 6 * ((p * 1) ^ 6 * qJ a) := h
      _ = p ^ 6 * ((p * w - q * r) ^ 6 * qJ a) := by ring
  exact mul_left_cancel₀ (pow_ne_zero 6 hp) h1

private lemma qK_qcomp_of_p_ne_zero (a : Fin 5 → ℤ) (p q r w x y : ℤ) (hp : p ≠ 0) :
    qK (qcomp a p q r w) x y = (p * w - q * r) ^ 2 * qK a (p * x + q * y) (r * x + w * y) := by
  have h := congr_fun (congr_fun (congr_arg qK (bruhat_eq a p q r w)) (p * x)) y
  rw [qK_comp_scale, qK_comp_shearU, qK_comp_scale, qK_comp_shearL, qK_comp_scale] at h
  have h1 : p ^ 2 * qK (qcomp a p q r w) (p * x) (p * y) =
      p ^ 2 * ((p * w - q * r) ^ 2 * qK a (p * (p * x + q * y)) (p * (r * x + w * y))) := by
    have hrhs : qK a (p * (1 * (p * x + q * y)))
        (1 * (r * (1 * (p * x + q * y)) + (p * w - q * r) * y)) =
        qK a (p * (p * x + q * y)) (p * (r * x + w * y)) := by
      congr 1 <;> ring
    rw [hrhs] at h
    calc p ^ 2 * qK (qcomp a p q r w) (p * x) (p * y)
        = (1 * p) ^ 2 * qK (qcomp a p q r w) (1 * (p * x)) (p * y) := by ring
      _ = (1 * (p * w - q * r)) ^ 2 *
            ((p * 1) ^ 2 * qK a (p * (p * x + q * y)) (p * (r * x + w * y))) := h
      _ = p ^ 2 * ((p * w - q * r) ^ 2 * qK a (p * (p * x + q * y)) (p * (r * x + w * y))) := by
          ring
  have hhom : ∀ (b : Fin 5 → ℤ) (t u v : ℤ), qK b (t * u) (t * v) = t ^ 4 * qK b u v := by
    intro b t u v; unfold qK; ring
  have h2 := mul_left_cancel₀ (pow_ne_zero 2 hp) h1
  rw [hhom, hhom] at h2
  have h3 : p ^ 4 * qK (qcomp a p q r w) x y =
      p ^ 4 * ((p * w - q * r) ^ 2 * qK a (p * x + q * y) (r * x + w * y)) := by
    rw [h2]; ring
  exact mul_left_cancel₀ (pow_ne_zero 4 hp) h3

theorem qI_qcomp (a : Fin 5 → ℤ) (p q r w : ℤ) :
    qI (qcomp a p q r w) = (p * w - q * r) ^ 4 * qI a := by
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · subst hp hq
      simp only [qI, qcomp_zero, qcomp_one, qcomp_two, qcomp_three, qcomp_four]
      ring
    · rw [show qcomp a p q r w = qcomp (qcomp a q p w r) 0 1 1 0 by
        rw [qcomp_qcomp]; congr 1 <;> ring]
      rw [qI_comp_swap, qI_qcomp_of_p_ne_zero a q p w r hq]
      ring
  · exact qI_qcomp_of_p_ne_zero a p q r w hp

theorem qJ_qcomp (a : Fin 5 → ℤ) (p q r w : ℤ) :
    qJ (qcomp a p q r w) = (p * w - q * r) ^ 6 * qJ a := by
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · subst hp hq
      simp only [qJ, qcomp_zero, qcomp_one, qcomp_two, qcomp_three, qcomp_four]
      ring
    · rw [show qcomp a p q r w = qcomp (qcomp a q p w r) 0 1 1 0 by
        rw [qcomp_qcomp]; congr 1 <;> ring]
      rw [qJ_comp_swap, qJ_qcomp_of_p_ne_zero a q p w r hq]
      ring
  · exact qJ_qcomp_of_p_ne_zero a p q r w hp

theorem qD_qcomp (a : Fin 5 → ℤ) (p q r w : ℤ) :
    qD (qcomp a p q r w) = (p * w - q * r) ^ 12 * qD a := by
  unfold qD
  rw [qI_qcomp, qJ_qcomp]
  ring

theorem qK_qcomp (a : Fin 5 → ℤ) (p q r w x y : ℤ) :
    qK (qcomp a p q r w) x y = (p * w - q * r) ^ 2 * qK a (p * x + q * y) (r * x + w * y) := by
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · subst hp hq
      simp only [qK, qcomp_zero, qcomp_one, qcomp_two, qcomp_three, qcomp_four]
      ring
    · rw [show qcomp a p q r w = qcomp (qcomp a q p w r) 0 1 1 0 by
        rw [qcomp_qcomp]; congr 1 <;> ring]
      rw [qK_comp_swap, qK_qcomp_of_p_ne_zero a q p w r y x hq]
      have : (q * r - p * w) ^ 2 = (p * w - q * r) ^ 2 := by ring
      rw [this]
      congr 1; ring
  · exact qK_qcomp_of_p_ne_zero a p q r w x y hp

/-! ### Invariants (5.2) of the descent quartic -/

theorem qeval_descentForm_one_zero (A x y : ℤ) : qeval (descentForm A x y) 1 0 = 1 := by
  simp [qeval, descentForm]

theorem qeval_descentForm_root (A x y r : ℤ) :
    qeval (descentForm A x y) r 1 = r ^ 4 - 6 * x * r ^ 2 + 8 * y * r - (4 * A + 3 * x ^ 2) := by
  simp [qeval, descentForm]
  ring

theorem qI_descentForm (A x y : ℤ) : qI (descentForm A x y) = -48 * A := by
  simp [qI, descentForm]
  ring

theorem qJ_descentForm {A B x y : ℤ} (h : y ^ 2 = x ^ 3 + A * x + B) :
    qJ (descentForm A x y) = -1728 * B := by
  simp [qJ, descentForm]
  linear_combination -1728 * h

theorem qD_descentForm {A B x y : ℤ} (h : y ^ 2 = x ^ 3 + A * x + B) :
    qD (descentForm A x y) = -110592 * (4 * A ^ 3 + 27 * B ^ 2) := by
  unfold qD
  rw [qI_descentForm, qJ_descentForm h]
  ring

theorem qK_descentForm (A x y : ℤ) : qK (descentForm A x y) 1 0 = 144 * x := by
  simp [qK, descentForm]
  ring

/-! ### Skewed bound for `𝒦_F` and `a₀ ≠ 0` -/

/-- If `|aᵢ| ≤ B s^{2i-4}` then `|𝒦_F(x, y)| ≤ 500 B² U_sk(x, y)⁴`. -/
theorem qK_skew_bound (a : Fin 5 → ℤ) {B s : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (ha : ∀ i : Fin 5, |(a i : ℝ)| ≤ B * s ^ (2 * (i.val : ℤ) - 4)) (x y : ℤ) :
    |(qK a x y : ℝ)| ≤ 500 * B ^ 2 * skewSize s x y ^ 4 := by
  set U := skewSize s x y
  set X' : ℝ := (x : ℝ) / s
  set Y' : ℝ := s * (y : ℝ)
  have hX' : |X'| ≤ U := by
    change |(x : ℝ) / s| ≤ max (|(x : ℝ)| / s) (s * |(y : ℝ)|)
    rw [abs_div, abs_of_pos hs]
    exact le_max_left _ _
  have hY' : |Y'| ≤ U := by
    change |s * (y : ℝ)| ≤ max (|(x : ℝ)| / s) (s * |(y : ℝ)|)
    rw [abs_mul, abs_of_pos hs]
    exact le_max_right _ _
  have hU : 0 ≤ U := le_trans (abs_nonneg _) hX'
  let g : Fin 5 → ℝ := fun i => (a i : ℝ) * s ^ (4 - 2 * (i.val : ℤ))
  have hg : ∀ i : Fin 5, |g i| ≤ B := by
    intro i
    dsimp [g]
    rw [abs_mul, abs_of_pos (zpow_pos hs _)]
    have hi := ha i
    calc |(a i : ℝ)| * s ^ (4 - 2 * (i.val : ℤ))
        ≤ (B * s ^ (2 * (i.val : ℤ) - 4)) * s ^ (4 - 2 * (i.val : ℤ)) :=
          mul_le_mul_of_nonneg_right hi (zpow_nonneg hs.le _)
      _ = B * (s ^ (2 * (i.val : ℤ) - 4) * s ^ (4 - 2 * (i.val : ℤ))) := by ring
      _ = B * s ^ ((2 * (i.val : ℤ) - 4) + (4 - 2 * (i.val : ℤ))) := by
          rw [← zpow_add₀ hs.ne']
      _ = B := by norm_num
  have hs0 : s ≠ 0 := hs.ne'
  have hq0 : (a 0 : ℝ) = g 0 * s ^ (-4 : ℤ) := by
    dsimp [g]; norm_num; field_simp
  have hq1 : (a 1 : ℝ) = g 1 * s ^ (-2 : ℤ) := by
    dsimp [g]; norm_num; field_simp
  have hq2 : (a 2 : ℝ) = g 2 := by
    dsimp [g]; norm_num
  have hq3 : (a 3 : ℝ) = g 3 * s ^ (2 : ℤ) := by
    dsimp [g]; norm_num; field_simp
  have hq4 : (a 4 : ℝ) = g 4 * s ^ (4 : ℤ) := by
    dsimp [g]; norm_num; field_simp
  have hKeq : (qK a x y : ℝ) =
      (3 * g 1 * X' ^ 2 + 4 * g 2 * X' * Y' + 3 * g 3 * Y' ^ 2) ^ 2 -
      (12 * g 0 * X' ^ 2 + 6 * g 1 * X' * Y' + 2 * g 2 * Y' ^ 2) *
      (2 * g 2 * X' ^ 2 + 6 * g 3 * X' * Y' + 12 * g 4 * Y' ^ 2) := by
    unfold qK
    push_cast
    rw [hq0, hq1, hq2, hq3, hq4]
    dsimp [X', Y']
    norm_num
    field_simp
  rw [hKeq]
  have hX2 : X' ^ 2 ≤ U ^ 2 := by
    calc X' ^ 2 = |X'| ^ 2 := (sq_abs _).symm
      _ ≤ U ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hX' 2
  have hY2 : Y' ^ 2 ≤ U ^ 2 := by
    calc Y' ^ 2 = |Y'| ^ 2 := (sq_abs _).symm
      _ ≤ U ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hY' 2
  have hXY : |X' * Y'| ≤ U ^ 2 := by
    rw [abs_mul]
    calc |X'| * |Y'| ≤ U * U := mul_le_mul hX' hY' (abs_nonneg _) hU
      _ = U ^ 2 := by ring
  have hterm : ∀ (c : ℝ) (i : Fin 5) (t : ℝ), 0 ≤ c → |t| ≤ U ^ 2 →
      |c * g i * t| ≤ c * B * U ^ 2 := by
    intro c i t hc ht
    rw [abs_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hg i) hc) ht (abs_nonneg _) (by positivity)
  have hX2a : |X' ^ 2| ≤ U ^ 2 := by rwa [abs_of_nonneg (sq_nonneg _)]
  have hY2a : |Y' ^ 2| ≤ U ^ 2 := by rwa [abs_of_nonneg (sq_nonneg _)]
  have hFxy : |3 * g 1 * X' ^ 2 + 4 * g 2 * X' * Y' + 3 * g 3 * Y' ^ 2| ≤ 10 * B * U ^ 2 := by
    have h1 := hterm 3 1 (X' ^ 2) (by norm_num) hX2a
    have h2 : |4 * g 2 * X' * Y'| ≤ 4 * B * U ^ 2 := by
      rw [show 4 * g 2 * X' * Y' = 4 * g 2 * (X' * Y') by ring]
      exact hterm 4 2 (X' * Y') (by norm_num) hXY
    have h3 := hterm 3 3 (Y' ^ 2) (by norm_num) hY2a
    have ht1 := abs_add_le (3 * g 1 * X' ^ 2 + 4 * g 2 * X' * Y') (3 * g 3 * Y' ^ 2)
    have ht2 := abs_add_le (3 * g 1 * X' ^ 2) (4 * g 2 * X' * Y')
    linarith
  have hFxx : |12 * g 0 * X' ^ 2 + 6 * g 1 * X' * Y' + 2 * g 2 * Y' ^ 2| ≤ 20 * B * U ^ 2 := by
    have h1 := hterm 12 0 (X' ^ 2) (by norm_num) hX2a
    have h2 : |6 * g 1 * X' * Y'| ≤ 6 * B * U ^ 2 := by
      rw [show 6 * g 1 * X' * Y' = 6 * g 1 * (X' * Y') by ring]
      exact hterm 6 1 (X' * Y') (by norm_num) hXY
    have h3 := hterm 2 2 (Y' ^ 2) (by norm_num) hY2a
    have ht1 := abs_add_le (12 * g 0 * X' ^ 2 + 6 * g 1 * X' * Y') (2 * g 2 * Y' ^ 2)
    have ht2 := abs_add_le (12 * g 0 * X' ^ 2) (6 * g 1 * X' * Y')
    linarith
  have hFyy : |2 * g 2 * X' ^ 2 + 6 * g 3 * X' * Y' + 12 * g 4 * Y' ^ 2| ≤ 20 * B * U ^ 2 := by
    have h1 := hterm 2 2 (X' ^ 2) (by norm_num) hX2a
    have h2 : |6 * g 3 * X' * Y'| ≤ 6 * B * U ^ 2 := by
      rw [show 6 * g 3 * X' * Y' = 6 * g 3 * (X' * Y') by ring]
      exact hterm 6 3 (X' * Y') (by norm_num) hXY
    have h3 := hterm 12 4 (Y' ^ 2) (by norm_num) hY2a
    have ht1 := abs_add_le (2 * g 2 * X' ^ 2 + 6 * g 3 * X' * Y') (12 * g 4 * Y' ^ 2)
    have ht2 := abs_add_le (2 * g 2 * X' ^ 2) (6 * g 3 * X' * Y')
    linarith
  calc |(3 * g 1 * X' ^ 2 + 4 * g 2 * X' * Y' + 3 * g 3 * Y' ^ 2) ^ 2 -
        (12 * g 0 * X' ^ 2 + 6 * g 1 * X' * Y' + 2 * g 2 * Y' ^ 2) *
        (2 * g 2 * X' ^ 2 + 6 * g 3 * X' * Y' + 12 * g 4 * Y' ^ 2)|
      ≤ |(3 * g 1 * X' ^ 2 + 4 * g 2 * X' * Y' + 3 * g 3 * Y' ^ 2) ^ 2| +
        |(12 * g 0 * X' ^ 2 + 6 * g 1 * X' * Y' + 2 * g 2 * Y' ^ 2) *
         (2 * g 2 * X' ^ 2 + 6 * g 3 * X' * Y' + 12 * g 4 * Y' ^ 2)| := abs_sub _ _
    _ = |3 * g 1 * X' ^ 2 + 4 * g 2 * X' * Y' + 3 * g 3 * Y' ^ 2| ^ 2 +
        |12 * g 0 * X' ^ 2 + 6 * g 1 * X' * Y' + 2 * g 2 * Y' ^ 2| *
        |2 * g 2 * X' ^ 2 + 6 * g 3 * X' * Y' + 12 * g 4 * Y' ^ 2| := by
        rw [abs_pow, abs_mul]
    _ ≤ (10 * B * U ^ 2) ^ 2 + (20 * B * U ^ 2) * (20 * B * U ^ 2) := by
        have h1 : |3 * g 1 * X' ^ 2 + 4 * g 2 * X' * Y' + 3 * g 3 * Y' ^ 2| ^ 2 ≤
            (10 * B * U ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hFxy 2
        have h2 : |12 * g 0 * X' ^ 2 + 6 * g 1 * X' * Y' + 2 * g 2 * Y' ^ 2| *
            |2 * g 2 * X' ^ 2 + 6 * g 3 * X' * Y' + 12 * g 4 * Y' ^ 2| ≤
            (20 * B * U ^ 2) * (20 * B * U ^ 2) :=
          mul_le_mul hFxx hFyy (abs_nonneg _) (by positivity)
        linarith
    _ = 500 * B ^ 2 * U ^ 4 := by ring

/-- If `c = a ∘ M` with `M ∈ GL₂(ℤ)`, `c₀ = 1` and `c(t, 1)` has no integer root, then `a₀ ≠ 0`. -/
theorem leading_ne_zero_of_no_root (c a : Fin 5 → ℤ) (p q r w : ℤ)
    (hdet : p * w - q * r = 1 ∨ p * w - q * r = -1) (hc : c = qcomp a p q r w) (hc0 : c 0 = 1)
    (hroot : ∀ t : ℤ, qeval c t 1 ≠ 0) : a 0 ≠ 0 := by
  intro ha0
  set d := p * w - q * r
  have hd2 : d ^ 2 = 1 := by rcases hdet with h | h <;> simp [d, h]
  have hinv : qeval c w (-r) = a 0 := by
    rw [hc, qeval_qcomp]
    have hx : p * w + q * (-r) = d := by dsimp [d]; ring
    have hy : r * w + w * (-r) = 0 := by ring
    rw [hx, hy]
    simp only [qeval, mul_zero, zero_pow (by norm_num : 4 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0), add_zero]
    rw [show d ^ 4 = (d ^ 2) ^ 2 by ring, hd2]
    ring
  have hcw : qeval c w (-r) = 0 := by rw [hinv, ha0]
  have hdvd : r ∣ w ^ 4 := by
    refine ⟨c 1 * w ^ 3 - c 2 * w ^ 2 * r + c 3 * w * r ^ 2 - c 4 * r ^ 3, ?_⟩
    have : qeval c w (-r) = w ^ 4 - r * (c 1 * w ^ 3 - c 2 * w ^ 2 * r + c 3 * w * r ^ 2 - c 4 * r ^ 3) := by
      unfold qeval; rw [hc0]; ring
    linarith
  have hcop : IsCoprime w r := by
    rcases hdet with h | h
    · exact ⟨p, -q, by linarith⟩
    · exact ⟨-p, q, by linarith⟩
  have hcop' : IsCoprime (w ^ 4) r := hcop.pow_left
  have hunit : IsUnit r := by
    exact isUnit_of_dvd_one (by
      rcases hcop' with ⟨u, v, huv⟩
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hdvd u) (dvd_mul_left r v))
  have hr_sq : r ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hunit with h | h <;> simp [h]
  have heq : qeval c (-(w * r)) 1 = qeval c w (-r) := by
    unfold qeval
    rcases Int.isUnit_iff.mp hunit with h | h
    · simp [h]; ring
    · simp [h]
  exact hroot (-(w * r)) (by rw [heq, hcw])

end SilvermanElliptic
