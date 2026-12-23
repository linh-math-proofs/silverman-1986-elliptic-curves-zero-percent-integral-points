module

public import Mathlib
public import Basic

/-! # Descent: the `|x_*|`-minimal integral `2`-descent (Proposition 5.1(2)) — minimal integral
point, real root of the descent quartic, and absence of integer roots off the divisor locus -/

@[expose] public section

namespace SilvermanElliptic

/-- A curve in the deep tail has an integral point `(x_*, y_*)`, `y_* ≥ 0`, of minimal abscissa. -/
theorem deep_exists_min_point {X : ℝ} {A B : ℤ} (h : (A, B) ∈ deepCurves X) :
    ∃ x y : ℤ, y ^ 2 = x ^ 3 + A * x + B ∧ 0 ≤ y ∧
      ∀ x' y' : ℤ, y' ^ 2 = x' ^ 3 + A * x' + B → x ≤ x' := by
  let P : ℤ → Prop := fun x => ∃ y : ℤ, y ^ 2 = x ^ 3 + A * x + B
  have hne : ∃ x : ℤ, P x := h.1.2
  have hbdd : ∃ lb : ℤ, ∀ x : ℤ, P x → lb ≤ x := by
    refine ⟨⌊X ^ ((1 : ℝ) / 2)⌋, fun x ⟨y, hy⟩ => ?_⟩
    have : (⌊X ^ ((1 : ℝ) / 2)⌋ : ℝ) ≤ (x : ℝ) := (Int.floor_le _).trans (h.2 x y hy).le
    exact_mod_cast this
  obtain ⟨x, ⟨y, hy⟩, hmin⟩ := Int.exists_least_of_bdd hbdd hne
  refine ⟨x, |y|, ?_, abs_nonneg y, fun x' y' hy' => hmin x' ⟨y', hy'⟩⟩
  simpa [sq_abs] using hy

/-- The descent quartic `f(t) = t⁴ - 6 x t² + 8 y t - (4A + 3x²)` has a real root (as `f(0) < 0`). -/
theorem descent_real_root {X : ℝ} (hX : 1 ≤ X) {A x y : ℤ} (hA : |(A : ℝ)| ≤ X ^ ((1 : ℝ) / 3))
    (hx : X ^ ((1 : ℝ) / 2) < (x : ℝ)) :
    ∃ θ : ℝ, θ ^ 4 - 6 * (x : ℝ) * θ ^ 2 + 8 * (y : ℝ) * θ - (4 * (A : ℝ) + 3 * (x : ℝ) ^ 2) = 0 := by
  let f : ℝ → ℝ := fun t =>
    t ^ 4 - 6 * (x : ℝ) * t ^ 2 + 8 * (y : ℝ) * t - (4 * (A : ℝ) + 3 * (x : ℝ) ^ 2)
  have hX12 : (1 : ℝ) ≤ X ^ ((1 : ℝ) / 2) := Real.one_le_rpow hX (by norm_num)
  have hx1 : (1 : ℝ) < (x : ℝ) := lt_of_le_of_lt hX12 hx
  have hx2 : (2 : ℝ) ≤ (x : ℝ) := by
    have : (1 : ℤ) < x := by exact_mod_cast hx1
    have : (2 : ℤ) ≤ x := by omega
    exact_mod_cast this
  have hX13_le : X ^ ((1 : ℝ) / 3) ≤ X ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hA_lt_x : |(A : ℝ)| < (x : ℝ) := lt_of_le_of_lt (hA.trans hX13_le) hx
  have hf0 : f 0 < 0 := by
    have hA_lower : -(x : ℝ) < (A : ℝ) := by linarith [neg_abs_le (A : ℝ)]
    show (0 : ℝ) ^ 4 - 6 * (x : ℝ) * 0 ^ 2 + 8 * (y : ℝ) * 0 - (4 * (A : ℝ) + 3 * (x : ℝ) ^ 2) < 0
    nlinarith
  let T : ℝ := 1 + |6 * (x : ℝ)| + |8 * (y : ℝ)| + |4 * (A : ℝ) + 3 * (x : ℝ) ^ 2|
  have hT1 : (1 : ℝ) ≤ T := by
    dsimp only [T]
    linarith [abs_nonneg (6 * (x : ℝ)), abs_nonneg (8 * (y : ℝ)),
      abs_nonneg (4 * (A : ℝ) + 3 * (x : ℝ) ^ 2)]
  have hT_pos : (0 : ℝ) ≤ T := by linarith
  have hfT : 0 < f T := by
    have h1 : 6 * (x : ℝ) * T ^ 2 ≤ |6 * (x : ℝ)| * T ^ 2 := by
      gcongr; exact le_abs_self _
    have h2 : -(8 * (y : ℝ) * T) ≤ |8 * (y : ℝ)| * T ^ 2 := by
      calc -(8 * (y : ℝ) * T)
          ≤ |8 * (y : ℝ) * T| := neg_le_abs _
        _ = |8 * (y : ℝ)| * T := by rw [abs_mul, abs_of_nonneg hT_pos]
        _ ≤ |8 * (y : ℝ)| * T ^ 2 := by
          have : T ≤ T ^ 2 := by nlinarith only [hT1]
          exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    have h3 : 4 * (A : ℝ) + 3 * (x : ℝ) ^ 2 ≤ |4 * (A : ℝ) + 3 * (x : ℝ) ^ 2| * T ^ 2 := by
      calc 4 * (A : ℝ) + 3 * (x : ℝ) ^ 2
          ≤ |4 * (A : ℝ) + 3 * (x : ℝ) ^ 2| := le_abs_self _
        _ ≤ |4 * (A : ℝ) + 3 * (x : ℝ) ^ 2| * T ^ 2 := by
          have : (1 : ℝ) ≤ T ^ 2 := by nlinarith only [hT1]
          nlinarith only [this, abs_nonneg (4 * (A : ℝ) + 3 * (x : ℝ) ^ 2)]
    have hsum : 6 * (x : ℝ) * T ^ 2 - 8 * (y : ℝ) * T + (4 * (A : ℝ) + 3 * (x : ℝ) ^ 2) ≤
        (T - 1) * T ^ 2 := by
      dsimp only [T] at h1 h2 h3 ⊢
      linarith only [h1, h2, h3]
    have hT3_lt : (T - 1) * T ^ 2 < T ^ 3 := by nlinarith only [hT1]
    have hT4_ge : T ^ 3 ≤ T ^ 4 := by
      have hsq : 0 ≤ T ^ 3 := by positivity
      calc T ^ 3 = T ^ 3 * 1 := (mul_one _).symm
        _ ≤ T ^ 3 * T := mul_le_mul_of_nonneg_left hT1 hsq
        _ = T ^ 4 := by ring
    show 0 < T ^ 4 - 6 * (x : ℝ) * T ^ 2 + 8 * (y : ℝ) * T - (4 * (A : ℝ) + 3 * (x : ℝ) ^ 2)
    linarith only [hsum, hT3_lt, hT4_ge]
  have hcont : ContinuousOn f (Set.Icc 0 T) := by
    dsimp only [f]
    fun_prop
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f 0) (f T) := ⟨hf0.le, hfT.le⟩
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc hT_pos hcont h0_mem
  exact ⟨θ, hθ⟩

private lemma int_dvd_two_of_root {A x y r : ℤ}
    (hr : r ^ 4 - 6 * x * r ^ 2 + 8 * y * r - (4 * A + 3 * x ^ 2) = 0) :
    2 ∣ r ^ 2 - x ∧ 2 ∣ r ^ 3 - 3 * r * x + 2 * y := by
  have hsq : (r ^ 2 - x) ^ 2 = 4 * (x * r ^ 2 - 2 * y * r + A + x ^ 2) := by
    linear_combination hr
  have h1 : 2 ∣ r ^ 2 - x := by
    have h2dvd : (2 : ℤ) ∣ (r ^ 2 - x) ^ 2 := ⟨2 * (x * r ^ 2 - 2 * y * r + A + x ^ 2), by linarith⟩
    exact Int.prime_two.dvd_of_dvd_pow h2dvd
  have h2 : 2 ∣ r ^ 3 - 3 * r * x + 2 * y := by
    obtain ⟨u, hu⟩ := h1
    refine ⟨r * u - r * x + y, ?_⟩
    linear_combination r * hu
  exact ⟨h1, h2⟩

private lemma descent_point_eq {A B x y r u v : ℤ}
    (hpt : y ^ 2 = x ^ 3 + A * x + B)
    (hr : r ^ 4 - 6 * x * r ^ 2 + 8 * y * r - (4 * A + 3 * x ^ 2) = 0)
    (hu : 2 * u = r ^ 2 - x)
    (hv : 2 * v = r ^ 3 - 3 * r * x + 2 * y) :
    v ^ 2 = u ^ 3 + A * u + B := by
  have h : 8 * (v ^ 2 - (u ^ 3 + A * u + B)) = 0 := by
    linear_combination
      (2 * (2 * v) + 2 * (r ^ 3 - 3 * r * x + 2 * y)) * hv
      - ((2 * u) ^ 2 + (2 * u) * (r ^ 2 - x) + (r ^ 2 - x) ^ 2 + 4 * A) * hu
      + 8 * hpt
      + (r ^ 2 - 3 * x) * hr
  linarith only [h]

private lemma descent_dup_eq {A B x y r u : ℤ}
    (hpt : y ^ 2 = x ^ 3 + A * x + B)
    (hr : r ^ 4 - 6 * x * r ^ 2 + 8 * y * r - (4 * A + 3 * x ^ 2) = 0)
    (hu : 2 * u = r ^ 2 - x) :
    4 * x * (u ^ 3 + A * u + B) = u ^ 4 - 2 * A * u ^ 2 - 8 * B * u + A ^ 2 := by
  have h : 16 * (4 * x * (u ^ 3 + A * u + B) - (u ^ 4 - 2 * A * u ^ 2 - 8 * B * u + A ^ 2)) = 0 := by
    have h1 : 16 * (4 * x * (u ^ 3 + A * u + B) - (u ^ 4 - 2 * A * u ^ 2 - 8 * B * u + A ^ 2)) =
        8 * x * ((2 * u) ^ 3 + 4 * A * (2 * u) + 8 * B) -
          ((2 * u) ^ 4 - 8 * A * (2 * u) ^ 2 - 64 * B * (2 * u) + 16 * A ^ 2) := by ring
    rw [h1, hu]
    linear_combination
      -(r ^ 4 - 6 * x * r ^ 2 + 8 * y * r - (4 * A + 3 * x ^ 2) - 16 * y * r) * hr
      - 64 * r ^ 2 * hpt
  linarith only [h]

/-- Proposition 5.1(2), no rational root: for `(A, B) ∈ 𝓔(X) \ 𝒟(X)` and an integral point
`(x, y)` of minimal abscissa `x > X^{1/2}`, the descent quartic has no integer root (an integer
root `r` would give the integral point `(u, v) = ((r² - x)/2, (r³ - 3 r x + 2 y)/2)` with `2(u, v)`
of abscissa `x`, forcing `3 A u² + 9 B u = A²`). -/
theorem descent_no_int_root {X : ℝ} (hX : (10 : ℝ) ^ 36 ≤ X) {A B x y : ℤ}
    (hAB : (A, B) ∈ curvesUpTo X) (hD : (A, B) ∉ divisorCurves X)
    (hpt : y ^ 2 = x ^ 3 + A * x + B)
    (hmin : ∀ x' y' : ℤ, y' ^ 2 = x' ^ 3 + A * x' + B → x ≤ x')
    (hx : X ^ ((1 : ℝ) / 2) < (x : ℝ)) :
    ∀ r : ℤ, r ^ 4 - 6 * x * r ^ 2 + 8 * y * r - (4 * A + 3 * x ^ 2) ≠ 0 := by
  intro r hr
  obtain ⟨⟨u, hu'⟩, ⟨v, hv'⟩⟩ := int_dvd_two_of_root hr
  have hu : 2 * u = r ^ 2 - x := by linarith
  have hv : 2 * v = r ^ 3 - 3 * r * x + 2 * y := by linarith
  have hv_pt : v ^ 2 = u ^ 3 + A * u + B := descent_point_eq hpt hr hu hv
  have hdup : 4 * x * (u ^ 3 + A * u + B) = u ^ 4 - 2 * A * u ^ 2 - 8 * B * u + A ^ 2 :=
    descent_dup_eq hpt hr hu
  have hxu : x ≤ u := hmin u v hv_pt
  have hX_pos : (0 : ℝ) ≤ X := by linarith
  have hX12_ge : (10 : ℝ) ^ 18 ≤ X ^ ((1 : ℝ) / 2) := by
    have hsq : ((10 : ℝ) ^ 18) ^ (2 : ℝ) ≤ X := by
      rw [show ((10 : ℝ) ^ 18) ^ (2 : ℝ) = (10 : ℝ) ^ 36 by
        rw [← Real.rpow_natCast _ 18, ← Real.rpow_mul (by norm_num)]
        norm_num]
      exact hX
    calc (10 : ℝ) ^ 18
        = (((10 : ℝ) ^ 18) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ X ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hsq (by norm_num)
  have hu_gt_X12 : X ^ ((1 : ℝ) / 2) < (u : ℝ) := lt_of_lt_of_le hx (by exact_mod_cast hxu)
  have hu_gt_18 : (10 : ℝ) ^ 18 < (u : ℝ) := lt_of_le_of_lt hX12_ge hu_gt_X12
  have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
  have hB_lt_u : |(B : ℝ)| < (u : ℝ) := lt_of_le_of_lt hAB.2.2 hu_gt_X12
  have hA3_le_X : |(A : ℝ)| ^ 3 ≤ X := by
    calc |(A : ℝ)| ^ 3
        ≤ (X ^ ((1 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ (abs_nonneg (A : ℝ)) hAB.2.1 3
      _ = X := by
        rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hX_pos,
          show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hX_lt_u2 : X < (u : ℝ) ^ 2 := by
    have hsq : (X ^ ((1 : ℝ) / 2)) ^ 2 < (u : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hu_gt_X12 (by positivity) (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hX_pos, show (1 : ℝ) / 2 * (2 : ℕ) = 1 by norm_num,
      Real.rpow_one] at hsq
  have hA_lt : 100 * |(A : ℝ)| < (u : ℝ) := by
    by_contra h
    push Not at h
    have h1 : (u : ℝ) ^ 3 ≤ (100 * |(A : ℝ)|) ^ 3 :=
      pow_le_pow_left₀ hu_pos.le h 3
    have h2 : (100 * |(A : ℝ)|) ^ 3 ≤ (10 : ℝ) ^ 6 * X := by
      calc (100 * |(A : ℝ)|) ^ 3
          = (10 : ℝ) ^ 6 * |(A : ℝ)| ^ 3 := by ring
        _ ≤ (10 : ℝ) ^ 6 * X := by gcongr
    have h3 : (10 : ℝ) ^ 6 * X < (u : ℝ) ^ 3 := by
      nlinarith only [hX_lt_u2, hu_gt_18]
    linarith only [h1, h2, h3]
  have heq : (4 * x - u) * (u ^ 3 + A * u + B) = -3 * A * u ^ 2 - 9 * B * u + A ^ 2 := by
    linarith only [hdup]
  have heqR : ((4 * x - u : ℤ) : ℝ) * ((u : ℝ) ^ 3 + (A : ℝ) * (u : ℝ) + (B : ℝ)) =
      -3 * (A : ℝ) * (u : ℝ) ^ 2 - 9 * (B : ℝ) * (u : ℝ) + (A : ℝ) ^ 2 := by
    exact_mod_cast heq
  have hdenom_pos : (u : ℝ) ^ 3 / 2 < (u : ℝ) ^ 3 + (A : ℝ) * (u : ℝ) + (B : ℝ) := by
    have h1 : |(A : ℝ) * (u : ℝ)| ≤ |(A : ℝ)| * (u : ℝ) := by
      rw [abs_mul, abs_of_pos hu_pos]
    have h2 : |(A : ℝ)| * (u : ℝ) < (u : ℝ) ^ 2 := by nlinarith only [hA_lt, hu_pos, abs_nonneg (A : ℝ)]
    have h3 : (u : ℝ) ^ 2 + (u : ℝ) < (u : ℝ) ^ 3 / 2 := by nlinarith only [hu_gt_18]
    linarith only [h1, h2, h3, neg_abs_le ((A : ℝ) * (u : ℝ)), neg_abs_le (B : ℝ), hB_lt_u]
  have hrhs_lt : |-3 * (A : ℝ) * (u : ℝ) ^ 2 - 9 * (B : ℝ) * (u : ℝ) + (A : ℝ) ^ 2| <
      (u : ℝ) ^ 3 / 2 := by
    have htri : |-3 * (A : ℝ) * (u : ℝ) ^ 2 - 9 * (B : ℝ) * (u : ℝ) + (A : ℝ) ^ 2| ≤
        3 * |(A : ℝ)| * (u : ℝ) ^ 2 + 9 * |(B : ℝ)| * (u : ℝ) + |(A : ℝ)| ^ 2 := by
      have h1 : |-3 * (A : ℝ) * (u : ℝ) ^ 2 - 9 * (B : ℝ) * (u : ℝ) + (A : ℝ) ^ 2| ≤
          |-3 * (A : ℝ) * (u : ℝ) ^ 2 - 9 * (B : ℝ) * (u : ℝ)| + |(A : ℝ) ^ 2| := abs_add_le _ _
      have h2 : |-3 * (A : ℝ) * (u : ℝ) ^ 2 - 9 * (B : ℝ) * (u : ℝ)| ≤
          |-3 * (A : ℝ) * (u : ℝ) ^ 2| + |9 * (B : ℝ) * (u : ℝ)| := abs_sub _ _
      have h3 : |-3 * (A : ℝ) * (u : ℝ) ^ 2| = 3 * |(A : ℝ)| * (u : ℝ) ^ 2 := by
        rw [abs_mul, abs_mul, show |(-3 : ℝ)| = 3 by norm_num, abs_of_pos (pow_pos hu_pos 2)]
      have h4 : |9 * (B : ℝ) * (u : ℝ)| = 9 * |(B : ℝ)| * (u : ℝ) := by
        rw [abs_mul, abs_mul, show |(9 : ℝ)| = 9 by norm_num, abs_of_pos hu_pos]
      have h5 : |(A : ℝ) ^ 2| = |(A : ℝ)| ^ 2 := by rw [abs_pow]
      linarith only [h1, h2, h3, h4, h5]
    nlinarith only [htri, hA_lt, hB_lt_u, hu_gt_18, abs_nonneg (A : ℝ)]
  have hdiff_lt_one : |((4 * x - u : ℤ) : ℝ)| < 1 := by
    have hmul : |((4 * x - u : ℤ) : ℝ)| * ((u : ℝ) ^ 3 + (A : ℝ) * (u : ℝ) + (B : ℝ)) =
        |-3 * (A : ℝ) * (u : ℝ) ^ 2 - 9 * (B : ℝ) * (u : ℝ) + (A : ℝ) ^ 2| := by
      rw [← abs_of_pos (lt_trans (by positivity) hdenom_pos), ← abs_mul, heqR]
    by_contra hge
    push Not at hge
    have : (u : ℝ) ^ 3 / 2 < |((4 * x - u : ℤ) : ℝ)| * ((u : ℝ) ^ 3 + (A : ℝ) * (u : ℝ) + (B : ℝ)) := by
      calc (u : ℝ) ^ 3 / 2
          < 1 * ((u : ℝ) ^ 3 + (A : ℝ) * (u : ℝ) + (B : ℝ)) := by linarith only [hdenom_pos]
        _ ≤ |((4 * x - u : ℤ) : ℝ)| * ((u : ℝ) ^ 3 + (A : ℝ) * (u : ℝ) + (B : ℝ)) :=
          mul_le_mul_of_nonneg_right hge (lt_trans (by positivity) hdenom_pos).le
    linarith only [hmul, hrhs_lt, this]
  have hdiff_zero : 4 * x - u = 0 := by
    have : |(4 * x - u : ℤ)| < 1 := by exact_mod_cast hdiff_lt_one
    have ⟨h1, h2⟩ := abs_lt.mp this
    omega
  have hdiv_eq : 3 * A * u ^ 2 + 9 * B * u = A ^ 2 := by
    rw [hdiff_zero, zero_mul] at heq
    linarith only [heq]
  have hu_ne : u ≠ 0 := by
    have : (0 : ℤ) < u := by exact_mod_cast hu_pos
    omega
  exact hD ⟨hAB, u, hu_ne, hdiv_eq⟩

end SilvermanElliptic
