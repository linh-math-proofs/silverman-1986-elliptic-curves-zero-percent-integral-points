module

public import Mathlib
public import Basic

/-! # MidCount: curves with an integral point of abscissa `2 X^{1/6} < x ≤ X^{1/2}`
(intermediate shells of Lemma 2.1 and the outer range of Proposition 2.2): at most `O(X^{3/4})`.

The proof injects `midCurves X` into integer triples `(x, |y|, A)` (recovering `B = y² - x³ - A x`),
groups `x` into dyadic blocks `[2^m, 2^{m+1})`, bounds the fibers in `y` and `A` by interval lengths,
and sums the resulting four finite geometric series.
-/

@[expose] public section

namespace SilvermanElliptic

/-! ## Elementary interval and geometric-series helpers -/

/-- Number of integers in a closed real interval `[a, b]` is at most `b - a + 1` when `a ≤ b`. -/
private lemma card_Icc_ceil_floor_le {a b : ℝ} (hab : a ≤ b) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b - a + 1 := by
  have h1 : (⌈a⌉ : ℝ) ≥ a := Int.le_ceil a
  have h2 : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
  by_cases h : ⌈a⌉ ≤ ⌊b⌋
  · rw [Int.card_Icc]
    have hnn : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉ := by omega
    rw [show (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg hnn]
    push_cast
    linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.card_empty]
    push_cast
    linarith

/-- Symmetric version: integers `n` with `|n - c| ≤ r` (for `r ≥ 0`) number at most `2 r + 1`. -/
private noncomputable def intBall (c r : ℝ) : Finset ℤ :=
  Finset.Icc ⌈c - r⌉ ⌊c + r⌋

private lemma mem_intBall_of_abs_sub_le {c r : ℝ} {n : ℤ} (h : |(n : ℝ) - c| ≤ r) :
    n ∈ intBall c r := by
  rw [intBall, Finset.mem_Icc]
  have hsub := abs_le.mp h
  constructor
  · exact Int.ceil_le.mpr (by linarith)
  · exact Int.le_floor.mpr (by linarith)

private lemma card_intBall_le {c r : ℝ} (hr : 0 ≤ r) :
    ((intBall c r).card : ℝ) ≤ 2 * r + 1 := by
  have h := card_Icc_ceil_floor_le (a := c - r) (b := c + r) (by linarith)
  exact h.trans_eq (by ring)

/-- Elementary bound `(n + 1 : ℝ) ≤ 2 * (2 ^ n) ^ (1/2)` for all `n : ℕ`. -/
private lemma nat_succ_le_two_mul_two_pow_half (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ≤ 2 * ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 2) := by
  have hlin : ∀ k : ℕ, 2 * k + 3 ≤ 4 * 2 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ j ihj =>
      rw [pow_succ]
      omega
  have hnat : (n + 1) ^ 2 ≤ 4 * 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ k ih =>
      have hl := hlin k
      have hsq : (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + (2 * k + 3) := by ring
      calc (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + (2 * k + 3) := hsq
        _ ≤ 4 * 2 ^ k + 4 * 2 ^ k := Nat.add_le_add ih hl
        _ = 4 * 2 ^ (k + 1) := by rw [pow_succ]; ring
  have hreal : (((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (2 * ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 2)) ^ 2 := by
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    rw [mul_pow, ← Real.rpow_natCast (((2 : ℝ) ^ n) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hpos]
    norm_num
    exact_mod_cast hnat
  nlinarith [show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity,
             show (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 2) by positivity]

/-- Upper bound for `∑_{m ∈ [m_lo, m_hi]} (2^m)^{-1/2}`. -/
private lemma sum_two_pow_neg_half_le (m_lo m_hi : ℕ) :
    ∑ m ∈ Finset.Icc m_lo m_hi, ((2 : ℝ) ^ m) ^ (-(1 : ℝ) / 2) ≤
      4 * ((2 : ℝ) ^ m_lo) ^ (-(1 : ℝ) / 2) := by
  set r : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 2)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hterm : ∀ m : ℕ, ((2 : ℝ) ^ m) ^ (-(1 : ℝ) / 2) = r ^ m := fun m => by
    dsimp [r]
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ _) m, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  simp_rw [hterm]
  by_cases h : m_lo ≤ m_hi
  · have hbij : ∑ m ∈ Finset.Icc m_lo m_hi, r ^ m =
        r ^ m_lo * ∑ k ∈ Finset.range (m_hi - m_lo + 1), r ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m - m_lo) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_Icc] at hm
        rw [Finset.mem_range]; omega
      · intro a ha b hb hab
        rw [Finset.mem_Icc] at ha hb; omega
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨m_lo + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        rw [Finset.mem_Icc] at hm
        rw [← pow_add, show m_lo + (m - m_lo) = m by omega]
    rw [hbij, geom_sum_eq (ne_of_lt hr_lt)]
    have hgeom : (r ^ (m_hi - m_lo + 1) - 1) / (r - 1) ≤ 1 / (1 - r) := by
      have h1 : (r ^ (m_hi - m_lo + 1) - 1) / (r - 1) =
          (1 - r ^ (m_hi - m_lo + 1)) / (1 - r) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (m_hi - m_lo + 1)])
        (by linarith)
    have hinv : 1 / (1 - r) ≤ 4 := by
      have hr_val : 4 * r ≤ 3 := by
        have hsq : (4 * r) ^ 2 ≤ 3 ^ 2 := by
          dsimp [r]
          rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num)]
          norm_num
        nlinarith [hr_pos]
      rw [div_le_iff₀ (by linarith)]
      linarith
    calc r ^ m_lo * ((r ^ (m_hi - m_lo + 1) - 1) / (r - 1))
        ≤ r ^ m_lo * (1 / (1 - r)) := by
          exact mul_le_mul_of_nonneg_left hgeom (pow_nonneg hr_pos.le m_lo)
      _ ≤ r ^ m_lo * 4 := by
          exact mul_le_mul_of_nonneg_left hinv (pow_nonneg hr_pos.le m_lo)
      _ = 4 * r ^ m_lo := by ring
  · rw [Finset.Icc_eq_empty h, Finset.sum_empty]
    positivity

/-- Upper bound for `∑_{m ∈ range (m_hi + 1)} (2^m)^{1/2}`. -/
private lemma sum_two_pow_half_le (m_hi : ℕ) :
    ∑ m ∈ Finset.range (m_hi + 1), ((2 : ℝ) ^ m) ^ ((1 : ℝ) / 2) ≤
      4 * ((2 : ℝ) ^ m_hi) ^ ((1 : ℝ) / 2) := by
  set r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 2)
  have hr_pos : 0 < r := by positivity
  have hr_gt : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hterm : ∀ m : ℕ, ((2 : ℝ) ^ m) ^ ((1 : ℝ) / 2) = r ^ m := fun m => by
    dsimp [r]
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ _) m, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  simp_rw [hterm]
  rw [geom_sum_eq (ne_of_gt hr_gt)]
  have hsub : 0 < r - 1 := by linarith
  have hratio : r / (r - 1) ≤ 4 := by
    rw [div_le_iff₀ hsub]
    have h4 : 4 ≤ 3 * r := by
      have hsq : (4 : ℝ) ^ 2 ≤ (3 * r) ^ 2 := by
        dsimp [r]
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [hr_pos]
    linarith
  calc (r ^ (m_hi + 1) - 1) / (r - 1)
      ≤ r ^ (m_hi + 1) / (r - 1) := by gcongr; linarith
    _ = (r / (r - 1)) * r ^ m_hi := by rw [pow_succ]; ring
    _ ≤ 4 * r ^ m_hi := by
        exact mul_le_mul_of_nonneg_right hratio (pow_nonneg hr_pos.le m_hi)

/-- Upper bound for `∑_{m ∈ range (m_hi + 1)} 2^m`. -/
private lemma sum_two_pow_le (m_hi : ℕ) :
    ∑ m ∈ Finset.range (m_hi + 1), (2 : ℝ) ^ m ≤ 2 * (2 : ℝ) ^ m_hi := by
  rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  rw [pow_succ]
  linarith

/-! ## Fiber bounds for a single dyadic block `[2^m, 2^{m+1})` -/

/-- Candidate triples `(x, y, A)` in the dyadic block `x ∈ [2^m, 2^{m+1})` for curves in
`midCurves X`. -/
private noncomputable def dyadicBlock (X : ℝ) (m : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Ico ((2 : ℤ) ^ m) ((2 : ℤ) ^ (m + 1))).biUnion fun x =>
    (intBall ((x : ℝ) ^ ((3 : ℝ) / 2)) (2 * X ^ ((1 : ℝ) / 3) * (x : ℝ) ^ (-(1 : ℝ) / 2))).biUnion
      fun y =>
        (intBall (((y : ℝ) ^ 2 - (x : ℝ) ^ 3) / (x : ℝ)) (X ^ ((1 : ℝ) / 2) / (x : ℝ))).image
          fun A => (x, y, A)

/-- Any witness `(x, y, A)` from `midCurves X` with `x ∈ [2^m, 2^{m+1})` and `y ≥ 0` lies in
`dyadicBlock X m`. -/
private lemma mem_dyadicBlock_of_witness {X : ℝ} (hX : 1 ≤ X) {A B x y : ℤ} {m : ℕ}
    (hp : (A, B) ∈ curvesUpTo X)
    (hx_lo : 2 * X ^ ((1 : ℝ) / 6) < (x : ℝ))
    (hx_m_lo : (2 : ℤ) ^ m ≤ x) (hx_m_hi : x < (2 : ℤ) ^ (m + 1))
    (hy_nn : 0 ≤ y) (heq : y ^ 2 = x ^ 3 + A * x + B) :
    (x, y, A) ∈ dyadicBlock X m := by
  have hXpos : 0 < X := by linarith
  have hX16_ge : 1 ≤ X ^ ((1 : ℝ) / 6) := Real.one_le_rpow hX (by norm_num)
  have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith
  have hx_ge_X16 : X ^ ((1 : ℝ) / 6) ≤ (x : ℝ) := by linarith
  have hA : |(A : ℝ)| ≤ X ^ ((1 : ℝ) / 3) := hp.2.1
  have hB : |(B : ℝ)| ≤ X ^ ((1 : ℝ) / 2) := hp.2.2
  rw [dyadicBlock, Finset.mem_biUnion]
  refine ⟨x, Finset.mem_Ico.mpr ⟨hx_m_lo, hx_m_hi⟩, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨y, ?_, ?_⟩
  · -- Bound `|y - x^{3/2}| ≤ 2 X^{1/3} x^{-1/2}`.
    apply mem_intBall_of_abs_sub_le
    have hx32_pos : 0 < (x : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hx_pos _
    have hdenom_pos : 0 < (y : ℝ) + (x : ℝ) ^ ((3 : ℝ) / 2) := by
      have : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_nn
      linarith
    have hsq : ((x : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (x : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((x : ℝ) ^ _) 2, ← Real.rpow_mul hx_pos.le]
      norm_num
    have hdiff_eq : (y : ℝ) ^ 2 - (x : ℝ) ^ 3 = (A : ℝ) * (x : ℝ) + (B : ℝ) := by
      have : ((y : ℝ) ^ 2 : ℝ) = (x : ℝ) ^ 3 + (A : ℝ) * (x : ℝ) + (B : ℝ) := by
        exact_mod_cast heq
      linarith
    have hdiff_le : |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| ≤ 2 * X ^ ((1 : ℝ) / 3) * (x : ℝ) := by
      rw [hdiff_eq]
      have hX12 : X ^ ((1 : ℝ) / 2) = X ^ ((1 : ℝ) / 3) * X ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_add hXpos]; norm_num
      calc |(A : ℝ) * (x : ℝ) + (B : ℝ)|
          ≤ |(A : ℝ) * (x : ℝ)| + |(B : ℝ)| := abs_add_le _ _
        _ = |(A : ℝ)| * (x : ℝ) + |(B : ℝ)| := by rw [abs_mul, abs_of_pos hx_pos]
        _ ≤ X ^ ((1 : ℝ) / 3) * (x : ℝ) + X ^ ((1 : ℝ) / 2) := by gcongr
        _ = X ^ ((1 : ℝ) / 3) * (x : ℝ) + X ^ ((1 : ℝ) / 3) * X ^ ((1 : ℝ) / 6) := by rw [hX12]
        _ ≤ X ^ ((1 : ℝ) / 3) * (x : ℝ) + X ^ ((1 : ℝ) / 3) * (x : ℝ) := by gcongr
        _ = 2 * X ^ ((1 : ℝ) / 3) * (x : ℝ) := by ring
    have hprod : |(y : ℝ) - (x : ℝ) ^ ((3 : ℝ) / 2)| * ((y : ℝ) + (x : ℝ) ^ ((3 : ℝ) / 2)) =
        |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
      rw [← abs_of_pos hdenom_pos, ← abs_mul]
      congr 1
      nlinarith [hsq]
    have hstep : |(y : ℝ) - (x : ℝ) ^ ((3 : ℝ) / 2)| * (x : ℝ) ^ ((3 : ℝ) / 2) ≤
        2 * X ^ ((1 : ℝ) / 3) * (x : ℝ) := by
      have hy_r : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_nn
      calc |(y : ℝ) - (x : ℝ) ^ ((3 : ℝ) / 2)| * (x : ℝ) ^ ((3 : ℝ) / 2)
          ≤ |(y : ℝ) - (x : ℝ) ^ ((3 : ℝ) / 2)| * ((y : ℝ) + (x : ℝ) ^ ((3 : ℝ) / 2)) := by
            gcongr; linarith
        _ = |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := hprod
        _ ≤ 2 * X ^ ((1 : ℝ) / 3) * (x : ℝ) := hdiff_le
    have hx_split : (x : ℝ) / (x : ℝ) ^ ((3 : ℝ) / 2) = (x : ℝ) ^ (-(1 : ℝ) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (x : ℝ)]
      rw [← Real.rpow_sub hx_pos]
      norm_num
    rw [← hx_split]
    rw [show 2 * X ^ ((1 : ℝ) / 3) * ((x : ℝ) / (x : ℝ) ^ ((3 : ℝ) / 2)) =
        (2 * X ^ ((1 : ℝ) / 3) * (x : ℝ)) / (x : ℝ) ^ ((3 : ℝ) / 2) by ring]
    exact (le_div_iff₀ hx32_pos).mpr hstep
  · -- Bound `|A - (y² - x³) / x| ≤ X^{1/2} / x`.
    refine Finset.mem_image.mpr ⟨A, ?_, rfl⟩
    apply mem_intBall_of_abs_sub_le
    have heq_r : (y : ℝ) ^ 2 = (x : ℝ) ^ 3 + (A : ℝ) * (x : ℝ) + (B : ℝ) := by
      exact_mod_cast heq
    have hfrac : (A : ℝ) - ((y : ℝ) ^ 2 - (x : ℝ) ^ 3) / (x : ℝ) = -(B : ℝ) / (x : ℝ) := by
      field_simp [hx_pos.ne']
      linarith
    rw [hfrac, abs_div, abs_neg, abs_of_pos hx_pos]
    exact div_le_div_of_nonneg_right hB hx_pos.le

/-- Cardinality bound for a single dyadic block `[2^m, 2^{m+1})`. -/
private lemma card_dyadicBlock_le {X : ℝ} (hX : 1 ≤ X) (m : ℕ) :
    ((dyadicBlock X m).card : ℝ) ≤
      8 * X ^ ((5 : ℝ) / 6) * ((2 : ℝ) ^ m) ^ (-(1 : ℝ) / 2) +
      4 * X ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ m) ^ ((1 : ℝ) / 2) +
      2 * X ^ ((1 : ℝ) / 2) + (2 : ℝ) ^ m := by
  set V : ℝ := (2 : ℝ) ^ m
  have hV_pos : 0 < V := by positivity
  have hXpos : 0 < X := by linarith
  have hX13_nn : 0 ≤ X ^ ((1 : ℝ) / 3) := by positivity
  have hX12_nn : 0 ≤ X ^ ((1 : ℝ) / 2) := by positivity
  have hcard_x : ((Finset.Ico ((2 : ℤ) ^ m) ((2 : ℤ) ^ (m + 1))).card : ℝ) = V := by
    rw [Int.card_Ico]
    have hle : (2 : ℤ) ^ m ≤ (2 : ℤ) ^ (m + 1) := by
      rw [pow_succ]; linarith [show (0 : ℤ) ≤ 2 ^ m by positivity]
    rw [show (((2 : ℤ) ^ (m + 1) - (2 : ℤ) ^ m).toNat : ℕ) = (2 : ℕ) ^ m by
      have : (2 : ℤ) ^ (m + 1) - (2 : ℤ) ^ m = ((2 ^ m : ℕ) : ℤ) := by
        rw [pow_succ]; push_cast; ring
      rw [this, Int.toNat_natCast]]
    push_cast [V]; rfl
  have hinner : ∀ x ∈ Finset.Ico ((2 : ℤ) ^ m) ((2 : ℤ) ^ (m + 1)),
      (((intBall ((x : ℝ) ^ ((3 : ℝ) / 2)) (2 * X ^ ((1 : ℝ) / 3) * (x : ℝ) ^ (-(1 : ℝ) / 2))).biUnion
        fun y =>
          (intBall (((y : ℝ) ^ 2 - (x : ℝ) ^ 3) / (x : ℝ)) (X ^ ((1 : ℝ) / 2) / (x : ℝ))).image
            fun A => (x, y, A)).card : ℝ) ≤
        (4 * X ^ ((1 : ℝ) / 3) * V ^ (-(1 : ℝ) / 2) + 1) *
        (2 * X ^ ((1 : ℝ) / 2) * V⁻¹ + 1) := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    have hV_le_x : V ≤ (x : ℝ) := by
      have : ((2 : ℤ) ^ m : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx.1
      simpa [V] using this
    have hx_pos : 0 < (x : ℝ) := lt_of_lt_of_le hV_pos hV_le_x
    have hx_nh : (x : ℝ) ^ (-(1 : ℝ) / 2) ≤ V ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hV_pos hV_le_x (by norm_num)
    have hx_inv : (x : ℝ)⁻¹ ≤ V⁻¹ := inv_anti₀ hV_pos hV_le_x
    have hy_card :
        ((intBall ((x : ℝ) ^ ((3 : ℝ) / 2))
            (2 * X ^ ((1 : ℝ) / 3) * (x : ℝ) ^ (-(1 : ℝ) / 2))).card : ℝ) ≤
          4 * X ^ ((1 : ℝ) / 3) * V ^ (-(1 : ℝ) / 2) + 1 := by
      have hr_nn : 0 ≤ 2 * X ^ ((1 : ℝ) / 3) * (x : ℝ) ^ (-(1 : ℝ) / 2) := by positivity
      calc _ ≤ 2 * (2 * X ^ ((1 : ℝ) / 3) * (x : ℝ) ^ (-(1 : ℝ) / 2)) + 1 := card_intBall_le hr_nn
        _ = 4 * X ^ ((1 : ℝ) / 3) * (x : ℝ) ^ (-(1 : ℝ) / 2) + 1 := by ring
        _ ≤ 4 * X ^ ((1 : ℝ) / 3) * V ^ (-(1 : ℝ) / 2) + 1 := by gcongr
    have hA_card : ∀ y : ℤ,
        (((intBall (((y : ℝ) ^ 2 - (x : ℝ) ^ 3) / (x : ℝ)) (X ^ ((1 : ℝ) / 2) / (x : ℝ))).image
            fun A => (x, y, A)).card : ℝ) ≤
          2 * X ^ ((1 : ℝ) / 2) * V⁻¹ + 1 := fun y => by
      have hle_img :
          (((intBall (((y : ℝ) ^ 2 - (x : ℝ) ^ 3) / (x : ℝ)) (X ^ ((1 : ℝ) / 2) / (x : ℝ))).image
            fun A => (x, y, A)).card : ℝ) ≤
          ((intBall (((y : ℝ) ^ 2 - (x : ℝ) ^ 3) / (x : ℝ)) (X ^ ((1 : ℝ) / 2) / (x : ℝ))).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      calc _ ≤ 2 * (X ^ ((1 : ℝ) / 2) / (x : ℝ)) + 1 :=
              hle_img.trans (card_intBall_le (by positivity))
        _ = 2 * X ^ ((1 : ℝ) / 2) * (x : ℝ)⁻¹ + 1 := by rw [div_eq_mul_inv]; ring
        _ ≤ 2 * X ^ ((1 : ℝ) / 2) * V⁻¹ + 1 := by gcongr
    calc _ ≤ (∑ y ∈ intBall ((x : ℝ) ^ ((3 : ℝ) / 2))
                (2 * X ^ ((1 : ℝ) / 3) * (x : ℝ) ^ (-(1 : ℝ) / 2)),
              (((intBall (((y : ℝ) ^ 2 - (x : ℝ) ^ 3) / (x : ℝ))
                (X ^ ((1 : ℝ) / 2) / (x : ℝ))).image fun A => (x, y, A)).card : ℝ)) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ intBall ((x : ℝ) ^ ((3 : ℝ) / 2))
                (2 * X ^ ((1 : ℝ) / 3) * (x : ℝ) ^ (-(1 : ℝ) / 2)),
              (2 * X ^ ((1 : ℝ) / 2) * V⁻¹ + 1) := Finset.sum_le_sum fun y _ => hA_card y
      _ = ((intBall ((x : ℝ) ^ ((3 : ℝ) / 2))
            (2 * X ^ ((1 : ℝ) / 3) * (x : ℝ) ^ (-(1 : ℝ) / 2))).card : ℝ) *
          (2 * X ^ ((1 : ℝ) / 2) * V⁻¹ + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * X ^ ((1 : ℝ) / 3) * V ^ (-(1 : ℝ) / 2) + 1) *
          (2 * X ^ ((1 : ℝ) / 2) * V⁻¹ + 1) := by
          gcongr
  have hexpand :
      V * ((4 * X ^ ((1 : ℝ) / 3) * V ^ (-(1 : ℝ) / 2) + 1) *
           (2 * X ^ ((1 : ℝ) / 2) * V⁻¹ + 1)) =
      8 * X ^ ((5 : ℝ) / 6) * V ^ (-(1 : ℝ) / 2) +
      4 * X ^ ((1 : ℝ) / 3) * V ^ ((1 : ℝ) / 2) +
      2 * X ^ ((1 : ℝ) / 2) + V := by
    have hX56 : X ^ ((1 : ℝ) / 3) * X ^ ((1 : ℝ) / 2) = X ^ ((5 : ℝ) / 6) := by
      rw [← Real.rpow_add hXpos]; norm_num
    have hVhalf : V * V ^ (-(1 : ℝ) / 2) = V ^ ((1 : ℝ) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one V]
      rw [← Real.rpow_add hV_pos]; norm_num
    have hVinv : V * V⁻¹ = 1 := mul_inv_cancel₀ hV_pos.ne'
    calc V * ((4 * X ^ ((1 : ℝ) / 3) * V ^ (-(1 : ℝ) / 2) + 1) *
              (2 * X ^ ((1 : ℝ) / 2) * V⁻¹ + 1))
        = 8 * (X ^ ((1 : ℝ) / 3) * X ^ ((1 : ℝ) / 2)) * (V * V⁻¹) * V ^ (-(1 : ℝ) / 2) +
          4 * X ^ ((1 : ℝ) / 3) * (V * V ^ (-(1 : ℝ) / 2)) +
          2 * X ^ ((1 : ℝ) / 2) * (V * V⁻¹) + V := by ring
      _ = 8 * X ^ ((5 : ℝ) / 6) * V ^ (-(1 : ℝ) / 2) +
          4 * X ^ ((1 : ℝ) / 3) * V ^ ((1 : ℝ) / 2) +
          2 * X ^ ((1 : ℝ) / 2) + V := by rw [hX56, hVinv, hVhalf]; ring
  rw [← hexpand]
  calc ((dyadicBlock X m).card : ℝ)
      ≤ ∑ x ∈ Finset.Ico ((2 : ℤ) ^ m) ((2 : ℤ) ^ (m + 1)),
          (((intBall ((x : ℝ) ^ ((3 : ℝ) / 2)) (2 * X ^ ((1 : ℝ) / 3) * (x : ℝ) ^ (-(1 : ℝ) / 2))).biUnion
            fun y =>
              (intBall (((y : ℝ) ^ 2 - (x : ℝ) ^ 3) / (x : ℝ))
                (X ^ ((1 : ℝ) / 2) / (x : ℝ))).image fun A => (x, y, A)).card : ℝ) := by
        unfold dyadicBlock
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ Finset.Ico ((2 : ℤ) ^ m) ((2 : ℤ) ^ (m + 1)),
          (4 * X ^ ((1 : ℝ) / 3) * V ^ (-(1 : ℝ) / 2) + 1) *
          (2 * X ^ ((1 : ℝ) / 2) * V⁻¹ + 1) := Finset.sum_le_sum hinner
    _ = ((Finset.Ico ((2 : ℤ) ^ m) ((2 : ℤ) ^ (m + 1))).card : ℝ) *
        ((4 * X ^ ((1 : ℝ) / 3) * V ^ (-(1 : ℝ) / 2) + 1) *
         (2 * X ^ ((1 : ℝ) / 2) * V⁻¹ + 1)) := by simp
    _ = V * ((4 * X ^ ((1 : ℝ) / 3) * V ^ (-(1 : ℝ) / 2) + 1) *
             (2 * X ^ ((1 : ℝ) / 2) * V⁻¹ + 1)) := by rw [hcard_x]

/-! ## Main theorem -/

/-- `#{(A, B) ∈ 𝓔(X) : ∃ (x, y) ∈ E_{A,B}(ℤ), 2 X^{1/6} < x ≤ X^{1/2}} = O(X^{3/4})`. -/
theorem midCurves_count :
    ∃ C X₀ : ℝ, ∀ X ≥ X₀, ((midCurves X).ncard : ℝ) ≤ C * X ^ ((3 : ℝ) / 4) := by
  refine ⟨54, 1, fun X hX => ?_⟩
  have hXpos : 0 < X := by linarith
  -- Dyadic range covering all integers `x` with `2 X^{1/6} < x ≤ X^{1/2}`.
  set n_lo : ℕ := ⌊2 * X ^ ((1 : ℝ) / 6)⌋₊
  set n_hi : ℕ := ⌊X ^ ((1 : ℝ) / 2)⌋₊
  set m_lo : ℕ := Nat.log 2 n_lo
  set m_hi : ℕ := Nat.log 2 n_hi
  set cover : Finset (ℤ × ℤ × ℤ) := (Finset.Icc m_lo m_hi).biUnion (dyadicBlock X)
  have hnhi_ne : n_hi ≠ 0 := by
    have h1 : (1 : ℝ) ≤ X ^ ((1 : ℝ) / 2) := Real.one_le_rpow hX (by norm_num)
    have : 1 ≤ n_hi := Nat.le_floor (by exact_mod_cast h1)
    omega
  have hm_lo_lb : X ^ ((1 : ℝ) / 6) ≤ (2 : ℝ) ^ m_lo := by
    have hlt1 : 2 * X ^ ((1 : ℝ) / 6) < (n_lo : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt2 : n_lo < 2 ^ (m_lo + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n_lo
    have hle : (n_lo : ℝ) + 1 ≤ (2 : ℝ) ^ (m_lo + 1) := by exact_mod_cast hlt2
    have h2 : 2 * X ^ ((1 : ℝ) / 6) < 2 * (2 : ℝ) ^ m_lo := by
      calc 2 * X ^ ((1 : ℝ) / 6) < (n_lo : ℝ) + 1 := hlt1
        _ ≤ (2 : ℝ) ^ (m_lo + 1) := hle
        _ = 2 * (2 : ℝ) ^ m_lo := by rw [pow_succ]; ring
    linarith
  have hm_hi_ub : (2 : ℝ) ^ m_hi ≤ X ^ ((1 : ℝ) / 2) := by
    have h1 : 2 ^ m_hi ≤ n_hi := Nat.pow_log_le_self 2 hnhi_ne
    have h2 : (n_hi : ℝ) ≤ X ^ ((1 : ℝ) / 2) := Nat.floor_le (by positivity)
    exact (by exact_mod_cast h1 : (2 : ℝ) ^ m_hi ≤ (n_hi : ℝ)).trans h2
  -- Injection `midCurves X → cover` via `p ↦ (x, |y|, A)`.
  have hcard_le : ((midCurves X).ncard : ℝ) ≤ (cover.card : ℝ) := by
    classical
    let f : ℤ × ℤ → ℤ × ℤ × ℤ := fun p =>
      if h : p ∈ midCurves X then
        (Classical.choose h.2, |Classical.choose (Classical.choose_spec h.2)|, p.1)
      else (0, 0, 0)
    have hmaps : Set.MapsTo f (midCurves X) (cover : Set (ℤ × ℤ × ℤ)) := by
      intro p hp
      simp only [f, dite_eq_left hp, Finset.mem_coe, cover, Finset.mem_biUnion, Finset.mem_Icc]
      set x : ℤ := Classical.choose hp.2
      set y0 : ℤ := Classical.choose (Classical.choose_spec hp.2)
      have hspec := Classical.choose_spec (Classical.choose_spec hp.2)
      have hx_lo : 2 * X ^ ((1 : ℝ) / 6) < (x : ℝ) := hspec.1
      have hx_hi : (x : ℝ) ≤ X ^ ((1 : ℝ) / 2) := hspec.2.1
      have heq : |y0| ^ 2 = x ^ 3 + p.1 * x + p.2 := by rw [sq_abs]; exact hspec.2.2
      have hx_nn : 0 ≤ x := by
        have : (0 : ℝ) ≤ (x : ℝ) := by linarith [Real.rpow_nonneg hXpos.le ((1 : ℝ) / 6)]
        exact_mod_cast this
      set xN : ℕ := x.toNat
      have hxN_eq : (xN : ℤ) = x := Int.toNat_of_nonneg hx_nn
      have hxN_lo : n_lo ≤ xN := by
        apply Nat.floor_le_of_le
        have : (xN : ℝ) = (x : ℝ) := by exact_mod_cast hxN_eq
        linarith
      have hxN_hi : xN ≤ n_hi := by
        apply Nat.le_floor
        have : (xN : ℝ) = (x : ℝ) := by exact_mod_cast hxN_eq
        linarith
      have hxN_ne : xN ≠ 0 := by
        have hpos : (0 : ℝ) < (x : ℝ) := by linarith [Real.rpow_pos_of_pos hXpos ((1 : ℝ) / 6)]
        have : 0 < xN := by
          have : (0 : ℝ) < (xN : ℝ) := by
            rw [show (xN : ℝ) = (x : ℝ) by exact_mod_cast hxN_eq]; exact hpos
          exact_mod_cast this
        omega
      set m : ℕ := Nat.log 2 xN
      refine ⟨m, ⟨Nat.log_mono_right hxN_lo, Nat.log_mono_right hxN_hi⟩, ?_⟩
      apply mem_dyadicBlock_of_witness hX hp.1 hx_lo
      · rw [← hxN_eq]; exact_mod_cast Nat.pow_log_le_self 2 hxN_ne
      · rw [← hxN_eq]; exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) xN
      · exact abs_nonneg y0
      · exact heq
    have hinj : Set.InjOn f (midCurves X) := by
      intro p hp q hq hfpq
      simp only [f, dite_eq_left hp, dite_eq_left hq, Prod.mk.injEq] at hfpq
      obtain ⟨hx_eq, hy_eq, hA_eq⟩ := hfpq
      have hsp := (Classical.choose_spec (Classical.choose_spec hp.2)).2.2
      have hsq := (Classical.choose_spec (Classical.choose_spec hq.2)).2.2
      set x1 := Classical.choose hp.2
      set x2 := Classical.choose hq.2
      set y1 := |Classical.choose (Classical.choose_spec hp.2)|
      set y2 := |Classical.choose (Classical.choose_spec hq.2)|
      have hx_eq' : x1 = x2 := hx_eq
      have hy_eq' : y1 = y2 := hy_eq
      have hsp' : y1 ^ 2 = x1 ^ 3 + p.1 * x1 + p.2 := by
        show |Classical.choose (Classical.choose_spec hp.2)| ^ 2 = _
        rw [sq_abs]; exact hsp
      have hsq' : y2 ^ 2 = x2 ^ 3 + q.1 * x2 + q.2 := by
        show |Classical.choose (Classical.choose_spec hq.2)| ^ 2 = _
        rw [sq_abs]; exact hsq
      ext
      · exact hA_eq
      · rw [hx_eq', hy_eq', hA_eq] at hsp'
        linarith [hsp', hsq']
    have hncard := Set.ncard_le_ncard_of_injOn f hmaps hinj cover.finite_toSet
    rw [Set.ncard_coe_finset] at hncard
    exact_mod_cast hncard
  -- Sum the dyadic block bounds over `Icc m_lo m_hi`.
  have hsum_le : (cover.card : ℝ) ≤
      ∑ m ∈ Finset.Icc m_lo m_hi,
        (8 * X ^ ((5 : ℝ) / 6) * ((2 : ℝ) ^ m) ^ (-(1 : ℝ) / 2) +
         4 * X ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ m) ^ ((1 : ℝ) / 2) +
         2 * X ^ ((1 : ℝ) / 2) + (2 : ℝ) ^ m) := by
    calc (cover.card : ℝ)
        ≤ ∑ m ∈ Finset.Icc m_lo m_hi, ((dyadicBlock X m).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun m _ => card_dyadicBlock_le hX m
  have hsub_range : Finset.Icc m_lo m_hi ⊆ Finset.range (m_hi + 1) := by
    intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
  -- Term 1: `8 X^{5/6} * ∑ (2^m)^{-1/2} ≤ 32 X^{3/4}`.
  have ht1 : ∑ m ∈ Finset.Icc m_lo m_hi,
      8 * X ^ ((5 : ℝ) / 6) * ((2 : ℝ) ^ m) ^ (-(1 : ℝ) / 2) ≤ 32 * X ^ ((3 : ℝ) / 4) := by
    rw [← Finset.mul_sum]
    have hs := sum_two_pow_neg_half_le m_lo m_hi
    have hlo : ((2 : ℝ) ^ m_lo) ^ (-(1 : ℝ) / 2) ≤ X ^ (-(1 : ℝ) / 12) := by
      calc ((2 : ℝ) ^ m_lo) ^ (-(1 : ℝ) / 2)
          ≤ (X ^ ((1 : ℝ) / 6)) ^ (-(1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hm_lo_lb (by norm_num)
        _ = X ^ (-(1 : ℝ) / 12) := by rw [← Real.rpow_mul hXpos.le]; norm_num
    have hexp : X ^ ((5 : ℝ) / 6) * X ^ (-(1 : ℝ) / 12) = X ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hXpos]; norm_num
    calc 8 * X ^ ((5 : ℝ) / 6) * ∑ m ∈ Finset.Icc m_lo m_hi, ((2 : ℝ) ^ m) ^ (-(1 : ℝ) / 2)
        ≤ 8 * X ^ ((5 : ℝ) / 6) * (4 * ((2 : ℝ) ^ m_lo) ^ (-(1 : ℝ) / 2)) := by gcongr
      _ ≤ 8 * X ^ ((5 : ℝ) / 6) * (4 * X ^ (-(1 : ℝ) / 12)) := by gcongr
      _ = 32 * (X ^ ((5 : ℝ) / 6) * X ^ (-(1 : ℝ) / 12)) := by ring
      _ = 32 * X ^ ((3 : ℝ) / 4) := by rw [hexp]
  -- Term 2: `4 X^{1/3} * ∑ (2^m)^{1/2} ≤ 16 X^{7/12} ≤ 16 X^{3/4}`.
  have ht2 : ∑ m ∈ Finset.Icc m_lo m_hi,
      4 * X ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ m) ^ ((1 : ℝ) / 2) ≤ 16 * X ^ ((3 : ℝ) / 4) := by
    rw [← Finset.mul_sum]
    have hsub : ∑ m ∈ Finset.Icc m_lo m_hi, ((2 : ℝ) ^ m) ^ ((1 : ℝ) / 2) ≤
        ∑ m ∈ Finset.range (m_hi + 1), ((2 : ℝ) ^ m) ^ ((1 : ℝ) / 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_range (fun _ _ _ => by positivity)
    have hhi : ((2 : ℝ) ^ m_hi) ^ ((1 : ℝ) / 2) ≤ X ^ ((1 : ℝ) / 4) := by
      calc ((2 : ℝ) ^ m_hi) ^ ((1 : ℝ) / 2)
          ≤ (X ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hm_hi_ub (by norm_num)
        _ = X ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_mul hXpos.le]; norm_num
    have hexp : X ^ ((1 : ℝ) / 3) * X ^ ((1 : ℝ) / 4) ≤ X ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hXpos]
      exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    calc 4 * X ^ ((1 : ℝ) / 3) * ∑ m ∈ Finset.Icc m_lo m_hi, ((2 : ℝ) ^ m) ^ ((1 : ℝ) / 2)
        ≤ 4 * X ^ ((1 : ℝ) / 3) * (4 * ((2 : ℝ) ^ m_hi) ^ ((1 : ℝ) / 2)) := by
          gcongr; exact hsub.trans (sum_two_pow_half_le m_hi)
      _ ≤ 4 * X ^ ((1 : ℝ) / 3) * (4 * X ^ ((1 : ℝ) / 4)) := by gcongr
      _ = 16 * (X ^ ((1 : ℝ) / 3) * X ^ ((1 : ℝ) / 4)) := by ring
      _ ≤ 16 * X ^ ((3 : ℝ) / 4) := by gcongr
  -- Term 3: `∑ 2 X^{1/2} ≤ 4 X^{3/4}`.
  have ht3 : ∑ _m ∈ Finset.Icc m_lo m_hi, 2 * X ^ ((1 : ℝ) / 2) ≤ 4 * X ^ ((3 : ℝ) / 4) := by
    have hcard : ((Finset.Icc m_lo m_hi).card : ℝ) ≤ ((m_hi + 1 : ℕ) : ℝ) := by
      have : (Finset.Icc m_lo m_hi).card ≤ (Finset.range (m_hi + 1)).card :=
        Finset.card_le_card hsub_range
      simpa using (Nat.cast_le (α := ℝ).mpr this)
    have hhi : ((2 : ℝ) ^ m_hi) ^ ((1 : ℝ) / 2) ≤ X ^ ((1 : ℝ) / 4) := by
      calc ((2 : ℝ) ^ m_hi) ^ ((1 : ℝ) / 2)
          ≤ (X ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hm_hi_ub (by norm_num)
        _ = X ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_mul hXpos.le]; norm_num
    have hexp : X ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 2) = X ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hXpos]; norm_num
    calc ∑ _m ∈ Finset.Icc m_lo m_hi, 2 * X ^ ((1 : ℝ) / 2)
        = ((Finset.Icc m_lo m_hi).card : ℝ) * (2 * X ^ ((1 : ℝ) / 2)) := by simp
      _ ≤ ((m_hi + 1 : ℕ) : ℝ) * (2 * X ^ ((1 : ℝ) / 2)) := by gcongr
      _ ≤ (2 * ((2 : ℝ) ^ m_hi) ^ ((1 : ℝ) / 2)) * (2 * X ^ ((1 : ℝ) / 2)) := by
          gcongr; exact nat_succ_le_two_mul_two_pow_half m_hi
      _ ≤ (2 * X ^ ((1 : ℝ) / 4)) * (2 * X ^ ((1 : ℝ) / 2)) := by gcongr
      _ = 4 * (X ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 2)) := by ring
      _ = 4 * X ^ ((3 : ℝ) / 4) := by rw [hexp]
  -- Term 4: `∑ 2^m ≤ 2 X^{1/2} ≤ 2 X^{3/4}`.
  have ht4 : ∑ m ∈ Finset.Icc m_lo m_hi, (2 : ℝ) ^ m ≤ 2 * X ^ ((3 : ℝ) / 4) := by
    have hsub : ∑ m ∈ Finset.Icc m_lo m_hi, (2 : ℝ) ^ m ≤
        ∑ m ∈ Finset.range (m_hi + 1), (2 : ℝ) ^ m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_range (fun _ _ _ => by positivity)
    have hle : X ^ ((1 : ℝ) / 2) ≤ X ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    calc ∑ m ∈ Finset.Icc m_lo m_hi, (2 : ℝ) ^ m
        ≤ 2 * (2 : ℝ) ^ m_hi := hsub.trans (sum_two_pow_le m_hi)
      _ ≤ 2 * X ^ ((1 : ℝ) / 2) := by gcongr
      _ ≤ 2 * X ^ ((3 : ℝ) / 4) := by gcongr
  calc ((midCurves X).ncard : ℝ)
      ≤ (cover.card : ℝ) := hcard_le
    _ ≤ ∑ m ∈ Finset.Icc m_lo m_hi,
          (8 * X ^ ((5 : ℝ) / 6) * ((2 : ℝ) ^ m) ^ (-(1 : ℝ) / 2) +
           4 * X ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ m) ^ ((1 : ℝ) / 2) +
           2 * X ^ ((1 : ℝ) / 2) + (2 : ℝ) ^ m) := hsum_le
    _ = (∑ m ∈ Finset.Icc m_lo m_hi, 8 * X ^ ((5 : ℝ) / 6) * ((2 : ℝ) ^ m) ^ (-(1 : ℝ) / 2)) +
        (∑ m ∈ Finset.Icc m_lo m_hi, 4 * X ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ m) ^ ((1 : ℝ) / 2)) +
        (∑ _m ∈ Finset.Icc m_lo m_hi, 2 * X ^ ((1 : ℝ) / 2)) +
        (∑ m ∈ Finset.Icc m_lo m_hi, (2 : ℝ) ^ m) := by
          simp only [Finset.sum_add_distrib]
    _ ≤ 32 * X ^ ((3 : ℝ) / 4) + 16 * X ^ ((3 : ℝ) / 4) +
        4 * X ^ ((3 : ℝ) / 4) + 2 * X ^ ((3 : ℝ) / 4) := by linarith
    _ = 54 * X ^ ((3 : ℝ) / 4) := by ring

end SilvermanElliptic
