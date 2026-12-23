module

public import Mathlib
public import Basic
public import QuarticAlgebra
public import RealNormalForm
public import LatticeReduction

/-! # Reduction: self-contained real-root `GL₂(ℤ)` reduction (Proposition 5.3(1)) — every
integral quartic with `Δ ≠ 0`, a real root, `|I| ≤ H²` and `|J| ≤ 2H³` is `GL₂(ℤ)`-equivalent to a
form with skewed coefficients `|aᵢ| ≤ 40 H s^{2i-4}`

## Main result
* `gl2_reduction`: combines `real_normal_form` (which transforms `c` over `SL₂±(ℝ)` to
  `H (x³ y - I/(3H²) x y³ - J/(27H³) y⁴)`) with `lattice_reduction` applied to the inverse matrix
  to obtain `a = c ∘ m` with `m ∈ GL₂(ℤ)` and `|aᵢ| ≤ 40 H s^{2i-4}` for `s ≥ 9/10`.
-/

@[expose] public section

namespace SilvermanElliptic

/-! ## Elementary coefficient-extraction and real-substitution helpers -/

private lemma qeval_inj {f g : Fin 5 → ℤ} (h : ∀ x y : ℤ, qeval f x y = qeval g x y) : f = g := by
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  have h1m := h 1 (-1)
  have h12 := h 1 2
  simp only [qeval] at h10 h01 h11 h1m h12
  ext i
  fin_cases i <;> dsimp <;> linarith

private lemma rqeval_inj {f g : Fin 5 → ℝ} (h : ∀ x y : ℝ, rqeval f x y = rqeval g x y) :
    ∀ i : Fin 5, f i = g i := by
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  have h1m := h 1 (-1)
  have h12 := h 1 2
  simp only [rqeval] at h10 h01 h11 h1m h12
  intro i
  fin_cases i <;> dsimp <;> linarith

private lemma rqeval_qcomp (c : Fin 5 → ℤ) (m₁₁ m₁₂ m₂₁ m₂₂ : ℤ) (x y : ℝ) :
    rqeval (fun i => (qcomp c m₁₁ m₁₂ m₂₁ m₂₂ i : ℝ)) x y =
      rqeval (fun i => (c i : ℝ)) ((m₁₁ : ℝ) * x + (m₁₂ : ℝ) * y)
        ((m₂₁ : ℝ) * x + (m₂₂ : ℝ) * y) := by
  have hv0 : (0 : Fin 5).val = 0 := rfl
  have hv1 : (1 : Fin 5).val = 1 := rfl
  have hv2 : (2 : Fin 5).val = 2 := rfl
  have hv3 : (3 : Fin 5).val = 3 := rfl
  have hv4 : (4 : Fin 5).val = 4 := rfl
  simp only [rqeval, qcomp, Fin.sum_univ_five, hv0, hv1, hv2, hv3, hv4]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.choose]
  ring

/-! ## `ℓ¹` bound for the rotated normal form -/

/-- Coefficients of `(e₁ U - σ e₂ V)³ (e₂ U + σ e₁ V) - α (e₁ U - σ e₂ V) (e₂ U + σ e₁ V)³ -
β (e₂ U + σ e₁ V)⁴` in the basis `U^{4-k} V^k`. -/
private def rotCoeff (e₁ e₂ σ α β : ℝ) : Fin 5 → ℝ
  | 0 => e₁ ^ 3 * e₂ - α * e₁ * e₂ ^ 3 - β * e₂ ^ 4
  | 1 => σ * (e₁ ^ 4 - 3 * e₁ ^ 2 * e₂ ^ 2 - α * (3 * e₁ ^ 2 * e₂ ^ 2 - e₂ ^ 4) -
      4 * β * e₁ * e₂ ^ 3)
  | 2 => σ ^ 2 * (3 * e₁ * e₂ ^ 3 - 3 * e₁ ^ 3 * e₂ - α * (3 * e₁ ^ 3 * e₂ - 3 * e₁ * e₂ ^ 3) -
      6 * β * e₁ ^ 2 * e₂ ^ 2)
  | 3 => σ ^ 3 * (3 * e₁ ^ 2 * e₂ ^ 2 - e₂ ^ 4 - α * (e₁ ^ 4 - 3 * e₁ ^ 2 * e₂ ^ 2) -
      4 * β * e₁ ^ 3 * e₂)
  | 4 => σ ^ 4 * (-e₁ * e₂ ^ 3 - α * (-e₁ ^ 3 * e₂) - β * e₁ ^ 4)

private lemma rotCoeff_eval (e₁ e₂ σ α β U V : ℝ) :
    let X := e₁ * U - σ * e₂ * V
    let Y := e₂ * U + σ * e₁ * V
    X ^ 3 * Y - α * X * Y ^ 3 - β * Y ^ 4 = rqeval (rotCoeff e₁ e₂ σ α β) U V := by
  simp only [rqeval, rotCoeff]
  ring

private lemma abs_sum_pow_four_le {e₁ e₂ : ℝ} (he : e₁ ^ 2 + e₂ ^ 2 = 1) :
    (|e₁| + |e₂|) ^ 4 ≤ 4 := by
  have hsq : (|e₁| + |e₂|) ^ 2 ≤ 2 := by
    have h1 : |e₁| ^ 2 = e₁ ^ 2 := sq_abs e₁
    have h2 : |e₂| ^ 2 = e₂ ^ 2 := sq_abs e₂
    nlinarith [sq_nonneg (|e₁| - |e₂|)]
  nlinarith [sq_nonneg ((|e₁| + |e₂|) ^ 2)]

private lemma rotCoeff_l1_le {e₁ e₂ σ α β : ℝ} (he : e₁ ^ 2 + e₂ ^ 2 = 1)
    (hσ : σ = 1 ∨ σ = -1) (hα : |α| ≤ 1 / 3) (hβ : |β| ≤ 2 / 27) :
    ∑ k : Fin 5, |rotCoeff e₁ e₂ σ α β k| ≤ 152 / 27 := by
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ2 : |σ ^ 2| = 1 := by rw [abs_pow, hσabs, one_pow]
  have hσ3 : |σ ^ 3| = 1 := by rw [abs_pow, hσabs, one_pow]
  have hσ4 : |σ ^ 4| = 1 := by rw [abs_pow, hσabs, one_pow]
  have he4 : (|e₁| + |e₂|) ^ 4 ≤ 4 := abs_sum_pow_four_le he
  have hA : |e₁ ^ 3 * e₂| + (|e₁ ^ 4| + 3 * |e₁ ^ 2 * e₂ ^ 2|) +
      (3 * |e₁ * e₂ ^ 3| + 3 * |e₁ ^ 3 * e₂|) +
      (3 * |e₁ ^ 2 * e₂ ^ 2| + |e₂ ^ 4|) + |e₁ * e₂ ^ 3| ≤ 4 := by
    simp only [abs_mul, abs_pow]
    linarith [he4, show (|e₁| + |e₂|) ^ 4 =
      |e₁| ^ 4 + 4 * |e₁| ^ 3 * |e₂| + 6 * |e₁| ^ 2 * |e₂| ^ 2 +
      4 * |e₁| * |e₂| ^ 3 + |e₂| ^ 4 by ring]
  have hB : |e₁ * e₂ ^ 3| + (3 * |e₁ ^ 2 * e₂ ^ 2| + |e₂ ^ 4|) +
      (3 * |e₁ ^ 3 * e₂| + 3 * |e₁ * e₂ ^ 3|) +
      (|e₁ ^ 4| + 3 * |e₁ ^ 2 * e₂ ^ 2|) + |e₁ ^ 3 * e₂| ≤ 4 := by
    simp only [abs_mul, abs_pow]
    linarith [he4, show (|e₁| + |e₂|) ^ 4 =
      |e₁| ^ 4 + 4 * |e₁| ^ 3 * |e₂| + 6 * |e₁| ^ 2 * |e₂| ^ 2 +
      4 * |e₁| * |e₂| ^ 3 + |e₂| ^ 4 by ring]
  have hC : |e₂ ^ 4| + 4 * |e₁ * e₂ ^ 3| + 6 * |e₁ ^ 2 * e₂ ^ 2| +
      4 * |e₁ ^ 3 * e₂| + |e₁ ^ 4| ≤ 4 := by
    simp only [abs_mul, abs_pow]
    linarith [he4, show (|e₁| + |e₂|) ^ 4 =
      |e₁| ^ 4 + 4 * |e₁| ^ 3 * |e₂| + 6 * |e₁| ^ 2 * |e₂| ^ 2 +
      4 * |e₁| * |e₂| ^ 3 + |e₂| ^ 4 by ring]
  have h0 : |rotCoeff e₁ e₂ σ α β 0| ≤
      |e₁ ^ 3 * e₂| + |α| * |e₁ * e₂ ^ 3| + |β| * |e₂ ^ 4| := by
    rw [show rotCoeff e₁ e₂ σ α β 0 = e₁ ^ 3 * e₂ - α * e₁ * e₂ ^ 3 - β * e₂ ^ 4 from rfl]
    calc |e₁ ^ 3 * e₂ - α * e₁ * e₂ ^ 3 - β * e₂ ^ 4|
        ≤ |e₁ ^ 3 * e₂ - α * e₁ * e₂ ^ 3| + |β * e₂ ^ 4| := abs_sub _ _
      _ ≤ (|e₁ ^ 3 * e₂| + |α * e₁ * e₂ ^ 3|) + |β * e₂ ^ 4| := by gcongr; exact abs_sub _ _
      _ = |e₁ ^ 3 * e₂| + |α| * |e₁ * e₂ ^ 3| + |β| * |e₂ ^ 4| := by
          rw [mul_assoc α, abs_mul α, abs_mul β]
  have h1 : |rotCoeff e₁ e₂ σ α β 1| ≤
      (|e₁ ^ 4| + 3 * |e₁ ^ 2 * e₂ ^ 2|) +
      |α| * (3 * |e₁ ^ 2 * e₂ ^ 2| + |e₂ ^ 4|) + |β| * (4 * |e₁ * e₂ ^ 3|) := by
    rw [show rotCoeff e₁ e₂ σ α β 1 = σ * (e₁ ^ 4 - 3 * e₁ ^ 2 * e₂ ^ 2 -
        α * (3 * e₁ ^ 2 * e₂ ^ 2 - e₂ ^ 4) - 4 * β * e₁ * e₂ ^ 3) from rfl,
      abs_mul, hσabs, one_mul]
    calc |e₁ ^ 4 - 3 * e₁ ^ 2 * e₂ ^ 2 - α * (3 * e₁ ^ 2 * e₂ ^ 2 - e₂ ^ 4) -
          4 * β * e₁ * e₂ ^ 3|
        ≤ |e₁ ^ 4 - 3 * e₁ ^ 2 * e₂ ^ 2 - α * (3 * e₁ ^ 2 * e₂ ^ 2 - e₂ ^ 4)| +
          |4 * β * e₁ * e₂ ^ 3| := abs_sub _ _
      _ ≤ (|e₁ ^ 4 - 3 * e₁ ^ 2 * e₂ ^ 2| + |α * (3 * e₁ ^ 2 * e₂ ^ 2 - e₂ ^ 4)|) +
          |4 * β * e₁ * e₂ ^ 3| := by gcongr; exact abs_sub _ _
      _ ≤ (|e₁ ^ 4| + |3 * e₁ ^ 2 * e₂ ^ 2|) + |α| * (|3 * e₁ ^ 2 * e₂ ^ 2| + |e₂ ^ 4|) +
          |4 * β * e₁ * e₂ ^ 3| := by
            rw [abs_mul α]; gcongr
            · exact abs_sub _ _
            · exact abs_sub _ _
      _ = (|e₁ ^ 4| + 3 * |e₁ ^ 2 * e₂ ^ 2|) + |α| * (3 * |e₁ ^ 2 * e₂ ^ 2| + |e₂ ^ 4|) +
          |β| * (4 * |e₁ * e₂ ^ 3|) := by
            rw [mul_assoc (3 : ℝ), abs_mul (3 : ℝ), show |(3 : ℝ)| = 3 by norm_num,
              mul_assoc (4 * β), abs_mul (4 * β), abs_mul (4 : ℝ),
              show |(4 : ℝ)| = 4 by norm_num]
            ring
  have h2 : |rotCoeff e₁ e₂ σ α β 2| ≤
      (3 * |e₁ * e₂ ^ 3| + 3 * |e₁ ^ 3 * e₂|) +
      |α| * (3 * |e₁ ^ 3 * e₂| + 3 * |e₁ * e₂ ^ 3|) + |β| * (6 * |e₁ ^ 2 * e₂ ^ 2|) := by
    rw [show rotCoeff e₁ e₂ σ α β 2 = σ ^ 2 * (3 * e₁ * e₂ ^ 3 - 3 * e₁ ^ 3 * e₂ -
        α * (3 * e₁ ^ 3 * e₂ - 3 * e₁ * e₂ ^ 3) - 6 * β * e₁ ^ 2 * e₂ ^ 2) from rfl,
      abs_mul, hσ2, one_mul]
    calc |3 * e₁ * e₂ ^ 3 - 3 * e₁ ^ 3 * e₂ - α * (3 * e₁ ^ 3 * e₂ - 3 * e₁ * e₂ ^ 3) -
          6 * β * e₁ ^ 2 * e₂ ^ 2|
        ≤ |3 * e₁ * e₂ ^ 3 - 3 * e₁ ^ 3 * e₂ - α * (3 * e₁ ^ 3 * e₂ - 3 * e₁ * e₂ ^ 3)| +
          |6 * β * e₁ ^ 2 * e₂ ^ 2| := abs_sub _ _
      _ ≤ (|3 * e₁ * e₂ ^ 3 - 3 * e₁ ^ 3 * e₂| +
          |α * (3 * e₁ ^ 3 * e₂ - 3 * e₁ * e₂ ^ 3)|) + |6 * β * e₁ ^ 2 * e₂ ^ 2| := by
            gcongr; exact abs_sub _ _
      _ ≤ (|3 * e₁ * e₂ ^ 3| + |3 * e₁ ^ 3 * e₂|) +
          |α| * (|3 * e₁ ^ 3 * e₂| + |3 * e₁ * e₂ ^ 3|) + |6 * β * e₁ ^ 2 * e₂ ^ 2| := by
            rw [abs_mul α]; gcongr
            · exact abs_sub _ _
            · exact abs_sub _ _
      _ = (3 * |e₁ * e₂ ^ 3| + 3 * |e₁ ^ 3 * e₂|) +
          |α| * (3 * |e₁ ^ 3 * e₂| + 3 * |e₁ * e₂ ^ 3|) + |β| * (6 * |e₁ ^ 2 * e₂ ^ 2|) := by
            rw [mul_assoc (3 : ℝ), abs_mul (3 : ℝ),
              mul_assoc (3 : ℝ), abs_mul (3 : ℝ),
              show |(3 : ℝ)| = 3 by norm_num,
              mul_assoc (6 * β), abs_mul (6 * β), abs_mul (6 : ℝ),
              show |(6 : ℝ)| = 6 by norm_num]
            ring
  have h3 : |rotCoeff e₁ e₂ σ α β 3| ≤
      (3 * |e₁ ^ 2 * e₂ ^ 2| + |e₂ ^ 4|) +
      |α| * (|e₁ ^ 4| + 3 * |e₁ ^ 2 * e₂ ^ 2|) + |β| * (4 * |e₁ ^ 3 * e₂|) := by
    rw [show rotCoeff e₁ e₂ σ α β 3 = σ ^ 3 * (3 * e₁ ^ 2 * e₂ ^ 2 - e₂ ^ 4 -
        α * (e₁ ^ 4 - 3 * e₁ ^ 2 * e₂ ^ 2) - 4 * β * e₁ ^ 3 * e₂) from rfl,
      abs_mul, hσ3, one_mul]
    calc |3 * e₁ ^ 2 * e₂ ^ 2 - e₂ ^ 4 - α * (e₁ ^ 4 - 3 * e₁ ^ 2 * e₂ ^ 2) -
          4 * β * e₁ ^ 3 * e₂|
        ≤ |3 * e₁ ^ 2 * e₂ ^ 2 - e₂ ^ 4 - α * (e₁ ^ 4 - 3 * e₁ ^ 2 * e₂ ^ 2)| +
          |4 * β * e₁ ^ 3 * e₂| := abs_sub _ _
      _ ≤ (|3 * e₁ ^ 2 * e₂ ^ 2 - e₂ ^ 4| + |α * (e₁ ^ 4 - 3 * e₁ ^ 2 * e₂ ^ 2)|) +
          |4 * β * e₁ ^ 3 * e₂| := by gcongr; exact abs_sub _ _
      _ ≤ (|3 * e₁ ^ 2 * e₂ ^ 2| + |e₂ ^ 4|) + |α| * (|e₁ ^ 4| + |3 * e₁ ^ 2 * e₂ ^ 2|) +
          |4 * β * e₁ ^ 3 * e₂| := by
            rw [abs_mul α]; gcongr
            · exact abs_sub _ _
            · exact abs_sub _ _
      _ = (3 * |e₁ ^ 2 * e₂ ^ 2| + |e₂ ^ 4|) + |α| * (|e₁ ^ 4| + 3 * |e₁ ^ 2 * e₂ ^ 2|) +
          |β| * (4 * |e₁ ^ 3 * e₂|) := by
            rw [mul_assoc (3 : ℝ), abs_mul (3 : ℝ), show |(3 : ℝ)| = 3 by norm_num,
              mul_assoc (4 * β), abs_mul (4 * β), abs_mul (4 : ℝ),
              show |(4 : ℝ)| = 4 by norm_num]
            ring
  have h4 : |rotCoeff e₁ e₂ σ α β 4| ≤
      |e₁ * e₂ ^ 3| + |α| * |e₁ ^ 3 * e₂| + |β| * |e₁ ^ 4| := by
    rw [show rotCoeff e₁ e₂ σ α β 4 = σ ^ 4 * (-e₁ * e₂ ^ 3 - α * (-e₁ ^ 3 * e₂) -
        β * e₁ ^ 4) from rfl, abs_mul, hσ4, one_mul]
    calc |-e₁ * e₂ ^ 3 - α * (-e₁ ^ 3 * e₂) - β * e₁ ^ 4|
        ≤ |-e₁ * e₂ ^ 3 - α * (-e₁ ^ 3 * e₂)| + |β * e₁ ^ 4| := abs_sub _ _
      _ ≤ (|-e₁ * e₂ ^ 3| + |α * (-e₁ ^ 3 * e₂)|) + |β * e₁ ^ 4| := by
            gcongr; exact abs_sub _ _
      _ = |e₁ * e₂ ^ 3| + |α| * |e₁ ^ 3 * e₂| + |β| * |e₁ ^ 4| := by
            rw [neg_mul, abs_neg, abs_mul α, neg_mul, abs_neg, abs_mul β]
  simp only [Fin.sum_univ_five]
  have hB0 : 0 ≤ |e₁ * e₂ ^ 3| + (3 * |e₁ ^ 2 * e₂ ^ 2| + |e₂ ^ 4|) +
      (3 * |e₁ ^ 3 * e₂| + 3 * |e₁ * e₂ ^ 3|) +
      (|e₁ ^ 4| + 3 * |e₁ ^ 2 * e₂ ^ 2|) + |e₁ ^ 3 * e₂| := by positivity
  have hC0 : 0 ≤ |e₂ ^ 4| + 4 * |e₁ * e₂ ^ 3| + 6 * |e₁ ^ 2 * e₂ ^ 2| +
      4 * |e₁ ^ 3 * e₂| + |e₁ ^ 4| := by positivity
  calc |rotCoeff e₁ e₂ σ α β 0| + |rotCoeff e₁ e₂ σ α β 1| + |rotCoeff e₁ e₂ σ α β 2| +
        |rotCoeff e₁ e₂ σ α β 3| + |rotCoeff e₁ e₂ σ α β 4|
      ≤ (|e₁ ^ 3 * e₂| + (|e₁ ^ 4| + 3 * |e₁ ^ 2 * e₂ ^ 2|) +
          (3 * |e₁ * e₂ ^ 3| + 3 * |e₁ ^ 3 * e₂|) +
          (3 * |e₁ ^ 2 * e₂ ^ 2| + |e₂ ^ 4|) + |e₁ * e₂ ^ 3|) +
        |α| * (|e₁ * e₂ ^ 3| + (3 * |e₁ ^ 2 * e₂ ^ 2| + |e₂ ^ 4|) +
          (3 * |e₁ ^ 3 * e₂| + 3 * |e₁ * e₂ ^ 3|) +
          (|e₁ ^ 4| + 3 * |e₁ ^ 2 * e₂ ^ 2|) + |e₁ ^ 3 * e₂|) +
        |β| * (|e₂ ^ 4| + 4 * |e₁ * e₂ ^ 3| + 6 * |e₁ ^ 2 * e₂ ^ 2| +
          4 * |e₁ ^ 3 * e₂| + |e₁ ^ 4|) := by linarith only [h0, h1, h2, h3, h4]
    _ ≤ 4 + (1 / 3) * 4 + (2 / 27) * 4 := by
        exact add_le_add (add_le_add hA (mul_le_mul hα hB hB0 (by norm_num)))
          (mul_le_mul hβ hC hC0 (by norm_num))
    _ = 152 / 27 := by norm_num

/-! ## Shear-scaling expansion and coefficient bounds -/

/-- Coefficients of `H · g'((x + u y)/s, s y)` in the basis `x^{4-i} y^i`. -/
private noncomputable def skewCoeff (H s u : ℝ) (g : Fin 5 → ℝ) : Fin 5 → ℝ
  | 0 => H * s ^ (-4 : ℤ) * g 0
  | 1 => H * s ^ (-2 : ℤ) * (4 * g 0 * (u * s ^ (-2 : ℤ)) + g 1)
  | 2 => H * s ^ (0 : ℤ) *
      (6 * g 0 * (u * s ^ (-2 : ℤ)) ^ 2 + 3 * g 1 * (u * s ^ (-2 : ℤ)) + g 2)
  | 3 => H * s ^ (2 : ℤ) *
      (4 * g 0 * (u * s ^ (-2 : ℤ)) ^ 3 + 3 * g 1 * (u * s ^ (-2 : ℤ)) ^ 2 +
        2 * g 2 * (u * s ^ (-2 : ℤ)) + g 3)
  | 4 => H * s ^ (4 : ℤ) *
      (g 0 * (u * s ^ (-2 : ℤ)) ^ 4 + g 1 * (u * s ^ (-2 : ℤ)) ^ 3 +
        g 2 * (u * s ^ (-2 : ℤ)) ^ 2 + g 3 * (u * s ^ (-2 : ℤ)) + g 4)

private lemma skewCoeff_eval (H s u : ℝ) (hs : s ≠ 0) (g : Fin 5 → ℝ) (x y : ℝ) :
    H * rqeval g ((x + u * y) / s) (s * y) = rqeval (skewCoeff H s u g) x y := by
  simp only [rqeval, skewCoeff, zpow_neg, zpow_ofNat]
  field_simp [hs]
  ring

private lemma abs_skewCoeff_le {H s u : ℝ} {g : Fin 5 → ℝ} (hH : 0 < H) (hs : 9 / 10 ≤ s)
    (hu : |u| ≤ 1 / 2) (hg : ∑ k : Fin 5, |g k| ≤ 152 / 27) (i : Fin 5) :
    |skewCoeff H s u g i| ≤ 40 * H * s ^ (2 * (i.val : ℤ) - 4) := by
  have hs_pos : 0 < s := by linarith
  set t := u * s ^ (-2 : ℤ)
  have ht : |t| ≤ 50 / 81 := by
    change |u * s ^ (-2 : ℤ)| ≤ 50 / 81
    rw [abs_mul, zpow_neg, zpow_two, abs_inv, abs_of_pos (mul_pos hs_pos hs_pos)]
    have hss : (81 / 100 : ℝ) ≤ s * s := by nlinarith
    have hinv : (s * s)⁻¹ ≤ 100 / 81 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 81 / 100) hss
      rwa [show ((81 / 100 : ℝ)⁻¹) = 100 / 81 by norm_num] at h
    calc |u| * (s * s)⁻¹ ≤ (1 / 2) * (100 / 81) := by gcongr
      _ = 50 / 81 := by norm_num
  have ht1 : |t| ≤ 50 / 81 := ht
  have ht2 : |t| ^ 2 ≤ (50 / 81 : ℝ) ^ 2 := by nlinarith [abs_nonneg t]
  have ht3 : |t| ^ 3 ≤ (50 / 81 : ℝ) ^ 3 := by nlinarith [abs_nonneg t, ht2]
  have ht4 : |t| ^ 4 ≤ (50 / 81 : ℝ) ^ 4 := by nlinarith [abs_nonneg t, ht3]
  have hg_sum : |g 0| + |g 1| + |g 2| + |g 3| + |g 4| ≤ 152 / 27 := by
    simpa only [Fin.sum_univ_five] using hg
  have h1t : (1 + |t|) ^ 4 ≤ (131 / 81 : ℝ) ^ 4 := by
    have hle : 1 + |t| ≤ 131 / 81 := by linarith
    exact pow_le_pow_left₀ (by positivity) hle 4
  have hconst : (131 / 81 : ℝ) ^ 4 * (152 / 27) ≤ 40 := by norm_num
  have h40 : ∀ f : ℝ, |f| ≤ (131 / 81 : ℝ) ^ 4 * (|g 0| + |g 1| + |g 2| + |g 3| + |g 4|) →
      ∀ k : ℤ, |H * s ^ k * f| ≤ 40 * H * s ^ k := by
    intro f hf k
    rw [abs_mul, abs_mul, abs_of_pos hH, abs_of_pos (zpow_pos hs_pos k)]
    have hle : |f| ≤ 40 := by
      calc |f| ≤ (131 / 81 : ℝ) ^ 4 * (|g 0| + |g 1| + |g 2| + |g 3| + |g 4|) := hf
        _ ≤ (131 / 81 : ℝ) ^ 4 * (152 / 27) := by gcongr
        _ ≤ 40 := hconst
    calc H * s ^ k * |f| ≤ H * s ^ k * 40 := by gcongr
      _ = 40 * H * s ^ k := by ring
  fin_cases i
  · change |H * s ^ (-4 : ℤ) * g 0| ≤ 40 * H * s ^ (-4 : ℤ)
    apply h40 _ _ (-4)
    nlinarith [abs_nonneg (g 0), abs_nonneg (g 1), abs_nonneg (g 2), abs_nonneg (g 3),
      abs_nonneg (g 4)]
  · change |H * s ^ (-2 : ℤ) * (4 * g 0 * t + g 1)| ≤ 40 * H * s ^ (-2 : ℤ)
    apply h40 _ _ (-2)
    have htri : |4 * g 0 * t + g 1| ≤ 4 * |t| * |g 0| + |g 1| := by
      calc |4 * g 0 * t + g 1| ≤ |4 * g 0 * t| + |g 1| := abs_add_le _ _
        _ = 4 * |t| * |g 0| + |g 1| := by
            simp only [abs_mul, show |(4 : ℝ)| = 4 by norm_num]; ring
    nlinarith [htri, abs_nonneg t, abs_nonneg (g 0), abs_nonneg (g 1), abs_nonneg (g 2),
      abs_nonneg (g 3), abs_nonneg (g 4)]
  · change |H * s ^ (0 : ℤ) * (6 * g 0 * t ^ 2 + 3 * g 1 * t + g 2)| ≤ 40 * H * s ^ (0 : ℤ)
    apply h40 _ _ 0
    have htri : |6 * g 0 * t ^ 2 + 3 * g 1 * t + g 2| ≤
        6 * |t| ^ 2 * |g 0| + 3 * |t| * |g 1| + |g 2| := by
      calc |6 * g 0 * t ^ 2 + 3 * g 1 * t + g 2|
          ≤ |6 * g 0 * t ^ 2 + 3 * g 1 * t| + |g 2| := abs_add_le _ _
        _ ≤ (|6 * g 0 * t ^ 2| + |3 * g 1 * t|) + |g 2| := by gcongr; exact abs_add_le _ _
        _ = 6 * |t| ^ 2 * |g 0| + 3 * |t| * |g 1| + |g 2| := by
            simp only [abs_mul, abs_pow, show |(6 : ℝ)| = 6 by norm_num,
              show |(3 : ℝ)| = 3 by norm_num]; ring
    nlinarith [htri, abs_nonneg t, ht2, abs_nonneg (g 0), abs_nonneg (g 1), abs_nonneg (g 2),
      abs_nonneg (g 3), abs_nonneg (g 4)]
  · change |H * s ^ (2 : ℤ) * (4 * g 0 * t ^ 3 + 3 * g 1 * t ^ 2 + 2 * g 2 * t + g 3)| ≤
      40 * H * s ^ (2 : ℤ)
    apply h40 _ _ 2
    have htri : |4 * g 0 * t ^ 3 + 3 * g 1 * t ^ 2 + 2 * g 2 * t + g 3| ≤
        4 * |t| ^ 3 * |g 0| + 3 * |t| ^ 2 * |g 1| + 2 * |t| * |g 2| + |g 3| := by
      calc |4 * g 0 * t ^ 3 + 3 * g 1 * t ^ 2 + 2 * g 2 * t + g 3|
          ≤ |4 * g 0 * t ^ 3 + 3 * g 1 * t ^ 2 + 2 * g 2 * t| + |g 3| := abs_add_le _ _
        _ ≤ (|4 * g 0 * t ^ 3 + 3 * g 1 * t ^ 2| + |2 * g 2 * t|) + |g 3| := by
              gcongr; exact abs_add_le _ _
        _ ≤ ((|4 * g 0 * t ^ 3| + |3 * g 1 * t ^ 2|) + |2 * g 2 * t|) + |g 3| := by
              gcongr; exact abs_add_le _ _
        _ = 4 * |t| ^ 3 * |g 0| + 3 * |t| ^ 2 * |g 1| + 2 * |t| * |g 2| + |g 3| := by
            simp only [abs_mul, abs_pow, show |(4 : ℝ)| = 4 by norm_num,
              show |(3 : ℝ)| = 3 by norm_num, show |(2 : ℝ)| = 2 by norm_num]; ring
    nlinarith [htri, abs_nonneg t, ht2, ht3, abs_nonneg (g 0), abs_nonneg (g 1), abs_nonneg (g 2),
      abs_nonneg (g 3), abs_nonneg (g 4)]
  · change |H * s ^ (4 : ℤ) * (g 0 * t ^ 4 + g 1 * t ^ 3 + g 2 * t ^ 2 + g 3 * t + g 4)| ≤
      40 * H * s ^ (4 : ℤ)
    apply h40 _ _ 4
    have htri : |g 0 * t ^ 4 + g 1 * t ^ 3 + g 2 * t ^ 2 + g 3 * t + g 4| ≤
        |t| ^ 4 * |g 0| + |t| ^ 3 * |g 1| + |t| ^ 2 * |g 2| + |t| * |g 3| + |g 4| := by
      calc |g 0 * t ^ 4 + g 1 * t ^ 3 + g 2 * t ^ 2 + g 3 * t + g 4|
          ≤ |g 0 * t ^ 4 + g 1 * t ^ 3 + g 2 * t ^ 2 + g 3 * t| + |g 4| := abs_add_le _ _
        _ ≤ (|g 0 * t ^ 4 + g 1 * t ^ 3 + g 2 * t ^ 2| + |g 3 * t|) + |g 4| := by
              gcongr; exact abs_add_le _ _
        _ ≤ ((|g 0 * t ^ 4 + g 1 * t ^ 3| + |g 2 * t ^ 2|) + |g 3 * t|) + |g 4| := by
              gcongr; exact abs_add_le _ _
        _ ≤ (((|g 0 * t ^ 4| + |g 1 * t ^ 3|) + |g 2 * t ^ 2|) + |g 3 * t|) + |g 4| := by
              gcongr; exact abs_add_le _ _
        _ = |t| ^ 4 * |g 0| + |t| ^ 3 * |g 1| + |t| ^ 2 * |g 2| + |t| * |g 3| + |g 4| := by
            simp only [abs_mul, abs_pow]; ring
    nlinarith [htri, abs_nonneg t, ht2, ht3, ht4, abs_nonneg (g 0), abs_nonneg (g 1),
      abs_nonneg (g 2), abs_nonneg (g 3), abs_nonneg (g 4)]

/-! ## Proposition 5.3(1) -/

/-- Proposition 5.3(1): there are `a ∈ ℤ⁵`, `M = (p q; r w) ∈ GL₂(ℤ)` with `c = a ∘ M` and a
skewness `s ≥ 9/10` with `|aᵢ| ≤ 40 H s^{2i-4}`. -/
theorem gl2_reduction (c : Fin 5 → ℤ) {H : ℝ} (hH : 0 < H) (hI : |(qI c : ℝ)| ≤ H ^ 2)
    (hJ : |(qJ c : ℝ)| ≤ 2 * H ^ 3) (hD : qD c ≠ 0) {θ : ℝ}
    (hθ : (c 0 : ℝ) * θ ^ 4 + c 1 * θ ^ 3 + c 2 * θ ^ 2 + c 3 * θ + c 4 = 0) :
    ∃ (a : Fin 5 → ℤ) (p q r w : ℤ) (s : ℝ),
      (p * w - q * r = 1 ∨ p * w - q * r = -1) ∧ c = qcomp a p q r w ∧ 9 / 10 ≤ s ∧
      ∀ i : Fin 5, |(a i : ℝ)| ≤ 40 * H * s ^ (2 * (i.val : ℤ) - 4) := by
  obtain ⟨g₁₁, g₁₂, g₂₁, g₂₂, hgdet, hg⟩ := real_normal_form c hH hD hθ
  set dg : ℝ := g₁₁ * g₂₂ - g₁₂ * g₂₁
  have hdg2 : dg ^ 2 = 1 := by rcases hgdet with h | h <;> simp [h]
  set h₁₁ : ℝ := dg * g₂₂
  set h₁₂ : ℝ := -dg * g₁₂
  set h₂₁ : ℝ := -dg * g₂₁
  set h₂₂ : ℝ := dg * g₁₁
  have hhdet : h₁₁ * h₂₂ - h₁₂ * h₂₁ = 1 ∨ h₁₁ * h₂₂ - h₁₂ * h₂₁ = -1 := by
    have heq : h₁₁ * h₂₂ - h₁₂ * h₂₁ = dg := by
      simp only [h₁₁, h₁₂, h₂₁, h₂₂]
      calc dg * g₂₂ * (dg * g₁₁) - -dg * g₁₂ * (-dg * g₂₁)
          = dg ^ 2 * (g₁₁ * g₂₂ - g₁₂ * g₂₁) := by ring
        _ = 1 * dg := by rw [hdg2]
        _ = dg := one_mul dg
    rwa [heq]
  obtain ⟨m₁₁, m₁₂, m₂₁, m₂₂, s, u, e₁, e₂, σ, hmdet, he, hσ, hs, hu,
    hw11, hw21, hw12, hw22⟩ := lattice_reduction h₁₁ h₁₂ h₂₁ h₂₂ hhdet
  set dm : ℤ := m₁₁ * m₂₂ - m₁₂ * m₂₁
  have hdm2 : dm ^ 2 = 1 := by rcases hmdet with h | h <;> simp [h]
  let a : Fin 5 → ℤ := qcomp c m₁₁ m₁₂ m₂₁ m₂₂
  let p : ℤ := dm * m₂₂
  let q : ℤ := -dm * m₁₂
  let r : ℤ := -dm * m₂₁
  let w : ℤ := dm * m₁₁
  have hpdet : p * w - q * r = 1 ∨ p * w - q * r = -1 := by
    have heq : p * w - q * r = dm := by
      simp only [p, q, r, w]
      calc dm * m₂₂ * (dm * m₁₁) - -dm * m₁₂ * (-dm * m₂₁)
          = dm ^ 2 * (m₁₁ * m₂₂ - m₁₂ * m₂₁) := by ring
        _ = 1 * dm := by rw [hdm2]
        _ = dm := one_mul dm
    rwa [heq]
  have hc_eq : c = qcomp a p q r w := by
    apply qeval_inj
    intro x y
    rw [qeval_qcomp a p q r w x y, qeval_qcomp c m₁₁ m₁₂ m₂₁ m₂₂]
    have hx : m₁₁ * (p * x + q * y) + m₁₂ * (r * x + w * y) = x := by
      simp only [p, q, r, w]
      calc m₁₁ * (dm * m₂₂ * x + -dm * m₁₂ * y) + m₁₂ * (-dm * m₂₁ * x + dm * m₁₁ * y)
          = dm * (m₁₁ * m₂₂ - m₁₂ * m₂₁) * x := by ring
        _ = dm ^ 2 * x := by ring
        _ = x := by rw [hdm2, one_mul]
    have hy : m₂₁ * (p * x + q * y) + m₂₂ * (r * x + w * y) = y := by
      simp only [p, q, r, w]
      calc m₂₁ * (dm * m₂₂ * x + -dm * m₁₂ * y) + m₂₂ * (-dm * m₂₁ * x + dm * m₁₁ * y)
          = dm * (m₁₁ * m₂₂ - m₁₂ * m₂₁) * y := by ring
        _ = dm ^ 2 * y := by ring
        _ = y := by rw [hdm2, one_mul]
    rw [hx, hy]
  refine ⟨a, p, q, r, w, s, hpdet, hc_eq, hs, ?_⟩
  set α : ℝ := (qI c : ℝ) / (3 * H ^ 2)
  set β : ℝ := (qJ c : ℝ) / (27 * H ^ 3)
  have h3pos : (0 : ℝ) < 3 * H ^ 2 := by positivity
  have h27pos : (0 : ℝ) < 27 * H ^ 3 := by positivity
  have hα : |α| ≤ 1 / 3 := by
    rw [show α = (qI c : ℝ) / (3 * H ^ 2) from rfl, abs_div, abs_of_pos h3pos]
    exact (div_le_div_iff₀ h3pos (by norm_num)).mpr (by linarith [hI])
  have hβ : |β| ≤ 2 / 27 := by
    rw [show β = (qJ c : ℝ) / (27 * H ^ 3) from rfl, abs_div, abs_of_pos h27pos]
    exact (div_le_div_iff₀ h27pos (by norm_num)).mpr (by linarith [hJ])
  have hs_ne : s ≠ 0 := by linarith
  have ha_eq : ∀ i : Fin 5, (a i : ℝ) = skewCoeff H s u (rotCoeff e₁ e₂ σ α β) i := by
    apply rqeval_inj
    intro x y
    rw [← skewCoeff_eval H s u hs_ne (rotCoeff e₁ e₂ σ α β) x y,
      ← rotCoeff_eval e₁ e₂ σ α β ((x + u * y) / s) (s * y)]
    set U : ℝ := (x + u * y) / s
    set V : ℝ := s * y
    set X : ℝ := e₁ * U - σ * e₂ * V
    set Y : ℝ := e₂ * U + σ * e₁ * V
    have hX : h₁₁ * ((m₁₁ : ℝ) * x + (m₁₂ : ℝ) * y) +
        h₁₂ * ((m₂₁ : ℝ) * x + (m₂₂ : ℝ) * y) = X := by
      calc h₁₁ * ((m₁₁ : ℝ) * x + (m₁₂ : ℝ) * y) + h₁₂ * ((m₂₁ : ℝ) * x + (m₂₂ : ℝ) * y)
          = (h₁₁ * m₁₁ + h₁₂ * m₂₁) * x + (h₁₁ * m₁₂ + h₁₂ * m₂₂) * y := by ring
        _ = (e₁ / s) * x + (u * e₁ / s - σ * s * e₂) * y := by rw [hw11, hw12]
        _ = e₁ * ((x + u * y) / s) - σ * e₂ * (s * y) := by ring
    have hY : h₂₁ * ((m₁₁ : ℝ) * x + (m₁₂ : ℝ) * y) +
        h₂₂ * ((m₂₁ : ℝ) * x + (m₂₂ : ℝ) * y) = Y := by
      calc h₂₁ * ((m₁₁ : ℝ) * x + (m₁₂ : ℝ) * y) + h₂₂ * ((m₂₁ : ℝ) * x + (m₂₂ : ℝ) * y)
          = (h₂₁ * m₁₁ + h₂₂ * m₂₁) * x + (h₂₁ * m₁₂ + h₂₂ * m₂₂) * y := by ring
        _ = (e₂ / s) * x + (u * e₂ / s + σ * s * e₁) * y := by rw [hw21, hw22]
        _ = e₂ * ((x + u * y) / s) + σ * e₁ * (s * y) := by ring
    have hgX : g₁₁ * X + g₁₂ * Y = (m₁₁ : ℝ) * x + (m₁₂ : ℝ) * y := by
      rw [← hX, ← hY]
      simp only [h₁₁, h₁₂, h₂₁, h₂₂]
      calc g₁₁ * (dg * g₂₂ * ((m₁₁ : ℝ) * x + (m₁₂ : ℝ) * y) +
              -dg * g₁₂ * ((m₂₁ : ℝ) * x + (m₂₂ : ℝ) * y)) +
            g₁₂ * (-dg * g₂₁ * ((m₁₁ : ℝ) * x + (m₁₂ : ℝ) * y) +
              dg * g₁₁ * ((m₂₁ : ℝ) * x + (m₂₂ : ℝ) * y))
          = dg * (g₁₁ * g₂₂ - g₁₂ * g₂₁) * ((m₁₁ : ℝ) * x + (m₁₂ : ℝ) * y) := by ring
        _ = dg ^ 2 * ((m₁₁ : ℝ) * x + (m₁₂ : ℝ) * y) := by ring
        _ = (m₁₁ : ℝ) * x + (m₁₂ : ℝ) * y := by rw [hdg2, one_mul]
    have hgY : g₂₁ * X + g₂₂ * Y = (m₂₁ : ℝ) * x + (m₂₂ : ℝ) * y := by
      rw [← hX, ← hY]
      simp only [h₁₁, h₁₂, h₂₁, h₂₂]
      calc g₂₁ * (dg * g₂₂ * ((m₁₁ : ℝ) * x + (m₁₂ : ℝ) * y) +
              -dg * g₁₂ * ((m₂₁ : ℝ) * x + (m₂₂ : ℝ) * y)) +
            g₂₂ * (-dg * g₂₁ * ((m₁₁ : ℝ) * x + (m₁₂ : ℝ) * y) +
              dg * g₁₁ * ((m₂₁ : ℝ) * x + (m₂₂ : ℝ) * y))
          = dg * (g₁₁ * g₂₂ - g₁₂ * g₂₁) * ((m₂₁ : ℝ) * x + (m₂₂ : ℝ) * y) := by ring
        _ = dg ^ 2 * ((m₂₁ : ℝ) * x + (m₂₂ : ℝ) * y) := by ring
        _ = (m₂₁ : ℝ) * x + (m₂₂ : ℝ) * y := by rw [hdg2, one_mul]
    rw [rqeval_qcomp c m₁₁ m₁₂ m₂₁ m₂₂ x y, ← hgX, ← hgY, hg X Y]
  intro i
  rw [ha_eq i]
  exact abs_skewCoeff_le hH hs hu (rotCoeff_l1_le he hσ hα hβ) i

end SilvermanElliptic
