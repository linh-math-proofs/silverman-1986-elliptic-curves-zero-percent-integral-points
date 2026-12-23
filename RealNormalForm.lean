module

public import Mathlib
public import Basic

/-! # RealNormalForm: `SL₂^±(ℝ)`-normal form `H (x³ y - I/(3H²) x y³ - J/(27H³) y⁴)` of a real
binary quartic with a real linear factor (Proposition 5.3(1), rotation–shear–scaling step) -/

@[expose] public section

namespace SilvermanElliptic

/-- Evaluation of a real binary quartic form. -/
def rqeval (b : Fin 5 → ℝ) (x y : ℝ) : ℝ :=
  b 0 * x ^ 4 + b 1 * x ^ 3 * y + b 2 * x ^ 2 * y ^ 2 + b 3 * x * y ^ 3 + b 4 * y ^ 4

/-! ## Real quartic invariants and elementary substitutions -/

private def rqI (b : Fin 5 → ℝ) : ℝ :=
  12 * b 0 * b 4 - 3 * b 1 * b 3 + b 2 ^ 2

private def rqJ (b : Fin 5 → ℝ) : ℝ :=
  72 * b 0 * b 2 * b 4 + 9 * b 1 * b 2 * b 3 - 27 * b 0 * b 3 ^ 2 - 27 * b 1 ^ 2 * b 4 -
    2 * b 2 ^ 3

private def rqD (b : Fin 5 → ℝ) : ℝ :=
  4 * rqI b ^ 3 - rqJ b ^ 2

/-- Shear `(x, y) ↦ (x + t y, y)` acting on the coefficients of a real binary quartic. -/
private def rshear (b : Fin 5 → ℝ) (t : ℝ) : Fin 5 → ℝ :=
  ![b 0,
    4 * b 0 * t + b 1,
    6 * b 0 * t ^ 2 + 3 * b 1 * t + b 2,
    4 * b 0 * t ^ 3 + 3 * b 1 * t ^ 2 + 2 * b 2 * t + b 3,
    b 0 * t ^ 4 + b 1 * t ^ 3 + b 2 * t ^ 2 + b 3 * t + b 4]

private lemma rqeval_rshear (b : Fin 5 → ℝ) (t x y : ℝ) :
    rqeval (rshear b t) x y = rqeval b (x + t * y) y := by
  simp only [rqeval, rshear, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma rqI_rshear (b : Fin 5 → ℝ) (t : ℝ) :
    rqI (rshear b t) = rqI b := by
  simp only [rqI, rshear, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma rqJ_rshear (b : Fin 5 → ℝ) (t : ℝ) :
    rqJ (rshear b t) = rqJ b := by
  simp only [rqJ, rshear, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Variable swap `(x, y) ↦ (y, x)` acting on the coefficients of a real binary quartic. -/
private def rswap (b : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![b 4, b 3, b 2, b 1, b 0]

private lemma rqeval_rswap (b : Fin 5 → ℝ) (x y : ℝ) :
    rqeval (rswap b) x y = rqeval b y x := by
  simp only [rqeval, rswap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma rqI_rswap (b : Fin 5 → ℝ) :
    rqI (rswap b) = rqI b := by
  simp only [rqI, rswap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma rqJ_rswap (b : Fin 5 → ℝ) :
    rqJ (rswap b) = rqJ b := by
  simp only [rqJ, rswap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Diagonal scaling `(x, y) ↦ (α x, β y)` acting on the coefficients of a real binary quartic. -/
private def rscale (b : Fin 5 → ℝ) (α β : ℝ) : Fin 5 → ℝ :=
  ![b 0 * α ^ 4, b 1 * α ^ 3 * β, b 2 * α ^ 2 * β ^ 2, b 3 * α * β ^ 3, b 4 * β ^ 4]

private lemma rqeval_rscale (b : Fin 5 → ℝ) (α β x y : ℝ) :
    rqeval (rscale b α β) x y = rqeval b (α * x) (β * y) := by
  simp only [rqeval, rscale, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma rqI_rscale (b : Fin 5 → ℝ) (α β : ℝ) :
    rqI (rscale b α β) = (α * β) ^ 4 * rqI b := by
  simp only [rqI, rscale, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma rqJ_rscale (b : Fin 5 → ℝ) (α β : ℝ) :
    rqJ (rscale b α β) = (α * β) ^ 6 * rqJ b := by
  simp only [rqJ, rscale, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- An integral quartic with `Δ ≠ 0` and a real root `θ` of `c(t, 1)` is, after a real substitution
of determinant `±1`, equal to `H · f₀` with `f₀ = x³ y - I/(3H²) x y³ - J/(27H³) y⁴`. -/
theorem real_normal_form (c : Fin 5 → ℤ) {H : ℝ} (hH : 0 < H) (hD : qD c ≠ 0) {θ : ℝ}
    (hθ : (c 0 : ℝ) * θ ^ 4 + c 1 * θ ^ 3 + c 2 * θ ^ 2 + c 3 * θ + c 4 = 0) :
    ∃ g₁₁ g₁₂ g₂₁ g₂₂ : ℝ, (g₁₁ * g₂₂ - g₁₂ * g₂₁ = 1 ∨ g₁₁ * g₂₂ - g₁₂ * g₂₁ = -1) ∧
      ∀ x y : ℝ, rqeval (fun i => (c i : ℝ)) (g₁₁ * x + g₁₂ * y) (g₂₁ * x + g₂₂ * y) =
        H * (x ^ 3 * y - (qI c : ℝ) / (3 * H ^ 2) * x * y ^ 3 - (qJ c : ℝ) / (27 * H ^ 3) * y ^ 4) := by
  let b : Fin 5 → ℝ := fun i => (c i : ℝ)
  have hIb : rqI b = (qI c : ℝ) := by simp [rqI, qI, b]
  have hJb : rqJ b = (qJ c : ℝ) := by simp [rqJ, qJ, b]
  have hDb : rqD b ≠ 0 := by
    have : rqD b = (qD c : ℝ) := by simp [rqD, qD, hIb, hJb]
    rw [this]
    exact_mod_cast hD
  -- Step 1: shear by θ and swap variables (det = -1) to move the root to ∞.
  let g1 : Fin 5 → ℝ := rswap (rshear b θ)
  have hI1 : rqI g1 = (qI c : ℝ) := by
    simp only [g1, rqI_rswap, rqI_rshear, hIb]
  have hJ1 : rqJ g1 = (qJ c : ℝ) := by
    simp only [g1, rqJ_rswap, rqJ_rshear, hJb]
  have hD1 : rqD g1 ≠ 0 := by
    simpa only [rqD, hI1, hJ1, hIb, hJb] using hDb
  have hg1_0 : g1 0 = 0 := by
    simp only [g1, rswap, rshear, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact hθ
  have hg1_1 : g1 1 ≠ 0 := by
    intro h0
    apply hD1
    simp only [rqD, rqI, rqJ, hg1_0, h0]
    ring
  -- Step 2: shear by u = -g1 2 / (3 * g1 1) (det = 1) to eliminate the x²y² term.
  let u : ℝ := -g1 2 / (3 * g1 1)
  let g2 : Fin 5 → ℝ := rshear g1 u
  have hI2 : rqI g2 = (qI c : ℝ) := by
    simp only [g2, rqI_rshear, hI1]
  have hJ2 : rqJ g2 = (qJ c : ℝ) := by
    simp only [g2, rqJ_rshear, hJ1]
  have hg2_0 : g2 0 = 0 := by
    simp only [g2, rshear, Matrix.cons_val_zero, hg1_0]
  have hg2_1 : g2 1 = g1 1 := by
    simp only [g2, rshear, Matrix.cons_val_one, Matrix.cons_val_zero, hg1_0]
    ring
  have hg2_2 : g2 2 = 0 := by
    simp only [g2, rshear, Matrix.cons_val, hg1_0, u]
    field_simp [hg1_1]
    ring
  -- Step 3: diagonal scaling (det = ε = ±1) to normalize the x³y coefficient to H.
  let ε : ℝ := if 0 < g1 1 then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by
    by_cases hpos : 0 < g1 1 <;> simp [ε, hpos]
  have hε_mul : ε * g1 1 = |g1 1| := by
    by_cases hpos : 0 < g1 1
    · simp [ε, hpos, abs_of_pos hpos]
    · have hneg : g1 1 < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hg1_1
      simp [ε, hpos, abs_of_neg hneg]
  let α : ℝ := Real.sqrt (H / |g1 1|)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hH (abs_pos.mpr hg1_1))
  have hα_sq : α ^ 2 = H / |g1 1| := Real.sq_sqrt (le_of_lt (div_pos hH (abs_pos.mpr hg1_1)))
  let β : ℝ := ε / α
  have hαβ : α * β = ε := by
    simp only [β]
    field_simp [hα_pos.ne']
  have hαβ_sq : (α * β) ^ 2 = 1 := by
    rw [hαβ]
    rcases hε with h | h <;> rw [h] <;> norm_num
  have hαβ_4 : (α * β) ^ 4 = 1 := by
    have : (α * β) ^ 4 = ((α * β) ^ 2) ^ 2 := by ring
    rw [this, hαβ_sq]; norm_num
  have hαβ_6 : (α * β) ^ 6 = 1 := by
    have : (α * β) ^ 6 = ((α * β) ^ 2) ^ 3 := by ring
    rw [this, hαβ_sq]; norm_num
  let g3 : Fin 5 → ℝ := rscale g2 α β
  have hg3_0 : g3 0 = 0 := by
    simp only [g3, rscale, Matrix.cons_val_zero, hg2_0, zero_mul]
  have hg3_1 : g3 1 = H := by
    simp only [g3, rscale, Matrix.cons_val_one, Matrix.cons_val_zero, hg2_1]
    have h1 : g1 1 * α ^ 3 * β = (α * β) * g1 1 * α ^ 2 := by ring
    rw [h1, hαβ, hε_mul, hα_sq]
    field_simp [abs_ne_zero.mpr hg1_1]
  have hg3_2 : g3 2 = 0 := by
    simp only [g3, rscale, Matrix.cons_val, hg2_2, zero_mul]
  have hI3 : rqI g3 = (qI c : ℝ) := by
    simp only [g3, rqI_rscale, hαβ_4, one_mul, hI2]
  have hJ3 : rqJ g3 = (qJ c : ℝ) := by
    simp only [g3, rqJ_rscale, hαβ_6, one_mul, hJ2]
  have hg3_3 : g3 3 = -(qI c : ℝ) / (3 * H) := by
    have hIeq : -3 * H * g3 3 = (qI c : ℝ) := by
      rw [← hI3]
      simp only [rqI, hg3_0, hg3_1, hg3_2]
      ring
    have hHne : H ≠ 0 := hH.ne'
    field_simp [hHne]
    linarith [hIeq]
  have hg3_4 : g3 4 = -(qJ c : ℝ) / (27 * H ^ 2) := by
    have hJeq : -27 * H ^ 2 * g3 4 = (qJ c : ℝ) := by
      rw [← hJ3]
      simp only [rqJ, hg3_0, hg3_1, hg3_2]
      ring
    have hHne : H ≠ 0 := hH.ne'
    field_simp [hHne]
    linarith [hJeq]
  refine ⟨θ * α, (θ * u + 1) * β, α, u * β, ?_, ?_⟩
  · have hdet : θ * α * (u * β) - (θ * u + 1) * β * α = -ε := by
      calc θ * α * (u * β) - (θ * u + 1) * β * α = -(α * β) := by ring
        _ = -ε := by rw [hαβ]
    rw [hdet]
    rcases hε with h | h <;> rw [h] <;> simp
  · intro x y
    have hcomp : rqeval g3 x y =
        rqeval b (θ * α * x + (θ * u + 1) * β * y) (α * x + u * β * y) := by
      rw [show g3 = rscale g2 α β from rfl, rqeval_rscale,
        show g2 = rshear g1 u from rfl, rqeval_rshear,
        show g1 = rswap (rshear b θ) from rfl, rqeval_rswap, rqeval_rshear]
      congr 1 <;> ring
    have heq : rqeval g3 x y =
        H * (x ^ 3 * y - (qI c : ℝ) / (3 * H ^ 2) * x * y ^ 3 - (qJ c : ℝ) / (27 * H ^ 3) * y ^ 4) := by
      rw [rqeval, hg3_0, hg3_1, hg3_2, hg3_3, hg3_4]
      have hHne : H ≠ 0 := hH.ne'
      field_simp [hHne]
      ring
    exact hcomp.symm.trans heq

end SilvermanElliptic
