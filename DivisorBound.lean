module

public import Mathlib

/-! # DivisorBound: the divisor bound `τ(m) ≤ C_ε m^ε` (Lemma 1.1(3), (1.11)) -/

@[expose] public section

namespace SilvermanElliptic

/-- Bound a single prime-power factor in the divisor-count product, with a uniform correction
constant only below the cutoff `P`. -/
private lemma prime_factor_divisor_count_le {ε : ℝ} (hε : 0 < ε) {P : ℕ}
    (hP : ∀ p : ℕ, P ≤ p → 2 ≤ (p : ℝ) ^ ε) {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (n.factorization p + 1 : ℝ) ≤
      (if p < P then 2 ^ ε / (2 ^ ε - 1) else 1) *
        ((p : ℝ) ^ ε) ^ n.factorization p := by
  let b : ℝ := 2 ^ ε
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hε
  split_ifs with h
  · have he := one_add_mul_le_pow (a := b - 1) (by linarith : -2 ≤ b - 1)
      (n.factorization p)
    rw [add_sub_cancel] at he
    have hpow : 1 ≤ b ^ n.factorization p := one_le_pow₀ hb.le
    have hmul : (n.factorization p + 1 : ℝ) * (b - 1) ≤ b * b ^ n.factorization p := by
      nlinarith
    calc
      (n.factorization p + 1 : ℝ) ≤ b / (b - 1) * b ^ n.factorization p := by
        simpa only [div_mul_eq_mul_div] using (le_div_iff₀ (sub_pos.mpr hb)).mpr hmul
      _ ≤ b / (b - 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
        gcongr
        exact Real.rpow_le_rpow (by norm_num)
          (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le) hε.le
  · rw [one_mul]
    have htwo := hP p (by omega)
    have he : n.factorization p + 1 ≤ 2 ^ n.factorization p := Nat.lt_two_pow_self
    exact (by exact_mod_cast he : (n.factorization p + 1 : ℝ) ≤
      (2 : ℝ) ^ n.factorization p).trans (pow_le_pow_left₀ (by norm_num) htwo _)

/-- For every `ε > 0` there is `C > 0` with `τ(m) ≤ C m^ε` for all `m ∈ ℕ`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ ε := by
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (2 : ℝ)))
  let A : ℝ := 2 ^ ε / (2 ^ ε - 1)
  have hb : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hA : 1 ≤ A := (le_div_iff₀ (sub_pos.mpr hb)).mpr (by linarith)
  refine ⟨A ^ P, by positivity, fun m ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Real.zero_rpow hε.ne']
  have hprod : (∏ p ∈ m.primeFactors, (if p < P then A else 1)) ≤ A ^ P := by
    rw [← Finset.prod_filter]
    simpa using Finset.prod_le_prod_of_subset_of_one_le₀
      (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      (fun _ _ ↦ hA.trans' zero_le_one) (fun _ _ _ ↦ hA)
  have hfactor : (∏ p ∈ m.primeFactors, ((p : ℝ) ^ ε) ^ m.factorization p) =
      (m : ℝ) ^ ε := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm ε,
      Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    rw [Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
    norm_cast
    rw [← Nat.prod_primeFactors_pow_factorization hm]
  calc
    (m.divisors.card : ℝ) = ∏ p ∈ m.primeFactors, (m.factorization p + 1 : ℝ) := by
      rw [Nat.card_divisors hm, Nat.cast_prod]
      simp only [Nat.cast_add, Nat.cast_one]
    _ ≤ ∏ p ∈ m.primeFactors,
        (if p < P then A else 1) * ((p : ℝ) ^ ε) ^ m.factorization p :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        (fun _ hp ↦ prime_factor_divisor_count_le hε hP hp)
    _ = (∏ p ∈ m.primeFactors, (if p < P then A else 1)) * (m : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hfactor]
    _ ≤ A ^ P * (m : ℝ) ^ ε := mul_le_mul_of_nonneg_right hprod (by positivity)

end SilvermanElliptic
