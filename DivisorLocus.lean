module

public import Mathlib
public import Basic
public import DivisorBound

/-! # DivisorLocus: the divisor locus `𝒟(X)` has `O(X^{3/4})` elements (Proposition 5.1(1)) -/

@[expose] public section

namespace SilvermanElliptic

/-- A curve `(A, B) ∈ 𝒟(X)` has `A ≠ 0` since `A = 0` and `u ≠ 0` force `B = 0`, contradicting
nonsingularity `4A³ + 27B² ≠ 0`. -/
private lemma fst_ne_zero_of_mem_divisorCurves {X : ℝ} {p : ℤ × ℤ}
    (hp : p ∈ divisorCurves X) : p.1 ≠ 0 := by
  rcases hp with ⟨⟨hns, _, _⟩, u, hu, heq⟩
  intro hA
  rw [hA] at heq hns
  simp only [mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), zero_add] at heq
  have hB : p.2 = 0 := by
    have hmul : (9 * u) * p.2 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hu)
  simp [hB] at hns

/-- `#𝒟(X) = O(X^{3/4})` (indeed `O(X^{1/3} (log X)²)`): `(A, u)` with `u ∣ A²` determines `B`. -/
theorem divisorCurves_count :
    ∃ C X₀ : ℝ, ∀ X ≥ X₀, ((divisorCurves X).ncard : ℝ) ≤ C * X ^ ((3 : ℝ) / 4) := by
  classical
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨6 * Cd, 1, fun X hX => ?_⟩
  let N : ℕ := ⌊X ^ ((1 : ℝ) / 3)⌋₊
  -- Target finite set encoding `(A, |u|, sign(u))` with `|A| ≤ N` and `|u| ∣ A²`.
  let T : Finset (ℤ × ℕ × Bool) :=
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).biUnion fun A =>
      ((A ^ 2).natAbs.divisors ×ˢ (Finset.univ : Finset Bool)).image fun p => (A, p.1, p.2)
  -- For each `p ∈ 𝒟(X)`, choose a nonzero `u` witnessing `3 A u² + 9 B u = A²`.
  let witness : ℤ × ℤ → ℤ := fun p =>
    if h : ∃ u : ℤ, u ≠ 0 ∧ 3 * p.1 * u ^ 2 + 9 * p.2 * u = p.1 ^ 2 then h.choose else 1
  let φ : ℤ × ℤ → ℤ × ℕ × Bool := fun p => (p.1, (witness p).natAbs, decide (0 ≤ witness p))
  have hmaps : Set.MapsTo φ (divisorCurves X) (T : Set (ℤ × ℕ × Bool)) := by
    intro p hp
    have hA : p.1 ≠ 0 := fst_ne_zero_of_mem_divisorCurves hp
    have hle : |(p.1 : ℝ)| ≤ X ^ ((1 : ℝ) / 3) := hp.1.2.1
    have hN : p.1.natAbs ≤ N := Nat.le_floor (by simpa [Nat.cast_natAbs, Int.cast_abs] using hle)
    have hA_mem : p.1 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc]
      have h1 : -(p.1.natAbs : ℤ) ≤ p.1 := neg_le_of_abs_le (by rw [← Int.natCast_natAbs])
      have h2 : p.1 ≤ (p.1.natAbs : ℤ) := le_of_abs_le (by rw [← Int.natCast_natAbs])
      omega
    have hex : ∃ u : ℤ, u ≠ 0 ∧ 3 * p.1 * u ^ 2 + 9 * p.2 * u = p.1 ^ 2 := hp.2
    have hw_spec : witness p ≠ 0 ∧ 3 * p.1 * (witness p) ^ 2 + 9 * p.2 * witness p = p.1 ^ 2 := by
      simpa [witness, dite_eq_left hex] using hex.choose_spec
    have hdvd : (witness p).natAbs ∣ (p.1 ^ 2).natAbs := by
      apply Int.natAbs_dvd_natAbs.mpr
      refine ⟨3 * p.1 * witness p + 9 * p.2, ?_⟩
      linarith [hw_spec.2]
    have hA2_ne : (p.1 ^ 2).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (pow_ne_zero 2 hA)
    simp only [Finset.mem_coe, T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, and_true, Nat.mem_divisors, φ]
    exact ⟨p.1, hA_mem, ((witness p).natAbs, decide (0 ≤ witness p)), ⟨hdvd, hA2_ne⟩, rfl⟩
  have hinj : Set.InjOn φ (divisorCurves X) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hA_eq : p₁.1 = p₂.1 := congrArg (fun t => t.1) heq
    have hnat_eq : (witness p₁).natAbs = (witness p₂).natAbs :=
      congrArg (fun t => t.2.1) heq
    have hsign_eq : decide (0 ≤ witness p₁) = decide (0 ≤ witness p₂) :=
      congrArg (fun t => t.2.2) heq
    have hw₁ : witness p₁ ≠ 0 ∧ 3 * p₁.1 * (witness p₁) ^ 2 + 9 * p₁.2 * witness p₁ = p₁.1 ^ 2 := by
      simpa [witness, dite_eq_left hp₁.2] using hp₁.2.choose_spec
    have hw₂ : witness p₂ ≠ 0 ∧ 3 * p₂.1 * (witness p₂) ^ 2 + 9 * p₂.2 * witness p₂ = p₂.1 ^ 2 := by
      simpa [witness, dite_eq_left hp₂.2] using hp₂.2.choose_spec
    have hw_eq : witness p₁ = witness p₂ := by
      have hpos : (0 ≤ witness p₁) ↔ (0 ≤ witness p₂) := by
        simpa using congrArg (· = true) hsign_eq
      rcases Int.natAbs_eq_natAbs_iff.mp hnat_eq with h | h
      · exact h
      · omega
    have hB_eq : p₁.2 = p₂.2 := by
      have hmul : (9 * witness p₂) * (p₁.2 - p₂.2) = 0 := by
        rw [hA_eq, hw_eq] at hw₁
        linarith [hw₁.2, hw₂.2]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hw₂.1))
    exact Prod.ext hA_eq hB_eq
  have hncard_le : (divisorCurves X).ncard ≤ T.card := by
    simpa [Set.ncard_coe_finset] using
      Set.ncard_le_ncard_of_injOn φ hmaps hinj (Finset.finite_toSet T)
  have hT_card : (T.card : ℝ) ≤
      ∑ A ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), 2 * ((A ^ 2).natAbs.divisors.card : ℝ) := by
    have hnat : T.card ≤
        ∑ A ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), 2 * (A ^ 2).natAbs.divisors.card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun A _ => ?_)
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
    exact_mod_cast hnat
  have hX_pos : (0 : ℝ) < X := by linarith
  have hterm : ∀ A ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      2 * ((A ^ 2).natAbs.divisors.card : ℝ) ≤ 2 * Cd * X ^ ((1 : ℝ) / 12) := by
    intro A hA
    rw [Finset.mem_Icc] at hA
    have hA_le_N : |(A : ℝ)| ≤ (N : ℝ) := by
      rw [abs_le]
      exact ⟨by exact_mod_cast hA.1, by exact_mod_cast hA.2⟩
    have hN_le : (N : ℝ) ≤ X ^ ((1 : ℝ) / 3) :=
      Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
    have hA_le : |(A : ℝ)| ≤ X ^ ((1 : ℝ) / 3) := hA_le_N.trans hN_le
    have hsq : ((A ^ 2).natAbs : ℝ) ≤ X ^ ((2 : ℝ) / 3) := by
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_pow, abs_pow]
      calc |(A : ℝ)| ^ 2
          ≤ (X ^ ((1 : ℝ) / 3)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hA_le 2
        _ = X ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
            norm_num
    have hpow : ((A ^ 2).natAbs : ℝ) ^ ((1 : ℝ) / 8) ≤ X ^ ((1 : ℝ) / 12) := by
      calc ((A ^ 2).natAbs : ℝ) ^ ((1 : ℝ) / 8)
          ≤ (X ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 8) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hsq (by norm_num)
        _ = X ^ ((1 : ℝ) / 12) := by
            rw [← Real.rpow_mul hX_pos.le]
            norm_num
    calc 2 * ((A ^ 2).natAbs.divisors.card : ℝ)
        ≤ 2 * (Cd * ((A ^ 2).natAbs : ℝ) ^ ((1 : ℝ) / 8)) := by
          gcongr
          exact hdiv (A ^ 2).natAbs
      _ ≤ 2 * (Cd * X ^ ((1 : ℝ) / 12)) := by gcongr
      _ = 2 * Cd * X ^ ((1 : ℝ) / 12) := by ring
  have hIcc_card : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) ≤ 3 * X ^ ((1 : ℝ) / 3) := by
    have hcard_eq : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
      rw [Int.card_Icc]
      omega
    have hN_le : (N : ℝ) ≤ X ^ ((1 : ℝ) / 3) :=
      Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
    have hone_le : (1 : ℝ) ≤ X ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow hX (by norm_num)
    rw [hcard_eq]
    push_cast
    linarith
  calc ((divisorCurves X).ncard : ℝ)
      ≤ (T.card : ℝ) := by exact_mod_cast hncard_le
    _ ≤ ∑ A ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), 2 * ((A ^ 2).natAbs.divisors.card : ℝ) := hT_card
    _ ≤ ∑ _A ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (2 * Cd * X ^ ((1 : ℝ) / 12)) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) * (2 * Cd * X ^ ((1 : ℝ) / 12)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * X ^ ((1 : ℝ) / 3)) * (2 * Cd * X ^ ((1 : ℝ) / 12)) := by
        gcongr
    _ = 6 * Cd * X ^ ((5 : ℝ) / 12) := by
        calc (3 * X ^ ((1 : ℝ) / 3)) * (2 * Cd * X ^ ((1 : ℝ) / 12))
            = 6 * Cd * (X ^ ((1 : ℝ) / 3) * X ^ ((1 : ℝ) / 12)) := by ring
          _ = 6 * Cd * X ^ ((1 : ℝ) / 3 + (1 : ℝ) / 12) := by rw [← Real.rpow_add hX_pos]
          _ = 6 * Cd * X ^ ((5 : ℝ) / 12) := by norm_num
    _ ≤ 6 * Cd * X ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by norm_num)) (by positivity)

end SilvermanElliptic
