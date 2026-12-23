module

public import Mathlib
public import Basic
public import SharpMordellDefs
public import ProjLineHeight

/-! # HeightCap: the `LineHeightWith` height cap of Proposition 5.3(2)

Establishes the skewed effective height bound for solutions to an integral binary quartic
Thue equation `F(x₁, x₂) = 1` with `a₀ ≠ 0` and `qD a ≠ 0`, using Blaschke–Landau's inequality,
Cramér's lower bound on pairwise root differences, the product formula, and
`SharpMordell.SharpMordellLineHeight` applied at `n = 4`, `F = ℚ`, `s = 49`.

## Main Results
- `height_cap`: Proposition 5.3(2) — `skewSize σ x₁ x₂ ≤ C * B * |qD a|^{7/24 + 1/100}`.

## Helper Structure (ported and specialized to `K = ℚ`, `n = 4`, `h = 1`)
1. Blaschke–Landau inequality (`landau_inequality`).
2. Cramér–Mahler lower bound (`cramer_mahler_lower_bound`).
3. Discriminant identities (`discr_map_of_injective`, `discr_eq_prod_sub`, `qD_eq_27_mul_discr`).
4. Homogenization (`homogEval*`), splitting-field roots (`formToPolyQ_splitting_roots`).
5. Bad primes (`exists_bad_primes_finset`) and good étale reduction (`quartic_good_reduction`).
6. Skewed height cap assembly (`height_cap`).
-/

@[expose] public section

open NumberField Filter Topology Polynomial
open scoped NumberField Polynomial

namespace SilvermanElliptic

noncomputable section

/-! ## Section 1: Landau's Inequality (`|a| ∏ max 1 |αᵢ| ≤ ‖P‖₂`) -/

private lemma blaschke_term_identity (a b z : ℂ) :
    ‖a - z * b‖ ^ 2 - ‖b - starRingEnd ℂ z * a‖ ^ 2 =
      (‖z‖ ^ 2 - 1) * (‖b‖ ^ 2 - ‖a‖ ^ 2) := by
  have h1 : ‖a - z * b‖ ^ 2 = Complex.normSq (a - z * b) := (Complex.normSq_eq_norm_sq _).symm
  have h2 : ‖b - starRingEnd ℂ z * a‖ ^ 2 = Complex.normSq (b - starRingEnd ℂ z * a) :=
    (Complex.normSq_eq_norm_sq _).symm
  have h3 : ‖a‖ ^ 2 = Complex.normSq a := (Complex.normSq_eq_norm_sq _).symm
  have h4 : ‖b‖ ^ 2 = Complex.normSq b := (Complex.normSq_eq_norm_sq _).symm
  have h5 : ‖z‖ ^ 2 = Complex.normSq z := (Complex.normSq_eq_norm_sq _).symm
  rw [h1, h2, h3, h4, h5]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma l2_norm_blaschke (g : ℂ[X]) (z : ℂ) (N : ℕ) (hg : g.natDegree < N) :
    ∑ k ∈ Finset.range (N + 1), ‖((Polynomial.X - Polynomial.C z) * g).coeff k‖ ^ 2 =
      ∑ k ∈ Finset.range (N + 1),
        ‖((1 - Polynomial.C (starRingEnd ℂ z) * Polynomial.X) * g).coeff k‖ ^ 2 := by
  have hdiff : ∑ k ∈ Finset.range (N + 1),
      (‖((Polynomial.X - Polynomial.C z) * g).coeff k‖ ^ 2 -
       ‖((1 - Polynomial.C (starRingEnd ℂ z) * Polynomial.X) * g).coeff k‖ ^ 2) = 0 := by
    let a : ℕ → ℂ := fun k => if k = 0 then 0 else g.coeff (k - 1)
    have hcoeff1 : ∀ k, ((Polynomial.X - Polynomial.C z) * g).coeff k = a k - z * g.coeff k := by
      intro k
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp [a, Polynomial.coeff_X_mul_zero]
      | succ k => simp [a, Polynomial.coeff_X_mul]
    have hcoeff2 : ∀ k, ((1 - Polynomial.C (starRingEnd ℂ z) * Polynomial.X) * g).coeff k =
        g.coeff k - starRingEnd ℂ z * a k := by
      intro k
      rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp [a, Polynomial.coeff_X_mul_zero]
      | succ k => simp [a, Polynomial.coeff_X_mul]
    have hterm : ∀ k,
        ‖((Polynomial.X - Polynomial.C z) * g).coeff k‖ ^ 2 -
        ‖((1 - Polynomial.C (starRingEnd ℂ z) * Polynomial.X) * g).coeff k‖ ^ 2 =
          (‖z‖ ^ 2 - 1) * (‖g.coeff k‖ ^ 2 - ‖a k‖ ^ 2) := by
      intro k; rw [hcoeff1, hcoeff2]; exact blaschke_term_identity (a k) (g.coeff k) z
    simp_rw [hterm, ← Finset.mul_sum]
    have htel : ∀ M : ℕ,
        ∑ k ∈ Finset.range (M + 1), (‖g.coeff k‖ ^ 2 - ‖a k‖ ^ 2) = ‖g.coeff M‖ ^ 2 := by
      intro M
      induction M with
      | zero => simp [a]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have ha_succ : a (m + 1) = g.coeff m := by
          dsimp only [a]; rw [if_neg (Nat.add_one_ne_zero m), Nat.add_sub_cancel]
        rw [ha_succ]
        ring
    rw [htel N, Polynomial.coeff_eq_zero_of_natDegree_lt hg, norm_zero, zero_pow two_ne_zero,
      mul_zero]
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff
  exact hdiff

/-- Landau's inequality: for `P = C a * ∏ i : Fin n, (X - C (α i)) ∈ ℂ[X]`,
`‖a‖ * ∏ i, max 1 ‖α i‖ ≤ √(∑_{k=0}^n ‖P.coeff k‖²)`. -/
private lemma landau_inequality {n : ℕ} (a : ℂ) (α : Fin n → ℂ) :
    let P : ℂ[X] := Polynomial.C a * ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))
    ‖a‖ * ∏ i : Fin n, max 1 ‖α i‖ ≤
      Real.sqrt (∑ k ∈ Finset.range (n + 1), ‖P.coeff k‖ ^ 2) := by
  intro P
  let q : Fin n → ℂ[X] := fun i =>
    if ‖α i‖ ≤ 1 then Polynomial.X - Polynomial.C (α i)
    else 1 - Polynomial.C (starRingEnd ℂ (α i)) * Polynomial.X
  have hL2_eq : ∀ s : Finset (Fin n),
      let Ps : ℂ[X] := Polynomial.C a *
        (∏ i ∈ s, q i) * (∏ i ∈ Finset.univ \ s, (Polynomial.X - Polynomial.C (α i)))
      ∑ k ∈ Finset.range (n + 1), ‖Ps.coeff k‖ ^ 2 =
        ∑ k ∈ Finset.range (n + 1), ‖P.coeff k‖ ^ 2 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      dsimp only [P]
      simp only [Finset.prod_empty, mul_one, Finset.sdiff_empty]
    | @insert i₀ s hi₀ ih =>
      dsimp only
      let g : ℂ[X] := Polynomial.C a * (∏ i ∈ s, q i) *
        (∏ i ∈ (Finset.univ \ s).erase i₀, (Polynomial.X - Polynomial.C (α i)))
      have hdeg_q : ∀ i : Fin n, (q i).natDegree ≤ 1 := by
        intro i; dsimp only [q]
        split_ifs
        · exact Polynomial.natDegree_X_sub_C_le _
        · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have hdeg_g : g.natDegree < n := by
        have h1 : g.natDegree ≤ (Polynomial.C a).natDegree + (∏ i ∈ s, q i).natDegree +
            (∏ i ∈ (Finset.univ \ s).erase i₀, (Polynomial.X - Polynomial.C (α i))).natDegree :=
          (Polynomial.natDegree_mul_le).trans (Nat.add_le_add_right Polynomial.natDegree_mul_le _)
        have h2 : (∏ i ∈ s, q i).natDegree ≤ s.card := by
          calc
            (∏ i ∈ s, q i).natDegree ≤ ∑ i ∈ s, (q i).natDegree := Polynomial.natDegree_prod_le _ _
            _ ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i _ => hdeg_q i
            _ = s.card := by simp
        have h3 : (∏ i ∈ (Finset.univ \ s).erase i₀, (Polynomial.X - Polynomial.C (α i))).natDegree ≤
            ((Finset.univ \ s).erase i₀).card := by
          calc
            _ ≤ ∑ i ∈ (Finset.univ \ s).erase i₀, (Polynomial.X - Polynomial.C (α i)).natDegree :=
              Polynomial.natDegree_prod_le _ _
            _ ≤ ∑ _i ∈ (Finset.univ \ s).erase i₀, 1 :=
              Finset.sum_le_sum (f := fun i => (Polynomial.X - Polynomial.C (α i)).natDegree)
                fun i _ => Polynomial.natDegree_X_sub_C_le (α i)
            _ = ((Finset.univ \ s).erase i₀).card := by simp
        have hmem_sdiff : i₀ ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₀⟩
        have hcard_eq : s.card + ((Finset.univ \ s).erase i₀).card + 1 = n := by
          have h1' := Finset.card_erase_add_one hmem_sdiff
          have h2' := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
          rw [Finset.card_univ, Fintype.card_fin] at h2'
          omega
        simp only [Polynomial.natDegree_C, zero_add] at h1
        omega
      have hsdiff_eq : Finset.univ \ insert i₀ s = (Finset.univ \ s).erase i₀ := by
        ext j; simp [and_comm]
      have hP_ins : Polynomial.C a * (∏ i ∈ insert i₀ s, q i) *
          (∏ i ∈ Finset.univ \ insert i₀ s, (Polynomial.X - Polynomial.C (α i))) = q i₀ * g := by
        rw [Finset.prod_insert hi₀, hsdiff_eq]; dsimp only [g]; ring
      have hP_old : Polynomial.C a * (∏ i ∈ s, q i) *
          (∏ i ∈ Finset.univ \ s, (Polynomial.X - Polynomial.C (α i))) =
          (Polynomial.X - Polynomial.C (α i₀)) * g := by
        have hmem_sdiff : i₀ ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₀⟩
        rw [← Finset.mul_prod_erase _ _ hmem_sdiff]; dsimp only [g]; ring
      rw [hP_ins, ← ih, hP_old]
      dsimp only [q]
      split_ifs
      · rfl
      · exact (l2_norm_blaschke g (α i₀) n hdeg_g).symm
  let Q : ℂ[X] := Polynomial.C a * ∏ i : Fin n, q i
  have hQ_L2 : ∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ ^ 2 =
      ∑ k ∈ Finset.range (n + 1), ‖P.coeff k‖ ^ 2 := by
    have h := hL2_eq Finset.univ
    simpa [Q] using h
  have hcoeff_prod : ∀ (s : Finset (Fin n)),
      (∏ i ∈ s, q i).natDegree ≤ s.card ∧
      (∏ i ∈ s, q i).coeff s.card =
        ∏ i ∈ s, (if ‖α i‖ ≤ 1 then (1 : ℂ) else -starRingEnd ℂ (α i)) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert i₀ s hi₀ ih =>
      rw [Finset.prod_insert hi₀, Finset.card_insert_of_notMem hi₀, Finset.prod_insert hi₀]
      have hq1 : (q i₀).natDegree ≤ 1 := by
        dsimp only [q]; split_ifs
        · exact Polynomial.natDegree_X_sub_C_le _
        · exact (Polynomial.natDegree_sub_le _ _).trans
            (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      have hq_c1 : (q i₀).coeff 1 = if ‖α i₀‖ ≤ 1 then (1 : ℂ) else -starRingEnd ℂ (α i₀) := by
        dsimp only [q]; split_ifs
        · simp
        · simp [Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      refine ⟨(Polynomial.natDegree_mul_le).trans (by omega), ?_⟩
      rw [add_comm s.card 1, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (f := fun i k => (q i₀).coeff i * (∏ x ∈ s, q x).coeff k)]
      rw [Finset.sum_eq_single 1]
      · simp [hq_c1, ih.2]
      · intro k hk hne
        have hk_le : k ≤ 1 + s.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hk1 : 1 < k
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq1 hk1), zero_mul]
        · have hk0 : k = 0 := by omega
          subst hk0
          rw [Nat.sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih.1 (by omega)),
            mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hQ_cn : ‖Q.coeff n‖ = ‖a‖ * ∏ i : Fin n, max 1 ‖α i‖ := by
    have hcp := (hcoeff_prod Finset.univ).2
    rw [Finset.card_univ, Fintype.card_fin] at hcp
    dsimp only [Q]
    rw [Polynomial.coeff_C_mul, hcp, norm_mul, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with hle
    · simp [max_eq_left hle]
    · push Not at hle
      simp [max_eq_right (le_of_lt hle)]
  rw [← hQ_cn, ← hQ_L2]
  have hle : ‖Q.coeff n‖ ^ 2 ≤ ∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖Q.coeff k‖)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
  rw [← Real.sqrt_sq (norm_nonneg (Q.coeff n))]
  exact Real.sqrt_le_sqrt hle

/-! ## Section 2: Cramér–Mahler Lower Bound -/

/-- Cramér–Mahler lower bound on the maximum pairwise projective distance between roots. -/
private lemma cramer_mahler_lower_bound {n : ℕ} (hn : 3 ≤ n) (a : ℂ) (ha : a ≠ 0)
    (α : Fin n → ℂ)
    (x₀ y₀ : ℂ) (hL_ne : ∀ i : Fin n, x₀ - α i * y₀ ≠ 0)
    (M : ℝ) (hM_ge : ∀ i j : Fin n, i ≠ j →
      ‖α i - α j‖ / (‖x₀ - α i * y₀‖ * ‖x₀ - α j * y₀‖) ≤ M) :
    let c : ℝ := ‖a‖ * ∏ i : Fin n, Real.sqrt (1 + ‖α i‖ ^ 2)
    let h_abs : ℝ := ‖a‖ * ∏ i : Fin n, ‖x₀ - α i * y₀‖
    let disc_abs : ℝ := ‖a‖ ^ (2 * n - 2) * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖α i - α j‖
    let Y : ℝ := max ‖x₀‖ ‖y₀‖
    disc_abs ^ ((1 : ℝ) / 2) / (c ^ (n - 2) * h_abs) * (Y / 2) ^ (n - 2) ≤ M := by
  intro c h_abs disc_abs Y
  have hn_pos : 0 < n := by omega
  haveI : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let s : Fin n → ℝ := fun i => Real.sqrt (1 + ‖α i‖ ^ 2)
  have hs_pos : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (by positivity)
  have hs_ge1 : ∀ i, 1 ≤ s i := fun i => by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖α i‖])
  have hs_ge_norm : ∀ i, ‖α i‖ ≤ s i := fun i => by
    rw [← Real.sqrt_sq (norm_nonneg (α i))]
    exact Real.sqrt_le_sqrt (by linarith)
  let r : Fin n → ℝ := fun i => ‖x₀ - α i * y₀‖ / s i
  have hr_pos : ∀ i, 0 < r i := fun i => div_pos (norm_pos_iff.mpr (hL_ne i)) (hs_pos i)
  let d_ij : Fin n → Fin n → ℝ := fun i j => ‖α i - α j‖ / (s i * s j)
  have hd_nn : ∀ i j, 0 ≤ d_ij i j := fun i j => by positivity
  have hd_symm : ∀ i j, d_ij i j = d_ij j i := fun i j => by
    dsimp only [d_ij]; rw [norm_sub_rev, mul_comm (s i)]
  have hd_le1 : ∀ i j, d_ij i j ≤ 1 := fun i j => by
    dsimp only [d_ij]
    rw [div_le_one (mul_pos (hs_pos i) (hs_pos j))]
    have hsq : ‖α i - α j‖ ^ 2 ≤ (s i * s j) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have htri : ‖α i - α j‖ ≤ ‖α i‖ + ‖α j‖ := norm_sub_le _ _
      have h1 : ‖α i - α j‖ ^ 2 ≤ (‖α i‖ + ‖α j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (‖α i‖ + ‖α j‖) ^ 2 ≤ (1 + ‖α i‖ ^ 2) * (1 + ‖α j‖ ^ 2) := by
        nlinarith [sq_nonneg (‖α i‖ * ‖α j‖ - 1)]
      exact h1.trans h2
    exact le_of_sq_le_sq hsq (by positivity)
  have hc_pos : 0 < c := mul_pos (norm_pos_iff.mpr ha) (Finset.prod_pos fun i _ => hs_pos i)
  have hh_pos : 0 < h_abs :=
    mul_pos (norm_pos_iff.mpr ha) (Finset.prod_pos fun i _ => norm_pos_iff.mpr (hL_ne i))
  have hc_prod_r : c * ∏ i : Fin n, r i = h_abs := by
    dsimp only [c, r, h_abs]
    rw [Finset.prod_div_distrib, mul_assoc,
      mul_div_cancel₀ _ (ne_of_gt (Finset.prod_pos fun i _ => hs_pos i))]
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  have hcramer : ∀ j ∈ Finset.univ.erase i₀, d_ij i₀ j * (Y / 2) ≤ r j := by
    intro j _
    have hle_r : r i₀ ≤ r j := hi₀_min j (Finset.mem_univ j)
    have h_x : d_ij i₀ j * ‖x₀‖ ≤ r i₀ + r j := by
      have hid : (α j - α i₀) * x₀ = α j * (x₀ - α i₀ * y₀) - α i₀ * (x₀ - α j * y₀) := by ring
      have h1 : ‖α i₀ - α j‖ * ‖x₀‖ ≤
          ‖α j‖ * ‖x₀ - α i₀ * y₀‖ + ‖α i₀‖ * ‖x₀ - α j * y₀‖ := by
        rw [norm_sub_rev, ← norm_mul, hid]
        exact (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
      have h2 : ‖α j‖ * ‖x₀ - α i₀ * y₀‖ + ‖α i₀‖ * ‖x₀ - α j * y₀‖ ≤
          s j * ‖x₀ - α i₀ * y₀‖ + s i₀ * ‖x₀ - α j * y₀‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (hs_ge_norm j) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hs_ge_norm i₀) (norm_nonneg _))
      have hdiv := div_le_div_of_nonneg_right (h1.trans h2)
        (le_of_lt (mul_pos (hs_pos i₀) (hs_pos j)))
      have hL : ‖α i₀ - α j‖ * ‖x₀‖ / (s i₀ * s j) = d_ij i₀ j * ‖x₀‖ := by
        dsimp only [d_ij]; ring
      have hR : (s j * ‖x₀ - α i₀ * y₀‖ + s i₀ * ‖x₀ - α j * y₀‖) / (s i₀ * s j) = r i₀ + r j := by
        dsimp only [r]; field_simp [ne_of_gt (hs_pos i₀), ne_of_gt (hs_pos j)]
      rwa [hL, hR] at hdiv
    have h_y : d_ij i₀ j * ‖y₀‖ ≤ r i₀ + r j := by
      have hid : (α j - α i₀) * y₀ = (x₀ - α i₀ * y₀) - (x₀ - α j * y₀) := by ring
      have h1 : ‖α i₀ - α j‖ * ‖y₀‖ ≤ ‖x₀ - α i₀ * y₀‖ + ‖x₀ - α j * y₀‖ := by
        rw [norm_sub_rev, ← norm_mul, hid]; exact norm_sub_le _ _
      have h2 : ‖x₀ - α i₀ * y₀‖ + ‖x₀ - α j * y₀‖ ≤
          s j * ‖x₀ - α i₀ * y₀‖ + s i₀ * ‖x₀ - α j * y₀‖ :=
        add_le_add (le_mul_of_one_le_left (norm_nonneg _) (hs_ge1 j))
          (le_mul_of_one_le_left (norm_nonneg _) (hs_ge1 i₀))
      have hdiv := div_le_div_of_nonneg_right (h1.trans h2)
        (le_of_lt (mul_pos (hs_pos i₀) (hs_pos j)))
      have hL : ‖α i₀ - α j‖ * ‖y₀‖ / (s i₀ * s j) = d_ij i₀ j * ‖y₀‖ := by
        dsimp only [d_ij]; ring
      have hR : (s j * ‖x₀ - α i₀ * y₀‖ + s i₀ * ‖x₀ - α j * y₀‖) / (s i₀ * s j) = r i₀ + r j := by
        dsimp only [r]; field_simp [ne_of_gt (hs_pos i₀), ne_of_gt (hs_pos j)]
      rwa [hL, hR] at hdiv
    have hY : d_ij i₀ j * Y ≤ 2 * r j := by
      dsimp only [Y]
      rcases le_total ‖x₀‖ ‖y₀‖ with hxy | hyx
      · rw [max_eq_right hxy]; linarith
      · rw [max_eq_left hyx]; linarith
    linarith
  have hM_step : ∀ j ∈ Finset.univ.erase i₀, d_ij i₀ j / (r i₀ * r j) ≤ M := by
    intro j hj
    have hne : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
    have h1 := hM_ge i₀ j hne
    have heq : d_ij i₀ j / (r i₀ * r j) =
        ‖α i₀ - α j‖ / (‖x₀ - α i₀ * y₀‖ * ‖x₀ - α j * y₀‖) := by
      dsimp only [d_ij, r]; field_simp [ne_of_gt (hs_pos i₀), ne_of_gt (hs_pos j)]
    rwa [heq]
  have hM_nn : 0 ≤ M := by
    obtain ⟨j₀, hj₀⟩ : (Finset.univ.erase i₀).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hcard := congrArg Finset.card hemp
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        Finset.card_empty] at hcard
      omega
    exact (div_nonneg (hd_nn i₀ j₀)
      (mul_nonneg (le_of_lt (hr_pos i₀)) (le_of_lt (hr_pos j₀)))).trans (hM_step j₀ hj₀)
  set P_d : ℝ := ∏ j ∈ Finset.univ.erase i₀, d_ij i₀ j
  set P_r : ℝ := ∏ j ∈ Finset.univ.erase i₀, r j
  have hcard_er : (Finset.univ.erase i₀).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hPr_pos : 0 < P_r := Finset.prod_pos fun j _ => hr_pos j
  have hri0_eq : r i₀ = h_abs / (c * P_r) := by
    have h1 : c * (r i₀ * P_r) = h_abs := by
      dsimp only [P_r]; rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]; exact hc_prod_r
    rw [eq_div_iff (ne_of_gt (mul_pos hc_pos hPr_pos))]; linarith
  have hPr_ge : P_d * (Y / 2) ^ (n - 1) ≤ P_r := by
    have h1 := Finset.prod_le_prod₀
      (fun j _ => by positivity : ∀ j ∈ Finset.univ.erase i₀, 0 ≤ d_ij i₀ j * (Y / 2)) hcramer
    rwa [Finset.prod_mul_distrib, Finset.prod_const, hcard_er] at h1
  have hM_pow : (c * P_d / h_abs) ^ (n - 1) * (Y / 2) ^ ((n - 1) * (n - 2)) ≤ M ^ (n - 1) := by
    have h1 := Finset.prod_le_prod₀
      (fun j _ => by positivity : ∀ j ∈ Finset.univ.erase i₀, 0 ≤ d_ij i₀ j / (r i₀ * r j))
      hM_step
    rw [Finset.prod_const, hcard_er, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, hcard_er] at h1
    have hlhs : P_d / (r i₀ ^ (n - 1) * P_r) =
        (c * P_d / h_abs) * (c * P_r / h_abs) ^ (n - 2) := by
      have habs : ∀ (pd h_v c_v pr : ℝ), h_v ≠ 0 → c_v ≠ 0 → pr ≠ 0 →
          pd / ((h_v / (c_v * pr)) ^ (n - 1) * pr) =
            (c_v * pd / h_v) * (c_v * pr / h_v) ^ (n - 2) := by
        intro pd h_v c_v pr hh0 hc0 hp0
        rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, div_pow, mul_pow, div_pow, mul_pow]
        have hh1 : h_v ^ (n - 2) ≠ 0 := pow_ne_zero _ hh0
        have hc1 : c_v ^ (n - 2) ≠ 0 := pow_ne_zero _ hc0
        have hp1 : pr ^ (n - 2) ≠ 0 := pow_ne_zero _ hp0
        field_simp [hh0, hc0, hp0, hh1, hc1, hp1]
      rw [hri0_eq]
      exact habs P_d h_abs c P_r (ne_of_gt hh_pos) (ne_of_gt hc_pos) (ne_of_gt hPr_pos)
    rw [hlhs] at h1
    have hstep : (c * P_d / h_abs) ^ (n - 2) * (Y / 2) ^ ((n - 1) * (n - 2)) ≤
        (c * P_r / h_abs) ^ (n - 2) := by
      have h2 : (c * P_d / h_abs) * (Y / 2) ^ (n - 1) ≤ c * P_r / h_abs := by
        have h3 := mul_le_mul_of_nonneg_left hPr_ge (le_of_lt hc_pos)
        have h4 := div_le_div_of_nonneg_right h3 (le_of_lt hh_pos)
        linarith [show c * (P_d * (Y / 2) ^ (n - 1)) / h_abs =
          (c * P_d / h_abs) * (Y / 2) ^ (n - 1) by ring]
      have h3 := pow_le_pow_left₀ (by positivity) h2 (n - 2)
      rwa [mul_pow, ← pow_mul] at h3
    calc
      (c * P_d / h_abs) ^ (n - 1) * (Y / 2) ^ ((n - 1) * (n - 2))
          = (c * P_d / h_abs) *
              ((c * P_d / h_abs) ^ (n - 2) * (Y / 2) ^ ((n - 1) * (n - 2))) := by
        rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; ring
      _ ≤ (c * P_d / h_abs) * (c * P_r / h_abs) ^ (n - 2) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ M ^ (n - 1) := h1
  have hM_ge_Pd : (c * P_d / h_abs) * (Y / 2) ^ (n - 2) ≤ M := by
    have hpow : ((c * P_d / h_abs) * (Y / 2) ^ (n - 2)) ^ (n - 1) ≤ M ^ (n - 1) := by
      rw [mul_pow, ← pow_mul, mul_comm (n - 2) (n - 1)]; exact hM_pow
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt hM_nn (by omega : n - 1 ≠ 0)
    linarith
  have hPd_sq : disc_abs / c ^ (2 * n - 2) ≤ P_d ^ 2 := by
    have htot_eq : ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, d_ij i j =
        disc_abs / c ^ (2 * n - 2) := by
      dsimp only [d_ij, disc_abs, c]
      have hprod_s : ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (s i * s j) =
          (∏ i : Fin n, s i) ^ (2 * n - 2) := by
        have hinner : ∀ i : Fin n, ∏ j ∈ Finset.univ.erase i, (s i * s j) =
            s i ^ (n - 2) * ∏ j : Fin n, s j := by
          intro i
          rw [Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i),
            show n - 1 = (n - 2) + 1 by omega, pow_succ]
          ring
        simp_rw [hinner, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ← pow_add]
        congr 1; omega
      simp_rw [Finset.prod_div_distrib]
      rw [hprod_s, mul_pow]
      have ha_ne : ‖a‖ ^ (2 * n - 2) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr ha)
      have hs_ne : (∏ i : Fin n, s i) ^ (2 * n - 2) ≠ 0 :=
        pow_ne_zero _ (ne_of_gt (Finset.prod_pos fun i _ => hs_pos i))
      field_simp [ha_ne, hs_ne]
      ring
    rw [← htot_eq]
    have hsplit : ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, d_ij i j =
        (∏ j ∈ Finset.univ.erase i₀, d_ij i₀ j) *
        (∏ i ∈ Finset.univ.erase i₀, ∏ j ∈ Finset.univ.erase i, d_ij i j) :=
      (Finset.mul_prod_erase Finset.univ
        (fun i => ∏ j ∈ Finset.univ.erase i, d_ij i j) (Finset.mem_univ i₀)).symm
    have hrest_le : ∏ i ∈ Finset.univ.erase i₀, ∏ j ∈ Finset.univ.erase i, d_ij i j ≤ P_d := by
      have hterm : ∀ i ∈ Finset.univ.erase i₀,
          ∏ j ∈ Finset.univ.erase i, d_ij i j ≤ d_ij i₀ i := by
        intro i hi
        have hi0_mem : i₀ ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, Finset.mem_univ i₀⟩
        rw [← Finset.mul_prod_erase _ _ hi0_mem, hd_symm i i₀]
        refine mul_le_of_le_one_right (hd_nn i₀ i) ?_
        have h1 : ∏ j ∈ (Finset.univ.erase i).erase i₀, d_ij i j ≤
            ∏ _j ∈ (Finset.univ.erase i).erase i₀, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun j _ => hd_nn i j) (fun j _ => hd_le1 i j)
        simpa using h1
      exact Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ => hd_nn i j) hterm
    rw [hsplit, sq]
    exact mul_le_mul_of_nonneg_left hrest_le (Finset.prod_nonneg fun j _ => hd_nn i₀ j)
  have hPd_ge : disc_abs ^ ((1 : ℝ) / 2) / c ^ (n - 1) ≤ P_d := by
    have hsq : (disc_abs ^ ((1 : ℝ) / 2) / c ^ (n - 1)) ^ 2 ≤ P_d ^ 2 := by
      have hdisc_nn : 0 ≤ disc_abs := by
        dsimp only [disc_abs]
        exact mul_nonneg (by positivity)
          (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => norm_nonneg _)
      rw [div_pow, ← Real.rpow_natCast (disc_abs ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hdisc_nn,
        show (1 : ℝ) / 2 * (2 : ℕ) = 1 by norm_num, Real.rpow_one, ← pow_mul,
        show (n - 1) * 2 = 2 * n - 2 by omega]
      exact hPd_sq
    exact le_of_sq_le_sq hsq (Finset.prod_nonneg fun j _ => hd_nn i₀ j)
  refine le_trans ?_ hM_ge_Pd
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 : c * (disc_abs ^ ((1 : ℝ) / 2) / c ^ (n - 1)) / h_abs ≤ c * P_d / h_abs :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPd_ge (le_of_lt hc_pos))
      (le_of_lt hh_pos)
  refine le_trans (le_of_eq ?_) h1
  rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  field_simp [ne_of_gt hc_pos, ne_of_gt hh_pos]

/-! ## Section 3: Quartic Polynomials, Discriminant Identities & Vieta -/

/-- The integral univariate quartic `∑_{i=0}^4 aᵢ X^{4-i} ∈ ℤ[X]`. -/
private def formToPolyZ (a : Fin 5 → ℤ) : ℤ[X] :=
  ∑ i : Fin 5, Polynomial.C (a i) * Polynomial.X ^ (4 - i.val)

/-- The rational univariate quartic `∑_{i=0}^4 aᵢ X^{4-i} ∈ ℚ[X]`. -/
private def formToPolyQ (a : Fin 5 → ℤ) : ℚ[X] :=
  (formToPolyZ a).map (Int.castRingHom ℚ)

/-- The discriminant `disc(F) ∈ ℤ` of an integral binary quartic `a`. -/
private def formDiscZ (a : Fin 5 → ℤ) : ℤ :=
  (formToPolyZ a).discr

private lemma formToPolyZ_coeff (a : Fin 5 → ℤ) (k : ℕ) :
    (formToPolyZ a).coeff k = if hk : k ≤ 4 then a ⟨4 - k, by omega⟩ else 0 := by
  dsimp only [formToPolyZ]
  change Polynomial.lcoeff ℤ k (∑ i : Fin 5, Polynomial.C (a i) * Polynomial.X ^ (4 - i.val)) = _
  rw [map_sum]
  have hterm : ∀ i : Fin 5,
      Polynomial.lcoeff ℤ k (Polynomial.C (a i) * Polynomial.X ^ (4 - i.val)) =
        if k = 4 - i.val then a i else 0 := fun i => by
    change (Polynomial.C (a i) * Polynomial.X ^ (4 - i.val)).coeff k = _
    rw [Polynomial.coeff_C_mul_X_pow]
  simp_rw [hterm]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨4 - k, by omega⟩]
    · simp [Nat.sub_sub_self hk]
    · intro i _ hne
      rw [if_neg]; intro heq; apply hne; apply Fin.ext
      have hi : i.val < 5 := i.2
      change i.val = 4 - k
      omega
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]; omega

private lemma formToPolyZ_natDegree {a : Fin 5 → ℤ} (ha0 : a 0 ≠ 0) :
    (formToPolyZ a).natDegree = 4 := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [formToPolyZ_coeff, dif_neg (by omega)]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [formToPolyZ_coeff, dif_pos le_rfl]
    simpa using ha0

private lemma formToPolyQ_coeff (a : Fin 5 → ℤ) (k : ℕ) (hk : k ≤ 4) :
    (formToPolyQ a).coeff k = (a ⟨4 - k, by omega⟩ : ℚ) := by
  rw [formToPolyQ, Polynomial.coeff_map, formToPolyZ_coeff, dif_pos hk]
  rfl

private lemma formToPolyQ_natDegree {a : Fin 5 → ℤ} (ha0 : a 0 ≠ 0) :
    (formToPolyQ a).natDegree = 4 := by
  rw [formToPolyQ, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
    formToPolyZ_natDegree ha0]

private lemma formToPolyQ_leadingCoeff {a : Fin 5 → ℤ} (ha0 : a 0 ≠ 0) :
    (formToPolyQ a).leadingCoeff = (a 0 : ℚ) := by
  rw [Polynomial.leadingCoeff, formToPolyQ_natDegree ha0, formToPolyQ_coeff a 4 le_rfl]
  rfl

private lemma discr_map_of_injective {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (φ : R →+* S) (hφ : Function.Injective φ) {p : R[X]} (hp : 1 ≤ p.natDegree) :
    φ p.discr = (p.map φ).discr := by
  have hdeg_map : (p.map φ).natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hφ p
  have hdeg_pos : 0 < p.degree := by
    rw [Polynomial.degree_eq_natDegree
      (by intro h0; rw [h0, Polynomial.natDegree_zero] at hp; omega)]
    exact_mod_cast hp
  have hdeg_map_pos : 0 < (p.map φ).degree := by
    rw [Polynomial.degree_eq_natDegree
      (by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_map; omega), hdeg_map]
    exact_mod_cast hp
  have h1 := congrArg φ (Polynomial.resultant_deriv hdeg_pos)
  have h2 := Polynomial.resultant_deriv hdeg_map_pos
  have hres_map :
      (p.map φ).resultant (p.map φ).derivative (p.map φ).natDegree ((p.map φ).natDegree - 1) =
        φ (p.resultant p.derivative p.natDegree (p.natDegree - 1)) := by
    rw [hdeg_map, Polynomial.derivative_map]
    exact Polynomial.resultant_map_map p p.derivative p.natDegree (p.natDegree - 1) φ
  have heq : φ ((-1) ^ (p.natDegree * (p.natDegree - 1) / 2) * p.leadingCoeff * p.discr) =
      (-1) ^ ((p.map φ).natDegree * ((p.map φ).natDegree - 1) / 2) *
        (p.map φ).leadingCoeff * (p.map φ).discr :=
    h1.symm.trans (hres_map.symm.trans h2)
  simp only [map_mul, map_pow, map_neg, map_one, hdeg_map,
    Polynomial.leadingCoeff_map_of_injective hφ] at heq
  have hfac_ne : (-1 : S) ^ (p.natDegree * (p.natDegree - 1) / 2) * φ p.leadingCoeff ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    intro h0
    have hlc0 : p.leadingCoeff = 0 := hφ (h0.trans (map_zero φ).symm)
    have hp0 : p = 0 := Polynomial.leadingCoeff_eq_zero.mp hlc0
    rw [hp0, Polynomial.natDegree_zero] at hp; omega
  exact mul_left_cancel₀ hfac_ne heq

private lemma formDiscZ_cast_eq {a : Fin 5 → ℤ} (ha0 : a 0 ≠ 0) :
    (formDiscZ a : ℚ) = (formToPolyQ a).discr := by
  exact discr_map_of_injective (Int.castRingHom ℚ) Int.cast_injective
    (by rw [formToPolyZ_natDegree ha0]; omega)

/-- For any polynomial `P = C a * ∏ i : Fin n, (X - C (α i))` over a field `E` with `n ≥ 1`,
`a ≠ 0`: `(-1)^(n(n-1)/2) * P.discr = a^(2n - 2) * ∏ i, ∏ j ∈ univ.erase i, (α i - α j)`. -/
private lemma discr_eq_prod_sub {E : Type*} [Field E] {n : ℕ} (hn : 1 ≤ n)
    (a : E) (ha : a ≠ 0) (α : Fin n → E) :
    let P : E[X] := Polynomial.C a * ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))
    (-1 : E) ^ (n * (n - 1) / 2) * P.discr =
      a ^ (2 * n - 2) * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
  intro P
  have hmon : (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (α i)
  have hdeg_prod : (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (α i)]
    simp [Polynomial.natDegree_X_sub_C]
  have hdegP : P.natDegree = n := by
    dsimp only [P]; rw [Polynomial.natDegree_C_mul ha, hdeg_prod]
  have hlcP : P.leadingCoeff = a := by
    dsimp only [P]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]
  have hdeg_pos : 0 < P.degree := by
    rw [Polynomial.degree_eq_natDegree
      (by intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlcP; exact ha hlcP.symm), hdegP]
    exact_mod_cast hn
  have hres1 := Polynomial.resultant_deriv hdeg_pos
  rw [hdegP, hlcP] at hres1
  have hsplits : P.Splits := by
    dsimp only [P]
    exact (Polynomial.Splits.C a).mul
      (Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C (α i))
  have hdeg_dP : P.derivative.natDegree ≤ n - 1 := by
    rw [← hdegP]; exact Polynomial.natDegree_derivative_le P
  have hres2 := Polynomial.resultant_eq_prod_eval P P.derivative (n - 1) hdeg_dP hsplits
  rw [hdegP, hlcP] at hres2
  have hroots : P.roots = Finset.univ.val.map α := by
    dsimp only [P]
    rw [Polynomial.roots_C_mul _ ha, Polynomial.roots_prod _ _ (hmon.ne_zero)]
    simp [Polynomial.roots_X_sub_C]
  rw [hroots, Multiset.map_map] at hres2
  have hprod_eval : (Multiset.map (P.derivative.eval ∘ α) Finset.univ.val).prod =
      ∏ i : Fin n, P.derivative.eval (α i) := rfl
  rw [hprod_eval] at hres2
  have hderiv_eval : ∀ i : Fin n,
      P.derivative.eval (α i) = a * ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
    intro i
    dsimp only [P]
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.derivative_prod_finset]
    change a * Polynomial.evalRingHom (α i) (∑ j : Fin n,
        (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α k))) *
          Polynomial.derivative (Polynomial.X - Polynomial.C (α j))) = _
    rw [map_sum, Finset.sum_eq_single i]
    · change a * ((∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α k))) *
          Polynomial.derivative (Polynomial.X - Polynomial.C (α i))).eval (α i) = _
      simp [Polynomial.eval_prod]
    · intro j _ hji
      change ((∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α k))) *
          Polynomial.derivative (Polynomial.X - Polynomial.C (α j))).eval (α i) = 0
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      have h0 : ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α k)).eval (α i) = 0 :=
        Finset.prod_eq_zero hi_mem (by simp)
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hderiv_eval, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hres2
  have hcomb : (-1 : E) ^ (n * (n - 1) / 2) * a * P.discr =
      a ^ (n - 1) * (a ^ n * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (α i - α j)) :=
    hres1.symm.trans hres2
  have hpow : a ^ (n - 1) * a ^ n = a * a ^ (2 * n - 2) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  have hcomb2 : a * ((-1 : E) ^ (n * (n - 1) / 2) * P.discr) =
      a * (a ^ (2 * n - 2) * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (α i - α j)) := by
    rw [← mul_assoc, hpow] at hcomb; linear_combination hcomb
  exact mul_left_cancel₀ ha hcomb2

/-- Quartic discriminant identity: `27 * formDiscZ a = qD a` for every quartic with `a₀ ≠ 0`. -/
private lemma qD_eq_27_mul_formDiscZ {a : Fin 5 → ℤ} (ha0 : a 0 ≠ 0) :
    qD a = 27 * formDiscZ a := by
  let E := (formToPolyQ a).SplittingField
  let P : E[X] := (formToPolyQ a).map (algebraMap ℚ E)
  have hsplits : P.Splits := Polynomial.SplittingField.splits (formToPolyQ a)
  have hdegP : P.natDegree = 4 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ E).injective,
      formToPolyQ_natDegree ha0]
  have hlcP : P.leadingCoeff = (a 0 : E) := by
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ E).injective,
      formToPolyQ_leadingCoeff ha0]
    simp
  have hcard : P.roots.card = 4 :=
    (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm.trans hdegP
  let L : List E := P.roots.toList
  have hL_len : L.length = 4 := by rw [Multiset.length_toList, hcard]
  let α : Fin 4 → E := fun i => L[i.val]'(by omega)
  have hP_eq : P = Polynomial.C (a 0 : E) * ∏ i : Fin 4, (Polynomial.X - Polynomial.C (α i)) := by
    have hprod_roots : P = Polynomial.C (a 0 : E) *
        (P.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
      have h := Polynomial.Splits.eq_prod_roots hsplits
      rwa [hlcP] at h
    change P = Polynomial.C (a 0 : E) * ∏ i : Fin 4, (Polynomial.X - Polynomial.C (α i))
    rw [hprod_roots]; congr 1
    have h1 : P.roots = (L : Multiset E) := (Multiset.coe_toList P.roots).symm
    rw [h1, Multiset.map_coe, Multiset.prod_coe]
    have h2 : (L.map fun r => Polynomial.X - Polynomial.C r).prod =
        ∏ i : Fin L.length, (Polynomial.X - Polynomial.C L[i.val]) := by
      conv_lhs => rw [← List.ofFn_getElem (xs := L)]
      rw [List.map_ofFn, List.prod_ofFn]; rfl
    rw [h2]
    refine Fintype.prod_equiv (finCongr hL_len) _ _ fun i => ?_
    simp [α]
  have hcoeff : ∀ k : ℕ, (hk : k ≤ 4) → (a ⟨4 - k, by omega⟩ : E) = P.coeff k := fun k hk => by
    dsimp only [P]
    rw [Polynomial.coeff_map, formToPolyQ_coeff a k hk]
    simp
  have hP_expand : P = Polynomial.C (a 0 : E) *
      (Polynomial.X ^ 4
       - Polynomial.C (α 0 + α 1 + α 2 + α 3) * Polynomial.X ^ 3
       + Polynomial.C (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3) * Polynomial.X ^ 2
       - Polynomial.C (α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3) * Polynomial.X
       + Polynomial.C (α 0 * α 1 * α 2 * α 3)) := by
    rw [hP_eq, Fin.prod_univ_four]
    congr 1
    simp only [map_add, map_mul]
    ring
  have ha1 : (a 1 : E) = -(a 0 : E) * (α 0 + α 1 + α 2 + α 3) := by
    have h := hcoeff 3 (by omega)
    rw [hP_expand, Polynomial.coeff_C_mul] at h
    change (a 1 : E) = _ at h
    rw [h]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
    try ring
  have ha2 : (a 2 : E) = (a 0 : E) *
      (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3) := by
    have h := hcoeff 2 (by omega)
    rw [hP_expand, Polynomial.coeff_C_mul] at h
    change (a 2 : E) = _ at h
    rw [h]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
    try ring
  have ha3 : (a 3 : E) = -(a 0 : E) *
      (α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3) := by
    have h := hcoeff 1 (by omega)
    rw [hP_expand, Polynomial.coeff_C_mul] at h
    change (a 3 : E) = _ at h
    rw [h]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
    try ring
  have ha4 : (a 4 : E) = (a 0 : E) * (α 0 * α 1 * α 2 * α 3) := by
    have h := hcoeff 0 (by omega)
    rw [hP_expand, Polynomial.coeff_C_mul] at h
    change (a 4 : E) = _ at h
    rw [h]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
    try ring
  have hdisc_P : P.discr =
      (a 0 : E) ^ 6 * ∏ i : Fin 4, ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
    have h1 := discr_eq_prod_sub (by omega : 1 ≤ 4) (a 0 : E) (by exact_mod_cast ha0) α
    dsimp only at h1
    rw [← hP_eq] at h1
    have hsgn : (-1 : E) ^ (4 * (4 - 1) / 2) = 1 := by norm_num
    rw [hsgn, one_mul] at h1
    simpa using h1
  have hprod_expand :
      ∏ i : Fin 4, ∏ j ∈ Finset.univ.erase i, (α i - α j) =
        ((α 0 - α 1) * (α 0 - α 2) * (α 0 - α 3) *
         (α 1 - α 2) * (α 1 - α 3) * (α 2 - α 3)) ^ 2 := by
    rw [Fin.prod_univ_four]
    have h0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
    have h1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
    have h2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
    have h3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
    rw [h0, h1, h2, h3]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Fin.reduceEq, or_self, not_false_eq_true]
    ring
  have hE_eq : (qD a : E) = (27 * formDiscZ a : E) := by
    have hdisc_cast : (formDiscZ a : E) = P.discr := by
      have h1 : (formDiscZ a : E) = algebraMap ℚ E (formDiscZ a : ℚ) := by simp
      rw [h1, formDiscZ_cast_eq ha0]
      exact discr_map_of_injective (algebraMap ℚ E) (algebraMap ℚ E).injective
        (by rw [formToPolyQ_natDegree ha0]; omega)
    rw [hdisc_cast, hdisc_P, hprod_expand]
    dsimp only [qD, qI, qJ]
    push_cast
    rw [ha1, ha2, ha3, ha4]
    ring
  exact_mod_cast hE_eq

/-! ## Section 4: Homogenization & Splitting-Field Roots -/

/-- Degree-`d` homogenization of a univariate polynomial `p` evaluated at `(u, v)`. -/
private def homogEval {R : Type*} [CommRing R] (d : ℕ) (p : R[X]) (u v : R) : R :=
  ∑ j ∈ Finset.range (d + 1), p.coeff j * u ^ j * v ^ (d - j)

private lemma homogEval_C {R : Type*} [CommRing R] (a u v : R) :
    homogEval 0 (Polynomial.C a) u v = a := by
  simp [homogEval]

private lemma homogEval_X_sub_C {R : Type*} [CommRing R] (α u v : R) :
    homogEval 1 (Polynomial.X - Polynomial.C α) u v = u - α * v := by
  simp [homogEval, Finset.sum_range_succ]
  ring

private lemma homogEval_mul {R : Type*} [CommRing R] {d₁ d₂ : ℕ} {p₁ p₂ : R[X]}
    (hp₁ : p₁.natDegree ≤ d₁) (hp₂ : p₂.natDegree ≤ d₂) (u v : R) :
    homogEval (d₁ + d₂) (p₁ * p₂) u v = homogEval d₁ p₁ u v * homogEval d₂ p₂ u v := by
  unfold homogEval
  rw [Finset.sum_mul_sum]
  have h1 : ∀ j ∈ Finset.range (d₁ + d₂ + 1),
      (p₁ * p₂).coeff j * u ^ j * v ^ (d₁ + d₂ - j) =
        ∑ i ∈ Finset.range (j + 1),
          (p₁.coeff i * u ^ i * v ^ (d₁ - i)) *
            (p₂.coeff (j - i) * u ^ (j - i) * v ^ (d₂ - (j - i))) := by
    intro j _
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i k => p₁.coeff i * p₂.coeff k),
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hx1 : i ≤ d₁
    · by_cases hx2 : j - i ≤ d₂
      · have hpow_u : u ^ j = u ^ i * u ^ (j - i) := by rw [← pow_add]; congr 1; omega
        have hpow_v : v ^ (d₁ + d₂ - j) = v ^ (d₁ - i) * v ^ (d₂ - (j - i)) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_u, hpow_v]; ring
      · have h0 : p₂.coeff (j - i) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h0]
    · have h0 : p₁.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0]
  rw [Finset.sum_congr rfl h1]
  let f : ℕ × ℕ → R := fun x =>
    (p₁.coeff x.1 * u ^ x.1 * v ^ (d₁ - x.1)) * (p₂.coeff x.2 * u ^ x.2 * v ^ (d₂ - x.2))
  change ∑ j ∈ Finset.range (d₁ + d₂ + 1), ∑ i ∈ Finset.range (j + 1), f (i, j - i) =
    ∑ i ∈ Finset.range (d₁ + 1), ∑ k ∈ Finset.range (d₂ + 1), f (i, k)
  rw [← Finset.sum_product', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun a _ _ => (a.2, a.1 - a.2)) ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ ha hne
    simp only [Finset.mem_sigma, Finset.mem_range] at ha
    simp only [Finset.mem_product, Finset.mem_range]
    have hi : i ≤ d₁ := by
      by_contra hlt; apply hne
      have h0 : p₁.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [f, h0]
    have hk : j - i ≤ d₂ := by
      by_contra hlt; apply hne
      have h0 : p₂.coeff (j - i) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [f, h0]
    omega
  · rintro ⟨j₁, i₁⟩ ha₁ _ ⟨j₂, i₂⟩ ha₂ _ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at ha₁ ha₂
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hsub⟩
    have hj : j₁ = j₂ := by omega
    subst hj; rfl
  · rintro ⟨i, k⟩ hik hne
    simp only [Finset.mem_product, Finset.mem_range] at hik
    refine ⟨⟨i + k, i⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simpa [Nat.add_sub_cancel_left] using hne
    · exact Prod.ext rfl (Nat.add_sub_cancel_left i k)
  · intro _ _ _; rfl

private lemma homogEval_prod_X_sub_C {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (α : ι → R) (u v : R) :
    homogEval s.card (∏ i ∈ s, (Polynomial.X - Polynomial.C (α i))) u v =
      ∏ i ∈ s, (u - α i * v) := by
  induction s using Finset.induction with
  | empty => simp [homogEval]
  | @insert i₀ s hi₀ ih =>
    rw [Finset.card_insert_of_notMem hi₀, Finset.prod_insert hi₀, Finset.prod_insert hi₀, add_comm]
    have hdeg1 : (Polynomial.X - Polynomial.C (α i₀)).natDegree ≤ 1 :=
      Polynomial.natDegree_X_sub_C_le _
    have hdeg2 : (∏ i ∈ s, (Polynomial.X - Polynomial.C (α i))).natDegree ≤ s.card := by
      calc (∏ i ∈ s, (Polynomial.X - Polynomial.C (α i))).natDegree
          ≤ ∑ i ∈ s, (Polynomial.X - Polynomial.C (α i)).natDegree :=
            Polynomial.natDegree_prod_le s (fun i => Polynomial.X - Polynomial.C (α i))
        _ ≤ ∑ _i ∈ s, 1 :=
            Finset.sum_le_sum (f := fun i => (Polynomial.X - Polynomial.C (α i)).natDegree)
              fun i _ => Polynomial.natDegree_X_sub_C_le (α i)
        _ = s.card := by simp
    rw [homogEval_mul hdeg1 hdeg2, homogEval_X_sub_C, ih]

private lemma homogEval_C_mul_prod {R : Type*} [CommRing R] {n : ℕ}
    (a : R) (α : Fin n → R) (u v : R) :
    homogEval n (Polynomial.C a * ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))) u v =
      a * ∏ i : Fin n, (u - α i * v) := by
  have h0 : (Polynomial.C a).natDegree ≤ 0 := by simp
  have h1 : (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))).natDegree ≤ n := by
    calc (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))).natDegree
        ≤ ∑ i : Fin n, (Polynomial.X - Polynomial.C (α i)).natDegree :=
          Polynomial.natDegree_prod_le Finset.univ (fun i => Polynomial.X - Polynomial.C (α i))
      _ ≤ ∑ _i : Fin n, 1 :=
          Finset.sum_le_sum (f := fun i => (Polynomial.X - Polynomial.C (α i)).natDegree)
            fun i _ => Polynomial.natDegree_X_sub_C_le (α i)
      _ = n := by simp
  have heq := homogEval_mul h0 h1 u v
  rw [zero_add, homogEval_C] at heq
  rw [heq]
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  simpa [hcard] using congrArg (a * ·) (homogEval_prod_X_sub_C Finset.univ α u v)

private lemma homogEval_formToPolyQ_map {R : Type*} [CommRing R]
    (a : Fin 5 → ℤ) (φ : ℚ →+* R) (u v : R) :
    homogEval 4 ((formToPolyQ a).map φ) u v =
      ∑ k : Fin 5, φ (a k : ℚ) * u ^ (4 - k.val) * v ^ k.val := by
  unfold homogEval
  rw [← Fin.sum_univ_eq_sum_range]
  refine (Fintype.sum_equiv (Fin.revPerm) _ _ fun j => ?_).symm
  simp only [Fin.revPerm_apply, Fin.val_rev, Polynomial.coeff_map]
  have hj : j.val < 5 := j.2
  have hrev : 5 - (j.val + 1) = 4 - j.val := by omega
  rw [hrev, formToPolyQ_coeff a (4 - j.val) (by omega)]
  have hidx : (⟨4 - (4 - j.val), by omega⟩ : Fin 5) = j := Fin.ext (by dsimp; omega)
  rw [hidx, show 4 - (4 - j.val) = j.val by omega]

/-- Splitting-field roots of a separable rational quartic `formToPolyQ a`. -/
private lemma formToPolyQ_splitting_roots {a : Fin 5 → ℤ} (ha0 : a 0 ≠ 0)
    (hsep : (formToPolyQ a).Separable) :
    let E := (formToPolyQ a).SplittingField
    ∃ α : Fin 4 → E,
      Function.Injective α ∧
      (formToPolyQ a).map (algebraMap ℚ E) =
        Polynomial.C (a 0 : E) * ∏ i : Fin 4, (Polynomial.X - Polynomial.C (α i)) := by
  intro E
  let P : E[X] := (formToPolyQ a).map (algebraMap ℚ E)
  have hsplits : P.Splits := Polynomial.SplittingField.splits (formToPolyQ a)
  have hdegP : P.natDegree = 4 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ E).injective,
      formToPolyQ_natDegree ha0]
  have hlcP : P.leadingCoeff = (a 0 : E) := by
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ E).injective,
      formToPolyQ_leadingCoeff ha0]
    simp
  have hcard : P.roots.card = 4 :=
    (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm.trans hdegP
  have hnodup : P.roots.Nodup :=
    Polynomial.nodup_roots (hsep.map (f := algebraMap ℚ E))
  let L : List E := P.roots.toList
  have hL_len : L.length = 4 := by rw [Multiset.length_toList, hcard]
  have hL_nodup : L.Nodup := Multiset.coe_nodup.mp (by rw [Multiset.coe_toList]; exact hnodup)
  let α : Fin 4 → E := fun i => L[i.val]'(by omega)
  refine ⟨α, ?_, ?_⟩
  · intro i j hij
    have h1 := (List.nodup_iff_injective_get.mp hL_nodup)
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  · have hprod_roots : P = Polynomial.C (a 0 : E) *
        (P.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
      have h := Polynomial.Splits.eq_prod_roots hsplits
      rwa [hlcP] at h
    change P = Polynomial.C (a 0 : E) * ∏ i : Fin 4, (Polynomial.X - Polynomial.C (α i))
    rw [hprod_roots]; congr 1
    have h1 : P.roots = (L : Multiset E) := (Multiset.coe_toList P.roots).symm
    rw [h1, Multiset.map_coe, Multiset.prod_coe]
    have h2 : (L.map fun r => Polynomial.X - Polynomial.C r).prod =
        ∏ i : Fin L.length, (Polynomial.X - Polynomial.C L[i.val]) := by
      conv_lhs => rw [← List.ofFn_getElem (xs := L)]
      rw [List.map_ofFn, List.prod_ofFn]; rfl
    rw [h2]
    refine Fintype.prod_equiv (finCongr hL_len) _ _ fun i => ?_
    simp [α]

/-- A quartic with `a₀ ≠ 0` and `qD a ≠ 0` is separable over `ℚ`. -/
private lemma formToPolyQ_separable_of_qD_ne_zero {a : Fin 5 → ℤ} (ha0 : a 0 ≠ 0)
    (hD : qD a ≠ 0) : (formToPolyQ a).Separable := by
  have hdisc_ne : formDiscZ a ≠ 0 := by
    intro h0; apply hD; rw [qD_eq_27_mul_formDiscZ ha0, h0, mul_zero]
  let E := (formToPolyQ a).SplittingField
  let P : E[X] := (formToPolyQ a).map (algebraMap ℚ E)
  have hsplits : P.Splits := Polynomial.SplittingField.splits (formToPolyQ a)
  have hdegP : P.natDegree = 4 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ E).injective,
      formToPolyQ_natDegree ha0]
  have hlcP : P.leadingCoeff = (a 0 : E) := by
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ E).injective,
      formToPolyQ_leadingCoeff ha0]
    simp
  have hcard : P.roots.card = 4 :=
    (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm.trans hdegP
  let L : List E := P.roots.toList
  have hL_len : L.length = 4 := by rw [Multiset.length_toList, hcard]
  let α : Fin 4 → E := fun i => L[i.val]'(by omega)
  have hP_eq : P = Polynomial.C (a 0 : E) * ∏ i : Fin 4, (Polynomial.X - Polynomial.C (α i)) := by
    have hprod_roots : P = Polynomial.C (a 0 : E) *
        (P.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
      have h := Polynomial.Splits.eq_prod_roots hsplits
      rwa [hlcP] at h
    change P = Polynomial.C (a 0 : E) * ∏ i : Fin 4, (Polynomial.X - Polynomial.C (α i))
    rw [hprod_roots]; congr 1
    have h1 : P.roots = (L : Multiset E) := (Multiset.coe_toList P.roots).symm
    rw [h1, Multiset.map_coe, Multiset.prod_coe]
    have h2 : (L.map fun r => Polynomial.X - Polynomial.C r).prod =
        ∏ i : Fin L.length, (Polynomial.X - Polynomial.C L[i.val]) := by
      conv_lhs => rw [← List.ofFn_getElem (xs := L)]
      rw [List.map_ofFn, List.prod_ofFn]; rfl
    rw [h2]
    refine Fintype.prod_equiv (finCongr hL_len) _ _ fun i => ?_
    simp [α]
  have hdisc_P : P.discr =
      (a 0 : E) ^ 6 * ∏ i : Fin 4, ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
    have h1 := discr_eq_prod_sub (by omega : 1 ≤ 4) (a 0 : E) (by exact_mod_cast ha0) α
    dsimp only at h1
    rw [← hP_eq] at h1
    have hsgn : (-1 : E) ^ (4 * (4 - 1) / 2) = 1 := by norm_num
    rw [hsgn, one_mul] at h1
    simpa using h1
  have hdisc_P_ne : P.discr ≠ 0 := by
    have h1 : (formDiscZ a : E) = P.discr := by
      have h2 : (formDiscZ a : E) = algebraMap ℚ E (formDiscZ a : ℚ) := by simp
      rw [h2, formDiscZ_cast_eq ha0]
      exact discr_map_of_injective (algebraMap ℚ E) (algebraMap ℚ E).injective
        (by rw [formToPolyQ_natDegree ha0]; omega)
    rw [← h1]
    exact_mod_cast hdisc_ne
  have hα_inj : Function.Injective α := by
    intro i j hij
    by_contra hne
    apply hdisc_P_ne
    rw [hdisc_P]
    have hzero : ∏ k : Fin 4, ∏ m ∈ Finset.univ.erase k, (α k - α m) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩)
          (sub_eq_zero.mpr hij))
    rw [hzero, mul_zero]
  have hsepP : P.Separable := by
    rw [hP_eq]
    have hprod_sep : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (α i))).Separable :=
      Polynomial.separable_prod_X_sub_C_iff'.mpr hα_inj.injOn
    have ha0E : (a 0 : E) ≠ 0 := by exact_mod_cast ha0
    rw [Polynomial.Separable, Polynomial.derivative_C_mul]
    rcases hprod_sep with ⟨s, t, hst⟩
    refine ⟨Polynomial.C (a 0 : E)⁻¹ * s, Polynomial.C (a 0 : E)⁻¹ * t, ?_⟩
    calc Polynomial.C (a 0 : E)⁻¹ * s *
            (Polynomial.C (a 0 : E) * ∏ i : Fin 4, (Polynomial.X - Polynomial.C (α i))) +
          Polynomial.C (a 0 : E)⁻¹ * t *
            (Polynomial.C (a 0 : E) *
              Polynomial.derivative (∏ i : Fin 4, (Polynomial.X - Polynomial.C (α i))))
        = (Polynomial.C (a 0 : E)⁻¹ * Polynomial.C (a 0 : E)) *
            (s * ∏ i : Fin 4, (Polynomial.X - Polynomial.C (α i)) +
              t * Polynomial.derivative (∏ i : Fin 4, (Polynomial.X - Polynomial.C (α i)))) := by
          ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ ha0E, map_one, one_mul, hst]
  exact (Polynomial.separable_map (algebraMap ℚ E)).mp hsepP

/-! ## Section 5: Bad Primes & Good Étale Reduction over `ℚ` -/

private lemma exists_bad_primes_finset {z : 𝓞 ℚ} (hz : z ≠ 0) :
    ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)),
      (∀ l ∉ S, ¬ l.asIdeal ∣ Ideal.span ({z} : Set (𝓞 ℚ))) ∧
      ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal : ℝ) ≤
        Real.log (Ideal.absNorm (Ideal.span ({z} : Set (𝓞 ℚ))) : ℝ) := by
  classical
  let I : Ideal (𝓞 ℚ) := Ideal.span ({z} : Set (𝓞 ℚ))
  have hI_ne : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hz
  have hI_ne0 : I ≠ 0 := hI_ne
  let Fset : Finset (Ideal (𝓞 ℚ)) := (UniqueFactorizationMonoid.normalizedFactors I).toFinset
  have hF_prop : ∀ p ∈ Fset, p.IsPrime ∧ p ≠ ⊥ := by
    intro p hp
    have hirr : Irreducible p :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
    exact ⟨Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr),
      hirr.ne_zero⟩
  let S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :=
    Fset.attach.image fun p => ⟨p.1, (hF_prop p.1 p.2).1, (hF_prop p.1 p.2).2⟩
  refine ⟨S, ?_, ?_⟩
  · intro l hl_not hdvd
    apply hl_not
    obtain ⟨p, hp_mem, hp_assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hI_ne0 l.irreducible hdvd
    have hp_eq : p = l.asIdeal := by
      obtain ⟨u, hu⟩ := hp_assoc
      have hu_top : (u : Ideal (𝓞 ℚ)) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
      rw [← hu, hu_top, Ideal.mul_top]
    rw [Finset.mem_image]
    refine ⟨⟨p, Multiset.mem_toFinset.mpr hp_mem⟩, Finset.mem_attach _ _, ?_⟩
    exact IsDedekindDomain.HeightOneSpectrum.ext hp_eq
  · have hprod_eq_Fset : ∏ l ∈ S, l.asIdeal = ∏ p ∈ Fset, p := by
      dsimp only [S]
      rw [Finset.prod_image (fun a _ b _ hab =>
        Subtype.ext (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hab))]
      exact Finset.prod_attach Fset id
    have hprod_dvd : ∏ l ∈ S, l.asIdeal ∣ I := by
      rw [hprod_eq_Fset]
      have hle : (UniqueFactorizationMonoid.normalizedFactors I).dedup ≤
          UniqueFactorizationMonoid.normalizedFactors I := Multiset.dedup_le _
      have hdvd1 : (UniqueFactorizationMonoid.normalizedFactors I).dedup.prod ∣
          (UniqueFactorizationMonoid.normalizedFactors I).prod := Multiset.prod_dvd_prod_of_le hle
      have hprod_eq : (UniqueFactorizationMonoid.normalizedFactors I).prod = I := by
        obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hI_ne0
        have hu_top : (u : Ideal (𝓞 ℚ)) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
        calc (UniqueFactorizationMonoid.normalizedFactors I).prod
            = (UniqueFactorizationMonoid.normalizedFactors I).prod * ⊤ := (Ideal.mul_top _).symm
          _ = (UniqueFactorizationMonoid.normalizedFactors I).prod * (u : Ideal (𝓞 ℚ)) := by
              rw [hu_top]
          _ = I := hu
      have hFset_prod : ∏ p ∈ Fset, p =
          (UniqueFactorizationMonoid.normalizedFactors I).dedup.prod := by
        dsimp only [Fset, Finset.prod]; simp [Multiset.toFinset]
      rw [hFset_prod]
      exact hdvd1.trans (dvd_of_eq hprod_eq)
    have hnorm_pos : ∀ l ∈ S, (0 : ℝ) < (Ideal.absNorm l.asIdeal : ℝ) := fun l _ => by
      exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp l.ne_bot)
    have hI_norm_pos : 0 < Ideal.absNorm I :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI_ne)
    have hnorm_le : ∏ l ∈ S, (Ideal.absNorm l.asIdeal : ℝ) ≤ (Ideal.absNorm I : ℝ) := by
      have hndvd : Ideal.absNorm (∏ l ∈ S, l.asIdeal) ∣ Ideal.absNorm I := by
        rcases hprod_dvd with ⟨J, hJ⟩; rw [hJ, map_mul]; exact dvd_mul_right _ _
      have hnat : Ideal.absNorm (∏ l ∈ S, l.asIdeal) ≤ Ideal.absNorm I :=
        Nat.le_of_dvd hI_norm_pos hndvd
      rw [map_prod] at hnat
      exact_mod_cast hnat
    rw [← Real.log_prod (fun l hl => ne_of_gt (hnorm_pos l hl))]
    exact Real.log_le_log (Finset.prod_pos hnorm_pos) hnorm_le

/-- Good étale reduction at every prime `l ∉ S` for the monic integral quartic `f`. -/
private lemma quartic_good_reduction (a : Fin 5 → ℤ) (x₁ x₂ u₀ v₀ : ℤ)
    (f : ℚ[X])
    (hf_eq : f = ∑ k : Fin 5, Polynomial.C (a k : ℚ) *
      (Polynomial.C (u₀ : ℚ) + Polynomial.C (x₁ : ℚ) * Polynomial.X) ^ (4 - k.val) *
      (Polynomial.C (v₀ : ℚ) + Polynomial.C (x₂ : ℚ) * Polynomial.X) ^ k.val)
    (hf_monic : f.Monic) (hf_deg : f.natDegree = 4)
    (hf_discr : f.discr = (formDiscZ a : ℚ))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (hS_not_dvd : ∀ l ∉ S, ¬ l.asIdeal ∣ Ideal.span ({(formDiscZ a : 𝓞 ℚ)} : Set (𝓞 ℚ))) :
    ∀ l ∉ S, ∃ (t : ℚ) (g : (l.valuation ℚ).valuationSubring[X]),
      g.Monic ∧ IsCoprime g g.derivative ∧
      g.map (l.valuation ℚ).valuationSubring.subtype = f.comp (Polynomial.X - Polynomial.C t) := by
  intro l hl
  let O := (l.valuation ℚ).valuationSubring
  have hnot_d := hS_not_dvd l hl
  have hval_le1 : ∀ z : ℤ, l.valuation ℚ (z : ℚ) ≤ 1 := fun z => by
    change l.valuation ℚ ((z : 𝓞 ℚ) : ℚ) ≤ 1
    exact l.valuation_le_one (z : 𝓞 ℚ)
  have hval_d : l.valuation ℚ (formDiscZ a : ℚ) = 1 := by
    change l.valuation ℚ (((formDiscZ a : 𝓞 ℚ) : ℚ)) = 1
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    have hnot_lt : ¬ l.intValuation (formDiscZ a : 𝓞 ℚ) < 1 :=
      mt (l.intValuation_lt_one_iff_dvd (formDiscZ a : 𝓞 ℚ)).mp hnot_d
    exact le_antisymm (l.intValuation_le_one _) (not_lt.mp hnot_lt)
  let mkO : ℤ → O := fun z => ⟨(z : ℚ), hval_le1 z⟩
  let g : O[X] := ∑ k : Fin 5, Polynomial.C (mkO (a k)) *
    (Polynomial.C (mkO u₀) + Polynomial.C (mkO x₁) * Polynomial.X) ^ (4 - k.val) *
    (Polynomial.C (mkO v₀) + Polynomial.C (mkO x₂) * Polynomial.X) ^ k.val
  have hg_map : g.map O.subtype = f := by
    rw [hf_eq]
    dsimp only [g, mkO]
    simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add]
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic]
    apply Subtype.val_injective
    change O.subtype g.leadingCoeff = O.subtype 1
    rw [← Polynomial.leadingCoeff_map_of_injective Subtype.val_injective, hg_map,
      hf_monic.leadingCoeff, map_one]
  have hg_deg : g.natDegree = 4 := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f := O.subtype) Subtype.val_injective g,
      hg_map, hf_deg]
  have hg_discr_unit : IsUnit g.discr := by
    have hsub_discr : (g.discr : ℚ) = f.discr := by
      change O.subtype g.discr = f.discr
      rw [← hg_map]
      exact discr_map_of_injective O.subtype Subtype.val_injective (by rw [hg_deg]; omega)
    have hval_discr : l.valuation ℚ (g.discr : ℚ) = 1 := by
      rw [hsub_discr, hf_discr, hval_d]
    have hinv_mem : (g.discr : ℚ)⁻¹ ∈ O := by
      change l.valuation ℚ (g.discr : ℚ)⁻¹ ≤ 1
      rw [map_inv₀, hval_discr, inv_one]
    have hne0 : (g.discr : ℚ) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hval_discr; exact zero_ne_one hval_discr
    exact IsUnit.of_mul_eq_one ⟨(g.discr : ℚ)⁻¹, hinv_mem⟩ (Subtype.ext (mul_inv_cancel₀ hne0))
  have hg_cop : IsCoprime g g.derivative := by
    rw [← Polynomial.isUnit_resultant_iff_isCoprime hg_monic]
    have hdeg_pos : 0 < g.degree := by
      rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero, hg_deg]; exact_mod_cast (by omega : 0 < 4)
    have hdeg_dg : g.derivative.natDegree = g.natDegree - 1 := by
      apply le_antisymm (Polynomial.natDegree_derivative_le g)
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ g.natDegree)]
      have hlc : g.coeff g.natDegree = 1 := hg_monic.leadingCoeff
      rw [hlc, one_mul]
      intro h0
      have h0Q : (((g.natDegree - 1 : ℕ) : ℚ) + 1) = 0 := by
        have := congrArg O.subtype h0
        simpa using this
      have h0N : (g.natDegree - 1) + 1 = 0 := by exact_mod_cast h0Q
      omega
    have hres := Polynomial.resultant_deriv hdeg_pos
    rw [← hdeg_dg] at hres
    rw [hres, hg_monic.leadingCoeff, mul_one]
    exact (isUnit_neg_one.pow _).mul hg_discr_unit
  exact ⟨0, g, hg_monic, hg_cop, by simp; exact hg_map⟩

private lemma absNorm_span_int_le (z : ℤ) :
    Ideal.absNorm (Ideal.span ({(z : 𝓞 ℚ)} : Set (𝓞 ℚ))) = z.natAbs := by
  have h1 : Ideal.absNorm (Ideal.span ({(z : 𝓞 ℚ)} : Set (𝓞 ℚ))) =
      (Algebra.norm ℤ (z : 𝓞 ℚ)).natAbs := by
    rw [Ideal.absNorm_span_singleton]
  rw [h1]
  have hnorm : Algebra.norm ℤ (z : 𝓞 ℚ) = z := by
    change Algebra.norm ℤ (algebraMap ℤ (𝓞 ℚ) z) = z
    rw [Algebra.norm_algebraMap]
    have hrank : Module.finrank ℤ (𝓞 ℚ) = 1 := by
      rw [NumberField.RingOfIntegers.rank, Module.finrank_self]
    rw [hrank, pow_one]
  rw [hnorm]

/-! ## Section 6: Skewed Height Cap (Proposition 5.3(2)) -/

/-- Proposition 5.3(2) at `s_* = 49`: if `F` is an integral quartic with `a₀ ≠ 0`, `Δ(F) ≠ 0`,
`F(x₁, x₂) = 1` and skewed coefficients `|aᵢ| ≤ B σ^{2i-4}`, then
`U_sk = max(σ⁻¹|x₁|, σ|x₂|) ≤ C B |27 Δ(F)|^{7/24 + 1/100}`. -/
theorem height_cap (hAlpoge : SharpMordell.SharpMordellLineHeight) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Fin 5 → ℤ) (x₁ x₂ : ℤ) (σ B : ℝ), 0 < σ → 0 < B → a 0 ≠ 0 →
      qD a ≠ 0 → qeval a x₁ x₂ = 1 →
      (∀ i : Fin 5, |(a i : ℝ)| ≤ B * σ ^ (2 * (i.val : ℤ) - 4)) →
      skewSize σ x₁ x₂ ≤ C * B * |(qD a : ℝ)| ^ ((7 : ℝ) / 24 + 1 / 100) := by
  classical
  let s : ℕ := 49
  let a_s : ℝ := 1 + 1 / ((s : ℝ) + 1)
  let C_c : ℝ := 4 * Real.sqrt 5
  let C : ℝ := max 160 (2 * C_c * Real.exp ((ack 16 (s + 5) : ℝ) / 2))
  refine ⟨C, by positivity, ?_⟩
  intro a x₁ x₂ σ B hσ hB ha0 hqD heval hbound
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hCc_pos : 0 < C_c := by positivity
  -- Step 1: Discriminant nonzero, `|qD a| ≥ 1`, and separability.
  have hdisc_ne : formDiscZ a ≠ 0 := by
    intro h0; apply hqD; rw [qD_eq_27_mul_formDiscZ ha0, h0, mul_zero]
  let Δ : ℝ := |(formDiscZ a : ℝ)|
  have hΔ_ge1 : 1 ≤ Δ := by
    dsimp only [Δ]; exact_mod_cast Int.one_le_abs hdisc_ne
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ_ge1
  have hqD_ge1 : 1 ≤ |(qD a : ℝ)| := by exact_mod_cast Int.one_le_abs hqD
  have hΔ_le_qD : Δ ≤ |(qD a : ℝ)| := by
    have h1 : (qD a : ℝ) = 27 * (formDiscZ a : ℝ) := by exact_mod_cast qD_eq_27_mul_formDiscZ ha0
    rw [h1, abs_mul, show |(27 : ℝ)| = 27 by norm_num]
    dsimp only [Δ]
    linarith [abs_nonneg (formDiscZ a : ℝ)]
  have hsep : (formToPolyQ a).Separable := formToPolyQ_separable_of_qD_ne_zero ha0 hqD
  -- Step 2: Handle small `Y = skewSize σ x₁ x₂ ≤ 2` via `1 = |F(x₁, x₂)| ≤ 5 B Y⁴`.
  let Y : ℝ := skewSize σ x₁ x₂
  by_cases hY_le : Y ≤ 2
  · have hY_nn : 0 ≤ Y := le_trans (by positivity) (le_max_left _ _)
    have h1_le_BY4 : 1 ≤ 5 * B * Y ^ 4 := by
      have hx1_le : |(x₁ : ℝ)| / σ ≤ Y := le_max_left _ _
      have hx2_le : σ * |(x₂ : ℝ)| ≤ Y := le_max_right _ _
      have hterm : ∀ i : Fin 5,
          |(a i : ℝ) * (x₁ : ℝ) ^ (4 - i.val) * (x₂ : ℝ) ^ i.val| ≤ B * Y ^ 4 := by
        intro i
        have hi : i.val ≤ 4 := by omega
        have habs_eq : |(a i : ℝ) * (x₁ : ℝ) ^ (4 - i.val) * (x₂ : ℝ) ^ i.val| =
            (|(a i : ℝ)| * σ ^ (4 - 2 * (i.val : ℤ))) *
              (|(x₁ : ℝ)| / σ) ^ (4 - i.val) * (σ * |(x₂ : ℝ)|) ^ i.val := by
          rw [abs_mul, abs_mul, abs_pow, abs_pow, div_pow, mul_pow]
          have hzpow : σ ^ (4 - 2 * (i.val : ℤ)) * (1 / σ ^ (4 - i.val)) * σ ^ i.val = 1 := by
            rw [← zpow_natCast σ (4 - i.val), ← zpow_natCast σ i.val, one_div, ← zpow_neg,
              ← zpow_add₀ hσ_ne, ← zpow_add₀ hσ_ne]
            have hexp : (4 - 2 * (i.val : ℤ)) + -((4 - i.val : ℕ) : ℤ) + (i.val : ℤ) = 0 := by
              omega
            rw [hexp, zpow_zero]
          have : (|(a i : ℝ)| * σ ^ (4 - 2 * (i.val : ℤ))) *
              (|(x₁ : ℝ)| ^ (4 - i.val) / σ ^ (4 - i.val)) *
              (σ ^ i.val * |(x₂ : ℝ)| ^ i.val) =
              |(a i : ℝ)| * |(x₁ : ℝ)| ^ (4 - i.val) * |(x₂ : ℝ)| ^ i.val *
                (σ ^ (4 - 2 * (i.val : ℤ)) * (1 / σ ^ (4 - i.val)) * σ ^ i.val) := by ring
          rw [this, hzpow, mul_one]
        rw [habs_eq]
        have hc_le : |(a i : ℝ)| * σ ^ (4 - 2 * (i.val : ℤ)) ≤ B := by
          calc |(a i : ℝ)| * σ ^ (4 - 2 * (i.val : ℤ))
              ≤ (B * σ ^ (2 * (i.val : ℤ) - 4)) * σ ^ (4 - 2 * (i.val : ℤ)) :=
                mul_le_mul_of_nonneg_right (hbound i) (zpow_nonneg (le_of_lt hσ) _)
            _ = B * (σ ^ (2 * (i.val : ℤ) - 4) * σ ^ (4 - 2 * (i.val : ℤ))) := by ring
            _ = B * σ ^ (0 : ℤ) := by rw [← zpow_add₀ hσ_ne]; congr 2; omega
            _ = B := by rw [zpow_zero, mul_one]
        calc (|(a i : ℝ)| * σ ^ (4 - 2 * (i.val : ℤ))) *
              (|(x₁ : ℝ)| / σ) ^ (4 - i.val) * (σ * |(x₂ : ℝ)|) ^ i.val
            ≤ B * Y ^ (4 - i.val) * Y ^ i.val := by
              refine mul_le_mul (mul_le_mul hc_le
                (pow_le_pow_left₀ (by positivity) hx1_le _) (by positivity) (le_of_lt hB))
                (pow_le_pow_left₀ (by positivity) hx2_le _) (by positivity) (by positivity)
          _ = B * Y ^ ((4 - i.val) + i.val) := by rw [mul_assoc, ← pow_add]
          _ = B * Y ^ 4 := by rw [Nat.sub_add_cancel hi]
      have heval_R : (1 : ℝ) = ∑ i : Fin 5, (a i : ℝ) * (x₁ : ℝ) ^ (4 - i.val) * (x₂ : ℝ) ^ i.val := by
        have h := congrArg (fun z : ℤ => (z : ℝ)) heval.symm
        dsimp only [qeval] at h
        rw [Fin.sum_univ_five]
        push_cast at h ⊢
        simpa using h
      calc (1 : ℝ) = |∑ i : Fin 5, (a i : ℝ) * (x₁ : ℝ) ^ (4 - i.val) * (x₂ : ℝ) ^ i.val| := by
            rw [← heval_R, abs_one]
        _ ≤ ∑ i : Fin 5, |(a i : ℝ) * (x₁ : ℝ) ^ (4 - i.val) * (x₂ : ℝ) ^ i.val| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 5, B * Y ^ 4 := Finset.sum_le_sum fun i _ => hterm i
        _ = 5 * B * Y ^ 4 := by simp [Finset.sum_const]; ring
    have hB_ge : (1 : ℝ) / 80 ≤ B := by
      have hY4 : Y ^ 4 ≤ 16 := by nlinarith [pow_le_pow_left₀ hY_nn hY_le 4]
      nlinarith
    have hqD_pow : 1 ≤ |(qD a : ℝ)| ^ ((7 : ℝ) / 24 + 1 / 100) :=
      Real.one_le_rpow hqD_ge1 (by norm_num)
    calc Y ≤ 2 := hY_le
      _ = 160 * (1 / 80) * 1 := by norm_num
      _ ≤ C * B * |(qD a : ℝ)| ^ ((7 : ℝ) / 24 + 1 / 100) :=
          mul_le_mul (mul_le_mul (le_max_left _ _) hB_ge (by norm_num) (by positivity))
            hqD_pow zero_le_one (by positivity)
  push Not at hY_le
  have hY2_pos : 0 < Y / 2 := by linarith
  -- Step 3: Construct integers `u₀, v₀` with `u₀ * x₂ - v₀ * x₁ = 1`.
  let A_int : ℤ := a 0 * x₁ ^ 3
  let B_int : ℤ := a 1 * x₁ ^ 3 + a 2 * x₁ ^ 2 * x₂ + a 3 * x₁ * x₂ ^ 2 + a 4 * x₂ ^ 3
  have hAB_eq : x₁ * A_int + x₂ * B_int = 1 := by
    rw [← heval]; dsimp only [qeval, A_int, B_int]; ring
  let u₀ : ℤ := B_int
  let v₀ : ℤ := -A_int
  have hdet : u₀ * x₂ - v₀ * x₁ = 1 := by dsimp only [u₀, v₀]; linarith
  -- Step 4: Splitting field `E`, roots `α` of `formToPolyQ a`, transformed monic `f : ℚ[X]`, roots `β`.
  let E := (formToPolyQ a).SplittingField
  haveI : FiniteDimensional ℚ E := inferInstance
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  haveI : NumberField E := {}
  obtain ⟨α, hα_inj, hsplit⟩ := formToPolyQ_splitting_roots ha0 hsep
  have ha0_E : (a 0 : E) ≠ 0 := by exact_mod_cast ha0
  have hprod_L : (a 0 : E) * ∏ i : Fin 4, ((x₁ : E) - α i * (x₂ : E)) = 1 := by
    have h1 := homogEval_C_mul_prod (a 0 : E) α (x₁ : E) (x₂ : E)
    rw [← hsplit, homogEval_formToPolyQ_map] at h1
    rw [← h1]
    have h2 : (qeval a x₁ x₂ : E) = 1 := by exact_mod_cast heval
    rw [← h2, qeval, Fin.sum_univ_five]
    push_cast
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, map_intCast,
      pow_zero, pow_one, mul_one, show (3 : Fin 5).val = 3 from rfl,
      show (4 : Fin 5).val = 4 from rfl]
    ring
  have hL_ne : ∀ i : Fin 4, (x₁ : E) - α i * (x₂ : E) ≠ 0 := by
    intro i h0
    have h1 : (1 : E) = 0 := by
      rw [← hprod_L, Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]
    exact one_ne_zero h1
  let f : ℚ[X] := ∑ k : Fin 5, Polynomial.C (a k : ℚ) *
    (Polynomial.C (u₀ : ℚ) + Polynomial.C (x₁ : ℚ) * Polynomial.X) ^ (4 - k.val) *
    (Polynomial.C (v₀ : ℚ) + Polynomial.C (x₂ : ℚ) * Polynomial.X) ^ k.val
  let β : Fin 4 → E := fun i => -(((u₀ : E) - α i * (v₀ : E)) / ((x₁ : E) - α i * (x₂ : E)))
  have hβ_sub : ∀ i j : Fin 4,
      β i - β j = -(α i - α j) / (((x₁ : E) - α i * (x₂ : E)) * ((x₁ : E) - α j * (x₂ : E))) := by
    intro i j
    have hdet_E : (u₀ : E) * (x₂ : E) - (v₀ : E) * (x₁ : E) = 1 := by exact_mod_cast hdet
    dsimp only [β]
    rw [neg_sub_neg, div_sub_div _ _ (hL_ne j) (hL_ne i)]
    congr 1
    · linear_combination -(α i - α j) * hdet_E
    · ring
  have hβ_inj : Function.Injective β := by
    intro i j hij
    have h0 : β i - β j = 0 := sub_eq_zero.mpr hij
    rw [hβ_sub, div_eq_zero_iff] at h0
    rcases h0 with h1 | h2
    · exact hα_inj (sub_eq_zero.mp (neg_eq_zero.mp h1))
    · exact False.elim (mul_ne_zero (hL_ne i) (hL_ne j) h2)
  have hf_split : f.map (algebraMap ℚ E) = ∏ i : Fin 4, (Polynomial.X - Polynomial.C (β i)) := by
    let U : E[X] := Polynomial.C (u₀ : E) + Polynomial.C (x₁ : E) * Polynomial.X
    let V : E[X] := Polynomial.C (v₀ : E) + Polynomial.C (x₂ : E) * Polynomial.X
    have h1 := homogEval_C_mul_prod (Polynomial.C (a 0 : E)) (fun i => Polynomial.C (α i)) U V
    have hmap_C : (formToPolyQ a).map (Polynomial.C.comp (algebraMap ℚ E)) =
        Polynomial.C (Polynomial.C (a 0 : E)) *
          ∏ i : Fin 4, (Polynomial.X - Polynomial.C (Polynomial.C (α i))) := by
      rw [← Polynomial.map_map, hsplit]
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub,
        Polynomial.map_X]
    rw [← hmap_C, homogEval_formToPolyQ_map] at h1
    have hsum_eq : (∑ k : Fin 5, Polynomial.C (a k : E) * U ^ (4 - k.val) * V ^ k.val) =
        Polynomial.C (a 0 : E) * ∏ i : Fin 4, (U - Polynomial.C (α i) * V) := by
      simpa using h1
    have hf_map : f.map (algebraMap ℚ E) =
        Polynomial.C (a 0 : E) * ∏ i : Fin 4, (U - Polynomial.C (α i) * V) := by
      rw [← hsum_eq]
      dsimp only [f, U, V]
      simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add]
    have hfac : ∀ i : Fin 4,
        U - Polynomial.C (α i) * V =
          Polynomial.C ((x₁ : E) - α i * (x₂ : E)) * (Polynomial.X - Polynomial.C (β i)) := by
      intro i
      dsimp only [U, V, β]
      have hmul_c : ((x₁ : E) - α i * (x₂ : E)) *
          (((u₀ : E) - α i * (v₀ : E)) / ((x₁ : E) - α i * (x₂ : E))) =
          (u₀ : E) - α i * (v₀ : E) := mul_div_cancel₀ _ (hL_ne i)
      have hmul_neg : ((x₁ : E) - α i * (x₂ : E)) *
          (-(((u₀ : E) - α i * (v₀ : E)) / ((x₁ : E) - α i * (x₂ : E)))) =
          -((u₀ : E) - α i * (v₀ : E)) := by rw [mul_neg, hmul_c]
      rw [mul_sub, ← map_mul, hmul_neg, Polynomial.C_neg, sub_neg_eq_add]
      simp only [map_sub, map_mul]
      ring
    rw [hf_map]
    simp_rw [hfac, Finset.prod_mul_distrib, ← map_prod]
    rw [← mul_assoc, ← map_mul, hprod_L, map_one, one_mul]
  have hf_monic : f.Monic := by
    have hmonE : (f.map (algebraMap ℚ E)).Monic := by
      rw [hf_split]
      exact Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (β i)
    rwa [Polynomial.Monic, Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ E).injective,
      ← map_one (algebraMap ℚ E), (algebraMap ℚ E).injective.eq_iff] at hmonE
  have hf_deg : f.natDegree = 4 := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ E).injective, hf_split,
      Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (β i)]
    simp
  have hf_sep : f.Separable := by
    have hsepE : (f.map (algebraMap ℚ E)).Separable := by
      rw [hf_split, Polynomial.separable_prod_X_sub_C_iff']
      exact hβ_inj.injOn
    exact (Polynomial.separable_map (algebraMap ℚ E)).mp hsepE
  -- Step 5: Discriminant identity `f.discr = (formDiscZ a : ℚ)`.
  let Δ_E : E := ∏ i : Fin 4, ∏ j ∈ Finset.univ.erase i, (β i - β j)
  have hΔ_E_ne : Δ_E ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (fun heq => (Finset.ne_of_mem_erase hj).symm (hβ_inj heq))
  have hf_discr_E : algebraMap ℚ E f.discr = Δ_E := by
    have h1 := discr_eq_prod_sub (by omega : 1 ≤ 4) (1 : E) one_ne_zero β
    dsimp only at h1
    rw [Polynomial.C_1, one_mul, one_pow, one_mul, ← hf_split,
      ← discr_map_of_injective (algebraMap ℚ E) (algebraMap ℚ E).injective
        (by rw [hf_deg]; omega)] at h1
    simpa [show (-1 : E) ^ (4 * (4 - 1) / 2) = 1 by norm_num] using h1
  have hΔ_E_eq : Δ_E = algebraMap ℚ E (formDiscZ a : ℚ) := by
    have hL_prod_pow : ∏ i : Fin 4, ∏ j ∈ Finset.univ.erase i,
        (((x₁ : E) - α i * (x₂ : E)) * ((x₁ : E) - α j * (x₂ : E))) =
        (∏ i : Fin 4, ((x₁ : E) - α i * (x₂ : E))) ^ 6 := by
      let Lf : Fin 4 → E := fun i => (x₁ : E) - α i * (x₂ : E)
      change ∏ i : Fin 4, ∏ j ∈ Finset.univ.erase i, (Lf i * Lf j) = (∏ i : Fin 4, Lf i) ^ 6
      have h1 : ∀ i : Fin 4, ∏ j ∈ Finset.univ.erase i, (Lf i * Lf j) =
          Lf i ^ 3 * ∏ j ∈ Finset.univ.erase i, Lf j := fun i => by
        rw [Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow]
      have hdouble : ∏ i : Fin 4, ∏ j ∈ Finset.univ.erase i, Lf j = (∏ i : Fin 4, Lf i) ^ 3 := by
        have hne : ∏ i : Fin 4, Lf i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hL_ne i
        have hmul : (∏ i : Fin 4, Lf i) * ∏ i : Fin 4, ∏ j ∈ Finset.univ.erase i, Lf j =
            (∏ i : Fin 4, Lf i) ^ 4 := by
          rw [← Finset.prod_mul_distrib]
          have hstep : ∀ i : Fin 4, Lf i * ∏ j ∈ Finset.univ.erase i, Lf j = ∏ j : Fin 4, Lf j :=
            fun i => Finset.mul_prod_erase Finset.univ Lf (Finset.mem_univ i)
          simp_rw [hstep, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [show (∏ i : Fin 4, Lf i) ^ 4 = (∏ i : Fin 4, Lf i) * (∏ i : Fin 4, Lf i) ^ 3 by ring]
          at hmul
        exact mul_left_cancel₀ hne hmul
      rw [hdouble]; ring
    have hneg_prod : ∏ i : Fin 4, ∏ j ∈ Finset.univ.erase i, -(α i - α j) =
        ∏ i : Fin 4, ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
      have h1 : ∀ i : Fin 4, ∏ j ∈ Finset.univ.erase i, -(α i - α j) =
          (-1 : E) ^ 3 * ∏ j ∈ Finset.univ.erase i, (α i - α j) := fun i => by
        rw [Finset.prod_neg, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    have hdisc_F_E : algebraMap ℚ E (formDiscZ a : ℚ) =
        (a 0 : E) ^ 6 * ∏ i : Fin 4, ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
      have h1 := discr_eq_prod_sub (by omega : 1 ≤ 4) (a 0 : E) ha0_E α
      dsimp only at h1
      rw [← hsplit,
        ← discr_map_of_injective (algebraMap ℚ E) (algebraMap ℚ E).injective
          (by rw [formToPolyQ_natDegree ha0]; omega),
        ← formDiscZ_cast_eq ha0] at h1
      simpa [show (-1 : E) ^ (4 * (4 - 1) / 2) = 1 by norm_num] using h1
    dsimp only [Δ_E]
    simp_rw [hβ_sub, Finset.prod_div_distrib, hL_prod_pow, hneg_prod]
    have hP_ne : (∏ i : Fin 4, ((x₁ : E) - α i * (x₂ : E))) ^ 6 ≠ 0 :=
      pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hL_ne i)
    rw [div_eq_iff hP_ne, hdisc_F_E]
    have hprod6 : (a 0 : E) ^ 6 * (∏ i : Fin 4, ((x₁ : E) - α i * (x₂ : E))) ^ 6 = 1 := by
      rw [← mul_pow, hprod_L, one_pow]
    linear_combination (∏ i : Fin 4, ∏ j ∈ Finset.univ.erase i, (α i - α j)) * hprod6.symm
  have hf_discr : f.discr = (formDiscZ a : ℚ) :=
    (algebraMap ℚ E).injective (hf_discr_E.trans hΔ_E_eq)
  -- Step 6: Good reduction outside `S = primes dividing formDiscZ a` and `line_diffHeight_bound`.
  have hdisc_O_ne : (formDiscZ a : 𝓞 ℚ) ≠ 0 := by exact_mod_cast hdisc_ne
  obtain ⟨S, hS_not_dvd, hS_log_le⟩ := exists_bad_primes_finset hdisc_O_ne
  have hgood := quartic_good_reduction a x₁ x₂ u₀ v₀ f rfl hf_monic hf_deg hf_discr S hS_not_dvd
  have hheight_upper := line_diffHeight_bound hAlpoge (by omega : 4 ≤ s)
    (by rw [Module.finrank_self]; omega : Module.finrank ℚ ℚ ≤ s)
    f hf_monic hf_sep β hf_split S hgood
  -- Step 7: Product-formula + skewed Cramér–Mahler lower bound on `diffHeight β / [E : ℚ]`.
  haveI : Nonempty (Fin 4 × Fin 4) := ⟨(0, 0)⟩
  let tuple : Fin 4 × Fin 4 → E := fun p => β p.1 - β p.2
  have htuple_ne : tuple ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (0, 1)
    dsimp only [tuple] at h1
    have heq := congrArg Fin.val (hβ_inj (sub_eq_zero.mp h1))
    simp at heq
  have hmulH := NumberField.mulHeight_eq htuple_ne
  have hfin_supp_Δ : (fun w : NumberField.FinitePlace E => w Δ_E).HasFiniteMulSupport :=
    NumberField.FinitePlace.hasFiniteMulSupport hΔ_E_ne
  have hfin_supp_sup :
      (fun w : NumberField.FinitePlace E => ⨆ p, w (tuple p)).HasFiniteMulSupport := by
    let S₀ : Set (NumberField.FinitePlace E) :=
      ⋃ p : {p : Fin 4 × Fin 4 // tuple p ≠ 0},
        Function.mulSupport (fun w : NumberField.FinitePlace E => w (tuple p.1))
    have hS0_fin : S₀.Finite :=
      Set.finite_iUnion fun p => NumberField.FinitePlace.hasFiniteMulSupport p.2
    refine hS0_fin.subset ?_
    intro w hw
    by_contra hnot; apply hw
    have hall : ∀ p : Fin 4 × Fin 4, w (tuple p) ≤ 1 := fun p => by
      by_cases hp : tuple p = 0
      · simp [hp]
      · have h1 : w (tuple p) = 1 := by
          by_contra hne; apply hnot; exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hne⟩
        linarith
    obtain ⟨p₀, hp₀⟩ : ∃ p : Fin 4 × Fin 4, w (tuple p) = 1 := by
      obtain ⟨p, hp⟩ := Function.ne_iff.mp htuple_ne
      exact ⟨p, by by_contra hne; apply hnot; exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hne⟩⟩
    change (⨆ p, w (tuple p)) = 1
    exact le_antisymm (ciSup_le hall)
      (hp₀ ▸ le_ciSup (f := fun p => w (tuple p)) (Set.finite_range _).bddAbove p₀)
  have hfin_le : ∏ᶠ w : NumberField.FinitePlace E, w Δ_E ≤
      (∏ᶠ w : NumberField.FinitePlace E, ⨆ p, w (tuple p)) ^ 12 := by
    let Sfin : Finset (NumberField.FinitePlace E) :=
      hfin_supp_Δ.toFinset ∪ hfin_supp_sup.toFinset
    have h1 : ∏ᶠ w : NumberField.FinitePlace E, w Δ_E = ∏ w ∈ Sfin, w Δ_E :=
      finprod_eq_prod_of_mulSupport_subset _ fun w hw =>
        Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin_supp_Δ.mem_toFinset.mpr hw))
    have h2 : ∏ᶠ w : NumberField.FinitePlace E, ⨆ p, w (tuple p) =
        ∏ w ∈ Sfin, ⨆ p, w (tuple p) :=
      finprod_eq_prod_of_mulSupport_subset _ fun w hw =>
        Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin_supp_sup.mem_toFinset.mpr hw))
    rw [h1, h2, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun w _ => AbsoluteValue.nonneg w.1 Δ_E) fun w _ => ?_
    dsimp only [Δ_E]
    rw [map_prod]
    calc ∏ i : Fin 4, w (∏ j ∈ Finset.univ.erase i, (β i - β j))
        = ∏ i : Fin 4, ∏ j ∈ Finset.univ.erase i, w (β i - β j) :=
          Finset.prod_congr rfl fun i _ => map_prod w _ _
      _ ≤ ∏ i : Fin 4, ∏ _j ∈ Finset.univ.erase i, (⨆ p, w (tuple p)) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => AbsoluteValue.nonneg w.1 _)
            fun i _ => Finset.prod_le_prod₀ (fun _ _ => AbsoluteValue.nonneg w.1 _) fun j _ =>
              le_ciSup (f := fun p => w (tuple p)) (Set.finite_range _).bddAbove (i, j)
      _ = (⨆ p, w (tuple p)) ^ 12 := by
          simp [Finset.prod_const, Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin,
            ← pow_mul]
  have hprod_formula := NumberField.prod_abs_eq_one hΔ_E_ne
  have hfin_Δ_eq : ∏ᶠ w : NumberField.FinitePlace E, w Δ_E =
      (∏ v : NumberField.InfinitePlace E, (v Δ_E) ^ v.mult)⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod_formula
  -- Skewed Cramér–Mahler bound at each infinite place `v` of `E`.
  let L_arch : ℝ := Δ ^ ((1 : ℝ) / 2) / (C_c * B) ^ 2 * (Y / 2) ^ 2
  have hLarch_pos : 0 < L_arch := by positivity
  have hv_bounds : ∀ v : NumberField.InfinitePlace E,
      L_arch ≤ (⨆ p, v (tuple p)) ∧ v Δ_E = Δ := by
    intro v
    let φ : E →+* ℂ := v.embedding
    have hv_eq : ∀ z : E, v z = ‖φ z‖ := fun z =>
      (NumberField.InfinitePlace.norm_embedding_eq v z).symm
    have hv_Δ : v Δ_E = Δ := by
      rw [hv_eq, hΔ_E_eq]
      change ‖φ (formDiscZ a : E)‖ = |(formDiscZ a : ℝ)|
      simp
    refine ⟨?_, hv_Δ⟩
    let σC : ℂ := (σ : ℂ)
    have hσC_ne : σC ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_ne
    have hσC_norm : ‖σC‖ = σ := by
      change ‖(σ : ℂ)‖ = σ
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hσ)]
    let a' : ℂ := (a 0 : ℂ) * σC ^ 4
    let α' : Fin 4 → ℂ := fun i => φ (α i) / σC ^ 2
    let x' : ℂ := (x₁ : ℂ) / σC
    let y' : ℂ := σC * (x₂ : ℂ)
    have ha'_ne : a' ≠ 0 := mul_ne_zero (by exact_mod_cast ha0) (pow_ne_zero 4 hσC_ne)
    have hL'_eq : ∀ i : Fin 4, x' - α' i * y' = (φ ((x₁ : E) - α i * (x₂ : E))) / σC := fun i => by
      dsimp only [x', α', y']
      simp only [map_sub, map_mul, map_intCast]
      field_simp [hσC_ne]
    have hL'_ne : ∀ i : Fin 4, x' - α' i * y' ≠ 0 := fun i => by
      rw [hL'_eq]
      exact div_ne_zero ((map_ne_zero φ).mpr (hL_ne i)) hσC_ne
    have hM_ge : ∀ i j : Fin 4, i ≠ j →
        ‖α' i - α' j‖ / (‖x' - α' i * y'‖ * ‖x' - α' j * y'‖) ≤ ⨆ p, v (tuple p) := by
      intro i j _
      have heq : ‖α' i - α' j‖ / (‖x' - α' i * y'‖ * ‖x' - α' j * y'‖) = v (tuple (i, j)) := by
        rw [hv_eq]
        dsimp only [tuple]
        rw [hβ_sub, hL'_eq i, hL'_eq j]
        dsimp only [α']
        rw [← sub_div, norm_div, norm_div, norm_div, norm_pow, hσC_norm,
          map_div₀, map_neg, map_sub, norm_div, norm_neg,
          map_mul, map_sub, map_mul, map_sub, map_mul, norm_mul]
        have hpos1 : 0 < ‖φ ((x₁ : E) - α i * (x₂ : E))‖ :=
          norm_pos_iff.mpr ((map_ne_zero φ).mpr (hL_ne i))
        have hpos2 : 0 < ‖φ ((x₁ : E) - α j * (x₂ : E))‖ :=
          norm_pos_iff.mpr ((map_ne_zero φ).mpr (hL_ne j))
        have hφ_sub1 : ‖φ (x₁ : E) - φ (α i) * φ (x₂ : E)‖ = ‖φ ((x₁ : E) - α i * (x₂ : E))‖ := by
          simp
        have hφ_sub2 : ‖φ (x₁ : E) - φ (α j) * φ (x₂ : E)‖ = ‖φ ((x₁ : E) - α j * (x₂ : E))‖ := by
          simp
        rw [hφ_sub1, hφ_sub2]
        field_simp [hσ_ne, ne_of_gt hpos1, ne_of_gt hpos2]
      rw [heq]
      exact le_ciSup (f := fun p => v (tuple p)) (Set.finite_range _).bddAbove (i, j)
    have hcram := cramer_mahler_lower_bound (by omega : 3 ≤ 4) a' ha'_ne α' x' y' hL'_ne
      (⨆ p, v (tuple p)) hM_ge
    -- Identify `h_abs' = 1`, `disc_abs' = Δ`, `Y' = Y`.
    have hh_abs_eq : ‖a'‖ * ∏ i : Fin 4, ‖x' - α' i * y'‖ = 1 := by
      have h1 := congrArg (fun z : E => ‖φ z‖) hprod_L
      simp only [map_mul, map_prod, map_one, norm_mul, norm_prod, norm_one] at h1
      have ha0_norm : ‖φ (a 0 : E)‖ = ‖(a 0 : ℂ)‖ := by simp
      rw [ha0_norm] at h1
      dsimp only [a']
      simp_rw [hL'_eq, norm_div, hσC_norm, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [norm_mul, norm_pow, hσC_norm]
      have hσ4 : σ ^ 4 ≠ 0 := pow_ne_zero 4 hσ_ne
      field_simp [hσ4]
      convert h1 using 3
    have hdisc_abs_eq : ‖a'‖ ^ 6 * ∏ i : Fin 4, ∏ j ∈ Finset.univ.erase i, ‖α' i - α' j‖ = Δ := by
      have hdisc_F_E : (formDiscZ a : E) =
          (a 0 : E) ^ 6 * ∏ i : Fin 4, ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
        have h1 := discr_eq_prod_sub (by omega : 1 ≤ 4) (a 0 : E) ha0_E α
        dsimp only at h1
        rw [← hsplit,
          ← discr_map_of_injective (algebraMap ℚ E) (algebraMap ℚ E).injective
            (by rw [formToPolyQ_natDegree ha0]; omega),
          ← formDiscZ_cast_eq ha0] at h1
        simpa [show (-1 : E) ^ (4 * (4 - 1) / 2) = 1 by norm_num] using h1
      have h1 := congrArg (fun z : E => ‖φ z‖) hdisc_F_E
      simp only [map_mul, map_pow, map_prod, map_sub, norm_mul, norm_pow, norm_prod] at h1
      have hΔ_norm : ‖φ (formDiscZ a : E)‖ = Δ := by simp [Δ]
      have ha0_norm : ‖φ (a 0 : E)‖ = ‖(a 0 : ℂ)‖ := by simp
      rw [hΔ_norm, ha0_norm] at h1
      dsimp only [a', α']
      simp_rw [← sub_div, norm_div, norm_pow, hσC_norm, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [norm_mul, norm_pow, hσC_norm, mul_pow]
      have hσ24 : σ ^ 24 ≠ 0 := pow_ne_zero 24 hσ_ne
      calc ‖(a 0 : ℂ)‖ ^ 6 * (σ ^ 4) ^ 6 *
              ((∏ i : Fin 4, ∏ j ∈ Finset.univ.erase i, ‖φ (α i) - φ (α j)‖) /
                ∏ _i : Fin 4, (σ ^ 2) ^ (4 - 1))
          = ‖(a 0 : ℂ)‖ ^ 6 *
              ∏ i : Fin 4, ∏ j ∈ Finset.univ.erase i, ‖φ (α i) - φ (α j)‖ := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            field_simp [hσ24]
            ring
        _ = Δ := h1.symm
    have hY_eq : max ‖x'‖ ‖y'‖ = Y := by
      dsimp only [x', y', Y, skewSize]
      rw [norm_div, norm_mul, hσC_norm]
      simp
    -- Bound `c' ≤ 4 * √5 * B = C_c * B` via Landau on the skewed quartic polynomial!
    let P' : ℂ[X] := Polynomial.C a' * ∏ i : Fin 4, (Polynomial.X - Polynomial.C (α' i))
    have hP'_coeff : ∀ k ∈ Finset.range 5,
        ‖P'.coeff k‖ ≤ B := by
      intro k hk
      have hk_le : k ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hP'_eq : P' = Polynomial.C (σC ^ (-4 : ℤ)) *
          ((formToPolyQ a).map (φ.comp (algebraMap ℚ E))).comp
            (Polynomial.C (σC ^ (2 : ℕ)) * Polynomial.X) := by
        rw [← Polynomial.map_map, hsplit]
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub,
          Polynomial.map_X, map_intCast, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.X_comp]
        have hfac : ∀ i : Fin 4,
            Polynomial.C (σC ^ (2 : ℕ)) * Polynomial.X - Polynomial.C (φ (α i)) =
              Polynomial.C (σC ^ (2 : ℕ)) * (Polynomial.X - Polynomial.C (α' i)) := fun i => by
          dsimp only [α']
          rw [mul_sub, ← map_mul, mul_div_cancel₀ _ (pow_ne_zero 2 hσC_ne)]
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← map_pow]
        dsimp only [P', a']
        have hc_eq : σC ^ (-4 : ℤ) * ((a 0 : ℂ) * (σC ^ (2 : ℕ)) ^ 4) = (a 0 : ℂ) * σC ^ 4 := by
          have : σC ^ (-4 : ℤ) * (σC ^ (2 : ℕ)) ^ 4 = σC ^ 4 := by
            rw [← pow_mul, ← zpow_natCast σC (2 * 4), ← zpow_add₀ hσC_ne,
              show (-4 : ℤ) + (2 * 4 : ℕ) = (4 : ℕ) by norm_num, zpow_natCast]
          calc σC ^ (-4 : ℤ) * ((a 0 : ℂ) * (σC ^ (2 : ℕ)) ^ 4)
              = (a 0 : ℂ) * (σC ^ (-4 : ℤ) * (σC ^ (2 : ℕ)) ^ 4) := by ring
            _ = (a 0 : ℂ) * σC ^ 4 := by rw [this]
        calc Polynomial.C ((a 0 : ℂ) * σC ^ 4) *
                ∏ i : Fin 4, (Polynomial.X - Polynomial.C (α' i))
            = Polynomial.C (σC ^ (-4 : ℤ) * ((a 0 : ℂ) * (σC ^ (2 : ℕ)) ^ 4)) *
                ∏ i : Fin 4, (Polynomial.X - Polynomial.C (α' i)) := by rw [hc_eq]
          _ = _ := by
            have hmap_a0 : Polynomial.map φ (a 0 : E[X]) = Polynomial.C (a 0 : ℂ) := by
              rw [show (a 0 : E[X]) = Polynomial.C (a 0 : E) by simp, Polynomial.map_C]
              simp
            rw [hmap_a0, Polynomial.C_comp]
            simp only [map_mul]
            ring
      have hP'_coeff_eq : P'.coeff k =
          (a ⟨4 - k, by omega⟩ : ℂ) * σC ^ (4 - 2 * ((4 - k : ℕ) : ℤ)) := by
        rw [hP'_eq, Polynomial.coeff_C_mul]
        have hcomp_coeff : ∀ (p : ℂ[X]) (c : ℂ) (m : ℕ),
            (p.comp (Polynomial.C c * Polynomial.X)).coeff m = p.coeff m * c ^ m := by
          intro p c m
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ =>
            rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, add_mul]
          | monomial r b =>
            rw [Polynomial.monomial_comp, mul_pow, ← map_pow, mul_comm (Polynomial.C (c ^ r)),
              ← mul_assoc, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul_X_pow,
              Polynomial.coeff_monomial]
            by_cases hmr : r = m
            · subst hmr; simp
            · simp [Ne.symm hmr]
        rw [hcomp_coeff, Polynomial.coeff_map, formToPolyQ_coeff a k hk_le]
        have hmap_int : (φ.comp (algebraMap ℚ E)) (a ⟨4 - k, by omega⟩ : ℚ) =
            (a ⟨4 - k, by omega⟩ : ℂ) := by simp
        rw [hmap_int]
        have hpow_eq : σC ^ (-4 : ℤ) * (σC ^ (2 : ℕ)) ^ k = σC ^ (4 - 2 * ((4 - k : ℕ) : ℤ)) := by
          rw [← pow_mul, ← zpow_natCast σC (2 * k), ← zpow_add₀ hσC_ne]
          congr 1; omega
        calc σC ^ (-4 : ℤ) * ((a ⟨4 - k, by omega⟩ : ℂ) * (σC ^ (2 : ℕ)) ^ k)
            = (a ⟨4 - k, by omega⟩ : ℂ) * (σC ^ (-4 : ℤ) * (σC ^ (2 : ℕ)) ^ k) := by ring
          _ = (a ⟨4 - k, by omega⟩ : ℂ) * σC ^ (4 - 2 * ((4 - k : ℕ) : ℤ)) := by rw [hpow_eq]
      rw [hP'_coeff_eq, norm_mul, Complex.norm_intCast, norm_zpow, hσC_norm]
      calc |(a ⟨4 - k, by omega⟩ : ℝ)| * σ ^ (4 - 2 * ((4 - k : ℕ) : ℤ))
          ≤ (B * σ ^ (2 * ((4 - k : ℕ) : ℤ) - 4)) * σ ^ (4 - 2 * ((4 - k : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_right (hbound ⟨4 - k, by omega⟩) (zpow_nonneg (le_of_lt hσ) _)
        _ = B := by
            rw [mul_assoc, ← zpow_add₀ hσ_ne,
              show 2 * ((4 - k : ℕ) : ℤ) - 4 + (4 - 2 * ((4 - k : ℕ) : ℤ)) = 0 by omega,
              zpow_zero, mul_one]
    have hc_le : ‖a'‖ * ∏ i : Fin 4, Real.sqrt (1 + ‖α' i‖ ^ 2) ≤ C_c * B := by
      have hsqrt_le : ∀ i : Fin 4,
          Real.sqrt (1 + ‖α' i‖ ^ 2) ≤ Real.sqrt 2 * max 1 ‖α' i‖ := fun i => by
        rw [← Real.sqrt_sq (le_trans zero_le_one (le_max_left 1 ‖α' i‖)),
          ← Real.sqrt_mul (by norm_num)]
        refine Real.sqrt_le_sqrt ?_
        have h1 : (1 : ℝ) ≤ max 1 ‖α' i‖ := le_max_left _ _
        have h2 : ‖α' i‖ ≤ max 1 ‖α' i‖ := le_max_right _ _
        have hsq1 : (1 : ℝ) ≤ (max 1 ‖α' i‖) ^ 2 := by nlinarith
        have hsq2 : ‖α' i‖ ^ 2 ≤ (max 1 ‖α' i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        linarith
      have hprod_sqrt : ∏ i : Fin 4, Real.sqrt (1 + ‖α' i‖ ^ 2) ≤
          4 * ∏ i : Fin 4, max 1 ‖α' i‖ := by
        calc ∏ i : Fin 4, Real.sqrt (1 + ‖α' i‖ ^ 2)
            ≤ ∏ i : Fin 4, (Real.sqrt 2 * max 1 ‖α' i‖) :=
              Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun i _ => hsqrt_le i
          _ = (Real.sqrt 2) ^ 4 * ∏ i : Fin 4, max 1 ‖α' i‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = 4 * ∏ i : Fin 4, max 1 ‖α' i‖ := by
              have h4 : (Real.sqrt 2) ^ 4 = 4 := by
                calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
                  _ = 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
                  _ = 4 := by norm_num
              rw [h4]
      have hland : ‖a'‖ * ∏ i : Fin 4, max 1 ‖α' i‖ ≤ Real.sqrt 5 * B := by
        refine (landau_inequality a' α').trans ?_
        have hsum_le : ∑ k ∈ Finset.range 5, ‖P'.coeff k‖ ^ 2 ≤ 5 * B ^ 2 := by
          calc ∑ k ∈ Finset.range 5, ‖P'.coeff k‖ ^ 2
              ≤ ∑ _k ∈ Finset.range 5, B ^ 2 :=
                Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _) (hP'_coeff k hk) 2
            _ = 5 * B ^ 2 := by simp [Finset.sum_const]
        calc Real.sqrt (∑ k ∈ Finset.range 5, ‖P'.coeff k‖ ^ 2)
            ≤ Real.sqrt (5 * B ^ 2) := Real.sqrt_le_sqrt hsum_le
          _ = Real.sqrt 5 * B := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt hB)]
      calc ‖a'‖ * ∏ i : Fin 4, Real.sqrt (1 + ‖α' i‖ ^ 2)
          ≤ ‖a'‖ * (4 * ∏ i : Fin 4, max 1 ‖α' i‖) :=
            mul_le_mul_of_nonneg_left hprod_sqrt (norm_nonneg _)
        _ = 4 * (‖a'‖ * ∏ i : Fin 4, max 1 ‖α' i‖) := by ring
        _ ≤ 4 * (Real.sqrt 5 * B) := mul_le_mul_of_nonneg_left hland (by norm_num)
        _ = C_c * B := by dsimp only [C_c]; ring
    have hc_pos : 0 < ‖a'‖ * ∏ i : Fin 4, Real.sqrt (1 + ‖α' i‖ ^ 2) :=
      mul_pos (norm_pos_iff.mpr ha'_ne)
        (Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (by positivity))
    dsimp only [L_arch]
    refine le_trans ?_ hcram
    rw [hh_abs_eq, hdisc_abs_eq, hY_eq, mul_one]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hc_pos 2)
      (pow_le_pow_left₀ (le_of_lt hc_pos) hc_le 2)
  -- Step 8: Combine product formula + `line_diffHeight_bound`.
  have hsum_mult : ∑ v : NumberField.InfinitePlace E, v.mult = Module.finrank ℚ E :=
    NumberField.InfinitePlace.sum_mult_eq
  have hmulH_pow : (L_arch ^ 12 / Δ) ^ Module.finrank ℚ E ≤ (Height.mulHeight tuple) ^ 12 := by
    rw [hmulH, mul_pow (∏ v : NumberField.InfinitePlace E, (⨆ i, v (tuple i)) ^ v.mult)]
    have hinf_le : (L_arch ^ 12) ^ Module.finrank ℚ E ≤
        (∏ v : NumberField.InfinitePlace E, (⨆ p, v (tuple p)) ^ v.mult) ^ 12 := by
      rw [← hsum_mult, ← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ => ?_
      rw [← pow_mul, ← pow_mul, mul_comm v.mult 12]
      exact pow_le_pow_left₀ (le_of_lt hLarch_pos) (hv_bounds v).1 _
    have hinf_Δ_eq : ∏ v : NumberField.InfinitePlace E, (v Δ_E) ^ v.mult =
        Δ ^ Module.finrank ℚ E := by
      rw [← hsum_mult, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun v _ => by rw [(hv_bounds v).2]
    have hfin_ge : (Δ ^ Module.finrank ℚ E)⁻¹ ≤
        (∏ᶠ w : NumberField.FinitePlace E, ⨆ p, w (tuple p)) ^ 12 := by
      rw [← hinf_Δ_eq, ← hfin_Δ_eq]; exact hfin_le
    rw [div_pow, div_eq_mul_inv]
    exact mul_le_mul hinf_le hfin_ge (by positivity)
      (pow_nonneg (Finset.prod_nonneg fun v _ => pow_nonneg
        (le_trans (le_of_lt hLarch_pos) (hv_bounds v).1) _) _)
  have hlog_step : (Module.finrank ℚ E : ℝ) * (12 * Real.log L_arch - Real.log Δ) ≤
      12 * SharpMordell.diffHeight β := by
    have h1 := Real.log_le_log (by positivity) hmulH_pow
    rw [Real.log_pow, Real.log_div (by positivity) (ne_of_gt hΔ_pos), Real.log_pow,
      Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hfinrank_pos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)
  have hdiffH_lower : Real.log L_arch - Real.log Δ / 12 ≤
      SharpMordell.diffHeight β / (Module.finrank ℚ E : ℝ) := by
    rw [le_div_iff₀ hfinrank_pos]
    linarith
  have hbound_upper : SharpMordell.bound S a_s a_s (ack 16 (s + 5)) ≤
      a_s * Real.log Δ + (ack 16 (s + 5) : ℝ) := by
    dsimp only [SharpMordell.bound]
    have hdiscr_Q : Real.log |(NumberField.discr ℚ : ℝ)| = 0 := by
      simp [NumberField.discr_rat]
    have hS_norm_eq : (Ideal.absNorm (Ideal.span ({(formDiscZ a : 𝓞 ℚ)} : Set (𝓞 ℚ))) : ℝ) = Δ := by
      rw [absNorm_span_int_le]
      dsimp only [Δ]
      rw [Nat.cast_natAbs]
      simp
    rw [hdiscr_Q, mul_zero, add_zero]
    rw [hS_norm_eq] at hS_log_le
    have ha_s_nn : 0 ≤ a_s := by dsimp only [a_s]; positivity
    linarith [mul_le_mul_of_nonneg_left hS_log_le ha_s_nn]
  have hchain : Real.log L_arch - Real.log Δ / 12 ≤
      a_s * Real.log Δ + (ack 16 (s + 5) : ℝ) :=
    hdiffH_lower.trans (hheight_upper.trans hbound_upper)
  have hlog_L : Real.log L_arch =
      (1 / 2 : ℝ) * Real.log Δ - 2 * Real.log (C_c * B) + 2 * Real.log (Y / 2) := by
    dsimp only [L_arch]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_rpow hΔ_pos, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlogY : Real.log (Y / 2) ≤
      Real.log (C_c * B * Real.exp ((ack 16 (s + 5) : ℝ) / 2) * Δ ^ ((7 : ℝ) / 24 + 1 / 100)) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp, Real.log_rpow hΔ_pos]
    dsimp only [a_s, s] at hchain
    rw [hlog_L] at hchain
    linarith
  have hY_div_le : Y / 2 ≤
      C_c * B * Real.exp ((ack 16 (s + 5) : ℝ) / 2) * Δ ^ ((7 : ℝ) / 24 + 1 / 100) := by
    rwa [← Real.log_le_log_iff hY2_pos (by positivity)]
  have hΔ_pow_le : Δ ^ ((7 : ℝ) / 24 + 1 / 100) ≤
      |(qD a : ℝ)| ^ ((7 : ℝ) / 24 + 1 / 100) :=
    Real.rpow_le_rpow (le_of_lt hΔ_pos) hΔ_le_qD (by norm_num)
  calc Y = 2 * (Y / 2) := by ring
    _ ≤ 2 * (C_c * B * Real.exp ((ack 16 (s + 5) : ℝ) / 2) *
          Δ ^ ((7 : ℝ) / 24 + 1 / 100)) := by linarith
    _ = (2 * C_c * Real.exp ((ack 16 (s + 5) : ℝ) / 2)) * B *
          Δ ^ ((7 : ℝ) / 24 + 1 / 100) := by ring
    _ ≤ C * B * |(qD a : ℝ)| ^ ((7 : ℝ) / 24 + 1 / 100) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hB))
          hΔ_pow_le (by positivity) (by positivity)

end

end SilvermanElliptic
