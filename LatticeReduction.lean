module

public import Mathlib

/-! # LatticeReduction: Gauss reduction of a unimodular planar lattice (Proposition 5.3(1)) —
`h m = k₁ · diag(s⁻¹, ±s) · (1 u; 0 1)` with `m ∈ GL₂(ℤ)`, `k₁` a rotation, `s⁴ ≥ 3/4`, `|u| ≤ 1/2` -/

@[expose] public section

namespace SilvermanElliptic

/-- Squared Euclidean norm of the image of `(a, b) ∈ ℤ²` under the real matrix
`h = (h₁₁ h₁₂; h₂₁ h₂₂)`. -/
private def latticeSqNorm (h₁₁ h₁₂ h₂₁ h₂₂ : ℝ) (a b : ℤ) : ℝ :=
  (h₁₁ * a + h₁₂ * b) ^ 2 + (h₂₁ * a + h₂₂ * b) ^ 2

/-- Cramer's rule gives explicit coordinate bounds for any vector with bounded image norm. -/
private lemma coord_sq_bound {h₁₁ h₁₂ h₂₁ h₂₂ : ℝ}
    (hdet : h₁₁ * h₂₂ - h₁₂ * h₂₁ = 1 ∨ h₁₁ * h₂₂ - h₁₂ * h₂₁ = -1)
    (a b : ℤ) :
    (a : ℝ) ^ 2 ≤ (h₂₂ ^ 2 + h₁₂ ^ 2) * latticeSqNorm h₁₁ h₁₂ h₂₁ h₂₂ a b ∧
    (b : ℝ) ^ 2 ≤ (h₂₁ ^ 2 + h₁₁ ^ 2) * latticeSqNorm h₁₁ h₁₂ h₂₁ h₂₂ a b := by
  unfold latticeSqNorm
  set w₁ : ℝ := h₁₁ * a + h₁₂ * b
  set w₂ : ℝ := h₂₁ * a + h₂₂ * b
  have ⟨ha, hb⟩ : (a : ℝ) ^ 2 = (h₂₂ * w₁ - h₁₂ * w₂) ^ 2 ∧
      (b : ℝ) ^ 2 = (-h₂₁ * w₁ + h₁₁ * w₂) ^ 2 := by
    rcases hdet with hd | hd
    · exact ⟨by congr 1; dsimp [w₁, w₂]; linear_combination -(a : ℝ) * hd,
             by congr 1; dsimp [w₁, w₂]; linear_combination -(b : ℝ) * hd⟩
    · exact ⟨by have : (a : ℝ) = -(h₂₂ * w₁ - h₁₂ * w₂) := by
                  dsimp [w₁, w₂]; linear_combination (a : ℝ) * hd
                rw [this]; ring,
             by have : (b : ℝ) = -(-h₂₁ * w₁ + h₁₁ * w₂) := by
                  dsimp [w₁, w₂]; linear_combination (b : ℝ) * hd
                rw [this]; ring⟩
  exact ⟨by rw [ha]; nlinarith only [sq_nonneg (h₂₂ * w₂ + h₁₂ * w₁)],
         by rw [hb]; nlinarith only [sq_nonneg (h₂₁ * w₂ + h₁₁ * w₁)]⟩

/-- A nonzero integer vector has strictly positive image squared norm when `det h = ±1`. -/
private lemma latticeSqNorm_pos {h₁₁ h₁₂ h₂₁ h₂₂ : ℝ}
    (hdet : h₁₁ * h₂₂ - h₁₂ * h₂₁ = 1 ∨ h₁₁ * h₂₂ - h₁₂ * h₂₁ = -1)
    {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0) :
    0 < latticeSqNorm h₁₁ h₁₂ h₂₁ h₂₂ a b := by
  have hnonneg : 0 ≤ latticeSqNorm h₁₁ h₁₂ h₂₁ h₂₂ a b := by
    unfold latticeSqNorm; positivity
  have ⟨ha, hb⟩ := coord_sq_bound hdet a b
  by_contra h
  push Not at h
  have hzero : latticeSqNorm h₁₁ h₁₂ h₂₁ h₂₂ a b = 0 := le_antisymm h hnonneg
  rw [hzero, mul_zero] at ha hb
  have ha0 : a = 0 := by exact_mod_cast (sq_eq_zero_iff.mp (le_antisymm ha (sq_nonneg _)))
  have hb0 : b = 0 := by exact_mod_cast (sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _)))
  exact hne.elim (fun h => h ha0) (fun h => h hb0)

/-- Existence of a shortest nonzero vector in the lattice `h ℤ²`. -/
private lemma exists_shortest_vec {h₁₁ h₁₂ h₂₁ h₂₂ : ℝ}
    (hdet : h₁₁ * h₂₂ - h₁₂ * h₂₁ = 1 ∨ h₁₁ * h₂₂ - h₁₂ * h₂₁ = -1) :
    ∃ m₁₁ m₂₁ : ℤ, (m₁₁ ≠ 0 ∨ m₂₁ ≠ 0) ∧
      ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
        latticeSqNorm h₁₁ h₁₂ h₂₁ h₂₂ m₁₁ m₂₁ ≤ latticeSqNorm h₁₁ h₁₂ h₂₁ h₂₂ a b := by
  set R : ℝ := latticeSqNorm h₁₁ h₁₂ h₂₁ h₂₂ 1 0
  have hR : 0 ≤ R := by unfold R latticeSqNorm; positivity
  set M : ℝ := (h₁₁ ^ 2 + h₁₂ ^ 2 + h₂₁ ^ 2 + h₂₂ ^ 2) * R
  have hM : 0 ≤ M := by positivity
  set B : ℤ := ⌈M⌉
  have hB : 0 ≤ B := Int.ceil_nonneg hM
  have hmem_of_le : ∀ a b : ℤ, latticeSqNorm h₁₁ h₁₂ h₂₁ h₂₂ a b ≤ R →
      a ∈ Finset.Icc (-B) B ∧ b ∈ Finset.Icc (-B) B := by
    intro a b hle
    have ⟨ha, hb⟩ := coord_sq_bound hdet a b
    have ha_le : (a : ℝ) ^ 2 ≤ (B : ℝ) := by
      have h1 : (h₂₂ ^ 2 + h₁₂ ^ 2) * latticeSqNorm h₁₁ h₁₂ h₂₁ h₂₂ a b ≤ M := by
        dsimp [M]; nlinarith [sq_nonneg h₁₁, sq_nonneg h₂₁]
      exact ha.trans (h1.trans (Int.le_ceil M))
    have hb_le : (b : ℝ) ^ 2 ≤ (B : ℝ) := by
      have h1 : (h₂₁ ^ 2 + h₁₁ ^ 2) * latticeSqNorm h₁₁ h₁₂ h₂₁ h₂₂ a b ≤ M := by
        dsimp [M]; nlinarith [sq_nonneg h₁₂, sq_nonneg h₂₂]
      exact hb.trans (h1.trans (Int.le_ceil M))
    have haZ : a ^ 2 ≤ B := by exact_mod_cast ha_le
    have hbZ : b ^ 2 ≤ B := by exact_mod_cast hb_le
    have hbound : ∀ x : ℤ, x ^ 2 ≤ B → -B ≤ x ∧ x ≤ B := fun x hx => by
      by_cases hx0 : x = 0
      · subst hx0; omega
      · have hx1 : 1 ≤ x ∨ x ≤ -1 := by omega
        rcases hx1 with hxp | hxn
        · exact ⟨by nlinarith only [hx, hxp], by nlinarith only [hx, hxp]⟩
        · exact ⟨by nlinarith only [hx, hxn], by nlinarith only [hx, hxn]⟩
    exact ⟨Finset.mem_Icc.mpr (hbound a haZ), Finset.mem_Icc.mpr (hbound b hbZ)⟩
  set S : Finset (ℤ × ℤ) :=
    (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).erase (0, 0)
  have h10_mem : ((1 : ℤ), (0 : ℤ)) ∈ S := by
    rw [Finset.mem_erase, Finset.mem_product]
    exact ⟨by decide, hmem_of_le 1 0 le_rfl⟩
  obtain ⟨⟨m₁₁, m₂₁⟩, hm_mem, hm_min⟩ :=
    Finset.exists_min_image S (fun p => latticeSqNorm h₁₁ h₁₂ h₂₁ h₂₂ p.1 p.2) ⟨(1, 0), h10_mem⟩
  have hm_ne : m₁₁ ≠ 0 ∨ m₂₁ ≠ 0 := by
    rw [Finset.mem_erase] at hm_mem
    by_contra h
    push Not at h
    exact hm_mem.1 (Prod.ext h.1 h.2)
  refine ⟨m₁₁, m₂₁, hm_ne, fun a b hne => ?_⟩
  by_cases hle : latticeSqNorm h₁₁ h₁₂ h₂₁ h₂₂ a b ≤ R
  · have hab_mem : (a, b) ∈ S := by
      rw [Finset.mem_erase, Finset.mem_product]
      refine ⟨?_, hmem_of_le a b hle⟩
      intro heq
      have ha0 : a = 0 := congrArg Prod.fst heq
      have hb0 : b = 0 := congrArg Prod.snd heq
      exact hne.elim (fun h => h ha0) (fun h => h hb0)
    exact hm_min (a, b) hab_mem
  · push Not at hle
    exact (hm_min (1, 0) h10_mem).trans hle.le

/-- A shortest nonzero vector of `h ℤ²` is primitive (`gcd = 1`). -/
private lemma shortest_vec_gcd_one {h₁₁ h₁₂ h₂₁ h₂₂ : ℝ}
    (hdet : h₁₁ * h₂₂ - h₁₂ * h₂₁ = 1 ∨ h₁₁ * h₂₂ - h₁₂ * h₂₁ = -1)
    {m₁₁ m₂₁ : ℤ} (hm_ne : m₁₁ ≠ 0 ∨ m₂₁ ≠ 0)
    (hm_min : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
      latticeSqNorm h₁₁ h₁₂ h₂₁ h₂₂ m₁₁ m₂₁ ≤ latticeSqNorm h₁₁ h₁₂ h₂₁ h₂₂ a b) :
    Int.gcd m₁₁ m₂₁ = 1 := by
  set g : ℕ := Int.gcd m₁₁ m₂₁
  have hg_pos : 0 < g := by
    rcases hm_ne with h | h
    · exact Int.gcd_pos_of_ne_zero_left m₂₁ h
    · exact Int.gcd_pos_of_ne_zero_right m₁₁ h
  by_contra hne1
  have hg_gt1 : 1 < g := by omega
  have hd1 : (g : ℤ) ∣ m₁₁ := Int.gcd_dvd_left m₁₁ m₂₁
  have hd2 : (g : ℤ) ∣ m₂₁ := Int.gcd_dvd_right m₁₁ m₂₁
  obtain ⟨a, ha⟩ := hd1
  obtain ⟨b, hb⟩ := hd2
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, mul_zero] at ha
    rw [h.2, mul_zero] at hb
    exact hm_ne.elim (fun h1 => h1 ha) (fun h2 => h2 hb)
  have hle := hm_min a b hab_ne
  have hscale : latticeSqNorm h₁₁ h₁₂ h₂₁ h₂₂ m₁₁ m₂₁ =
      (g : ℝ) ^ 2 * latticeSqNorm h₁₁ h₁₂ h₂₁ h₂₂ a b := by
    unfold latticeSqNorm
    rw [ha, hb]
    push_cast
    ring
  have hpos : 0 < latticeSqNorm h₁₁ h₁₂ h₂₁ h₂₂ a b := latticeSqNorm_pos hdet hab_ne
  have hg_sq : (1 : ℝ) < (g : ℝ) ^ 2 := by
    have : (1 : ℝ) < (g : ℝ) := by exact_mod_cast hg_gt1
    nlinarith
  nlinarith

/-- For a real matrix `h = (h₁₁ h₁₂; h₂₁ h₂₂)` with `det h = ±1` there are `m ∈ GL₂(ℤ)`, a unit vector
`e = (e₁, e₂)`, a sign `σ = ±1`, `s ≥ 9/10` and `|u| ≤ 1/2` such that the columns `w₁, w₂` of `h m`
are `w₁ = s⁻¹ e` and `w₂ = u s⁻¹ e + σ s e^⊥` (`e^⊥ = (-e₂, e₁)`): `w₁` is a shortest nonzero vector
of the lattice `h ℤ²` and `w₂` is Gauss-reduced against it. -/
theorem lattice_reduction (h₁₁ h₁₂ h₂₁ h₂₂ : ℝ)
    (hdet : h₁₁ * h₂₂ - h₁₂ * h₂₁ = 1 ∨ h₁₁ * h₂₂ - h₁₂ * h₂₁ = -1) :
    ∃ (m₁₁ m₁₂ m₂₁ m₂₂ : ℤ) (s u e₁ e₂ σ : ℝ),
      (m₁₁ * m₂₂ - m₁₂ * m₂₁ = 1 ∨ m₁₁ * m₂₂ - m₁₂ * m₂₁ = -1) ∧
      e₁ ^ 2 + e₂ ^ 2 = 1 ∧ (σ = 1 ∨ σ = -1) ∧ 9 / 10 ≤ s ∧ |u| ≤ 1 / 2 ∧
      h₁₁ * m₁₁ + h₁₂ * m₂₁ = e₁ / s ∧ h₂₁ * m₁₁ + h₂₂ * m₂₁ = e₂ / s ∧
      h₁₁ * m₁₂ + h₁₂ * m₂₂ = u * e₁ / s - σ * s * e₂ ∧
      h₂₁ * m₁₂ + h₂₂ * m₂₂ = u * e₂ / s + σ * s * e₁ := by
  obtain ⟨m₁₁, m₂₁, hm_ne, hm_min⟩ := exists_shortest_vec hdet
  have hgcd : Int.gcd m₁₁ m₂₁ = 1 := shortest_vec_gcd_one hdet hm_ne hm_min
  -- Bézout gives a unimodular completion (m₁₁ n₁₂; m₂₁ n₂₂) of determinant 1.
  set n₁₂ : ℤ := -Int.gcdB m₁₁ m₂₁
  set n₂₂ : ℤ := Int.gcdA m₁₁ m₂₁
  have hndet : m₁₁ * n₂₂ - n₁₂ * m₂₁ = 1 := by
    have hbez : (Int.gcd m₁₁ m₂₁ : ℤ) =
        m₁₁ * Int.gcdA m₁₁ m₂₁ + m₂₁ * Int.gcdB m₁₁ m₂₁ := Int.gcd_eq_gcd_ab m₁₁ m₂₁
    rw [hgcd] at hbez
    dsimp [n₁₂, n₂₂]
    norm_cast at hbez
    rw [hbez]
    ring
  -- Gauss-reduce the second column by subtracting the nearest integer multiple of the first.
  set w₁x : ℝ := h₁₁ * m₁₁ + h₁₂ * m₂₁
  set w₁y : ℝ := h₂₁ * m₁₁ + h₂₂ * m₂₁
  set v₂x : ℝ := h₁₁ * n₁₂ + h₁₂ * n₂₂
  set v₂y : ℝ := h₂₁ * n₁₂ + h₂₂ * n₂₂
  set N : ℝ := w₁x ^ 2 + w₁y ^ 2
  have hN_pos : 0 < N := latticeSqNorm_pos hdet hm_ne
  set k : ℤ := round ((v₂x * w₁x + v₂y * w₁y) / N)
  set m₁₂ : ℤ := n₁₂ - k * m₁₁
  set m₂₂ : ℤ := n₂₂ - k * m₂₁
  have hmdet : m₁₁ * m₂₂ - m₁₂ * m₂₁ = 1 := by
    dsimp [m₁₂, m₂₂]
    linear_combination hndet
  set w₂x : ℝ := h₁₁ * m₁₂ + h₁₂ * m₂₂
  set w₂y : ℝ := h₂₁ * m₁₂ + h₂₂ * m₂₂
  have hw₂x : w₂x = v₂x - (k : ℝ) * w₁x := by dsimp [w₂x, v₂x, w₁x, m₁₂, m₂₂]; push_cast; ring
  have hw₂y : w₂y = v₂y - (k : ℝ) * w₁y := by dsimp [w₂y, v₂y, w₁y, m₁₂, m₂₂]; push_cast; ring
  -- Orthonormal frame (e, e^⊥), scaling s, shear u, and orientation σ = det h.
  set r : ℝ := Real.sqrt N
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hN_pos
  have hr_sq : r ^ 2 = N := Real.sq_sqrt hN_pos.le
  set s : ℝ := 1 / r
  have hs_pos : 0 < s := by positivity
  set e₁ : ℝ := w₁x / r
  set e₂ : ℝ := w₁y / r
  set u : ℝ := (w₂x * w₁x + w₂y * w₁y) / N
  set σ : ℝ := h₁₁ * h₂₂ - h₁₂ * h₂₁
  have he_unit : e₁ ^ 2 + e₂ ^ 2 = 1 := by
    dsimp [e₁, e₂]
    field_simp
    linarith [hr_sq]
  have hu_bound : |u| ≤ 1 / 2 := by
    have hu_eq : u = (v₂x * w₁x + v₂y * w₁y) / N - (k : ℝ) := by
      dsimp [u]
      rw [hw₂x, hw₂y]
      field_simp
      ring
    rw [hu_eq]
    exact abs_sub_round _
  have hw₁x_eq : w₁x = e₁ / s := by dsimp [e₁, s]; field_simp
  have hw₁y_eq : w₁y = e₂ / s := by dsimp [e₂, s]; field_simp
  have hdet_w : w₁x * w₂y - w₁y * w₂x = σ := by
    have hm_real : (m₁₁ : ℝ) * m₂₂ - m₁₂ * m₂₁ = 1 := by exact_mod_cast hmdet
    dsimp [w₁x, w₁y, w₂x, w₂y, σ]
    linear_combination (h₁₁ * h₂₂ - h₁₂ * h₂₁) * hm_real
  have hw₂x_eq : w₂x = u * e₁ / s - σ * s * e₂ := by
    have hdot : u / s = (w₂x * e₁ + w₂y * e₂) := by
      dsimp [u, s, e₁, e₂]
      rw [← hr_sq]
      field_simp
    have hcross : σ * s = w₁x * w₂y / r - w₁y * w₂x / r := by
      dsimp [s]
      rw [← hdet_w]
      ring
    dsimp [e₁, e₂]
    calc w₂x = w₂x * (e₁ ^ 2 + e₂ ^ 2) := by rw [he_unit, mul_one]
      _ = (w₂x * e₁ + w₂y * e₂) * e₁ - (w₁x * w₂y / r - w₁y * w₂x / r) * e₂ := by
          dsimp [e₁, e₂]; ring
      _ = u * e₁ / s - σ * s * e₂ := by
          rw [← hcross, show u * e₁ / s = (u / s) * e₁ by ring, hdot]
  have hw₂y_eq : w₂y = u * e₂ / s + σ * s * e₁ := by
    have hdot : u / s = (w₂x * e₁ + w₂y * e₂) := by
      dsimp [u, s, e₁, e₂]
      rw [← hr_sq]
      field_simp
    have hcross : σ * s = w₁x * w₂y / r - w₁y * w₂x / r := by
      dsimp [s]
      rw [← hdet_w]
      ring
    dsimp [e₁, e₂]
    calc w₂y = w₂y * (e₁ ^ 2 + e₂ ^ 2) := by rw [he_unit, mul_one]
      _ = (w₂x * e₁ + w₂y * e₂) * e₂ + (w₁x * w₂y / r - w₁y * w₂x / r) * e₁ := by
          dsimp [e₁, e₂]; ring
      _ = u * e₂ / s + σ * s * e₁ := by
          rw [← hcross, show u * e₂ / s = (u / s) * e₂ by ring, hdot]
  -- Minimality of ‖w₁‖² ≤ ‖w₂‖² = u²/s² + s² gives s⁴ ≥ 3/4 > (9/10)⁴.
  have hσ_sq : σ ^ 2 = 1 := by rcases hdet with h | h <;> rw [show σ = _ from rfl, h] <;> norm_num
  have hm2_ne : m₁₂ ≠ 0 ∨ m₂₂ ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hmdet
    norm_num at hmdet
  have hw₂_sq : w₂x ^ 2 + w₂y ^ 2 = u ^ 2 / s ^ 2 + s ^ 2 := by
    rw [hw₂x_eq, hw₂y_eq]
    calc (u * e₁ / s - σ * s * e₂) ^ 2 + (u * e₂ / s + σ * s * e₁) ^ 2
        = (u ^ 2 / s ^ 2 + σ ^ 2 * s ^ 2) * (e₁ ^ 2 + e₂ ^ 2) := by ring
      _ = u ^ 2 / s ^ 2 + s ^ 2 := by rw [hσ_sq, he_unit]; ring
  have hN_eq : N = 1 / s ^ 2 := by
    dsimp [s]
    rw [div_pow, one_pow, one_div_one_div, hr_sq]
  have hmin_w2 : 1 / s ^ 2 ≤ u ^ 2 / s ^ 2 + s ^ 2 := by
    rw [← hN_eq, ← hw₂_sq]
    exact hm_min m₁₂ m₂₂ hm2_ne
  have hs4 : 3 / 4 ≤ s ^ 4 := by
    have hu_sq : u ^ 2 ≤ 1 / 4 := by
      rcases abs_le.mp hu_bound with ⟨h1, h2⟩
      nlinarith only [h1, h2]
    have hmul : 1 ≤ u ^ 2 + s ^ 4 := by
      have hpos : 0 < s ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hmin_w2 hpos.le
      field_simp at this
      linarith only [this]
    linarith only [hu_sq, hmul]
  have hs_lb : 9 / 10 ≤ s := by
    by_contra h
    push Not at h
    have hs2_lt : s ^ 2 < (9 / 10 : ℝ) ^ 2 := by nlinarith only [hs_pos, h]
    have hs4_lt : s ^ 4 < (9 / 10 : ℝ) ^ 4 := by nlinarith only [hs2_lt, sq_nonneg s]
    norm_num at hs4_lt
    linarith only [hs4, hs4_lt]
  exact ⟨m₁₁, m₁₂, m₂₁, m₂₂, s, u, e₁, e₂, σ,
    Or.inl hmdet, he_unit, hdet, hs_lb, hu_bound,
    hw₁x_eq, hw₁y_eq, hw₂x_eq, hw₂y_eq⟩

end SilvermanElliptic
