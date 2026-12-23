module

public import Mathlib
public import SharpMordellDefs

@[expose] public section

open CategoryTheory AlgebraicGeometry Polynomial MvPolynomial HomogeneousLocalization
open scoped Polynomial NumberField

namespace SilvermanElliptic

noncomputable section

/-! ### Section 1: Projective Line `ℙ¹_R` and Standard Affine Charts -/

abbrev P1Graded (R : Type) [CommRing R] : ℕ → Submodule R (MvPolynomial (Fin 2) R) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) R

attribute [local instance] MvPolynomial.gradedAlgebra

local instance instGradedRingP1 (R : Type) [CommRing R] : GradedRing (P1Graded R) :=
  MvPolynomial.gradedAlgebra

/-- The projective line `ℙ¹_R = Proj R[X₀, X₁]`. -/
abbrev projLine (R : Type) [CommRing R] : Scheme.{0} :=
  Proj (P1Graded R)

/-- Ring isomorphism `R ≃+* (P1Graded R 0)` sending `r ↦ C r`. -/
def degZeroEquiv (R : Type) [CommRing R] : R ≃+* P1Graded R 0 where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C (Fin 2) r⟩
  invFun p := MvPolynomial.constantCoeff p.1
  left_inv r := by simp
  right_inv p := by
    apply Subtype.ext
    change MvPolynomial.C (MvPolynomial.constantCoeff p.1) = p.1
    have hp : p.1.IsHomogeneous 0 := p.2
    ext d
    rw [MvPolynomial.coeff_C]
    by_cases hd : d = 0
    · subst hd; simp [MvPolynomial.constantCoeff_eq]
    · rw [if_neg (Ne.symm hd)]
      by_contra hne
      have hdeg0 : d.degree = 0 := by
        have h1 : (Finsupp.weight 1) d = 0 := hp (Ne.symm hne)
        simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using h1
      apply hd
      ext i
      have hle : d i ≤ d.degree := Finsupp.le_degree i d
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
  map_mul' _ _ := by apply Subtype.ext; simp [MvPolynomial.C_mul]
  map_add' _ _ := by apply Subtype.ext; simp [MvPolynomial.C_add]

lemma degZeroEquiv_apply_val {R : Type} [CommRing R] (r : R) :
    (degZeroEquiv R r : MvPolynomial (Fin 2) R) = MvPolynomial.C r := rfl

/-- The structure morphism `ℙ¹_R ⟶ Spec R`. -/
def projLineToSpec (R : Type) [CommRing R] : projLine R ⟶ Spec (.of R) :=
  Proj.toSpecZero (P1Graded R) ≫ Spec.map (CommRingCat.ofHom (degZeroEquiv R).toRingHom)

lemma X0_mem_deg1 (R : Type) [CommRing R] :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) ∈ P1Graded R 1 :=
  MvPolynomial.isHomogeneous_X R (0 : Fin 2)

lemma X1_mem_deg1 (R : Type) [CommRing R] :
    (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) ∈ P1Graded R 1 :=
  MvPolynomial.isHomogeneous_X R (1 : Fin 2)

lemma Xi_mem_deg1 (R : Type) [CommRing R] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) R) ∈ P1Graded R 1 :=
  MvPolynomial.isHomogeneous_X R i

/-- The coordinate `X₁ / X₀ ∈ Away (P1Graded R) (X 0)`. -/
def awayX0Var (R : Type) [CommRing R] : Away (P1Graded R) (MvPolynomial.X (0 : Fin 2)) :=
  HomogeneousLocalization.mk
    ⟨1, ⟨MvPolynomial.X 1, X1_mem_deg1 R⟩, ⟨MvPolynomial.X 0, X0_mem_deg1 R⟩, ⟨1, pow_one _⟩⟩

/-- The coordinate `X₀ / X₁ ∈ Away (P1Graded R) (X 1)`. -/
def awayX1Var (R : Type) [CommRing R] : Away (P1Graded R) (MvPolynomial.X (1 : Fin 2)) :=
  HomogeneousLocalization.mk
    ⟨1, ⟨MvPolynomial.X 0, X0_mem_deg1 R⟩, ⟨MvPolynomial.X 1, X1_mem_deg1 R⟩, ⟨1, pow_one _⟩⟩

/-- Canonical `R`-algebra structure on `Away (P1Graded R) f` via `degZeroEquiv`. -/
abbrev awayAlgebra (R : Type) [CommRing R] (f : MvPolynomial (Fin 2) R) :
    Algebra R (Away (P1Graded R) f) :=
  ((HomogeneousLocalization.fromZeroRingHom (P1Graded R) (Submonoid.powers f)).comp
    (degZeroEquiv R).toRingHom).toAlgebra

/-- The ring homomorphism `HomogeneousLocalization.val : Away (P1Graded R) f →+* Localization.Away f`. -/
def awayValHom (R : Type) [CommRing R] (f : MvPolynomial (Fin 2) R) :
    Away (P1Graded R) f →+* Localization.Away f where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

private lemma fin2_degree_eq (d : Fin 2 →₀ ℕ) : d 0 + d 1 = d.degree := by
  rw [Finsupp.degree_apply]
  have hsub : d.support ⊆ Finset.univ := Finset.subset_univ _
  rw [Finset.sum_subset hsub (fun i _ hi => by simpa [Finsupp.mem_support_iff] using hi)]
  simp [Fin.sum_univ_two]

private lemma fin2_monomial_eq {R : Type} [CommRing R] (d : Fin 2 →₀ ℕ) (r : R) :
    MvPolynomial.monomial d r =
      MvPolynomial.C r * (MvPolynomial.X (0 : Fin 2)) ^ (d 0) * (MvPolynomial.X (1 : Fin 2)) ^ (d 1) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_two, mul_assoc]

lemma eval2_X0_of_homog {R : Type} [CommRing R] {k : ℕ}
    {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous k) :
    letI := awayAlgebra R (MvPolynomial.X (0 : Fin 2))
    let e := MvPolynomial.eval₂Hom Polynomial.C ![1, (Polynomial.X : R[X])]
    (Polynomial.aeval (R := R) (awayX0Var R)) (e p) =
      HomogeneousLocalization.mk (𝒜 := P1Graded R) (x := Submonoid.powers (MvPolynomial.X (0 : Fin 2)))
        ⟨k, ⟨p, hp⟩, ⟨(MvPolynomial.X 0) ^ k, by
          have := SetLike.pow_mem_graded k (X0_mem_deg1 R)
          simpa using this⟩, ⟨k, rfl⟩⟩ := by
  letI := awayAlgebra R (MvPolynomial.X (0 : Fin 2))
  intro e
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mk]
  let S₀ : Submonoid (MvPolynomial (Fin 2) R) := Submonoid.powers (MvPolynomial.X (0 : Fin 2))
  let x0_mem : S₀ := ⟨MvPolynomial.X (0 : Fin 2), 1, pow_one _⟩
  let x0k_mem : S₀ := ⟨(MvPolynomial.X (0 : Fin 2)) ^ k, k, rfl⟩
  have hmk_X : (awayX0Var R).val = Localization.mk (MvPolynomial.X (1 : Fin 2)) x0_mem := by
    simp [awayX0Var, HomogeneousLocalization.val_mk, x0_mem]
  have hval_C : ∀ r : R, (algebraMap R (Away (P1Graded R) (MvPolynomial.X (0 : Fin 2))) r).val =
      Localization.mk (S := S₀) (MvPolynomial.C r) 1 := fun _ => rfl
  have h_eval_mon : ∀ (d : Fin 2 →₀ ℕ) (r : R), d.degree = k →
      ((Polynomial.aeval (R := R) (awayX0Var R)) (e (MvPolynomial.monomial d r))).val =
        Localization.mk (MvPolynomial.monomial d r) x0k_mem := by
    intro d r hd
    have hdeg_sum : d 0 + d 1 = k := (fin2_degree_eq d).trans hd
    have hmon_eq := fin2_monomial_eq d r
    have he_mon : e (MvPolynomial.monomial d r) = Polynomial.C r * (Polynomial.X : R[X]) ^ (d 1) := by
      rw [hmon_eq, map_mul, map_mul, map_pow, map_pow]
      simp [e]
    rw [he_mon, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, hval_C, hmk_X]
    rw [Localization.mk_pow, Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    have hpow_coe : ((x0_mem ^ d 1 : S₀) : MvPolynomial (Fin 2) R) = (MvPolynomial.X (0 : Fin 2)) ^ (d 1) := by
      simp [x0_mem]
    simp only [OneMemClass.coe_one, one_mul, hpow_coe, x0k_mem, hmon_eq]
    rw [← hdeg_sum, pow_add]
    ring
  have hp_sum : p = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) := p.as_sum
  conv_lhs => rw [hp_sum]
  rw [map_sum, map_sum]
  change awayValHom R (MvPolynomial.X (0 : Fin 2)) (∑ d ∈ p.support, _) = _
  rw [map_sum]
  have hrhs : Localization.mk p x0k_mem =
      Localization.mk (∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d)) x0k_mem :=
    congrArg (fun q => Localization.mk q x0k_mem) hp_sum
  change _ = Localization.mk p x0k_mem
  rw [hrhs]
  have hloc_sum : ∀ (s : Finset (Fin 2 →₀ ℕ)) (f : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) R),
      ∑ d ∈ s, Localization.mk (f d) x0k_mem = Localization.mk (∑ d ∈ s, f d) x0k_mem := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [Localization.mk_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ih, Localization.add_mk_self]
  rw [← hloc_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_deg : d.degree = k := by
    have h1 : (Finsupp.weight 1) d = k := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using h1
  exact h_eval_mon d (p.coeff d) hd_deg

lemma eval2_X1_of_homog {R : Type} [CommRing R] {k : ℕ}
    {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous k) :
    letI := awayAlgebra R (MvPolynomial.X (1 : Fin 2))
    let e := MvPolynomial.eval₂Hom Polynomial.C ![(Polynomial.X : R[X]), 1]
    (Polynomial.aeval (R := R) (awayX1Var R)) (e p) =
      HomogeneousLocalization.mk (𝒜 := P1Graded R) (x := Submonoid.powers (MvPolynomial.X (1 : Fin 2)))
        ⟨k, ⟨p, hp⟩, ⟨(MvPolynomial.X 1) ^ k, by
          have := SetLike.pow_mem_graded k (X1_mem_deg1 R)
          simpa using this⟩, ⟨k, rfl⟩⟩ := by
  letI := awayAlgebra R (MvPolynomial.X (1 : Fin 2))
  intro e
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mk]
  let S₁ : Submonoid (MvPolynomial (Fin 2) R) := Submonoid.powers (MvPolynomial.X (1 : Fin 2))
  let x1_mem : S₁ := ⟨MvPolynomial.X (1 : Fin 2), 1, pow_one _⟩
  let x1k_mem : S₁ := ⟨(MvPolynomial.X (1 : Fin 2)) ^ k, k, rfl⟩
  have hmk_X : (awayX1Var R).val = Localization.mk (MvPolynomial.X (0 : Fin 2)) x1_mem := by
    simp [awayX1Var, HomogeneousLocalization.val_mk, x1_mem]
  have hval_C : ∀ r : R, (algebraMap R (Away (P1Graded R) (MvPolynomial.X (1 : Fin 2))) r).val =
      Localization.mk (S := S₁) (MvPolynomial.C r) 1 := fun _ => rfl
  have h_eval_mon : ∀ (d : Fin 2 →₀ ℕ) (r : R), d.degree = k →
      ((Polynomial.aeval (R := R) (awayX1Var R)) (e (MvPolynomial.monomial d r))).val =
        Localization.mk (MvPolynomial.monomial d r) x1k_mem := by
    intro d r hd
    have hdeg_sum : d 0 + d 1 = k := (fin2_degree_eq d).trans hd
    have hmon_eq := fin2_monomial_eq d r
    have he_mon : e (MvPolynomial.monomial d r) = Polynomial.C r * (Polynomial.X : R[X]) ^ (d 0) := by
      rw [hmon_eq, map_mul, map_mul, map_pow, map_pow]
      simp [e]
    rw [he_mon, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, hval_C, hmk_X]
    rw [Localization.mk_pow, Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    have hpow_coe : ((x1_mem ^ d 0 : S₁) : MvPolynomial (Fin 2) R) = (MvPolynomial.X (1 : Fin 2)) ^ (d 0) := by
      simp [x1_mem]
    simp only [OneMemClass.coe_one, one_mul, hpow_coe, x1k_mem, hmon_eq]
    rw [← hdeg_sum, pow_add]
    ring
  have hp_sum : p = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) := p.as_sum
  conv_lhs => rw [hp_sum]
  rw [map_sum, map_sum]
  change awayValHom R (MvPolynomial.X (1 : Fin 2)) (∑ d ∈ p.support, _) = _
  rw [map_sum]
  have hrhs : Localization.mk p x1k_mem =
      Localization.mk (∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d)) x1k_mem :=
    congrArg (fun q => Localization.mk q x1k_mem) hp_sum
  change _ = Localization.mk p x1k_mem
  rw [hrhs]
  have hloc_sum : ∀ (s : Finset (Fin 2 →₀ ℕ)) (f : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) R),
      ∑ d ∈ s, Localization.mk (f d) x1k_mem = Localization.mk (∑ d ∈ s, f d) x1k_mem := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [Localization.mk_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ih, Localization.add_mk_self]
  rw [← hloc_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_deg : d.degree = k := by
    have h1 : (Finsupp.weight 1) d = k := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using h1
  exact h_eval_mon d (p.coeff d) hd_deg

/-- Explicit `R`-algebra isomorphism `R[X] ≃ₐ[R] Away (P1Graded R) (X 0)` sending `X ↦ X₁ / X₀`. -/
def awayX0Equiv (R : Type) [CommRing R] :
    letI := awayAlgebra R (MvPolynomial.X (0 : Fin 2))
    R[X] ≃ₐ[R] Away (P1Graded R) (MvPolynomial.X (0 : Fin 2)) := by
  letI := awayAlgebra R (MvPolynomial.X (0 : Fin 2))
  let e : MvPolynomial (Fin 2) R →+* R[X] := MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]
  have he_X0 : IsUnit (e (MvPolynomial.X (0 : Fin 2))) := by simp [e]
  let liftE : Localization.Away (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) →+* R[X] :=
    IsLocalization.Away.lift (MvPolynomial.X (0 : Fin 2)) he_X0
  let back : Away (P1Graded R) (MvPolynomial.X (0 : Fin 2)) →+* R[X] :=
    liftE.comp (awayValHom R (MvPolynomial.X (0 : Fin 2)))
  let fwd : R[X] →ₐ[R] Away (P1Graded R) (MvPolynomial.X (0 : Fin 2)) :=
    Polynomial.aeval (awayX0Var R)
  refine AlgEquiv.ofAlgHom fwd
    { toRingHom := back
      commutes' := fun r => by
        change liftE ((algebraMap R (Away (P1Graded R) (MvPolynomial.X 0)) r).val) = Polynomial.C r
        have hv : (algebraMap R (Away (P1Graded R) (MvPolynomial.X 0)) r).val =
            algebraMap (MvPolynomial (Fin 2) R) _ (MvPolynomial.C r) := rfl
        rw [hv, IsLocalization.Away.lift_eq]; simp [e] }
    ?_ ?_
  · apply AlgHom.ext; intro z
    obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (P1Graded R) (X0_mem_deg1 R) z
    have hhp : p ∈ P1Graded R n := by simpa only [smul_eq_mul, mul_one] using hp
    let x0n : Submonoid.powers (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) :=
      ⟨(MvPolynomial.X (0 : Fin 2)) ^ n, n, rfl⟩
    have hval : (HomogeneousLocalization.mk (𝒜 := P1Graded R) (x := Submonoid.powers (MvPolynomial.X (0 : Fin 2)))
        ⟨n, ⟨p, hhp⟩, ⟨(MvPolynomial.X 0) ^ n, by simpa using SetLike.pow_mem_graded n (X0_mem_deg1 R)⟩,
          ⟨n, rfl⟩⟩).val = Localization.mk p x0n := HomogeneousLocalization.val_mk _
    have hback : back (HomogeneousLocalization.mk (𝒜 := P1Graded R) (x := Submonoid.powers (MvPolynomial.X (0 : Fin 2)))
        ⟨n, ⟨p, hhp⟩, ⟨(MvPolynomial.X 0) ^ n, by simpa using SetLike.pow_mem_graded n (X0_mem_deg1 R)⟩,
          ⟨n, rfl⟩⟩) = e p := by
      change liftE ((HomogeneousLocalization.mk (𝒜 := P1Graded R) (x := Submonoid.powers (MvPolynomial.X (0 : Fin 2)))
        ⟨n, ⟨p, hhp⟩, ⟨(MvPolynomial.X 0) ^ n, by simpa using SetLike.pow_mem_graded n (X0_mem_deg1 R)⟩,
          ⟨n, rfl⟩⟩).val) = e p
      dsimp only [liftE, IsLocalization.Away.lift]
      rw [hval, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
      simp [e, x0n]
    have hmk_eq : Away.mk (P1Graded R) (X0_mem_deg1 R) n p hp =
        HomogeneousLocalization.mk (𝒜 := P1Graded R) (x := Submonoid.powers (MvPolynomial.X (0 : Fin 2)))
        ⟨n, ⟨p, hhp⟩, ⟨(MvPolynomial.X 0) ^ n, by simpa using SetLike.pow_mem_graded n (X0_mem_deg1 R)⟩, ⟨n, rfl⟩⟩ := by
      apply HomogeneousLocalization.val_injective
      simp [Away.val_mk, HomogeneousLocalization.val_mk]
    change fwd (back _) = _
    rw [hmk_eq, hback]
    exact eval2_X0_of_homog hhp
  · apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.coe_mk, fwd, Polynomial.aeval_X]
    change liftE (awayX0Var R).val = Polynomial.X
    let x01 : Submonoid.powers (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) :=
      ⟨MvPolynomial.X (0 : Fin 2), 1, pow_one _⟩
    have hval : (awayX0Var R).val = Localization.mk (MvPolynomial.X (1 : Fin 2)) x01 := by
      simp [awayX0Var, HomogeneousLocalization.val_mk, x01]
    dsimp only [liftE, IsLocalization.Away.lift]
    rw [hval, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
    simp [e, x01]

/-- Explicit `R`-algebra isomorphism `R[X] ≃ₐ[R] Away (P1Graded R) (X 1)` sending `X ↦ X₀ / X₁`. -/
def awayX1Equiv (R : Type) [CommRing R] :
    letI := awayAlgebra R (MvPolynomial.X (1 : Fin 2))
    R[X] ≃ₐ[R] Away (P1Graded R) (MvPolynomial.X (1 : Fin 2)) := by
  letI := awayAlgebra R (MvPolynomial.X (1 : Fin 2))
  let e : MvPolynomial (Fin 2) R →+* R[X] := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1]
  have he_X1 : IsUnit (e (MvPolynomial.X (1 : Fin 2))) := by simp [e]
  let liftE : Localization.Away (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) →+* R[X] :=
    IsLocalization.Away.lift (MvPolynomial.X (1 : Fin 2)) he_X1
  let back : Away (P1Graded R) (MvPolynomial.X (1 : Fin 2)) →+* R[X] :=
    liftE.comp (awayValHom R (MvPolynomial.X (1 : Fin 2)))
  let fwd : R[X] →ₐ[R] Away (P1Graded R) (MvPolynomial.X (1 : Fin 2)) :=
    Polynomial.aeval (awayX1Var R)
  refine AlgEquiv.ofAlgHom fwd
    { toRingHom := back
      commutes' := fun r => by
        change liftE ((algebraMap R (Away (P1Graded R) (MvPolynomial.X 1)) r).val) = Polynomial.C r
        have hv : (algebraMap R (Away (P1Graded R) (MvPolynomial.X 1)) r).val =
            algebraMap (MvPolynomial (Fin 2) R) _ (MvPolynomial.C r) := rfl
        rw [hv, IsLocalization.Away.lift_eq]; simp [e] }
    ?_ ?_
  · apply AlgHom.ext; intro z
    obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (P1Graded R) (X1_mem_deg1 R) z
    have hhp : p ∈ P1Graded R n := by simpa only [smul_eq_mul, mul_one] using hp
    let x1n : Submonoid.powers (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) :=
      ⟨(MvPolynomial.X (1 : Fin 2)) ^ n, n, rfl⟩
    have hval : (HomogeneousLocalization.mk (𝒜 := P1Graded R) (x := Submonoid.powers (MvPolynomial.X (1 : Fin 2)))
        ⟨n, ⟨p, hhp⟩, ⟨(MvPolynomial.X 1) ^ n, by simpa using SetLike.pow_mem_graded n (X1_mem_deg1 R)⟩,
          ⟨n, rfl⟩⟩).val = Localization.mk p x1n := HomogeneousLocalization.val_mk _
    have hback : back (HomogeneousLocalization.mk (𝒜 := P1Graded R) (x := Submonoid.powers (MvPolynomial.X (1 : Fin 2)))
        ⟨n, ⟨p, hhp⟩, ⟨(MvPolynomial.X 1) ^ n, by simpa using SetLike.pow_mem_graded n (X1_mem_deg1 R)⟩,
          ⟨n, rfl⟩⟩) = e p := by
      change liftE ((HomogeneousLocalization.mk (𝒜 := P1Graded R) (x := Submonoid.powers (MvPolynomial.X (1 : Fin 2)))
        ⟨n, ⟨p, hhp⟩, ⟨(MvPolynomial.X 1) ^ n, by simpa using SetLike.pow_mem_graded n (X1_mem_deg1 R)⟩,
          ⟨n, rfl⟩⟩).val) = e p
      dsimp only [liftE, IsLocalization.Away.lift]
      rw [hval, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
      simp [e, x1n]
    have hmk_eq : Away.mk (P1Graded R) (X1_mem_deg1 R) n p hp =
        HomogeneousLocalization.mk (𝒜 := P1Graded R) (x := Submonoid.powers (MvPolynomial.X (1 : Fin 2)))
        ⟨n, ⟨p, hhp⟩, ⟨(MvPolynomial.X 1) ^ n, by simpa using SetLike.pow_mem_graded n (X1_mem_deg1 R)⟩, ⟨n, rfl⟩⟩ := by
      apply HomogeneousLocalization.val_injective
      simp [Away.val_mk, HomogeneousLocalization.val_mk]
    change fwd (back _) = _
    rw [hmk_eq, hback]
    exact eval2_X1_of_homog hhp
  · apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.coe_mk, fwd, Polynomial.aeval_X]
    change liftE (awayX1Var R).val = Polynomial.X
    let x11 : Submonoid.powers (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) :=
      ⟨MvPolynomial.X (1 : Fin 2), 1, pow_one _⟩
    have hval : (awayX1Var R).val = Localization.mk (MvPolynomial.X (0 : Fin 2)) x11 := by
      simp [awayX1Var, HomogeneousLocalization.val_mk, x11]
    dsimp only [liftE, IsLocalization.Away.lift]
    rw [hval, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
    simp [e, x11]

/-! ### Section 2: Properness, Smoothness of Relative Dimension 1, Base Change, and Geometric Integrality -/

lemma irrelevant_le_span_X0_X1 (R : Type) [CommRing R] :
    (HomogeneousIdeal.irrelevant (P1Graded R)).toIdeal ≤
      Ideal.span (Set.range (fun i : Fin 2 => (MvPolynomial.X i : MvPolynomial (Fin 2) R))) := by
  intro p hp
  have h0 : MvPolynomial.constantCoeff p = 0 := by
    have h := (HomogeneousIdeal.mem_irrelevant_iff (P1Graded R) p).mp hp
    have hdeg0 : (GradedRing.proj (P1Graded R) 0 p : MvPolynomial (Fin 2) R) =
        MvPolynomial.C (MvPolynomial.constantCoeff p) := by
      rw [GradedRing.proj_apply]
      change (MvPolynomial.decomposition.decompose' p 0 : MvPolynomial (Fin 2) R) = _
      rw [MvPolynomial.decomposition.decompose'_apply]
      ext d
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
      by_cases hd : d = 0
      · subst hd; simp [MvPolynomial.constantCoeff_eq]
      · rw [if_neg (Ne.symm hd), if_neg]
        intro hdeg
        apply hd; ext i
        have := Finsupp.le_degree i d
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
    have hzero : (MvPolynomial.C (MvPolynomial.constantCoeff p) : MvPolynomial (Fin 2) R) = 0 := by
      rw [← hdeg0, h]
    exact MvPolynomial.C_injective (Fin 2) R (by simpa using hzero)
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hd_ne : d ≠ 0 := by
    intro hdz; subst hdz
    have := MvPolynomial.mem_support_iff.mp hd
    rw [← MvPolynomial.constantCoeff_eq] at this
    exact this h0
  have hpos : 0 < d 0 ∨ 0 < d 1 := by
    by_contra h; push Not at h
    apply hd_ne; ext i; simp only [Finsupp.coe_zero, Pi.zero_apply]
    fin_cases i
    · exact Nat.eq_zero_of_le_zero h.1
    · exact Nat.eq_zero_of_le_zero h.2
  rw [fin2_monomial_eq]
  rcases hpos with h0p | h1p
  · rw [show d 0 = (d 0 - 1) + 1 by omega, pow_succ]
    have hre : MvPolynomial.C (p.coeff d) * (MvPolynomial.X (0 : Fin 2) ^ (d 0 - 1) * MvPolynomial.X (0 : Fin 2)) *
        MvPolynomial.X (1 : Fin 2) ^ d 1 =
        (MvPolynomial.C (p.coeff d) * MvPolynomial.X (0 : Fin 2) ^ (d 0 - 1) * MvPolynomial.X (1 : Fin 2) ^ d 1) *
          MvPolynomial.X (0 : Fin 2) := by ring
    rw [hre]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
  · rw [show d 1 = (d 1 - 1) + 1 by omega, pow_succ]
    have hre : MvPolynomial.C (p.coeff d) * MvPolynomial.X (0 : Fin 2) ^ d 0 *
        (MvPolynomial.X (1 : Fin 2) ^ (d 1 - 1) * MvPolynomial.X (1 : Fin 2)) =
        (MvPolynomial.C (p.coeff d) * MvPolynomial.X (0 : Fin 2) ^ d 0 * MvPolynomial.X (1 : Fin 2) ^ (d 1 - 1)) *
          MvPolynomial.X (1 : Fin 2) := by ring
    rw [hre]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)

/-- The standard 2-chart affine open cover `{D₊(X₀), D₊(X₁)}` of `ℙ¹_R`. -/
abbrev projLineAffineCover (R : Type) [CommRing R] : (projLine R).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (P1Graded R) (fun i : Fin 2 => MvPolynomial.X i)
    (Xi_mem_deg1 R) (fun _ => one_pos) (irrelevant_le_span_X0_X1 R)

/-- Explicit 2-chart open cover of `ℙ¹_R` with `I₀ = Fin 2`, `X i = Spec (Away (P1Graded R) (X i))`,
and `f i = Proj.awayι (P1Graded R) (X i) _ one_pos`. -/
abbrev projLineCover (R : Type) [CommRing R] : (projLine R).OpenCover where
  I₀ := Fin 2
  X i := Spec (.of (Away (P1Graded R) (MvPolynomial.X i)))
  f i := Proj.awayι (P1Graded R) (MvPolynomial.X i) (Xi_mem_deg1 R i) one_pos
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun _ => inferInstance⟩
    obtain ⟨i, hx⟩ : ∃ i : Fin 2, x ∈ Proj.basicOpen (P1Graded R) (MvPolynomial.X i) := by
      by_contra h
      push Not at h
      have hle : HomogeneousIdeal.irrelevant (P1Graded R) ≤ x.asHomogeneousIdeal := by
        change (HomogeneousIdeal.irrelevant (P1Graded R)).toIdeal ≤ x.asHomogeneousIdeal.toIdeal
        refine (irrelevant_le_span_X0_X1 R).trans ?_
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        have hi := h i
        change ¬ (MvPolynomial.X i ∉ x.asHomogeneousIdeal) at hi
        push Not at hi
        exact hi
      exact x.not_irrelevant_le hle
    have hx' : x ∈ Set.range (Proj.awayι (P1Graded R) (MvPolynomial.X i) (Xi_mem_deg1 R i) one_pos).base := by
      change x ∈ ((Proj.awayι (P1Graded R) (MvPolynomial.X i) (Xi_mem_deg1 R i) one_pos).opensRange : Set (projLine R))
      rw [Proj.opensRange_awayι]
      exact hx
    obtain ⟨y, hy⟩ := hx'
    exact ⟨i, y, hy⟩

instance projLine_finiteType_degZero (R : Type) [CommRing R] :
    Algebra.FiniteType (P1Graded R 0) (MvPolynomial (Fin 2) R) := by
  classical
  refine ⟨⟨({(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R), MvPolynomial.X (1 : Fin 2)} :
      Finset (MvPolynomial (Fin 2) R)), ?_⟩⟩
  rw [eq_top_iff]
  intro p _
  induction p using MvPolynomial.induction_on with
  | C r => exact Subalgebra.algebraMap_mem _ (degZeroEquiv R r)
  | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
  | mul_X p i hp =>
    refine mul_mem (hp trivial) (Algebra.subset_adjoin ?_)
    fin_cases i <;> simp

instance projLineToSpec_isProper (R : Type) [CommRing R] : IsProper (projLineToSpec R) := by
  dsimp only [projLineToSpec]
  have : IsIso (Spec.map (CommRingCat.ofHom (degZeroEquiv R).toRingHom)) :=
    inferInstanceAs (IsIso (Spec.map (degZeroEquiv R).toCommRingCatIso.hom))
  infer_instance

lemma isStandardSmoothOfRelativeDimension_one_polynomial (R : Type) [CommRing R] :
    Algebra.IsStandardSmoothOfRelativeDimension 1 R R[X] := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 R (MvPolynomial (Fin 1) R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial_fin
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
    ((MvPolynomial.finSuccEquiv R 0).trans (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0))))

instance projLineToSpec_smoothOfRelativeDimension (R : Type) [CommRing R] :
    SmoothOfRelativeDimension 1 (projLineToSpec R) := by
  refine HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension 1)
    (projLineCover R) fun i => ?_
  have hcomp : (projLineCover R).f i ≫ projLineToSpec R =
      Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom (P1Graded R) (Submonoid.powers (MvPolynomial.X i))).comp
          (degZeroEquiv R).toRingHom)) := by
    dsimp only [projLineCover, projLineToSpec]
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    rfl
  rw [← HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension 1),
    hcomp, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  letI := awayAlgebra R (MvPolynomial.X i)
  have halg : Algebra.IsStandardSmoothOfRelativeDimension 1 R (Away (P1Graded R) (MvPolynomial.X i)) := by
    haveI := isStandardSmoothOfRelativeDimension_one_polynomial R
    fin_cases i
    · exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 (awayX0Equiv R)
    · exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 (awayX1Equiv R)
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1 (R := R)
    (S := Away (P1Graded R) (MvPolynomial.X i))).mpr halg

/-! ### Section 3: Base Change, Geometric Integrality, and `SmoothCurve K` -/

/-- The graded ring homomorphism `R[X₀, X₁] →+*ᵍ S[X₀, X₁]` induced by `φ : R →+* S`. -/
def p1GradedMap {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    P1Graded R →+*ᵍ P1Graded S where
  toRingHom := MvPolynomial.map φ
  map_mem {i} {p} hp := MvPolynomial.IsHomogeneous.map hp φ

/-- Transport `Away (P1Graded S) f` along an equality `f = g`. -/
def awayCast {S : Type} [CommRing S] {f g : MvPolynomial (Fin 2) S} (h : f = g) :
    Away (P1Graded S) f ≃+* Away (P1Graded S) g := by
  subst h; exact RingEquiv.refl _

lemma awayCast_mk {S : Type} [CommRing S] {f g : MvPolynomial (Fin 2) S} (h : f = g)
    (deg : ℕ) (num : P1Graded S deg) (den : P1Graded S deg) (hden : den.1 ∈ Submonoid.powers f) :
    awayCast h (HomogeneousLocalization.mk ⟨deg, num, den, hden⟩) =
      HomogeneousLocalization.mk ⟨deg, num, den, h ▸ hden⟩ := by
  subst h; rfl

lemma awayCast_fromZero {S : Type} [CommRing S] {f g : MvPolynomial (Fin 2) S} (h : f = g)
    (x : P1Graded S 0) :
    awayCast h (HomogeneousLocalization.fromZeroRingHom (P1Graded S) (Submonoid.powers f) x) =
      HomogeneousLocalization.fromZeroRingHom (P1Graded S) (Submonoid.powers g) x := by
  subst h; rfl

lemma spec_awayCast_comp_awayι {S : Type} [CommRing S] {f g : MvPolynomial (Fin 2) S}
    (hf : f ∈ P1Graded S 1) (h : f = g) :
    Spec.map (CommRingCat.ofHom (awayCast h).toRingHom) ≫
      Proj.awayι (P1Graded S) f hf one_pos =
      Proj.awayι (P1Graded S) g (h ▸ hf) one_pos := by
  subst h
  have h1 : CommRingCat.ofHom (awayCast (rfl : f = f)).toRingHom = 𝟙 _ := by
    ext x; rfl
  rw [h1, Spec.map_id, Category.id_comp]

lemma p1GradedMap_X {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (i : Fin 2) :
    (p1GradedMap φ) (MvPolynomial.X i) = MvPolynomial.X i :=
  MvPolynomial.map_X φ i

/-- The induced ring hom `Away (P1Graded R) (X i) →+* Away (P1Graded S) (X i)`. -/
def p1AwayMap {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (i : Fin 2) :
    Away (P1Graded R) (MvPolynomial.X i) →+* Away (P1Graded S) (MvPolynomial.X i) :=
  (awayCast (p1GradedMap_X φ i)).toRingHom.comp (Away.map (p1GradedMap φ) (MvPolynomial.X i))

lemma Xi_mem_irrelevant (R : Type) [CommRing R] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) R) ∈ HomogeneousIdeal.irrelevant (P1Graded R) := by
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply]
  have h1 : ((DirectSum.Decomposition.decompose' (MvPolynomial.X i : MvPolynomial (Fin 2) R) 0 : P1Graded R 0) :
      MvPolynomial (Fin 2) R) = 0 := by
    rw [MvPolynomial.decomposition.decompose'_apply]
    ext d
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with hdeg
    · rw [MvPolynomial.coeff_X']
      split_ifs with hds
      · exfalso
        subst hds
        have : (Finsupp.single i 1).degree = 1 := by simp [Finsupp.degree_apply]
        omega
      · rfl
    · rfl
  exact h1

lemma p1GradedMap_irrelevant {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    HomogeneousIdeal.irrelevant (P1Graded S) ≤
      (HomogeneousIdeal.irrelevant (P1Graded R)).map (p1GradedMap φ) := by
  change (HomogeneousIdeal.irrelevant (P1Graded S)).toIdeal ≤
    ((HomogeneousIdeal.irrelevant (P1Graded R)).map (p1GradedMap φ)).toIdeal
  refine (irrelevant_le_span_X0_X1 S).trans ?_
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have hmem : (MvPolynomial.X i : MvPolynomial (Fin 2) R) ∈ (HomogeneousIdeal.irrelevant (P1Graded R)).toIdeal :=
    Xi_mem_irrelevant R i
  have himg : (p1GradedMap φ).toRingHom (MvPolynomial.X i) = MvPolynomial.X i := MvPolynomial.map_X φ i
  change MvPolynomial.X i ∈ ((HomogeneousIdeal.irrelevant (P1Graded R)).map (p1GradedMap φ)).toIdeal
  rw [← himg]
  exact Ideal.mem_map_of_mem (p1GradedMap φ).toRingHom hmem

/-- Base-change morphism `ℙ¹_S ⟶ ℙ¹_R` induced by a ring homomorphism `φ : R →+* S`. -/
def projLineMap {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    projLine S ⟶ projLine R :=
  Proj.map (p1GradedMap φ) (p1GradedMap_irrelevant φ)

lemma awayι_comp_projLineMap {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (i : Fin 2) :
    (projLineCover S).f i ≫ projLineMap φ =
      Spec.map (CommRingCat.ofHom (p1AwayMap φ i)) ≫ (projLineCover R).f i := by
  have h1 := Proj.awayι_comp_map (p1GradedMap φ) (p1GradedMap_irrelevant φ) one_pos (MvPolynomial.X i) (Xi_mem_deg1 R i)
  dsimp only [projLineCover, projLineMap, p1AwayMap]
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ← h1, ← Category.assoc]
  exact (congrArg (· ≫ Proj.map (p1GradedMap φ) (p1GradedMap_irrelevant φ))
    (spec_awayCast_comp_awayι (S := S) (by rw [p1GradedMap_X]; exact Xi_mem_deg1 S i)
      (p1GradedMap_X φ i))).symm

lemma p1AwayMap_fromZero {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (i : Fin 2) (r : R) :
    p1AwayMap φ i
      (HomogeneousLocalization.fromZeroRingHom (P1Graded R) (Submonoid.powers (MvPolynomial.X i)) (degZeroEquiv R r)) =
      HomogeneousLocalization.fromZeroRingHom (P1Graded S) (Submonoid.powers (MvPolynomial.X i)) (degZeroEquiv S (φ r)) := by
  dsimp only [p1AwayMap, RingHom.comp_apply]
  have hmap : Away.map (p1GradedMap φ) (MvPolynomial.X i)
      (HomogeneousLocalization.fromZeroRingHom (P1Graded R) (Submonoid.powers (MvPolynomial.X i)) (degZeroEquiv R r)) =
      HomogeneousLocalization.fromZeroRingHom (P1Graded S) (Submonoid.powers ((p1GradedMap φ) (MvPolynomial.X i)))
        (degZeroEquiv S (φ r)) := by
    change HomogeneousLocalization.map (p1GradedMap φ) _
      (HomogeneousLocalization.mk ⟨0, degZeroEquiv R r, 1, Submonoid.one_mem _⟩) =
      HomogeneousLocalization.mk ⟨0, degZeroEquiv S (φ r), 1, Submonoid.one_mem _⟩
    rw [HomogeneousLocalization.map_mk]
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.val_mk]
    congr 1
    · exact MvPolynomial.map_C φ r
    · exact Subtype.ext (map_one _)
  rw [hmap]
  exact awayCast_fromZero (p1GradedMap_X φ i) (degZeroEquiv S (φ r))

lemma projLineMap_toSpec {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    projLineMap φ ≫ projLineToSpec R = projLineToSpec S ≫ Spec.map (CommRingCat.ofHom φ) := by
  refine (projLineCover S).hom_ext _ _ fun i => ?_
  rw [← Category.assoc, awayι_comp_projLineMap, Category.assoc]
  have h2 : (projLineCover R).f i ≫ projLineToSpec R =
      Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom (P1Graded R) (Submonoid.powers (MvPolynomial.X i))).comp
          (degZeroEquiv R).toRingHom)) := by
    dsimp only [projLineCover, projLineToSpec]
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]; rfl
  have h3 : (projLineCover S).f i ≫ projLineToSpec S =
      Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom (P1Graded S) (Submonoid.powers (MvPolynomial.X i))).comp
          (degZeroEquiv S).toRingHom)) := by
    dsimp only [projLineCover, projLineToSpec]
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]; rfl
  rw [h2, ← Category.assoc, h3, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact p1AwayMap_fromZero φ i r

private lemma awayMap_comp_equiv_X0 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    letI := awayAlgebra R (MvPolynomial.X (0 : Fin 2))
    letI := awayAlgebra S (MvPolynomial.X (0 : Fin 2))
    (p1AwayMap φ (0 : Fin 2)).comp (awayX0Equiv R).toRingHom =
      (awayX0Equiv S).toRingHom.comp (Polynomial.mapRingHom φ) := by
  letI := awayAlgebra R (MvPolynomial.X (0 : Fin 2))
  letI := awayAlgebra S (MvPolynomial.X (0 : Fin 2))
  apply Polynomial.ringHom_ext
  · intro r
    change p1AwayMap φ 0 ((awayX0Equiv R) (Polynomial.C r)) =
      (awayX0Equiv S) (Polynomial.map φ (Polynomial.C r))
    rw [Polynomial.map_C]
    have hCR : (awayX0Equiv R) (Polynomial.C r) =
        HomogeneousLocalization.fromZeroRingHom (P1Graded R) (Submonoid.powers (MvPolynomial.X 0)) (degZeroEquiv R r) := by
      change (awayX0Equiv R) (algebraMap R R[X] r) = _
      rw [AlgEquiv.commutes]; rfl
    have hCS : (awayX0Equiv S) (Polynomial.C (φ r)) =
        HomogeneousLocalization.fromZeroRingHom (P1Graded S) (Submonoid.powers (MvPolynomial.X 0)) (degZeroEquiv S (φ r)) := by
      change (awayX0Equiv S) (algebraMap S S[X] (φ r)) = _
      rw [AlgEquiv.commutes]; rfl
    rw [hCR, hCS]
    exact p1AwayMap_fromZero φ 0 r
  · change p1AwayMap φ 0 ((awayX0Equiv R) Polynomial.X) =
      (awayX0Equiv S) (Polynomial.map φ Polynomial.X)
    rw [Polynomial.map_X]
    have h0R : (awayX0Equiv R) Polynomial.X = awayX0Var R := by simp [awayX0Equiv]
    have h0S : (awayX0Equiv S) Polynomial.X = awayX0Var S := by simp [awayX0Equiv]
    rw [h0R, h0S]
    dsimp only [p1AwayMap, RingHom.comp_apply, awayX0Var]
    have hX0 : (p1GradedMap φ) (MvPolynomial.X (0 : Fin 2)) ∈ P1Graded S 1 := by
      rw [p1GradedMap_X]; exact Xi_mem_deg1 S 0
    have hmap : Away.map (p1GradedMap φ) (MvPolynomial.X (0 : Fin 2))
        (HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 1, Xi_mem_deg1 R 1⟩,
          ⟨MvPolynomial.X 0, Xi_mem_deg1 R 0⟩, Submonoid.mem_powers _⟩) =
        HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 1, Xi_mem_deg1 S 1⟩,
          ⟨(p1GradedMap φ) (MvPolynomial.X 0), hX0⟩,
          Submonoid.mem_powers _⟩ := by
      change HomogeneousLocalization.map (p1GradedMap φ) _ _ = _
      rw [HomogeneousLocalization.map_mk]
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.val_mk]
      congr 1
      exact MvPolynomial.map_X φ 1
    rw [hmap]
    change awayCast (p1GradedMap_X φ 0) _ = _
    rw [awayCast_mk]
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.val_mk]
    congr 1
    exact Subtype.ext (p1GradedMap_X φ 0)

private lemma awayMap_comp_equiv_X1 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    letI := awayAlgebra R (MvPolynomial.X (1 : Fin 2))
    letI := awayAlgebra S (MvPolynomial.X (1 : Fin 2))
    (p1AwayMap φ (1 : Fin 2)).comp (awayX1Equiv R).toRingHom =
      (awayX1Equiv S).toRingHom.comp (Polynomial.mapRingHom φ) := by
  letI := awayAlgebra R (MvPolynomial.X (1 : Fin 2))
  letI := awayAlgebra S (MvPolynomial.X (1 : Fin 2))
  apply Polynomial.ringHom_ext
  · intro r
    change p1AwayMap φ 1 ((awayX1Equiv R) (Polynomial.C r)) =
      (awayX1Equiv S) (Polynomial.map φ (Polynomial.C r))
    rw [Polynomial.map_C]
    have hCR : (awayX1Equiv R) (Polynomial.C r) =
        HomogeneousLocalization.fromZeroRingHom (P1Graded R) (Submonoid.powers (MvPolynomial.X 1)) (degZeroEquiv R r) := by
      change (awayX1Equiv R) (algebraMap R R[X] r) = _
      rw [AlgEquiv.commutes]; rfl
    have hCS : (awayX1Equiv S) (Polynomial.C (φ r)) =
        HomogeneousLocalization.fromZeroRingHom (P1Graded S) (Submonoid.powers (MvPolynomial.X 1)) (degZeroEquiv S (φ r)) := by
      change (awayX1Equiv S) (algebraMap S S[X] (φ r)) = _
      rw [AlgEquiv.commutes]; rfl
    rw [hCR, hCS]
    exact p1AwayMap_fromZero φ 1 r
  · change p1AwayMap φ 1 ((awayX1Equiv R) Polynomial.X) =
      (awayX1Equiv S) (Polynomial.map φ Polynomial.X)
    rw [Polynomial.map_X]
    have h1R : (awayX1Equiv R) Polynomial.X = awayX1Var R := by simp [awayX1Equiv]
    have h1S : (awayX1Equiv S) Polynomial.X = awayX1Var S := by simp [awayX1Equiv]
    rw [h1R, h1S]
    dsimp only [p1AwayMap, RingHom.comp_apply, awayX1Var]
    have hX1 : (p1GradedMap φ) (MvPolynomial.X (1 : Fin 2)) ∈ P1Graded S 1 := by
      rw [p1GradedMap_X]; exact Xi_mem_deg1 S 1
    have hmap : Away.map (p1GradedMap φ) (MvPolynomial.X (1 : Fin 2))
        (HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 0, Xi_mem_deg1 R 0⟩,
          ⟨MvPolynomial.X 1, Xi_mem_deg1 R 1⟩, Submonoid.mem_powers _⟩) =
        HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 0, Xi_mem_deg1 S 0⟩,
          ⟨(p1GradedMap φ) (MvPolynomial.X 1), hX1⟩,
          Submonoid.mem_powers _⟩ := by
      change HomogeneousLocalization.map (p1GradedMap φ) _ _ = _
      rw [HomogeneousLocalization.map_mk]
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.val_mk]
      congr 1
      exact MvPolynomial.map_X φ 0
    rw [hmap]
    change awayCast (p1GradedMap_X φ 1) _ = _
    rw [awayCast_mk]
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.val_mk]
    congr 1
    exact Subtype.ext (p1GradedMap_X φ 1)

/-- Base change for `ℙ¹`: for every ring hom `φ : R →+* S`, `ℙ¹_S` is the pullback `ℙ¹_R ×_{Spec R} Spec S`. -/
theorem projLine_isPullback {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    IsPullback (projLineMap φ) (projLineToSpec S) (projLineToSpec R) (Spec.map (CommRingCat.ofHom φ)) := by
  refine Scheme.isPullback_of_openCover (projLineMap φ) (projLineToSpec S) (projLineToSpec R)
    (Spec.map (CommRingCat.ofHom φ)) (projLineCover R) fun i => ?_
  let fS : Spec (.of (Away (P1Graded S) (MvPolynomial.X i))) ⟶ projLine S := (projLineCover S).f i
  let fR : Spec (.of (Away (P1Graded R) (MvPolynomial.X i))) ⟶ projLine R := (projLineCover R).f i
  let mapA : Spec (.of (Away (P1Graded S) (MvPolynomial.X i))) ⟶
      Spec (.of (Away (P1Graded R) (MvPolynomial.X i))) :=
    Spec.map (CommRingCat.ofHom (p1AwayMap φ i))
  have hsq : fS ≫ projLineMap φ = mapA ≫ fR := awayι_comp_projLineMap φ i
  haveI : IsOpenImmersion fS := inferInstanceAs (IsOpenImmersion (Proj.awayι (P1Graded S) (MvPolynomial.X i) (Xi_mem_deg1 S i) one_pos))
  haveI : IsOpenImmersion fR := inferInstanceAs (IsOpenImmersion (Proj.awayι (P1Graded R) (MvPolynomial.X i) (Xi_mem_deg1 R i) one_pos))
  have hrange : Set.range fS.base = Set.range (Limits.pullback.fst (projLineMap φ) fR).base := by
    rw [Scheme.Pullback.range_fst]
    change (fS.opensRange : Set (projLine S)) = projLineMap φ ⁻¹' (fR.opensRange : Set (projLine R))
    dsimp only [fS, fR, projLineCover, projLineMap]
    rw [Proj.opensRange_awayι, Proj.opensRange_awayι]
    change (Proj.basicOpen (P1Graded S) (MvPolynomial.X i) : Set (projLine S)) =
      ((Proj.map (p1GradedMap φ) (p1GradedMap_irrelevant φ) ⁻¹ᵁ Proj.basicOpen (P1Graded R) (MvPolynomial.X i)) :
        Set (projLine S))
    rw [Proj.map_preimage_basicOpen, p1GradedMap_X]
  let e : Spec (.of (Away (P1Graded S) (MvPolynomial.X i))) ≅ Limits.pullback (projLineMap φ) fR :=
    IsOpenImmersion.isoOfRangeEq fS (Limits.pullback.fst (projLineMap φ) fR) hrange
  have he_fst : e.hom ≫ Limits.pullback.fst (projLineMap φ) fR = fS :=
    IsOpenImmersion.isoOfRangeEq_hom_fac fS (Limits.pullback.fst (projLineMap φ) fR) hrange
  have he_snd : e.hom ≫ Limits.pullback.snd (projLineMap φ) fR = mapA := by
    rw [← cancel_mono fR, Category.assoc, ← Limits.pullback.condition, ← Category.assoc, he_fst, hsq]
  have haff : IsPullback mapA (fS ≫ projLineToSpec S) (fR ≫ projLineToSpec R) (Spec.map (CommRingCat.ofHom φ)) := by
    algebraize [φ, Polynomial.mapRingHom φ]
    have hpush_poly : IsPushout (CommRingCat.ofHom (algebraMap R R[X])) (CommRingCat.ofHom φ)
        (CommRingCat.ofHom (Polynomial.mapRingHom φ)) (CommRingCat.ofHom (algebraMap S S[X])) := by
      have h1 := (CommRingCat.isPushout_of_isPushout R S R[X] S[X]).flip
      convert h1 using 1
    have hpb_away : IsPullback mapA (fS ≫ projLineToSpec S) (fR ≫ projLineToSpec R)
        (Spec.map (CommRingCat.ofHom φ)) := by
      have hfR : fR ≫ projLineToSpec R = Spec.map (CommRingCat.ofHom
          ((HomogeneousLocalization.fromZeroRingHom (P1Graded R) (Submonoid.powers (MvPolynomial.X i))).comp
            (degZeroEquiv R).toRingHom)) := by
        dsimp only [fR, projLineCover, projLineToSpec]
        rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]; rfl
      have hfS : fS ≫ projLineToSpec S = Spec.map (CommRingCat.ofHom
          ((HomogeneousLocalization.fromZeroRingHom (P1Graded S) (Submonoid.powers (MvPolynomial.X i))).comp
            (degZeroEquiv S).toRingHom)) := by
        dsimp only [fS, projLineCover, projLineToSpec]
        rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]; rfl
      rw [hfR, hfS]
      have hpush_away : IsPushout
          (CommRingCat.ofHom
            ((HomogeneousLocalization.fromZeroRingHom (P1Graded R) (Submonoid.powers (MvPolynomial.X i))).comp
              (degZeroEquiv R).toRingHom))
          (CommRingCat.ofHom φ)
          (CommRingCat.ofHom (p1AwayMap φ i))
          (CommRingCat.ofHom
            ((HomogeneousLocalization.fromZeroRingHom (P1Graded S) (Submonoid.powers (MvPolynomial.X i))).comp
              (degZeroEquiv S).toRingHom)) := by
        fin_cases i
        · letI := awayAlgebra R (MvPolynomial.X (0 : Fin 2))
          letI := awayAlgebra S (MvPolynomial.X (0 : Fin 2))
          let eR : CommRingCat.of R[X] ≅ CommRingCat.of (Away (P1Graded R) (MvPolynomial.X (0 : Fin 2))) :=
            (awayX0Equiv R).toRingEquiv.toCommRingCatIso
          let eS : CommRingCat.of S[X] ≅ CommRingCat.of (Away (P1Graded S) (MvPolynomial.X (0 : Fin 2))) :=
            (awayX0Equiv S).toRingEquiv.toCommRingCatIso
          refine IsPushout.of_iso hpush_poly (Iso.refl _) eR (Iso.refl _) eS ?_ (by simp) ?_ ?_
          · apply CommRingCat.hom_ext; apply RingHom.ext; intro r
            exact (awayX0Equiv R).commutes r
          · apply CommRingCat.hom_ext; apply RingHom.ext; intro p
            have h := congrArg (fun g : R[X] →+* Away (P1Graded S) (MvPolynomial.X (0 : Fin 2)) => g p)
              (awayMap_comp_equiv_X0 φ)
            simpa [eR, eS] using h.symm
          · apply CommRingCat.hom_ext; apply RingHom.ext; intro s
            exact (awayX0Equiv S).commutes s
        · letI := awayAlgebra R (MvPolynomial.X (1 : Fin 2))
          letI := awayAlgebra S (MvPolynomial.X (1 : Fin 2))
          let eR : CommRingCat.of R[X] ≅ CommRingCat.of (Away (P1Graded R) (MvPolynomial.X (1 : Fin 2))) :=
            (awayX1Equiv R).toRingEquiv.toCommRingCatIso
          let eS : CommRingCat.of S[X] ≅ CommRingCat.of (Away (P1Graded S) (MvPolynomial.X (1 : Fin 2))) :=
            (awayX1Equiv S).toRingEquiv.toCommRingCatIso
          refine IsPushout.of_iso hpush_poly (Iso.refl _) eR (Iso.refl _) eS ?_ (by simp) ?_ ?_
          · apply CommRingCat.hom_ext; apply RingHom.ext; intro r
            exact (awayX1Equiv R).commutes r
          · apply CommRingCat.hom_ext; apply RingHom.ext; intro p
            have h := congrArg (fun g : R[X] →+* Away (P1Graded S) (MvPolynomial.X (1 : Fin 2)) => g p)
              (awayMap_comp_equiv_X1 φ)
            simpa [eR, eS] using h.symm
          · apply CommRingCat.hom_ext; apply RingHom.ext; intro s
            exact (awayX1Equiv S).commutes s
      exact isPullback_SpecMap_of_isPushout _ _ _ _ hpush_away
    exact hpb_away
  refine IsPullback.of_iso haff e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp; rfl) (by simp)
  · exact he_snd.symm
  · change fS ≫ projLineToSpec S = e.hom ≫ Limits.pullback.fst (projLineMap φ) fR ≫ projLineToSpec S
    rw [← Category.assoc, he_fst]

/-- Over any field `L`, `ℙ¹_L` is an integral scheme. -/
instance projLine_isIntegral (L : Type) [Field L] : IsIntegral (projLine L) := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  have hred_i : ∀ i : (projLineCover L).I₀, IsReduced ((projLineCover L).X i) := by
    intro i
    change IsReduced (Spec (.of (Away (P1Graded L) (MvPolynomial.X i))))
    haveI hdom : IsDomain (Away (P1Graded L) (MvPolynomial.X i)) := by
      fin_cases i
      · letI := awayAlgebra L (MvPolynomial.X (0 : Fin 2))
        exact (awayX0Equiv L).toRingEquiv.isDomain_iff.mp inferInstance
      · letI := awayAlgebra L (MvPolynomial.X (1 : Fin 2))
        exact (awayX1Equiv L).toRingEquiv.isDomain_iff.mp inferInstance
    infer_instance
  have hred : IsReduced (projLine L) := @IsReduced.of_openCover (projLine L) (projLineCover L) hred_i
  have hirr : IrreducibleSpace (projLine L) := by
    let botHom : HomogeneousIdeal (P1Graded L) :=
      ⟨⊥, fun _ p hp => by
        rw [Ideal.mem_bot] at hp ⊢; subst hp; simp⟩
    let η : projLine L :=
      ⟨botHom, Ideal.isPrime_bot, fun hle => by
        have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ∈
            HomogeneousIdeal.irrelevant (P1Graded L) := Xi_mem_irrelevant L 0
        have hbot : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) = 0 := Ideal.mem_bot.mp (hle hX0)
        exact MvPolynomial.X_ne_zero (0 : Fin 2) hbot⟩
    have hη_mem : ∀ (U : Set (projLine L)), IsOpen U → U.Nonempty → η ∈ U := by
      intro U hU ⟨x, hx⟩
      obtain ⟨V, ⟨U', ⟨f, rfl⟩, rfl⟩, hxV, hVU⟩ :=
        (Proj.isBasis_basicOpen (P1Graded L)).exists_subset_of_mem_open hx hU
      have hf_ne : f ≠ 0 := fun h0 => by
        have hnot : f ∉ x.asHomogeneousIdeal := hxV
        rw [h0] at hnot; exact hnot (Submodule.zero_mem _)
      refine hVU ?_
      change f ∉ (⊥ : Ideal (MvPolynomial (Fin 2) L))
      rwa [Ideal.mem_bot]
    have : Nonempty (projLine L) := ⟨η⟩
    have : PreirreducibleSpace (projLine L) :=
      ⟨fun u v hu hv hun hvn =>
        ⟨η, trivial, hη_mem u hu (hun.mono Set.inter_subset_right),
            hη_mem v hv (hvn.mono Set.inter_subset_right)⟩⟩
    exact ⟨inferInstance⟩
  exact ⟨hirr, hred⟩

instance projLineToSpec_geometricallyIntegral (K : Type) [Field K] :
    GeometricallyIntegral (projLineToSpec K) := by
  refine ⟨fun {L} _ g {W} fst snd h => ?_⟩
  let φ : K →+* L := (Spec.preimage g).hom
  have hg : g = Spec.map (CommRingCat.ofHom φ) := (Spec.map_preimage g).symm
  rw [hg] at h
  have hpb := projLine_isPullback φ
  let e : W ≅ projLine L := h.isoPullback ≪≫ hpb.isoPullback.symm
  exact IsIntegral.of_isIso e.inv

/-- `ℙ¹_K` packaged as a `SmoothCurve K` for Alpöge's `LineHeightWith` statement. -/
def projLineCurve (K : Type) [Field K] :
    SharpMordell.SmoothCurve K where
  X := projLine K
  hom := projLineToSpec K

/-- `ℙ¹_K` is an integral scheme (global form of `SharpMordell.SmoothCurve.isIntegral`). -/
instance projLineCurve_isIntegral (K : Type) [Field K] : IsIntegral (projLineCurve K).X :=
  (projLineCurve K).isIntegral

/-- The function field `K(ℙ¹)` is a field. -/
instance projLineCurve_field (K : Type) [Field K] : Field (projLineCurve K).field :=
  inferInstanceAs (Field (projLine K).functionField)

/-- The `K`-algebra structure on `K(ℙ¹)` given by the structure map (`SharpMordell.constants`). -/
instance projLineCurve_algebra (K : Type) [Field K] : Algebra K (projLineCurve K).field :=
  (SharpMordell.constants (projLineCurve K).hom).toAlgebra

/-! ### Section 4: Polynomial Pairs on `ℙ¹`, Étale Reduction, and `line_diffHeight_bound` -/

/-- Evaluation at `0` on the `D₊(X₁)` chart (`S = X₀ / X₁ ↦ 0`), cutting out the section `∞`. -/
def evalZeroAwayX1 (R : Type) [CommRing R] : Away (P1Graded R) (MvPolynomial.X (1 : Fin 2)) →+* R :=
  letI := awayAlgebra R (MvPolynomial.X (1 : Fin 2))
  (Polynomial.evalRingHom (0 : R)).comp (awayX1Equiv R).symm.toRingHom

lemma evalZeroAwayX1_comp_fromZero (R : Type) [CommRing R] :
    (evalZeroAwayX1 R).comp
      ((HomogeneousLocalization.fromZeroRingHom (P1Graded R) (Submonoid.powers (MvPolynomial.X (1 : Fin 2)))).comp
        (degZeroEquiv R).toRingHom) = RingHom.id R := by
  letI := awayAlgebra R (MvPolynomial.X (1 : Fin 2))
  ext r
  dsimp only [evalZeroAwayX1, RingHom.comp_apply, RingHom.id_apply]
  have h1 : (awayX1Equiv R).symm
      (HomogeneousLocalization.fromZeroRingHom (P1Graded R) (Submonoid.powers (MvPolynomial.X (1 : Fin 2)))
        (degZeroEquiv R r)) = Polynomial.C r := by
    change (awayX1Equiv R).symm (algebraMap R (Away (P1Graded R) (MvPolynomial.X 1)) r) = algebraMap R R[X] r
    exact (awayX1Equiv R).symm.commutes r
  change Polynomial.eval 0 ((awayX1Equiv R).symm
    (HomogeneousLocalization.fromZeroRingHom (P1Graded R) (Submonoid.powers (MvPolynomial.X (1 : Fin 2)))
      (degZeroEquiv R r))) = r
  rw [h1, Polynomial.eval_C]

lemma evalZeroAwayX1_surjective (R : Type) [CommRing R] : Function.Surjective (evalZeroAwayX1 R) := by
  intro r
  refine ⟨HomogeneousLocalization.fromZeroRingHom (P1Graded R) (Submonoid.powers (MvPolynomial.X 1)) (degZeroEquiv R r), ?_⟩
  exact congrArg (fun f : R →+* R => f r) (evalZeroAwayX1_comp_fromZero R)

lemma evalZeroAwayX1_awayX1Var (R : Type) [CommRing R] :
    evalZeroAwayX1 R (awayX1Var R) = 0 := by
  letI := awayAlgebra R (MvPolynomial.X (1 : Fin 2))
  have h1 : (awayX1Equiv R).symm (awayX1Var R) = Polynomial.X := by
    apply (awayX1Equiv R).injective
    rw [AlgEquiv.apply_symm_apply]
    simp [awayX1Equiv]
  change Polynomial.eval 0 ((awayX1Equiv R).symm (awayX1Var R)) = 0
  rw [h1, Polynomial.eval_X]

/-- The section `∞ : Spec R ⟶ ℙ¹_R` (cutting out `X₀ = 0` inside `D₊(X₁)`). -/
def inftySection (R : Type) [CommRing R] : Spec (.of R) ⟶ projLine R :=
  Spec.map (CommRingCat.ofHom (evalZeroAwayX1 R)) ≫ (projLineCover R).f 1

lemma inftySection_toSpec (R : Type) [CommRing R] :
    inftySection R ≫ projLineToSpec R = 𝟙 (Spec (.of R)) := by
  dsimp only [inftySection]
  rw [Category.assoc]
  have h1 : (projLineCover R).f 1 ≫ projLineToSpec R =
      Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom (P1Graded R) (Submonoid.powers (MvPolynomial.X 1))).comp
          (degZeroEquiv R).toRingHom)) := by
    dsimp only [projLineCover, projLineToSpec]
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]; rfl
  rw [h1, ← Spec.map_comp, ← CommRingCat.ofHom_comp, evalZeroAwayX1_comp_fromZero]
  exact Spec.map_id _

lemma inftySection_isClosedImmersion (R : Type) [CommRing R] :
    IsClosedImmersion (inftySection R) := by
  have hci : IsClosedImmersion (Spec.map (CommRingCat.ofHom (evalZeroAwayX1 R))) :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (evalZeroAwayX1 R))
      (evalZeroAwayX1_surjective R)
  have hpre : IsPreimmersion (inftySection R) := by
    dsimp only [inftySection]; infer_instance
  have hprop_comp : IsProper (inftySection R ≫ projLineToSpec R) := by
    rw [inftySection_toSpec R]; infer_instance
  haveI hprop : IsProper (inftySection R) := IsProper.of_comp (inftySection R) (projLineToSpec R)
  have hclosed : IsClosed (Set.range (inftySection R).base) := by
    rw [← Set.image_univ]
    exact (inftySection R).isClosedMap _ isClosed_univ
  exact IsClosedImmersion.of_isPreimmersion (inftySection R) hclosed

/-- The point at infinity `∞` on `projLineCurve K`. -/
def inftyPoint (K : Type) [Field K] : (projLineCurve K).Point :=
  ⟨inftySection K, inftySection_toSpec K⟩

lemma awayι_X1_notMem_basicOpen_X0_of_awayX1Var_mem {R : Type} [CommRing R]
    (q : PrimeSpectrum (Away (P1Graded R) (MvPolynomial.X (1 : Fin 2))))
    (hq : awayX1Var R ∈ q.asIdeal) :
    (projLineCover R).f 1 q ∉ Proj.basicOpen (P1Graded R) (MvPolynomial.X (0 : Fin 2)) := by
  intro hmem
  have hx1 : (projLineCover R).f 1 q ∈ Proj.basicOpen (P1Graded R) (MvPolynomial.X (1 : Fin 2)) := by
    rw [← Proj.opensRange_awayι (P1Graded R) (MvPolynomial.X 1) (Xi_mem_deg1 R 1) one_pos]
    exact ⟨q, rfl⟩
  let x := (projLineCover R).f 1 q
  have hU1 : IsAffineOpen (Proj.basicOpen (P1Graded R) (MvPolynomial.X (1 : Fin 2))) :=
    Proj.isAffineOpen_basicOpen (P1Graded R) (MvPolynomial.X 1) (Xi_mem_deg1 R 1) one_pos
  have hq_eq : PrimeSpectrum.comap (Proj.awayToSection (P1Graded R) (MvPolynomial.X 1)).hom
      (hU1.primeIdealOf ⟨x, hx1⟩) = q := by
    have hspec : (Proj.basicOpenIsoSpec (P1Graded R) (MvPolynomial.X 1) (Xi_mem_deg1 R 1) one_pos).hom ⟨x, hx1⟩ = q := by
      have hcomp := congrArg (fun f : Spec (.of (Away (P1Graded R) (MvPolynomial.X 1))) ⟶
          Spec (.of (Away (P1Graded R) (MvPolynomial.X 1))) => f.base q)
        (Iso.inv_hom_id (Proj.basicOpenIsoSpec (P1Graded R) (MvPolynomial.X 1) (Xi_mem_deg1 R 1) one_pos))
      have hx_sub : (⟨x, hx1⟩ : Proj.basicOpen (P1Graded R) (MvPolynomial.X 1)) =
          ((Proj.basicOpenIsoSpec (P1Graded R) (MvPolynomial.X 1) (Xi_mem_deg1 R 1) one_pos).inv).base q := by
        apply Subtype.ext
        rfl
      rw [hx_sub]
      exact hcomp
    rw [← hspec]
    rfl
  have hsect_mem : (Proj.awayToSection (P1Graded R) (MvPolynomial.X 1)).hom (awayX1Var R) ∈
      (hU1.primeIdealOf ⟨x, hx1⟩).asIdeal := by
    change awayX1Var R ∈ (PrimeSpectrum.comap (Proj.awayToSection (P1Graded R) (MvPolynomial.X 1)).hom
      (hU1.primeIdealOf ⟨x, hx1⟩)).asIdeal
    rw [hq_eq]
    exact hq
  letI := (projLine R).presheaf.algebra_section_stalk ⟨x, hx1⟩
  haveI hloc := hU1.isLocalization_stalk ⟨x, hx1⟩
  have hgerm_mem : (projLine R).presheaf.germ _ x hx1
      ((Proj.awayToSection (P1Graded R) (MvPolynomial.X 1)).hom (awayX1Var R)) ∈
      IsLocalRing.maximalIdeal ((projLine R).presheaf.stalk x) := by
    have hunder := IsLocalization.AtPrime.under_maximalIdeal
      (S := (projLine R).presheaf.stalk x) (hU1.primeIdealOf ⟨x, hx1⟩).asIdeal
    rw [← hunder] at hsect_mem
    exact hsect_mem
  haveI : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
  have hx1' : MvPolynomial.X (1 : Fin 2) ∈ x.asHomogeneousIdeal.toIdeal.primeCompl := hx1
  have hmem' : MvPolynomial.X (0 : Fin 2) ∈ x.asHomogeneousIdeal.toIdeal.primeCompl := hmem
  have hgerm_eq : (projLine R).presheaf.germ _ x hx1
      ((Proj.awayToSection (P1Graded R) (MvPolynomial.X 1)).hom (awayX1Var R)) =
      (Proj.stalkIso' (P1Graded R) x).symm
        (HomogeneousLocalization.mapId (P1Graded R) (Submonoid.powers_le.mpr hx1') (awayX1Var R)) := by
    have h := congrArg (fun g : CommRingCat.of (Away (P1Graded R) (MvPolynomial.X 1)) ⟶
        (projLine R).presheaf.stalk x => g.hom (awayX1Var R))
      (ProjectiveSpectrum.Proj.awayToSection_germ (P1Graded R) (MvPolynomial.X 1) x hx1)
    exact h
  have hunit : IsUnit (HomogeneousLocalization.mapId (P1Graded R) (Submonoid.powers_le.mpr hx1') (awayX1Var R)) := by
    let inv_el : HomogeneousLocalization.AtPrime (P1Graded R) x.asHomogeneousIdeal.toIdeal :=
      HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 1, Xi_mem_deg1 R 1⟩, ⟨MvPolynomial.X 0, Xi_mem_deg1 R 0⟩, hmem'⟩
    refine IsUnit.of_mul_eq_one inv_el ?_
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_one]
    have hmap_eq : HomogeneousLocalization.mapId (P1Graded R) (Submonoid.powers_le.mpr hx1') (awayX1Var R) =
        HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 0, Xi_mem_deg1 R 0⟩,
          ⟨MvPolynomial.X 1, Xi_mem_deg1 R 1⟩, hx1'⟩ := rfl
    rw [hmap_eq, HomogeneousLocalization.val_mul,
      HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk, Localization.mk_mul,
      ← Localization.mk_one, Localization.mk_eq_mk_iff]
    refine Localization.r_of_eq ?_
    change (1 : MvPolynomial (Fin 2) R) * (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) =
      (MvPolynomial.X (1 : Fin 2) * MvPolynomial.X (0 : Fin 2)) * (1 : MvPolynomial (Fin 2) R)
    ring
  have hunit_stalk : IsUnit ((projLine R).presheaf.germ _ x hx1
      ((Proj.awayToSection (P1Graded R) (MvPolynomial.X 1)).hom (awayX1Var R))) := by
    rw [hgerm_eq]
    exact hunit.map (Proj.stalkIso' (P1Graded R) x).symm.toRingHom
  exact IsLocalRing.notMem_maximalIdeal.mpr hunit_stalk hgerm_mem

lemma inftySection_notMem_basicOpen_X0 (R : Type) [CommRing R] (p : Spec (.of R)) :
    (inftySection R).base p ∉ Proj.basicOpen (P1Graded R) (MvPolynomial.X (0 : Fin 2)) := by
  dsimp only [inftySection]
  refine awayι_X1_notMem_basicOpen_X0_of_awayX1Var_mem _ ?_
  change evalZeroAwayX1 R (awayX1Var R) ∈ p.asIdeal
  rw [evalZeroAwayX1_awayX1Var]
  exact p.asIdeal.zero_mem

lemma mem_basicOpen_X0_or_eq_inftyPoint {K : Type} [Field K] (y : projLine K) :
    y ∈ Proj.basicOpen (P1Graded K) (MvPolynomial.X (0 : Fin 2)) ∨ y = (inftyPoint K).centre := by
  by_cases hy0 : y ∈ Proj.basicOpen (P1Graded K) (MvPolynomial.X (0 : Fin 2))
  · exact Or.inl hy0
  · right
    have hy1 : y ∈ Proj.basicOpen (P1Graded K) (MvPolynomial.X (1 : Fin 2)) := by
      by_contra hy1
      apply y.not_irrelevant_le
      change (HomogeneousIdeal.irrelevant (P1Graded K)).toIdeal ≤ y.asHomogeneousIdeal.toIdeal
      refine (irrelevant_le_span_X0_X1 K).trans ?_
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact not_not.mp hy0
      · exact not_not.mp hy1
    have hy1_range : y ∈ Set.range ((projLineCover K).f 1).base := by
      change y ∈ (((projLineCover K).f 1).opensRange : Set (projLine K))
      rw [Proj.opensRange_awayι]
      exact hy1
    obtain ⟨q, rfl⟩ := hy1_range
    letI := awayAlgebra K (MvPolynomial.X (1 : Fin 2))
    let 𝔭 : PrimeSpectrum K[X] := PrimeSpectrum.comap (awayX1Equiv K).toRingHom q
    have hX_mem : Polynomial.X ∈ 𝔭.asIdeal := by
      change (awayX1Equiv K) Polynomial.X ∈ q.asIdeal
      have hvar : (awayX1Equiv K) Polynomial.X = awayX1Var K := by simp [awayX1Equiv]
      rw [hvar]
      by_contra hnot
      have hU1 : IsAffineOpen (Proj.basicOpen (P1Graded K) (MvPolynomial.X (1 : Fin 2))) :=
        Proj.isAffineOpen_basicOpen (P1Graded K) (MvPolynomial.X 1) (Xi_mem_deg1 K 1) one_pos
      have hx1 : (projLineCover K).f 1 q ∈ Proj.basicOpen (P1Graded K) (MvPolynomial.X (1 : Fin 2)) := hy1
      let x := (projLineCover K).f 1 q
      have hq_eq : PrimeSpectrum.comap (Proj.awayToSection (P1Graded K) (MvPolynomial.X 1)).hom
          (hU1.primeIdealOf ⟨x, hx1⟩) = q := by
        have hspec : (Proj.basicOpenIsoSpec (P1Graded K) (MvPolynomial.X 1) (Xi_mem_deg1 K 1) one_pos).hom ⟨x, hx1⟩ = q := by
          have hcomp := congrArg (fun f : Spec (.of (Away (P1Graded K) (MvPolynomial.X 1))) ⟶
              Spec (.of (Away (P1Graded K) (MvPolynomial.X 1))) => f.base q)
            (Iso.inv_hom_id (Proj.basicOpenIsoSpec (P1Graded K) (MvPolynomial.X 1) (Xi_mem_deg1 K 1) one_pos))
          have hx_sub : ⟨x, hx1⟩ =
              ((Proj.basicOpenIsoSpec (P1Graded K) (MvPolynomial.X 1) (Xi_mem_deg1 K 1) one_pos).inv).base q := by
            apply Subtype.ext; rfl
          rw [hx_sub]; simpa using hcomp
        rw [← hspec]; rfl
      have hsect_not : (Proj.awayToSection (P1Graded K) (MvPolynomial.X 1)).hom (awayX1Var K) ∉
          (hU1.primeIdealOf ⟨x, hx1⟩).asIdeal := by
        intro hmem; apply hnot
        have : awayX1Var K ∈ (PrimeSpectrum.comap (Proj.awayToSection (P1Graded K) (MvPolynomial.X 1)).hom
            (hU1.primeIdealOf ⟨x, hx1⟩)).asIdeal := hmem
        rwa [hq_eq] at this
      letI := (projLine K).presheaf.algebra_section_stalk ⟨x, hx1⟩
      haveI hloc := hU1.isLocalization_stalk ⟨x, hx1⟩
      have hgerm_unit : IsUnit ((projLine K).presheaf.germ _ x hx1
          ((Proj.awayToSection (P1Graded K) (MvPolynomial.X 1)).hom (awayX1Var K))) := by
        rw [← IsLocalRing.notMem_maximalIdeal]
        intro hmem
        have hunder := IsLocalization.AtPrime.under_maximalIdeal
          (S := (projLine K).presheaf.stalk x) (hU1.primeIdealOf ⟨x, hx1⟩).asIdeal
        exact hsect_not (hunder ▸ hmem)
      haveI : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
      have hx1' : MvPolynomial.X (1 : Fin 2) ∈ x.asHomogeneousIdeal.toIdeal.primeCompl := hx1
      have hgerm_eq : (projLine K).presheaf.germ _ x hx1
          ((Proj.awayToSection (P1Graded K) (MvPolynomial.X 1)).hom (awayX1Var K)) =
          (Proj.stalkIso' (P1Graded K) x).symm
            (HomogeneousLocalization.mapId (P1Graded K) (Submonoid.powers_le.mpr hx1') (awayX1Var K)) :=
        congrArg (fun g : CommRingCat.of (Away (P1Graded K) (MvPolynomial.X 1)) ⟶
          (projLine K).presheaf.stalk x => g.hom (awayX1Var K))
          (ProjectiveSpectrum.Proj.awayToSection_germ (P1Graded K) (MvPolynomial.X 1) x hx1)
      rw [hgerm_eq] at hgerm_unit
      have hmap_unit : IsUnit (HomogeneousLocalization.mapId (P1Graded K) (Submonoid.powers_le.mpr hx1') (awayX1Var K)) := by
        have h1 := hgerm_unit.map (Proj.stalkIso' (P1Graded K) x).toRingHom
        change IsUnit ((Proj.stalkIso' (P1Graded K) x) ((Proj.stalkIso' (P1Graded K) x).symm _)) at h1
        rwa [RingEquiv.apply_symm_apply] at h1
      have hX0_in : MvPolynomial.X (0 : Fin 2) ∈ x.asHomogeneousIdeal.toIdeal := not_not.mp hy0
      obtain ⟨u, hu⟩ := hmap_unit
      have h1 : (HomogeneousLocalization.mapId (P1Graded K) (Submonoid.powers_le.mpr hx1') (awayX1Var K) *
          (u⁻¹ : _)).val = 1 := by
        rw [← hu, Units.mul_inv, HomogeneousLocalization.val_one]
      obtain ⟨v, hv⟩ := HomogeneousLocalization.mk_surjective (u⁻¹ : _).1
      rw [← hv, HomogeneousLocalization.val_mul] at h1
      have hmap_eq : HomogeneousLocalization.mapId (P1Graded K) (Submonoid.powers_le.mpr hx1') (awayX1Var K) =
          HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 0, Xi_mem_deg1 K 0⟩,
            ⟨MvPolynomial.X 1, Xi_mem_deg1 K 1⟩, hx1'⟩ := rfl
      rw [hmap_eq, HomogeneousLocalization.val_mk,
        HomogeneousLocalization.val_mk, Localization.mk_mul, ← Localization.mk_one,
        Localization.mk_eq_mk_iff] at h1
      obtain ⟨⟨c, hc⟩, hc_eq⟩ := Localization.r_iff_exists.mp h1
      have hprod_mem : c * (MvPolynomial.X (1 : Fin 2) * v.den.1) ∈ x.asHomogeneousIdeal.toIdeal := by
        have h1' : c * (MvPolynomial.X (0 : Fin 2) * v.num.1) = c * (MvPolynomial.X (1 : Fin 2) * v.den.1) := by
          simpa [mul_one, one_mul] using hc_eq
        rw [← h1']
        exact Ideal.mul_mem_left _ c (Ideal.mul_mem_right _ _ hX0_in)
      have hnot_mem : c * (MvPolynomial.X (1 : Fin 2) * v.den.1) ∉ x.asHomogeneousIdeal.toIdeal :=
        x.isPrime.mul_notMem hc (x.isPrime.mul_notMem hy1 v.den_mem)
      exact hnot_mem hprod_mem
    have hmax : (Ideal.span ({Polynomial.X} : Set K[X])).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
    have h𝔭_eq : 𝔭.asIdeal = Ideal.span {Polynomial.X} :=
      (hmax.eq_of_le 𝔭.isPrime.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX_mem))).symm
    have hq_eq : q = PrimeSpectrum.comap (evalZeroAwayX1 K) (IsLocalRing.closedPoint K) := by
      apply PrimeSpectrum.ext
      have hcom : Ideal.comap (awayX1Equiv K).toRingHom q.asIdeal =
          Ideal.comap (awayX1Equiv K).toRingHom
            (Ideal.comap (evalZeroAwayX1 K) (IsLocalRing.closedPoint K).asIdeal) := by
        change 𝔭.asIdeal = _
        rw [h𝔭_eq, Ideal.comap_comap]
        have hcomp : (evalZeroAwayX1 K).comp (awayX1Equiv K).toRingHom = Polynomial.evalRingHom (0 : K) := by
          apply Polynomial.ringHom_ext
          · intro r
            dsimp only [RingHom.comp_apply, evalZeroAwayX1]
            change Polynomial.eval 0 ((awayX1Equiv K).symm ((awayX1Equiv K) (Polynomial.C r))) =
              Polynomial.eval 0 (Polynomial.C r)
            rw [AlgEquiv.symm_apply_apply]
          · dsimp only [RingHom.comp_apply, evalZeroAwayX1]
            change Polynomial.eval 0 ((awayX1Equiv K).symm ((awayX1Equiv K) Polynomial.X)) =
              Polynomial.eval 0 Polynomial.X
            rw [AlgEquiv.symm_apply_apply]
        rw [hcomp]
        have hclosed_bot : (IsLocalRing.closedPoint K).asIdeal = ⊥ :=
          Ideal.eq_bot_of_prime (IsLocalRing.closedPoint K).asIdeal
        rw [hclosed_bot]
        ext p
        simp only [Ideal.mem_span_singleton, Ideal.mem_comap, Ideal.mem_bot,
          Polynomial.coe_evalRingHom, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      ext x
      obtain ⟨p, rfl⟩ := (awayX1Equiv K).surjective x
      exact SetLike.ext_iff.mp hcom p
    rw [hq_eq]
    rfl

/-- Ring isomorphism `K[X] ≃+* Γ(ℙ¹_K, D₊(X₀))`. -/
def polyToGammaU0 (K : Type) [Field K] :
    K[X] ≃+* Γ(projLine K, Proj.basicOpen (P1Graded K) (MvPolynomial.X (0 : Fin 2))) :=
  letI := awayAlgebra K (MvPolynomial.X (0 : Fin 2))
  (awayX0Equiv K).toRingEquiv.trans
    (Proj.basicOpenIsoAway (P1Graded K) (MvPolynomial.X (0 : Fin 2)) (Xi_mem_deg1 K 0) one_pos).commRingCatIsoToRingEquiv

/-- Ring isomorphism `K[X] ≃+* Γ(ℙ¹_K, D₊(X₁))`. -/
def polyToGammaU1 (K : Type) [Field K] :
    K[X] ≃+* Γ(projLine K, Proj.basicOpen (P1Graded K) (MvPolynomial.X (1 : Fin 2))) :=
  letI := awayAlgebra K (MvPolynomial.X (1 : Fin 2))
  (awayX1Equiv K).toRingEquiv.trans
    (Proj.basicOpenIsoAway (P1Graded K) (MvPolynomial.X (1 : Fin 2)) (Xi_mem_deg1 K 1) one_pos).commRingCatIsoToRingEquiv

lemma genericPoint_mem_basicOpen_Xi (K : Type) [Field K] (i : Fin 2) :
    genericPoint (projLine K) ∈ Proj.basicOpen (P1Graded K) (MvPolynomial.X i) := by
  have hne : (Proj.basicOpen (P1Graded K) (MvPolynomial.X i) : Set (projLine K)).Nonempty := by
    rw [← Proj.opensRange_awayι (P1Graded K) (MvPolynomial.X i) (Xi_mem_deg1 K i) one_pos]
    haveI : Nontrivial (Away (P1Graded K) (MvPolynomial.X i)) := by
      fin_cases i
      · letI := awayAlgebra K (MvPolynomial.X (0 : Fin 2))
        exact (awayX0Equiv K).symm.toRingEquiv.nontrivial
      · letI := awayAlgebra K (MvPolynomial.X (1 : Fin 2))
        exact (awayX1Equiv K).symm.toRingEquiv.nontrivial
    obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum (Away (P1Graded K) (MvPolynomial.X i))))
    exact ⟨_, q, rfl⟩
  exact ((genericPoint_spec (projLine K)).mem_open_set_iff (Proj.basicOpen (P1Graded K) (MvPolynomial.X i)).isOpen).mpr
    (by simpa using hne)

/-- The `K`-algebra homomorphism `K[X] →ₐ[K] (projLineCurve K).field` on the `D₊(X₀)` chart. -/
def polyToField (K : Type) [Field K] : K[X] →ₐ[K] (projLineCurve K).field :=
  let U₀ := Proj.basicOpen (P1Graded K) (MvPolynomial.X (0 : Fin 2))
  let hη0 : genericPoint (projLine K) ∈ U₀ := genericPoint_mem_basicOpen_Xi K 0
  let φ : K[X] →+* (projLineCurve K).field :=
    ((projLine K).presheaf.germ U₀ (genericPoint (projLine K)) hη0).hom.comp (polyToGammaU0 K).toRingHom
  { toRingHom := φ
    commutes' := fun r => by
      dsimp only [φ, RingHom.comp_apply, polyToGammaU0]
      change ((projLine K).presheaf.germ U₀ (genericPoint (projLine K)) hη0).hom
        ((Proj.awayToSection (P1Graded K) (MvPolynomial.X 0)).hom
          ((letI := awayAlgebra K (MvPolynomial.X 0); awayX0Equiv K) (Polynomial.C r))) =
        ((Scheme.ΓSpecIso (.of K)).inv ≫ (projLineToSpec K).appTop ≫
          (projLine K).presheaf.germ ⊤ (genericPoint (projLine K)) trivial).hom r
      have hCr : (letI := awayAlgebra K (MvPolynomial.X 0); awayX0Equiv K) (Polynomial.C r) =
          HomogeneousLocalization.fromZeroRingHom (P1Graded K) (Submonoid.powers (MvPolynomial.X 0))
            (degZeroEquiv K r) := by
        letI := awayAlgebra K (MvPolynomial.X 0)
        change (awayX0Equiv K) (algebraMap K K[X] r) = _
        rw [AlgEquiv.commutes]; rfl
      rw [hCr]
      have hres : (projLineToSpec K).appTop ≫ (projLine K).presheaf.germ ⊤ (genericPoint (projLine K)) trivial =
          ((projLineToSpec K).appTop ≫ (projLine K).presheaf.map (homOfLE le_top).op) ≫
            (projLine K).presheaf.germ U₀ (genericPoint (projLine K)) hη0 := by
        rw [Category.assoc, TopCat.Presheaf.germ_res]
      have happ : (Scheme.ΓSpecIso (.of K)).inv ≫ (projLineToSpec K).appTop ≫
            (projLine K).presheaf.map (homOfLE le_top).op =
          CommRingCat.ofHom
            ((HomogeneousLocalization.fromZeroRingHom (P1Graded K) (Submonoid.powers (MvPolynomial.X 0))).comp
              (degZeroEquiv K).toRingHom) ≫
            Proj.awayToSection (P1Graded K) (MvPolynomial.X 0) := by
        have hcomp : (projLineCover K).f 0 ≫ projLineToSpec K =
            Spec.map (CommRingCat.ofHom
              ((HomogeneousLocalization.fromZeroRingHom (P1Graded K) (Submonoid.powers (MvPolynomial.X 0))).comp
                (degZeroEquiv K).toRingHom)) := by
          dsimp only [projLineCover, projLineToSpec]
          rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]; rfl
        have htop := congrArg (fun g : Spec (.of (Away (P1Graded K) (MvPolynomial.X 0))) ⟶ Spec (.of K) =>
            (Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop ≫ (Scheme.ΓSpecIso _).hom) hcomp
        have hrhs : (Scheme.ΓSpecIso (.of K)).inv ≫
            (Spec.map (CommRingCat.ofHom
              ((HomogeneousLocalization.fromZeroRingHom (P1Graded K) (Submonoid.powers (MvPolynomial.X 0))).comp
                (degZeroEquiv K).toRingHom))).appTop ≫
            (Scheme.ΓSpecIso _).hom =
            CommRingCat.ofHom
              ((HomogeneousLocalization.fromZeroRingHom (P1Graded K) (Submonoid.powers (MvPolynomial.X 0))).comp
                (degZeroEquiv K).toRingHom) := by
          rw [← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
        let eSpec := Proj.basicOpenIsoSpec (P1Graded K) (MvPolynomial.X 0) (Xi_mem_deg1 K 0) one_pos
        have hlhs : (Scheme.ΓSpecIso (.of K)).inv ≫ ((projLineCover K).f 0 ≫ projLineToSpec K).appTop ≫
            (Scheme.ΓSpecIso _).hom =
            (Scheme.ΓSpecIso (.of K)).inv ≫ (projLineToSpec K).appTop ≫
              (projLine K).presheaf.map (homOfLE le_top).op ≫
              (Proj.basicOpenIsoAway (P1Graded K) (MvPolynomial.X 0) (Xi_mem_deg1 K 0) one_pos).inv := by
          have hf0 : (projLineCover K).f 0 = eSpec.inv ≫ U₀.ι := rfl
          have hmid : U₀.topIso.inv ≫ eSpec.inv.appTop ≫ (Scheme.ΓSpecIso _).hom =
              (Proj.basicOpenIsoAway (P1Graded K) (MvPolynomial.X 0) (Xi_mem_deg1 K 0) one_pos).inv := by
            rw [← Category.id_comp (Proj.basicOpenIsoAway _ _ _ _).inv, Iso.eq_comp_inv]
            have h2 : eSpec.hom.appTop = (Scheme.ΓSpecIso _).hom ≫
                Proj.awayToSection (P1Graded K) (MvPolynomial.X 0) ≫ U₀.topIso.inv :=
              Proj.basicOpenToSpec_app_top (P1Graded K) (MvPolynomial.X 0)
            have h5 : eSpec.inv.appTop ≫ (Scheme.ΓSpecIso _).hom ≫
                Proj.awayToSection (P1Graded K) (MvPolynomial.X 0) ≫ U₀.topIso.inv = 𝟙 _ := by
              rw [← h2]
              have hcomp_id : eSpec.inv.appTop ≫ eSpec.hom.appTop = (eSpec.hom ≫ eSpec.inv).appTop :=
                (Scheme.Hom.comp_appTop eSpec.hom eSpec.inv).symm
              rw [hcomp_id, Iso.hom_inv_id, Scheme.Hom.id_appTop]
            have h6 : U₀.topIso.inv ≫ eSpec.inv.appTop ≫ (Scheme.ΓSpecIso _).hom ≫
                Proj.awayToSection (P1Graded K) (MvPolynomial.X 0) = 𝟙 _ := by
              rw [← cancel_mono U₀.topIso.inv, Category.id_comp]
              have h5' := congrArg (U₀.topIso.inv ≫ ·) h5
              rw [Category.comp_id] at h5'
              simpa only [Category.assoc] using h5'
            have h6' : (U₀.topIso.inv ≫ eSpec.inv.appTop ≫ (Scheme.ΓSpecIso _).hom) ≫
                (Proj.basicOpenIsoAway (P1Graded K) (MvPolynomial.X 0) (Xi_mem_deg1 K 0) one_pos).hom = 𝟙 _ := by
              simpa only [Category.assoc, Proj.basicOpenIsoAway, asIso_hom] using h6
            exact h6'
          have hι : U₀.ι.appTop = (projLine K).presheaf.map (homOfLE le_top).op ≫ U₀.topIso.inv := by
            rw [Scheme.Opens.ι_appTop]
            change (projLine K).presheaf.map (homOfLE _).op =
              (projLine K).presheaf.map (homOfLE le_top).op ≫
                (projLine K).presheaf.map (eqToHom (U₀.ι_image_top)).op
            rw [← Functor.map_comp]
            rfl
          rw [hf0, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, hι]
          simp only [Category.assoc]
          have hmid' : U₀.topIso.inv ≫ eSpec.inv.appTop ≫ (Scheme.ΓSpecIso _).hom =
              (Proj.basicOpenIsoAway (P1Graded K) (MvPolynomial.X 0) (Xi_mem_deg1 K 0) one_pos).inv := hmid
          rw [hmid']
        rw [hlhs, hrhs] at htop
        have h8 := congrArg (· ≫ Proj.awayToSection (P1Graded K) (MvPolynomial.X 0)) htop
        simpa [Category.assoc, Proj.basicOpenIsoAway] using h8
      have hfinal_mor : (Scheme.ΓSpecIso (.of K)).inv ≫ (projLineToSpec K).appTop ≫
            (projLine K).presheaf.germ ⊤ (genericPoint (projLine K)) trivial =
          CommRingCat.ofHom
            ((HomogeneousLocalization.fromZeroRingHom (P1Graded K) (Submonoid.powers (MvPolynomial.X 0))).comp
              (degZeroEquiv K).toRingHom) ≫
            Proj.awayToSection (P1Graded K) (MvPolynomial.X 0) ≫
            (projLine K).presheaf.germ U₀ (genericPoint (projLine K)) hη0 := by
        rw [hres, ← Category.assoc, happ, Category.assoc]
      exact (congrArg (fun g : CommRingCat.of K ⟶ (projLine K).presheaf.stalk (genericPoint (projLine K)) => g.hom r)
        hfinal_mor).symm }

/-- The standard coordinate `T = X₁ / X₀` in the function field of `ℙ¹_K`. -/
def stdCoord (K : Type) [Field K] : (projLineCurve K).field :=
  polyToField K Polynomial.X

lemma polyToField_apply (K : Type) [Field K] (p : K[X]) :
    polyToField K p =
      ((projLine K).presheaf.germ (Proj.basicOpen (P1Graded K) (MvPolynomial.X (0 : Fin 2)))
        (genericPoint (projLine K)) (genericPoint_mem_basicOpen_Xi K 0)).hom (polyToGammaU0 K p) :=
  rfl

lemma polyToField_eq_aeval (K : Type) [Field K] (p : K[X]) :
    polyToField K p = Polynomial.aeval (stdCoord K) p := by
  have h : polyToField K = Polynomial.aeval (stdCoord K) := by
    apply Polynomial.algHom_ext
    simp [stdCoord]
  exact congrArg (fun f : K[X] →ₐ[K] (projLineCurve K).field => f p) h

lemma adjoin_stdCoord_eq_top (K : Type) [Field K] :
    IntermediateField.adjoin K ({stdCoord K} : Set (projLineCurve K).field) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  let U₀ := Proj.basicOpen (P1Graded K) (MvPolynomial.X (0 : Fin 2))
  have hU₀ : IsAffineOpen U₀ := Proj.isAffineOpen_basicOpen (P1Graded K) (MvPolynomial.X 0) (Xi_mem_deg1 K 0) one_pos
  haveI : Nonempty U₀ := ⟨⟨genericPoint (projLine K), genericPoint_mem_basicOpen_Xi K 0⟩⟩
  have hfrac : IsFractionRing Γ(projLine K, U₀) (projLine K).functionField :=
    functionField_isFractionRing_of_isAffineOpen (projLine K) U₀ hU₀
  obtain ⟨⟨a, b, hb⟩, hzab⟩ := IsLocalization.surj (M := nonZeroDivisors Γ(projLine K, U₀))
    (S := (projLine K).functionField) z
  let p := (polyToGammaU0 K).symm a
  let q := (polyToGammaU0 K).symm b
  have ha : polyToGammaU0 K p = a := (polyToGammaU0 K).apply_symm_apply a
  have hb' : polyToGammaU0 K q = b := (polyToGammaU0 K).apply_symm_apply b
  have hgb_ne : ((projLine K).germToFunctionField U₀).hom b ≠ 0 := by
    intro h0
    have h1 := IsFractionRing.injective Γ(projLine K, U₀) (projLine K).functionField
    have hb0 : b = 0 := h1 (h0.trans (map_zero _).symm)
    exact (nonZeroDivisors.ne_zero hb) hb0
  have hq_ne : polyToField K q ≠ 0 := by
    rw [polyToField_apply]
    change ((projLine K).germToFunctionField U₀).hom (polyToGammaU0 K q) ≠ 0
    rwa [hb']
  have hz_eq : z = polyToField K p / polyToField K q := by
    rw [eq_div_iff hq_ne]
    rw [polyToField_apply, polyToField_apply]
    let z' : (projLine K).functionField := z
    have h1 : z' * ((projLine K).germToFunctionField U₀).hom (polyToGammaU0 K q) =
        ((projLine K).germToFunctionField U₀).hom (polyToGammaU0 K p) := by
      rw [ha, hb']; exact hzab
    exact h1
  have haeval_mem : ∀ r : K[X], Polynomial.aeval (stdCoord K) r ∈
      IntermediateField.adjoin K ({stdCoord K} : Set (projLineCurve K).field) := by
    intro r
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | monomial m c =>
      rw [Polynomial.aeval_monomial]
      exact mul_mem (IntermediateField.algebraMap_mem _ c)
        (pow_mem (IntermediateField.subset_adjoin K _ (Set.mem_singleton _)) m)
  rw [hz_eq, polyToField_eq_aeval, polyToField_eq_aeval]
  exact div_mem (haeval_mem p) (haeval_mem q)

lemma stdCoord_notMem_localRing_infty (K : Type) [Field K] :
    stdCoord K ∉ SharpMordell.localRing (inftyPoint K).centre := by
  let U₀ := Proj.basicOpen (P1Graded K) (MvPolynomial.X (0 : Fin 2))
  let U₁ := Proj.basicOpen (P1Graded K) (MvPolynomial.X (1 : Fin 2))
  let η := genericPoint (projLine K)
  have hη0 : η ∈ U₀ := genericPoint_mem_basicOpen_Xi K 0
  have hη1 : η ∈ U₁ := genericPoint_mem_basicOpen_Xi K 1
  let xInf : projLine K := (inftyPoint K).centre
  have hxInf1 : xInf ∈ U₁ := by
    dsimp only [U₁]
    rw [← Proj.opensRange_awayι (P1Graded K) (MvPolynomial.X 1) (Xi_mem_deg1 K 1) one_pos]
    exact ⟨_, rfl⟩
  let s₁ : Γ(projLine K, U₁) := (Proj.awayToSection (P1Graded K) (MvPolynomial.X 1)).hom (awayX1Var K)
  let s_stalk : (projLine K).presheaf.stalk xInf := (projLine K).presheaf.germ U₁ xInf hxInf1 s₁
  let u0 : (projLine K).functionField := stdCoord K
  have hs_mul : u0 * algebraMap ((projLine K).presheaf.stalk xInf) (projLine K).functionField s_stalk = 1 := by
    have hcomp : algebraMap ((projLine K).presheaf.stalk xInf) (projLine K).functionField s_stalk =
        ((projLine K).presheaf.germ U₁ η hη1).hom s₁ := by
      haveI : Nonempty U₁ := ⟨⟨η, hη1⟩⟩
      letI := (projLine K).presheaf.algebra_section_stalk ⟨xInf, hxInf1⟩
      haveI := functionField_isScalarTower (projLine K) U₁ ⟨xInf, hxInf1⟩
      exact (IsScalarTower.algebraMap_apply Γ(projLine K, U₁) ((projLine K).presheaf.stalk xInf)
        (projLine K).functionField s₁).symm
    rw [hcomp]
    haveI : η.asHomogeneousIdeal.toIdeal.IsPrime := η.isPrime
    have hη0' : MvPolynomial.X (0 : Fin 2) ∈ η.asHomogeneousIdeal.toIdeal.primeCompl := hη0
    have hη1' : MvPolynomial.X (1 : Fin 2) ∈ η.asHomogeneousIdeal.toIdeal.primeCompl := hη1
    have h0 : u0 = (Proj.stalkIso' (P1Graded K) η).symm
        (HomogeneousLocalization.mapId (P1Graded K) (Submonoid.powers_le.mpr hη0') (awayX0Var K)) := by
      have h := congrArg (fun g : CommRingCat.of (Away (P1Graded K) (MvPolynomial.X 0)) ⟶
          (projLine K).presheaf.stalk η => g.hom (awayX0Var K))
        (ProjectiveSpectrum.Proj.awayToSection_germ (P1Graded K) (MvPolynomial.X 0) η hη0)
      have hx0 : (letI := awayAlgebra K (MvPolynomial.X 0); awayX0Equiv K) Polynomial.X = awayX0Var K := by
        letI := awayAlgebra K (MvPolynomial.X 0); simp [awayX0Equiv]
      dsimp only [u0, stdCoord]
      rw [polyToField_apply]
      dsimp only [polyToGammaU0, RingEquiv.trans_apply]
      change ((projLine K).presheaf.germ U₀ η hη0).hom
        ((Proj.awayToSection (P1Graded K) (MvPolynomial.X 0)).hom
          ((letI := awayAlgebra K (MvPolynomial.X 0); awayX0Equiv K) Polynomial.X)) = _
      rw [hx0]
      exact h
    have h1 : ((projLine K).presheaf.germ U₁ η hη1).hom s₁ =
        (Proj.stalkIso' (P1Graded K) η).symm
          (HomogeneousLocalization.mapId (P1Graded K) (Submonoid.powers_le.mpr hη1') (awayX1Var K)) := by
      exact congrArg (fun g : CommRingCat.of (Away (P1Graded K) (MvPolynomial.X 1)) ⟶
          (projLine K).presheaf.stalk η => g.hom (awayX1Var K))
        (ProjectiveSpectrum.Proj.awayToSection_germ (P1Graded K) (MvPolynomial.X 1) η hη1)
    rw [h0, h1]
    change (Proj.stalkIso' (P1Graded K) η).symm
        (HomogeneousLocalization.mapId (P1Graded K) (Submonoid.powers_le.mpr hη0') (awayX0Var K)) *
      (Proj.stalkIso' (P1Graded K) η).symm
        (HomogeneousLocalization.mapId (P1Graded K) (Submonoid.powers_le.mpr hη1') (awayX1Var K)) = 1
    rw [← map_mul]
    rw [show HomogeneousLocalization.mapId (P1Graded K) (Submonoid.powers_le.mpr hη0') (awayX0Var K) *
        HomogeneousLocalization.mapId (P1Graded K) (Submonoid.powers_le.mpr hη1') (awayX1Var K) = 1 from by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_one]
      have hm0 : HomogeneousLocalization.mapId (P1Graded K) (Submonoid.powers_le.mpr hη0') (awayX0Var K) =
          HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 1, Xi_mem_deg1 K 1⟩,
            ⟨MvPolynomial.X 0, Xi_mem_deg1 K 0⟩, hη0'⟩ := rfl
      have hm1 : HomogeneousLocalization.mapId (P1Graded K) (Submonoid.powers_le.mpr hη1') (awayX1Var K) =
          HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 0, Xi_mem_deg1 K 0⟩,
            ⟨MvPolynomial.X 1, Xi_mem_deg1 K 1⟩, hη1'⟩ := rfl
      rw [hm0, hm1, HomogeneousLocalization.val_mul,
        HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk, Localization.mk_mul,
        ← Localization.mk_one, Localization.mk_eq_mk_iff]
      refine Localization.r_of_eq ?_
      change (1 : MvPolynomial (Fin 2) K) * (MvPolynomial.X (1 : Fin 2) * MvPolynomial.X (0 : Fin 2)) =
        (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) * (1 : MvPolynomial (Fin 2) K)
      ring]
    exact map_one _
  have hs_max : s_stalk ∈ IsLocalRing.maximalIdeal ((projLine K).presheaf.stalk xInf) := by
    have hU1 : IsAffineOpen U₁ := Proj.isAffineOpen_basicOpen (P1Graded K) (MvPolynomial.X 1) (Xi_mem_deg1 K 1) one_pos
    letI := (projLine K).presheaf.algebra_section_stalk ⟨xInf, hxInf1⟩
    haveI hloc := hU1.isLocalization_stalk ⟨xInf, hxInf1⟩
    have hunder := IsLocalization.AtPrime.under_maximalIdeal
      (S := (projLine K).presheaf.stalk xInf) (hU1.primeIdealOf ⟨xInf, hxInf1⟩).asIdeal
    change s₁ ∈ Ideal.under Γ(projLine K, U₁) (IsLocalRing.maximalIdeal ((projLine K).presheaf.stalk xInf))
    rw [hunder]
    let q := PrimeSpectrum.comap (evalZeroAwayX1 K) (IsLocalRing.closedPoint K)
    have hq_eq : PrimeSpectrum.comap (Proj.awayToSection (P1Graded K) (MvPolynomial.X 1)).hom
        (hU1.primeIdealOf ⟨xInf, hxInf1⟩) = q := by
      have hspec : (Proj.basicOpenIsoSpec (P1Graded K) (MvPolynomial.X 1) (Xi_mem_deg1 K 1) one_pos).hom ⟨xInf, hxInf1⟩ = q := by
        have hcomp := congrArg (fun f : Spec (.of (Away (P1Graded K) (MvPolynomial.X 1))) ⟶
            Spec (.of (Away (P1Graded K) (MvPolynomial.X 1))) => f.base q)
          (Iso.inv_hom_id (Proj.basicOpenIsoSpec (P1Graded K) (MvPolynomial.X 1) (Xi_mem_deg1 K 1) one_pos))
        have hx_sub : (⟨xInf, hxInf1⟩ : Proj.basicOpen (P1Graded K) (MvPolynomial.X 1)) =
            ((Proj.basicOpenIsoSpec (P1Graded K) (MvPolynomial.X 1) (Xi_mem_deg1 K 1) one_pos).inv).base q := by
          apply Subtype.ext; rfl
        rw [hx_sub]; exact hcomp
      rw [← hspec]; rfl
    change awayX1Var K ∈ (PrimeSpectrum.comap (Proj.awayToSection (P1Graded K) (MvPolynomial.X 1)).hom
      (hU1.primeIdealOf ⟨xInf, hxInf1⟩)).asIdeal
    rw [hq_eq]
    change evalZeroAwayX1 K (awayX1Var K) ∈ (IsLocalRing.closedPoint K).asIdeal
    rw [evalZeroAwayX1_awayX1Var]
    exact Ideal.zero_mem _
  rintro ⟨a, ha⟩
  let a' : (projLine K).presheaf.stalk xInf := a
  have ha' : algebraMap ((projLine K).presheaf.stalk xInf) (projLine K).functionField a' = u0 := ha
  have h1 : algebraMap ((projLine K).presheaf.stalk xInf) (projLine K).functionField (a' * s_stalk) =
      algebraMap ((projLine K).presheaf.stalk xInf) (projLine K).functionField 1 := by
    rw [map_mul, ha', hs_mul, map_one]
  have h2 : a' * s_stalk = 1 :=
    IsFractionRing.injective ((projLine K).presheaf.stalk xInf) (projLine K).functionField h1
  have hunit : IsUnit s_stalk := IsUnit.of_mul_eq_one_right a' h2
  exact IsLocalRing.notMem_maximalIdeal.mpr hunit hs_max

/-- The embedding `Spec K[X] ↪ ℙ¹_K` of the standard `D₊(X₀)` affine chart. -/
def chart0Map (K : Type) [Field K] : PrimeSpectrum K[X] → projLine K :=
  letI := awayAlgebra K (MvPolynomial.X (0 : Fin 2))
  fun 𝔭 => ((projLineCover K).f 0).base (PrimeSpectrum.comap (awayX0Equiv K).symm.toRingHom 𝔭)

lemma chart0Map_injective (K : Type) [Field K] : Function.Injective (chart0Map K) := by
  letI := awayAlgebra K (MvPolynomial.X (0 : Fin 2))
  intro 𝔭₁ 𝔭₂ h
  have h1 : PrimeSpectrum.comap (awayX0Equiv K).symm.toRingHom 𝔭₁ =
      PrimeSpectrum.comap (awayX0Equiv K).symm.toRingHom 𝔭₂ :=
    ((projLineCover K).f 0).isOpenEmbedding.injective h
  apply PrimeSpectrum.ext
  ext p
  have h2 := congrArg (fun q : PrimeSpectrum (Away (P1Graded K) (MvPolynomial.X 0)) =>
    (awayX0Equiv K) p ∈ q.asIdeal) h1
  simpa using h2

lemma chart0Map_mem_basicOpen_X0 (K : Type) [Field K] (𝔭 : PrimeSpectrum K[X]) :
    chart0Map K 𝔭 ∈ Proj.basicOpen (P1Graded K) (MvPolynomial.X (0 : Fin 2)) := by
  rw [← Proj.opensRange_awayι (P1Graded K) (MvPolynomial.X 0) (Xi_mem_deg1 K 0) one_pos]
  exact ⟨_, rfl⟩

lemma mem_basicOpen_X0_iff_mem_range_chart0Map {K : Type} [Field K] (y : projLine K) :
    y ∈ Proj.basicOpen (P1Graded K) (MvPolynomial.X (0 : Fin 2)) ↔ y ∈ Set.range (chart0Map K) := by
  constructor
  · intro hy
    rw [← Proj.opensRange_awayι (P1Graded K) (MvPolynomial.X 0) (Xi_mem_deg1 K 0) one_pos] at hy
    obtain ⟨q, rfl⟩ := hy
    letI := awayAlgebra K (MvPolynomial.X (0 : Fin 2))
    refine ⟨PrimeSpectrum.comap (awayX0Equiv K).toRingHom q, ?_⟩
    dsimp only [chart0Map]
    congr 1
    apply PrimeSpectrum.ext
    ext x
    change (awayX0Equiv K) ((awayX0Equiv K).symm x) ∈ q.asIdeal ↔ x ∈ q.asIdeal
    simp
  · rintro ⟨𝔭, rfl⟩
    exact chart0Map_mem_basicOpen_X0 K 𝔭

lemma chart0Map_vanishesAt_iff (K : Type) [Field K] (𝔭 : PrimeSpectrum K[X]) (p : K[X]) :
    SharpMordell.VanishesAt
      (chart0Map K 𝔭) (Polynomial.aeval (stdCoord K) p) ↔ p ∈ 𝔭.asIdeal := by
  let U₀ := Proj.basicOpen (P1Graded K) (MvPolynomial.X (0 : Fin 2))
  have hU₀ : IsAffineOpen U₀ := Proj.isAffineOpen_basicOpen (P1Graded K) (MvPolynomial.X 0) (Xi_mem_deg1 K 0) one_pos
  let y := chart0Map K 𝔭
  have hy0 : y ∈ U₀ := chart0Map_mem_basicOpen_X0 K 𝔭
  haveI : Nonempty U₀ := ⟨⟨y, hy0⟩⟩
  let s : Γ(projLine K, U₀) := polyToGammaU0 K p
  have hs_img : algebraMap ((projLine K).presheaf.stalk y) (projLine K).functionField
      (((projLine K).presheaf.germ U₀ y hy0).hom s) = Polynomial.aeval (stdCoord K) p := by
    rw [← polyToField_eq_aeval, polyToField_apply]
    letI := (projLine K).presheaf.algebra_section_stalk ⟨y, hy0⟩
    haveI := functionField_isScalarTower (projLine K) U₀ ⟨y, hy0⟩
    exact (IsScalarTower.algebraMap_apply Γ(projLine K, U₀) ((projLine K).presheaf.stalk y)
      (projLine K).functionField s).symm
  have hvan : SharpMordell.VanishesAt y (Polynomial.aeval (stdCoord K) p) ↔
      ((projLine K).presheaf.germ U₀ y hy0).hom s ∈ IsLocalRing.maximalIdeal ((projLine K).presheaf.stalk y) := by
    constructor
    · rintro ⟨a, ha_max, ha_eq⟩
      have heq : a = ((projLine K).presheaf.germ U₀ y hy0).hom s :=
        IsFractionRing.injective ((projLine K).presheaf.stalk y) (projLine K).functionField (ha_eq.trans hs_img.symm)
      rwa [← heq]
    · intro hmem
      exact ⟨((projLine K).presheaf.germ U₀ y hy0).hom s, hmem, hs_img⟩
  rw [hvan]
  letI := (projLine K).presheaf.algebra_section_stalk ⟨y, hy0⟩
  haveI hloc := hU₀.isLocalization_stalk ⟨y, hy0⟩
  have hunder := IsLocalization.AtPrime.under_maximalIdeal
    (S := (projLine K).presheaf.stalk y) (hU₀.primeIdealOf ⟨y, hy0⟩).asIdeal
  change s ∈ Ideal.under Γ(projLine K, U₀)
    (IsLocalRing.maximalIdeal ((projLine K).presheaf.stalk y)) ↔ p ∈ 𝔭.asIdeal
  rw [hunder]
  letI := awayAlgebra K (MvPolynomial.X (0 : Fin 2))
  let q := PrimeSpectrum.comap (awayX0Equiv K).symm.toRingHom 𝔭
  have hq_eq : PrimeSpectrum.comap (Proj.awayToSection (P1Graded K) (MvPolynomial.X 0)).hom
      (hU₀.primeIdealOf ⟨y, hy0⟩) = q := by
    have hspec : (Proj.basicOpenIsoSpec (P1Graded K) (MvPolynomial.X 0) (Xi_mem_deg1 K 0) one_pos).hom ⟨y, hy0⟩ = q := by
      have hcomp := congrArg (fun f : Spec (.of (Away (P1Graded K) (MvPolynomial.X 0))) ⟶
          Spec (.of (Away (P1Graded K) (MvPolynomial.X 0))) => f.base q)
        (Iso.inv_hom_id (Proj.basicOpenIsoSpec (P1Graded K) (MvPolynomial.X 0) (Xi_mem_deg1 K 0) one_pos))
      have hx_sub : (⟨y, hy0⟩ : Proj.basicOpen (P1Graded K) (MvPolynomial.X 0)) =
          ((Proj.basicOpenIsoSpec (P1Graded K) (MvPolynomial.X 0) (Xi_mem_deg1 K 0) one_pos).inv).base q := by
        apply Subtype.ext; rfl
      rw [hx_sub]; exact hcomp
    rw [← hspec]; rfl
  change (awayX0Equiv K) p ∈ (PrimeSpectrum.comap (Proj.awayToSection (P1Graded K) (MvPolynomial.X 0)).hom
    (hU₀.primeIdealOf ⟨y, hy0⟩)).asIdeal ↔ p ∈ 𝔭.asIdeal
  rw [hq_eq]
  change (awayX0Equiv K).symm ((awayX0Equiv K) p) ∈ 𝔭.asIdeal ↔ p ∈ 𝔭.asIdeal
  simp

/-- The finite set of closed points `V(f) ⊂ D₊(X₀) ⊂ ℙ¹_K` for a monic polynomial `f : K[X]`. -/
def polyDivisorSet (K : Type) [Field K] (f : K[X]) : Set (projLineCurve K).X :=
  { y : projLine K | ∃ 𝔭 : PrimeSpectrum K[X], f ∈ 𝔭.asIdeal ∧ chart0Map K 𝔭 = y }

lemma polyDivisorSet_finite (K : Type) [Field K] (f : K[X]) (hf : f.Monic) :
    (polyDivisorSet K f).Finite := by
  classical
  have hf0 : f ≠ 0 := hf.ne_zero
  let Fset := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
  let g : {q : K[X] // q ∈ Fset} → projLine K := fun q =>
    chart0Map K ⟨Ideal.span {q.1},
      (PrincipalIdealRing.isMaximal_of_irreducible
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor q.1
          (Multiset.mem_toFinset.mp q.2))).isPrime⟩
  let S : Finset (projLine K) := Fset.attach.image g
  refine S.finite_toSet.subset ?_
  rintro y ⟨𝔭, hf_mem, hEq⟩
  let y0 : projLine K := chart0Map K 𝔭
  have hy_eq : (y : projLine K) = y0 := hEq.symm
  have hprod : (UniqueFactorizationMonoid.normalizedFactors f).prod ∈ 𝔭.asIdeal := by
    have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hf0
    obtain ⟨u, hu⟩ := hassoc
    have hprod_eq : (UniqueFactorizationMonoid.normalizedFactors f).prod = f * (u⁻¹ : K[X]ˣ) := by
      calc (UniqueFactorizationMonoid.normalizedFactors f).prod
          = ((UniqueFactorizationMonoid.normalizedFactors f).prod * (u : K[X])) * (u⁻¹ : K[X]ˣ) := by
              rw [mul_assoc, Units.mul_inv, mul_one]
        _ = f * (u⁻¹ : K[X]ˣ) := by rw [hu]
    rw [hprod_eq]
    exact Ideal.mul_mem_right _ _ hf_mem
  obtain ⟨q, hq_mem, hq_in⟩ := (𝔭.isPrime.multiset_prod_mem_iff_exists_mem _).mp hprod
  have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq_mem
  have hmax : (Ideal.span ({q} : Set K[X])).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq_irr
  have h𝔭_eq : 𝔭 = ⟨Ideal.span {q}, hmax.isPrime⟩ := by
    apply PrimeSpectrum.ext
    exact (hmax.eq_of_le 𝔭.isPrime.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_in))).symm
  change (y : projLine K) ∈ (S : Set (projLine K))
  rw [hy_eq, Finset.mem_coe]
  let q' : {q : K[X] // q ∈ Fset} := ⟨q, Multiset.mem_toFinset.mpr hq_mem⟩
  have hgq : g q' = chart0Map K 𝔭 := congrArg (chart0Map K) h𝔭_eq.symm
  change chart0Map K 𝔭 ∈ Fset.attach.image g
  rw [← hgq]
  exact Finset.mem_image_of_mem g (Finset.mem_attach Fset q')

/-- Closed immersion of `Spec (R[X] / (g))` into `ℙ¹_R` for any monic `g : R[X]`. -/
def polyClosedSection {R : Type} [CommRing R] (g : R[X]) :
    Spec (.of (R[X] ⧸ Ideal.span {g})) ⟶ projLine R :=
  letI := awayAlgebra R (MvPolynomial.X (0 : Fin 2))
  Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (Ideal.span {g})).comp (awayX0Equiv R).symm.toRingHom)) ≫
    (projLineCover R).f 0

lemma polyClosedSection_toSpec {R : Type} [CommRing R] (g : R[X]) :
    polyClosedSection g ≫ projLineToSpec R =
      Spec.map (CommRingCat.ofHom (algebraMap R (R[X] ⧸ Ideal.span {g}))) := by
  letI := awayAlgebra R (MvPolynomial.X (0 : Fin 2))
  dsimp only [polyClosedSection]
  rw [Category.assoc]
  have h1 : (projLineCover R).f 0 ≫ projLineToSpec R =
      Spec.map (CommRingCat.ofHom (algebraMap R (Away (P1Graded R) (MvPolynomial.X 0)))) := by
    dsimp only [projLineCover, projLineToSpec]
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]; rfl
  rw [h1, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  simp only [RingHom.comp_apply]
  have h2 : (awayX0Equiv R).symm (algebraMap R (Away (P1Graded R) (MvPolynomial.X 0)) r) = Polynomial.C r := by
    exact (awayX0Equiv R).symm.commutes r
  change Ideal.Quotient.mk (Ideal.span {g}) ((awayX0Equiv R).symm _) = _
  rw [h2]; rfl

lemma module_finite_quotient_monic {R : Type} [CommRing R] (g : R[X]) (hg : g.Monic) :
    Module.Finite R (R[X] ⧸ Ideal.span {g}) := by
  let pb : PowerBasis R (AdjoinRoot g) := AdjoinRoot.powerBasis' hg
  exact pb.finite

lemma polyClosedSection_isClosedImmersion {R : Type} [CommRing R] (g : R[X]) (hg : g.Monic) :
    IsClosedImmersion (polyClosedSection g) := by
  letI := awayAlgebra R (MvPolynomial.X (0 : Fin 2))
  have hsurj : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {g})).comp (awayX0Equiv R).symm.toRingHom) :=
    Ideal.Quotient.mk_surjective.comp (awayX0Equiv R).symm.surjective
  have hci : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      ((Ideal.Quotient.mk (Ideal.span {g})).comp (awayX0Equiv R).symm.toRingHom))) :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  have hpre : IsPreimmersion (polyClosedSection g) := by
    dsimp only [polyClosedSection]; infer_instance
  have hfin_mod : Module.Finite R (R[X] ⧸ Ideal.span {g}) := module_finite_quotient_monic g hg
  have hfin : IsFinite (polyClosedSection g ≫ projLineToSpec R) := by
    rw [polyClosedSection_toSpec g, IsFinite.SpecMap_iff]
    exact (RingHom.finite_algebraMap).mpr hfin_mod
  have hprop_comp : IsProper (polyClosedSection g ≫ projLineToSpec R) := inferInstance
  haveI hprop : IsProper (polyClosedSection g) := IsProper.of_comp (polyClosedSection g) (projLineToSpec R)
  have hclosed : IsClosed (Set.range (polyClosedSection g).base) := by
    rw [← Set.image_univ]
    exact (polyClosedSection g).isClosedMap _ isClosed_univ
  exact IsClosedImmersion.of_isPreimmersion (polyClosedSection g) hclosed

lemma chart0Map_isClosed_singleton_of_irreducible (K : Type) [Field K] {q : K[X]} (hq : Irreducible q) :
    IsClosed ({chart0Map K ⟨Ideal.span {q}, (PrincipalIdealRing.isMaximal_of_irreducible hq).isPrime⟩} :
      Set (projLine K)) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  let qm : K[X] := Polynomial.C q.leadingCoeff⁻¹ * q
  have hqm_monic : qm.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq0)]
  have hspan_eq : Ideal.span ({qm} : Set K[X]) = Ideal.span ({q} : Set K[X]) := by
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hmul : q = Polynomial.C q.leadingCoeff * qm := by
        dsimp only [qm]
        rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq0), map_one, one_mul]
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  haveI hmax : (Ideal.span ({qm} : Set K[X])).IsMaximal := by
    rw [hspan_eq]; exact PrincipalIdealRing.isMaximal_of_irreducible hq
  classical
  letI : Field (K[X] ⧸ Ideal.span ({qm} : Set K[X])) := Ideal.Quotient.field (Ideal.span {qm})
  have hclosed_range : IsClosed (Set.range (polyClosedSection qm).base) :=
    (polyClosedSection_isClosedImmersion qm hqm_monic).isClosedEmbedding.isClosed_range
  have hrange_eq : Set.range (polyClosedSection qm).base =
      {chart0Map K ⟨Ideal.span {q}, (PrincipalIdealRing.isMaximal_of_irreducible hq).isPrime⟩} := by
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl⟩
      haveI : p.asIdeal.IsPrime := p.isPrime
      have hp_bot : p.asIdeal = ⊥ := Ideal.eq_bot_of_prime p.asIdeal
      letI := awayAlgebra K (MvPolynomial.X (0 : Fin 2))
      change ((projLineCover K).f 0).base (PrimeSpectrum.comap ((Ideal.Quotient.mk (Ideal.span {qm})).comp
          (awayX0Equiv K).symm.toRingHom) p) = chart0Map K _
      dsimp only [chart0Map]
      congr 1
      apply PrimeSpectrum.ext
      ext x
      change Ideal.Quotient.mk (Ideal.span {qm}) ((awayX0Equiv K).symm x) ∈ p.asIdeal ↔
        (awayX0Equiv K).symm x ∈ Ideal.span {q}
      rw [hp_bot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, hspan_eq]
    · rintro rfl
      refine ⟨IsLocalRing.closedPoint (K[X] ⧸ Ideal.span {qm}), ?_⟩
      have hp_bot : (IsLocalRing.closedPoint (K[X] ⧸ Ideal.span {qm})).asIdeal = ⊥ :=
        Ideal.eq_bot_of_prime _
      letI := awayAlgebra K (MvPolynomial.X (0 : Fin 2))
      change ((projLineCover K).f 0).base (PrimeSpectrum.comap ((Ideal.Quotient.mk (Ideal.span {qm})).comp
          (awayX0Equiv K).symm.toRingHom) _) = chart0Map K _
      dsimp only [chart0Map]
      congr 1
      apply PrimeSpectrum.ext
      ext x
      change Ideal.Quotient.mk (Ideal.span {qm}) ((awayX0Equiv K).symm x) ∈ (IsLocalRing.closedPoint _).asIdeal ↔
        (awayX0Equiv K).symm x ∈ Ideal.span {q}
      rw [hp_bot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, hspan_eq]
  rwa [← hrange_eq]

/-- The `SmoothCurve.Pair K` associated to a monic polynomial `f : K[X]` on `ℙ¹_K`. -/
def polyPair (K : Type) [Field K] (f : K[X]) (hf : f.Monic) :
    SharpMordell.Pair K where
  C := projLineCurve K
  x := inftyPoint K
  Δ := (polyDivisorSet_finite K f hf).toFinset
  closed := by
    classical
    intro y hy
    rw [Set.Finite.mem_toFinset] at hy
    obtain ⟨𝔭, hf_mem, hEq⟩ := hy
    have hy_eq : (y : projLine K) = chart0Map K 𝔭 := hEq.symm
    have hprod : (UniqueFactorizationMonoid.normalizedFactors f).prod ∈ 𝔭.asIdeal := by
      obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero
      have hprod_eq : (UniqueFactorizationMonoid.normalizedFactors f).prod = f * (u⁻¹ : K[X]ˣ) := by
        calc (UniqueFactorizationMonoid.normalizedFactors f).prod
            = ((UniqueFactorizationMonoid.normalizedFactors f).prod * (u : K[X])) * (u⁻¹ : K[X]ˣ) := by
                rw [mul_assoc, Units.mul_inv, mul_one]
          _ = f * (u⁻¹ : K[X]ˣ) := by rw [hu]
      rw [hprod_eq]; exact Ideal.mul_mem_right _ _ hf_mem
    obtain ⟨q, hq_mem, hq_in⟩ := (𝔭.isPrime.multiset_prod_mem_iff_exists_mem _).mp hprod
    have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq_mem
    have hmax := PrincipalIdealRing.isMaximal_of_irreducible hq_irr
    have h𝔭_eq : 𝔭 = ⟨Ideal.span {q}, hmax.isPrime⟩ := by
      apply PrimeSpectrum.ext
      exact (hmax.eq_of_le 𝔭.isPrime.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_in))).symm
    change IsClosed ({(y : projLine K)} : Set (projLine K))
    rw [hy_eq, h𝔭_eq]
    exact chart0Map_isClosed_singleton_of_irreducible K hq_irr
  off := by
    intro hmem
    rw [Set.Finite.mem_toFinset] at hmem
    obtain ⟨𝔭, _, hEq⟩ := hmem
    have hy0 : chart0Map K 𝔭 ∈ Proj.basicOpen (P1Graded K) (MvPolynomial.X (0 : Fin 2)) :=
      chart0Map_mem_basicOpen_X0 K 𝔭
    have hEq' : chart0Map K 𝔭 = ((inftyPoint K).centre : projLine K) := hEq
    rw [hEq'] at hy0
    exact inftySection_notMem_basicOpen_X0 K (IsLocalRing.closedPoint K) hy0

lemma polyPair_isPolynomial (K : Type) [Field K] (f : K[X]) (hf : f.Monic) (hsep : f.Separable) :
    (polyPair K f hf).IsPolynomial (stdCoord K) f := by
  dsimp only [SharpMordell.Pair.IsPolynomial, polyPair]
  refine ⟨adjoin_stdCoord_eq_top K, stdCoord_notMem_localRing_infty K, hf, fun p => ?_⟩
  have hiff : (∀ y ∈ (polyDivisorSet_finite K f hf).toFinset,
      SharpMordell.VanishesAt y (Polynomial.aeval (stdCoord K) p)) ↔
      ∀ 𝔭 : PrimeSpectrum K[X], f ∈ 𝔭.asIdeal → p ∈ 𝔭.asIdeal := by
    constructor
    · intro h 𝔭 hf_mem
      let y0 : (projLineCurve K).X := chart0Map K 𝔭
      have hy : y0 ∈ (polyDivisorSet_finite K f hf).toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨𝔭, hf_mem, rfl⟩
      exact (chart0Map_vanishesAt_iff K 𝔭 p).mp (h y0 hy)
    · intro h y hy
      rw [Set.Finite.mem_toFinset] at hy
      obtain ⟨𝔭, hf_mem, hEq⟩ := hy
      have hy_eq : (y : projLine K) = chart0Map K 𝔭 := hEq.symm
      change SharpMordell.VanishesAt (y : projLine K) _
      rw [hy_eq]
      exact (chart0Map_vanishesAt_iff K 𝔭 p).mpr (h 𝔭 hf_mem)
  rw [hiff]
  have hrad : (∀ 𝔭 : PrimeSpectrum K[X], f ∈ 𝔭.asIdeal → p ∈ 𝔭.asIdeal) ↔
      p ∈ (Ideal.span ({f} : Set K[X])).radical := by
    rw [Ideal.radical_eq_sInf]
    simp only [Ideal.mem_sInf, Set.mem_setOf_eq, Ideal.span_le, Set.singleton_subset_iff]
    constructor
    · intro h I ⟨hfI, hIp⟩
      exact h ⟨I, hIp⟩ hfI
    · intro h 𝔭 hf𝔭
      exact h ⟨hf𝔭, 𝔭.isPrime⟩
  rw [hrad]
  have hsq : Squarefree f := hsep.squarefree
  constructor
  · intro hdiv
    exact Ideal.le_radical (Ideal.mem_span_singleton.mpr hdiv)
  · intro hmem
    obtain ⟨m, hm⟩ := hmem
    rw [Ideal.mem_span_singleton] at hm
    exact hsq.isRadical m p hm

/-! #### 4.3 Translation Automorphism, Disjoint Closed Immersions, and Étale Reduction -/

/-- Graded ring endomorphism of `K[X₀, X₁]` sending `X₀ ↦ X₀`, `X₁ ↦ X₁ + t X₀`. -/
def p1ShiftRingHom (K : Type) [Field K] (t : K) : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K :=
  (MvPolynomial.aeval (fun i : Fin 2 =>
    if i = 0 then MvPolynomial.X (0 : Fin 2)
    else MvPolynomial.X (1 : Fin 2) + MvPolynomial.C t * MvPolynomial.X (0 : Fin 2))).toRingHom

lemma p1ShiftRingHom_X0 (K : Type) [Field K] (t : K) :
    p1ShiftRingHom K t (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.X (0 : Fin 2) := by
  simp [p1ShiftRingHom]

lemma p1ShiftRingHom_X1 (K : Type) [Field K] (t : K) :
    p1ShiftRingHom K t (MvPolynomial.X (1 : Fin 2)) =
      MvPolynomial.X (1 : Fin 2) + MvPolynomial.C t * MvPolynomial.X (0 : Fin 2) := by
  simp [p1ShiftRingHom]

lemma p1ShiftRingHom_C (K : Type) [Field K] (t r : K) :
    p1ShiftRingHom K t (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [p1ShiftRingHom]

lemma p1ShiftRingHom_comp (K : Type) [Field K] (t₁ t₂ : K) :
    (p1ShiftRingHom K t₁).comp (p1ShiftRingHom K t₂) = p1ShiftRingHom K (t₁ + t₂) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [p1ShiftRingHom_C]
  · intro i; fin_cases i
    · simp [p1ShiftRingHom_X0]
    · change p1ShiftRingHom K t₁ (p1ShiftRingHom K t₂ (MvPolynomial.X (1 : Fin 2))) =
        p1ShiftRingHom K (t₁ + t₂) (MvPolynomial.X (1 : Fin 2))
      rw [p1ShiftRingHom_X1, p1ShiftRingHom_X1, map_add, map_mul, p1ShiftRingHom_X1,
        p1ShiftRingHom_C, p1ShiftRingHom_X0, MvPolynomial.C_add]
      ring

lemma p1ShiftRingHom_zero (K : Type) [Field K] :
    p1ShiftRingHom K 0 = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [p1ShiftRingHom_C]
  · intro i; fin_cases i <;> simp [p1ShiftRingHom_X0, p1ShiftRingHom_X1]

lemma p1ShiftRingHom_isHomogeneous (K : Type) [Field K] (t : K) {n : ℕ} {p : MvPolynomial (Fin 2) K}
    (hp : p.IsHomogeneous n) : (p1ShiftRingHom K t p).IsHomogeneous n := by
  rw [MvPolynomial.as_sum p, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hd_deg : d.degree = n := by
    have h1 := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using h1
  rw [fin2_monomial_eq, map_mul, map_mul, p1ShiftRingHom_C, map_pow, map_pow,
    p1ShiftRingHom_X0, p1ShiftRingHom_X1]
  have hdeg_sum : d 0 + d 1 = n := by
    rw [← hd_deg, Finsupp.degree_apply]
    have hsum : ∑ i ∈ d.support, d i = ∑ i : Fin 2, d i :=
      Finsupp.sum_fintype d (fun _ a => a) (fun _ => rfl)
    rw [hsum, Fin.sum_univ_two]
  have hC : (MvPolynomial.C (p.coeff d) : MvPolynomial (Fin 2) K).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 2) _
  have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K).IsHomogeneous 1 := Xi_mem_deg1 K 0
  have hX1 : (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C t * MvPolynomial.X (0 : Fin 2) :
      MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    refine (Xi_mem_deg1 K 1).add ?_
    simpa using (MvPolynomial.isHomogeneous_C (Fin 2) t).mul (Xi_mem_deg1 K 0)
  have hpow0 : (MvPolynomial.X (0 : Fin 2) ^ d 0 : MvPolynomial (Fin 2) K).IsHomogeneous (d 0) := by
    simpa using hX0.pow (d 0)
  have hpow1 : ((MvPolynomial.X (1 : Fin 2) + MvPolynomial.C t * MvPolynomial.X (0 : Fin 2)) ^ d 1 :
      MvPolynomial (Fin 2) K).IsHomogeneous (d 1) := by
    simpa using hX1.pow (d 1)
  have hmul := (hC.mul hpow0).mul hpow1
  simpa [hdeg_sum] using hmul

/-- Graded ring hom `P1Graded K →+*ᵍ P1Graded K` for `T ↦ T + t`. -/
def p1ShiftGraded (K : Type) [Field K] (t : K) : P1Graded K →+*ᵍ P1Graded K where
  toRingHom := p1ShiftRingHom K t
  map_mem {_} {_} hp := p1ShiftRingHom_isHomogeneous K t hp

lemma p1ShiftGraded_irrelevant (K : Type) [Field K] (t : K) :
    HomogeneousIdeal.irrelevant (P1Graded K) ≤
      (HomogeneousIdeal.irrelevant (P1Graded K)).map (p1ShiftGraded K t) := by
  change (HomogeneousIdeal.irrelevant (P1Graded K)).toIdeal ≤
    ((HomogeneousIdeal.irrelevant (P1Graded K)).map (p1ShiftGraded K t)).toIdeal
  refine (irrelevant_le_span_X0_X1 K).trans ?_
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · change MvPolynomial.X (0 : Fin 2) ∈ ((HomogeneousIdeal.irrelevant (P1Graded K)).map (p1ShiftGraded K t)).toIdeal
    rw [← p1ShiftRingHom_X0 K t]
    exact Ideal.mem_map_of_mem (p1ShiftGraded K t).toRingHom (Xi_mem_irrelevant K 0)
  · change MvPolynomial.X (1 : Fin 2) ∈ ((HomogeneousIdeal.irrelevant (P1Graded K)).map (p1ShiftGraded K t)).toIdeal
    have h : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) =
        p1ShiftRingHom K t (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C t * MvPolynomial.X (0 : Fin 2)) := by
      simp [p1ShiftRingHom_X0, p1ShiftRingHom_X1, p1ShiftRingHom_C]
    rw [h]
    have hmem : (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C t * MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ∈
        (HomogeneousIdeal.irrelevant (P1Graded K)).toIdeal :=
      Ideal.sub_mem _ (Xi_mem_irrelevant K 1) (Ideal.mul_mem_left _ _ (Xi_mem_irrelevant K 0))
    exact Ideal.mem_map_of_mem (p1ShiftGraded K t).toRingHom hmem

/-- Translation automorphism `τ_t : ℙ¹_K ≅ ℙ¹_K` sending `T ↦ T + t` on `D₊(X₀)` and fixing `∞`. -/
def projLineShift (K : Type) [Field K] (t : K) : projLine K ≅ projLine K where
  hom := Proj.map (p1ShiftGraded K t) (p1ShiftGraded_irrelevant K t)
  inv := Proj.map (p1ShiftGraded K (-t)) (p1ShiftGraded_irrelevant K (-t))
  hom_inv_id := by
    rw [← Proj.map_comp]
    have hcomp : (p1ShiftGraded K t).comp (p1ShiftGraded K (-t)) = GradedRingHom.id (P1Graded K) := by
      apply GradedRingHom.ext
      intro p
      change ((p1ShiftRingHom K t).comp (p1ShiftRingHom K (-t))) p = p
      rw [p1ShiftRingHom_comp, add_neg_cancel, p1ShiftRingHom_zero]; rfl
    have hmap : ∀ (f : P1Graded K →+*ᵍ P1Graded K) (hf : HomogeneousIdeal.irrelevant (P1Graded K) ≤
        (HomogeneousIdeal.irrelevant (P1Graded K)).map f), f = GradedRingHom.id (P1Graded K) →
        Proj.map f hf = 𝟙 (projLine K) := by
      rintro _ hf rfl; exact Proj.map_id
    exact hmap _ _ hcomp
  inv_hom_id := by
    rw [← Proj.map_comp]
    have hcomp : (p1ShiftGraded K (-t)).comp (p1ShiftGraded K t) = GradedRingHom.id (P1Graded K) := by
      apply GradedRingHom.ext
      intro p
      change ((p1ShiftRingHom K (-t)).comp (p1ShiftRingHom K t)) p = p
      rw [p1ShiftRingHom_comp, neg_add_cancel, p1ShiftRingHom_zero]; rfl
    have hmap : ∀ (f : P1Graded K →+*ᵍ P1Graded K) (hf : HomogeneousIdeal.irrelevant (P1Graded K) ≤
        (HomogeneousIdeal.irrelevant (P1Graded K)).map f), f = GradedRingHom.id (P1Graded K) →
        Proj.map f hf = 𝟙 (projLine K) := by
      rintro _ hf rfl; exact Proj.map_id
    exact hmap _ _ hcomp

lemma projLineShift_X0 (K : Type) [Field K] (t : K) :
    (p1ShiftGraded K t) (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.X (0 : Fin 2) :=
  p1ShiftRingHom_X0 K t

def p1ShiftAwayX0 (K : Type) [Field K] (t : K) :
    Away (P1Graded K) (MvPolynomial.X (0 : Fin 2)) →+* Away (P1Graded K) (MvPolynomial.X (0 : Fin 2)) :=
  (awayCast (projLineShift_X0 K t)).toRingHom.comp (Away.map (p1ShiftGraded K t) (MvPolynomial.X (0 : Fin 2)))

lemma awayι_X0_comp_projLineShift (K : Type) [Field K] (t : K) :
    (projLineCover K).f 0 ≫ (projLineShift K t).hom =
      Spec.map (CommRingCat.ofHom (p1ShiftAwayX0 K t)) ≫ (projLineCover K).f 0 := by
  have h1 := Proj.awayι_comp_map (p1ShiftGraded K t) (p1ShiftGraded_irrelevant K t) one_pos
    (MvPolynomial.X (0 : Fin 2)) (Xi_mem_deg1 K 0)
  dsimp only [projLineCover, projLineShift, p1ShiftAwayX0]
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ← h1, ← Category.assoc]
  exact (congrArg (· ≫ Proj.map (p1ShiftGraded K t) (p1ShiftGraded_irrelevant K t))
    (spec_awayCast_comp_awayι (S := K) (by rw [projLineShift_X0]; exact Xi_mem_deg1 K 0)
      (projLineShift_X0 K t))).symm

lemma p1ShiftAwayX0_comp_equiv (K : Type) [Field K] (t : K) :
    letI := awayAlgebra K (MvPolynomial.X (0 : Fin 2))
    (p1ShiftAwayX0 K t).comp (awayX0Equiv K).toRingHom =
      (awayX0Equiv K).toRingHom.comp (Polynomial.aeval (Polynomial.X + Polynomial.C t)).toRingHom := by
  letI := awayAlgebra K (MvPolynomial.X (0 : Fin 2))
  apply Polynomial.ringHom_ext
  · intro r
    change p1ShiftAwayX0 K t ((awayX0Equiv K) (Polynomial.C r)) =
      (awayX0Equiv K) (Polynomial.aeval (Polynomial.X + Polynomial.C t) (Polynomial.C r))
    rw [Polynomial.aeval_C]
    have hCR : (awayX0Equiv K) (Polynomial.C r) =
        HomogeneousLocalization.fromZeroRingHom (P1Graded K) (Submonoid.powers (MvPolynomial.X 0)) (degZeroEquiv K r) := by
      change (awayX0Equiv K) (algebraMap K K[X] r) = _
      rw [AlgEquiv.commutes]; rfl
    rw [hCR]
    dsimp only [p1ShiftAwayX0, RingHom.comp_apply]
    have hmap : Away.map (p1ShiftGraded K t) (MvPolynomial.X (0 : Fin 2))
        (HomogeneousLocalization.fromZeroRingHom (P1Graded K) (Submonoid.powers (MvPolynomial.X 0)) (degZeroEquiv K r)) =
        HomogeneousLocalization.fromZeroRingHom (P1Graded K) (Submonoid.powers ((p1ShiftGraded K t) (MvPolynomial.X 0)))
          (degZeroEquiv K r) := by
      change HomogeneousLocalization.map (p1ShiftGraded K t) _
        (HomogeneousLocalization.mk ⟨0, degZeroEquiv K r, 1, Submonoid.one_mem _⟩) =
        HomogeneousLocalization.mk ⟨0, degZeroEquiv K r, 1, Submonoid.one_mem _⟩
      rw [HomogeneousLocalization.map_mk]
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.val_mk]
      congr 1
      · exact p1ShiftRingHom_C K t r
      · exact Subtype.ext (map_one _)
    rw [hmap]
    rw [Polynomial.algebraMap_eq, hCR]
    exact awayCast_fromZero (projLineShift_X0 K t) (degZeroEquiv K r)
  · change p1ShiftAwayX0 K t ((awayX0Equiv K) Polynomial.X) =
      (awayX0Equiv K) (Polynomial.aeval (Polynomial.X + Polynomial.C t) Polynomial.X)
    rw [Polynomial.aeval_X, map_add]
    have h0K : (awayX0Equiv K) Polynomial.X = awayX0Var K := by simp [awayX0Equiv]
    have hCK : (awayX0Equiv K) (Polynomial.C t) =
        HomogeneousLocalization.fromZeroRingHom (P1Graded K) (Submonoid.powers (MvPolynomial.X 0)) (degZeroEquiv K t) := by
      change (awayX0Equiv K) (algebraMap K K[X] t) = _
      rw [AlgEquiv.commutes]; rfl
    rw [h0K, hCK]
    dsimp only [p1ShiftAwayX0, RingHom.comp_apply, awayX0Var]
    have hX0 : (p1ShiftGraded K t) (MvPolynomial.X (0 : Fin 2)) ∈ P1Graded K 1 := by
      rw [projLineShift_X0]; exact Xi_mem_deg1 K 0
    have hnum : (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C t * MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ∈
        P1Graded K 1 := by
      refine (Xi_mem_deg1 K 1).add ?_
      simpa using (MvPolynomial.isHomogeneous_C (Fin 2) t).mul (Xi_mem_deg1 K 0)
    have hmap : Away.map (p1ShiftGraded K t) (MvPolynomial.X (0 : Fin 2))
        (HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 1, Xi_mem_deg1 K 1⟩,
          ⟨MvPolynomial.X 0, Xi_mem_deg1 K 0⟩, Submonoid.mem_powers _⟩) =
        HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 1 + MvPolynomial.C t * MvPolynomial.X 0, hnum⟩,
          ⟨(p1ShiftGraded K t) (MvPolynomial.X 0), hX0⟩,
          Submonoid.mem_powers _⟩ := by
      change HomogeneousLocalization.map (p1ShiftGraded K t) _ _ = _
      rw [HomogeneousLocalization.map_mk]
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.val_mk]
      congr 1
      exact p1ShiftRingHom_X1 K t
    rw [hmap]
    change awayCast (projLineShift_X0 K t) _ = _
    rw [awayCast_mk]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_add, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
    change Localization.mk (MvPolynomial.X 1 + MvPolynomial.C t * MvPolynomial.X 0) ⟨_, _⟩ =
      Localization.mk (MvPolynomial.X 1) ⟨MvPolynomial.X 0, _⟩ +
      Localization.mk (MvPolynomial.C t) ⟨1, _⟩
    rw [Localization.add_mk, Localization.mk_eq_mk_iff]
    refine Localization.r_of_eq ?_
    simp only [OneMemClass.coe_one, Submonoid.coe_mul, one_mul, mul_one, projLineShift_X0]
    ring

lemma projLineShift_toSpec (K : Type) [Field K] (t : K) :
    (projLineShift K t).hom ≫ projLineToSpec K = projLineToSpec K := by
  have h1 : (projLineShift K t).hom ≫ Proj.toSpecZero (P1Graded K) = Proj.toSpecZero (P1Graded K) := by
    refine (Proj.mapAffineOpenCover (p1ShiftGraded K t) (p1ShiftGraded_irrelevant K t)).openCover.hom_ext _ _ fun s => ?_
    rcases s with ⟨d, x, hx⟩
    have hd : (0 : ℕ) < (d : ℕ) := d.pos
    have hcomp_s := Proj.awayι_comp_map (p1ShiftGraded K t) (p1ShiftGraded_irrelevant K t) hd x hx
    change Proj.awayι (P1Graded K) ((p1ShiftGraded K t) x) ((p1ShiftGraded K t).2 hx) hd ≫
        Proj.map (p1ShiftGraded K t) (p1ShiftGraded_irrelevant K t) ≫ Proj.toSpecZero (P1Graded K) =
      Proj.awayι (P1Graded K) ((p1ShiftGraded K t) x) ((p1ShiftGraded K t).2 hx) hd ≫
        Proj.toSpecZero (P1Graded K)
    rw [← Category.assoc, hcomp_s,
      Category.assoc, Proj.awayι_toSpecZero, Proj.awayι_toSpecZero, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    have hmap : Away.map (p1ShiftGraded K t) x
        (HomogeneousLocalization.fromZeroRingHom (P1Graded K) (Submonoid.powers x) z) =
        HomogeneousLocalization.mk ⟨0, ⟨(p1ShiftGraded K t) z.1, (p1ShiftGraded K t).2 z.2⟩,
          ⟨(p1ShiftGraded K t) 1, (p1ShiftGraded K t).2 (SetLike.GradedOne.one_mem)⟩,
          by simpa using Submonoid.one_mem (Submonoid.powers ((p1ShiftGraded K t) x))⟩ := rfl
    change Away.map (p1ShiftGraded K t) x
      (HomogeneousLocalization.fromZeroRingHom (P1Graded K) (Submonoid.powers x) z) =
      HomogeneousLocalization.mk ⟨0, z, 1, Submonoid.one_mem _⟩
    rw [hmap]
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.val_mk]
    have hz : z.1 = MvPolynomial.C (MvPolynomial.constantCoeff z.1) :=
      (congrArg Subtype.val ((degZeroEquiv K).apply_symm_apply z)).symm
    congr 1
    · change p1ShiftRingHom K t z.1 = z.1
      rw [hz, p1ShiftRingHom_C]
    · exact Subtype.ext (map_one _)
  dsimp only [projLineToSpec]
  rw [← Category.assoc, h1]

/-- Disjoint closed immersions combine to a closed immersion on the coproduct. -/
lemma isClosedImmersion_coprod_desc {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S)
    [IsClosedImmersion f] [IsClosedImmersion g]
    (hdisj : Disjoint (Set.range f.base) (Set.range g.base)) :
    IsClosedImmersion (Limits.coprod.desc f g) := by
  let h := Limits.coprod.desc f g
  have hce : Topology.IsClosedEmbedding h.base := by
    have hcomp_eq : h.base ∘ coprodMk X Y = Sum.elim f.base g.base := by
      ext (x | y)
      · rw [Function.comp_apply, coprodMk_inl, Sum.elim_inl]
        exact congrArg (fun m : X ⟶ S => m.base x) (Limits.coprod.inl_desc f g)
      · rw [Function.comp_apply, coprodMk_inr, Sum.elim_inr]
        exact congrArg (fun m : Y ⟶ S => m.base y) (Limits.coprod.inr_desc f g)
    have hsum : Topology.IsClosedEmbedding (Sum.elim f.base g.base) := by
      refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap ?_ ?_ ?_
      · exact Continuous.sumElim f.continuous g.continuous
      · rintro (x₁ | y₁) (x₂ | y₂) heq
        · exact congrArg Sum.inl (f.isClosedEmbedding.injective heq)
        · exact False.elim (Set.disjoint_left.mp hdisj ⟨x₁, rfl⟩ ⟨y₂, heq.symm⟩)
        · exact False.elim (Set.disjoint_left.mp hdisj ⟨x₂, heq.symm⟩ ⟨y₁, rfl⟩)
        · exact congrArg Sum.inr (g.isClosedEmbedding.injective heq)
      · intro U hU
        have hU1 : IsClosed (Sum.inl ⁻¹' U) := hU.preimage continuous_inl
        have hU2 : IsClosed (Sum.inr ⁻¹' U) := hU.preimage continuous_inr
        have himg : Sum.elim f.base g.base '' U =
            f.base '' (Sum.inl ⁻¹' U) ∪ g.base '' (Sum.inr ⁻¹' U) := by
          ext s; simp only [Set.mem_image, Set.mem_union, Set.mem_preimage]
          constructor
          · rintro ⟨(x | y), hmem, rfl⟩
            · exact Or.inl ⟨x, hmem, rfl⟩
            · exact Or.inr ⟨y, hmem, rfl⟩
          · rintro (⟨x, hmem, rfl⟩ | ⟨y, hmem, rfl⟩)
            · exact ⟨Sum.inl x, hmem, rfl⟩
            · exact ⟨Sum.inr y, hmem, rfl⟩
        rw [himg]
        exact (f.isClosedEmbedding.isClosedMap _ hU1).union (g.isClosedEmbedding.isClosedMap _ hU2)
    have hcomp2 : h.base = Sum.elim f.base g.base ∘ (coprodMk X Y).symm := by
      ext z; rw [Function.comp_apply, ← hcomp_eq, Function.comp_apply, Homeomorph.apply_symm_apply]
    rw [hcomp2]
    exact hsum.comp (coprodMk X Y).symm.isClosedEmbedding
  have hsurj : SurjectiveOnStalks h := ⟨fun z => by
    obtain ⟨z, rfl⟩ := (coprodMk X Y).surjective z
    rcases z with x | y
    · rw [coprodMk_inl]
      have heq : (Limits.coprod.inl ≫ h).stalkMap x =
          h.stalkMap ((Limits.coprod.inl : X ⟶ X ⨿ Y).base x) ≫ (Limits.coprod.inl : X ⟶ X ⨿ Y).stalkMap x :=
        Scheme.Hom.stalkMap_comp Limits.coprod.inl h x
      have hf_surj : Function.Surjective (f.stalkMap x) :=
        SurjectiveOnStalks.stalkMap_surjective (f := f) x
      have hcomp_eq : (Limits.coprod.inl : X ⟶ X ⨿ Y) ≫ h = f := Limits.coprod.inl_desc f g
      have hcomp_surj : Function.Surjective ((Limits.coprod.inl ≫ h).stalkMap x) := by
        rw [hcomp_eq]; exact hf_surj
      have hinl_bij : Function.Bijective ((Limits.coprod.inl : X ⟶ X ⨿ Y).stalkMap x) :=
        ConcreteCategory.bijective_of_isIso _
      intro w
      obtain ⟨u, hu⟩ := hcomp_surj ((Limits.coprod.inl : X ⟶ X ⨿ Y).stalkMap x w)
      rw [heq] at hu
      exact ⟨u, hinl_bij.1 hu⟩
    · rw [coprodMk_inr]
      have heq : (Limits.coprod.inr ≫ h).stalkMap y =
          h.stalkMap ((Limits.coprod.inr : Y ⟶ X ⨿ Y).base y) ≫ (Limits.coprod.inr : Y ⟶ X ⨿ Y).stalkMap y :=
        Scheme.Hom.stalkMap_comp Limits.coprod.inr h y
      have hg_surj : Function.Surjective (g.stalkMap y) :=
        SurjectiveOnStalks.stalkMap_surjective (f := g) y
      have hcomp_eq : (Limits.coprod.inr : Y ⟶ X ⨿ Y) ≫ h = g := Limits.coprod.inr_desc f g
      have hcomp_surj : Function.Surjective ((Limits.coprod.inr ≫ h).stalkMap y) := by
        rw [hcomp_eq]; exact hg_surj
      have hinr_bij : Function.Bijective ((Limits.coprod.inr : Y ⟶ X ⨿ Y).stalkMap y) :=
        ConcreteCategory.bijective_of_isIso _
      intro w
      obtain ⟨u, hu⟩ := hcomp_surj ((Limits.coprod.inr : Y ⟶ X ⨿ Y).stalkMap y w)
      rw [heq] at hu
      exact ⟨u, hinr_bij.1 hu⟩⟩
  exact ⟨hce⟩

/-- If `g : O[X]` is monic and `IsCoprime g g.derivative`, then `O[X] / (g)` is étale over `O`. -/
lemma etale_quotient_monic_coprime {O : Type} [CommRing O] (g : O[X])
    (hg_monic : g.Monic) (hcop : IsCoprime g g.derivative) :
    Algebra.Etale O (O[X] ⧸ Ideal.span {g}) := by
  obtain ⟨p₂, p₁, hp⟩ := hcop
  let P : StandardEtalePair O :=
    { f := g
      monic_f := hg_monic
      g := 1
      cond := ⟨p₁, p₂, 1, by simpa [mul_comm, add_comm] using hp⟩ }
  have hmapX : P.HasMap (Ideal.Quotient.mk (Ideal.span {g}) Polynomial.X) :=
    ⟨by
      have h1 : Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {g}) Polynomial.X) =
          Ideal.Quotient.mkₐ O (Ideal.span {g}) := by
        apply Polynomial.algHom_ext; simp
      rw [h1]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
     by simp [P]⟩
  let φ₁ : P.Ring →ₐ[O] (O[X] ⧸ Ideal.span {g}) :=
    P.lift (Ideal.Quotient.mk (Ideal.span {g}) Polynomial.X) hmapX
  let φ₂ : (O[X] ⧸ Ideal.span {g}) →ₐ[O] P.Ring :=
    Ideal.Quotient.liftₐ (Ideal.span {g}) (Polynomial.aeval P.X) fun p hp_mem => by
      rw [Ideal.mem_span_singleton] at hp_mem
      obtain ⟨q, rfl⟩ := hp_mem
      rw [map_mul, P.hasMap_X.1, zero_mul]
  let e : P.Ring ≃ₐ[O] (O[X] ⧸ Ideal.span {g}) :=
    AlgEquiv.ofAlgHom φ₁ φ₂
      (by
        apply Ideal.Quotient.algHom_ext
        apply Polynomial.algHom_ext
        change φ₁ (φ₂ (Ideal.Quotient.mk (Ideal.span {g}) Polynomial.X)) =
          Ideal.Quotient.mk (Ideal.span {g}) Polynomial.X
        have h2 : φ₂ (Ideal.Quotient.mk (Ideal.span {g}) Polynomial.X) = P.X := by
          dsimp only [φ₂]
          change Ideal.Quotient.lift (Ideal.span {g}) (Polynomial.aeval P.X).toRingHom _
            (Ideal.Quotient.mk (Ideal.span {g}) Polynomial.X) = P.X
          rw [Ideal.Quotient.lift_mk]
          exact Polynomial.aeval_X P.X
        rw [h2]
        exact StandardEtalePair.lift_X P (Ideal.Quotient.mk (Ideal.span {g}) Polynomial.X) hmapX)
      (by
        apply P.hom_ext
        change φ₂ (φ₁ P.X) = P.X
        have h1 : φ₁ P.X = Ideal.Quotient.mk (Ideal.span {g}) Polynomial.X :=
          StandardEtalePair.lift_X P (Ideal.Quotient.mk (Ideal.span {g}) Polynomial.X) hmapX
        rw [h1]
        dsimp only [φ₂]
        change Ideal.Quotient.lift (Ideal.span {g}) (Polynomial.aeval P.X).toRingHom _
          (Ideal.Quotient.mk (Ideal.span {g}) Polynomial.X) = P.X
        rw [Ideal.Quotient.lift_mk]
        exact Polynomial.aeval_X P.X)
  haveI : Algebra.Etale O P.Ring := inferInstance
  exact Algebra.Etale.of_equiv e

lemma projLineToSpec_smooth (R : Type) [CommRing R] : Smooth (projLineToSpec R) := by
  have h : SmoothOfRelativeDimension 1 (projLineToSpec R) := inferInstance
  exact h.smooth

/-- Key good-reduction theorem: if `f` shifts to a monic separable polynomial `g ∈ O[X]`
(`g.map O.subtype = f.comp (X - C t)`), then `polyPair K f hf` has good étale reduction at `O`. -/
theorem polyPair_isGoodAt {K : Type} [Field K] (f : K[X]) (hf : f.Monic)
    (O : ValuationSubring K) (t : K) (g : O[X]) (hg_monic : g.Monic)
    (hg_cop : IsCoprime g g.derivative)
    (hg_eq : g.map O.subtype = f.comp (Polynomial.X - Polynomial.C t)) :
    (polyPair K f hf).IsGoodAt O := by
  dsimp only [SharpMordell.Pair.IsGoodAt,
    SharpMordell.HasEtaleReduction, polyPair]
  let Q := O[X] ⧸ Ideal.span {g}
  let 𝒳 : Scheme.{0} := projLine O
  let Z : Scheme.{0} := Spec (.of Q) ⨿ Spec (.of O)
  let tmap : 𝒳 ⟶ Spec (.of O) := projLineToSpec O
  let i : (projLineCurve K).X ⟶ 𝒳 := (projLineShift K t).hom ≫ projLineMap O.subtype
  let z₁ : Spec (.of Q) ⟶ 𝒳 := polyClosedSection g
  let z₂ : Spec (.of O) ⟶ 𝒳 := inftySection O
  let z : Z ⟶ 𝒳 := Limits.coprod.desc z₁ z₂
  refine ⟨𝒳, Z, tmap, i, z, projLineToSpec_smooth O, projLineToSpec_isProper O, ?_, ?_, ?_, ?_⟩
  · -- 1. IsPullback i (projLineToSpec K) tmap (Spec.map O.subtype)
    have hpb := projLine_isPullback O.subtype
    change IsPullback ((projLineShift K t).hom ≫ projLineMap O.subtype) (projLineToSpec K) tmap
      (Spec.map (CommRingCat.ofHom O.subtype))
    refine IsPullback.of_iso hpb (projLineShift K t).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ (by simp [tmap]) (by simp)
    · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
      have hinv := congrArg ((projLineShift K t).inv ≫ ·) (projLineShift_toSpec K t)
      have hinv' : projLineToSpec K = (projLineShift K t).inv ≫ projLineToSpec K := by
        simpa [Category.assoc] using hinv
      exact hinv'
  · -- 2. IsClosedImmersion z
    haveI : IsClosedImmersion z₁ := polyClosedSection_isClosedImmersion g hg_monic
    haveI : IsClosedImmersion z₂ := inftySection_isClosedImmersion O
    have hdisj : Disjoint (Set.range z₁.base) (Set.range z₂.base) := by
      rw [Set.disjoint_left]
      rintro x ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
      have hx0 : z₁.base p₁ ∈ Proj.basicOpen (P1Graded O) (MvPolynomial.X (0 : Fin 2)) := by
        rw [← Proj.opensRange_awayι (P1Graded O) (MvPolynomial.X 0) (Xi_mem_deg1 O 0) one_pos]
        exact ⟨_, rfl⟩
      rw [← hEq] at hx0
      exact inftySection_notMem_basicOpen_X0 O p₂ hx0
    exact isClosedImmersion_coprod_desc z₁ z₂ hdisj
  · -- 3. Etale (z ≫ tmap)
    let covZ : Z.OpenCover :=
      { I₀ := Bool
        X b := if b then Spec (.of Q) else Spec (.of O)
        f b := match b with
          | true => Limits.coprod.inl
          | false => Limits.coprod.inr
        mem₀ := by
          rw [Scheme.presieve₀_mem_precoverage_iff]
          refine ⟨fun w => ?_, fun b => by cases b <;> infer_instance⟩
          obtain ⟨(w₁ | w₂), rfl⟩ := (coprodMk (Spec (.of Q)) (Spec (.of O))).surjective w
          · exact ⟨true, w₁, (coprodMk_inl _ _ _).symm⟩
          · exact ⟨false, w₂, (coprodMk_inr _ _ _).symm⟩ }
    haveI : ∀ b : covZ.I₀, IsAffine (covZ.X b) := fun b => by cases b <;> dsimp [covZ] <;> infer_instance
    refine HasRingHomProperty.of_source_openCover (P := @Etale) covZ fun b => ?_
    cases b
    · have hcomp : covZ.f false ≫ z ≫ tmap = 𝟙 (Spec (.of O)) := by
        change Limits.coprod.inr ≫ Limits.coprod.desc z₁ z₂ ≫ projLineToSpec O = _
        rw [← Category.assoc, Limits.coprod.inr_desc]
        exact inftySection_toSpec O
      rw [← HasRingHomProperty.iff_of_isAffine (P := @Etale), hcomp]
      exact inferInstanceAs (Etale (𝟙 (Spec (.of O))))
    · have hcomp : covZ.f true ≫ z ≫ tmap = Spec.map (CommRingCat.ofHom (algebraMap O Q)) := by
        change Limits.coprod.inl ≫ Limits.coprod.desc z₁ z₂ ≫ projLineToSpec O = _
        rw [← Category.assoc, Limits.coprod.inl_desc]
        exact polyClosedSection_toSpec g
      rw [← HasRingHomProperty.iff_of_isAffine (P := @Etale), hcomp, HasRingHomProperty.Spec_iff (P := @Etale)]
      exact (RingHom.etale_algebraMap).mpr (etale_quotient_monic_coprime g hg_monic hg_cop)
  · -- 4. i ⁻¹' Set.range z = insert (inftyPoint K).centre (polyDivisorSet_finite K f hf).toFinset
    have hrange_z : Set.range z.base = Set.range z₁.base ∪ Set.range z₂.base := by
      ext x; simp only [Set.mem_range, Set.mem_union]
      constructor
      · rintro ⟨w, rfl⟩
        obtain ⟨(w₁ | w₂), rfl⟩ := (coprodMk (Spec (.of Q)) (Spec (.of O))).surjective w
        · left; refine ⟨w₁, ?_⟩
          rw [coprodMk_inl]
          exact congrArg (fun m : Spec (.of Q) ⟶ 𝒳 => m.base w₁) (Limits.coprod.inl_desc z₁ z₂).symm
        · right; refine ⟨w₂, ?_⟩
          rw [coprodMk_inr]
          exact congrArg (fun m : Spec (.of O) ⟶ 𝒳 => m.base w₂) (Limits.coprod.inr_desc z₁ z₂).symm
      · rintro (⟨w₁, rfl⟩ | ⟨w₂, rfl⟩)
        · refine ⟨(Limits.coprod.inl : Spec (.of Q) ⟶ Z).base w₁, ?_⟩
          exact congrArg (fun m : Spec (.of Q) ⟶ 𝒳 => m.base w₁) (Limits.coprod.inl_desc z₁ z₂)
        · refine ⟨(Limits.coprod.inr : Spec (.of O) ⟶ Z).base w₂, ?_⟩
          exact congrArg (fun m : Spec (.of O) ⟶ 𝒳 => m.base w₂) (Limits.coprod.inr_desc z₁ z₂)
    have hi_pre_U0 : i.base ⁻¹' (Proj.basicOpen (P1Graded O) (MvPolynomial.X (0 : Fin 2)) : Set (projLine O)) =
        (Proj.basicOpen (P1Graded K) (MvPolynomial.X (0 : Fin 2)) : Set (projLine K)) := by
      ext y
      change (projLineMap O.subtype).base ((projLineShift K t).hom.base y) ∈
          (Proj.basicOpen (P1Graded O) (MvPolynomial.X (0 : Fin 2)) : Set (projLine O)) ↔ _
      change (Proj.map (p1ShiftGraded K t) (p1ShiftGraded_irrelevant K t)).base y ∈
          ((Proj.map (p1GradedMap O.subtype) (p1GradedMap_irrelevant O.subtype) ⁻¹ᵁ
            Proj.basicOpen (P1Graded O) (MvPolynomial.X (0 : Fin 2))) : Set (projLine K)) ↔ _
      rw [Proj.map_preimage_basicOpen, p1GradedMap_X]
      change y ∈ ((Proj.map (p1ShiftGraded K t) (p1ShiftGraded_irrelevant K t) ⁻¹ᵁ
            Proj.basicOpen (P1Graded K) (MvPolynomial.X (0 : Fin 2))) : Set (projLine K)) ↔ _
      rw [Proj.map_preimage_basicOpen, projLineShift_X0]
      rfl
    let ψ : O[X] →+* K[X] :=
      (Polynomial.aeval (Polynomial.X + Polynomial.C t)).toRingHom.comp (Polynomial.mapRingHom O.subtype)
    have hψ_g : ψ g = f := by
      dsimp only [ψ, RingHom.comp_apply]
      rw [Polynomial.coe_mapRingHom, hg_eq]
      have haeval_comp : ∀ p : K[X], Polynomial.aeval (Polynomial.X + Polynomial.C t) p =
          p.comp (Polynomial.X + Polynomial.C t) := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => simp [Polynomial.add_comp, h₁, h₂]
        | monomial n a => simp [Polynomial.monomial_comp]
      change Polynomial.aeval (Polynomial.X + Polynomial.C t) (f.comp (Polynomial.X - Polynomial.C t)) = f
      rw [haeval_comp, Polynomial.comp_assoc]
      simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hchart_comm : ∀ 𝔭 : PrimeSpectrum K[X],
        i.base (chart0Map K 𝔭) = ((projLineCover O).f 0).base
          (PrimeSpectrum.comap ((letI := awayAlgebra O (MvPolynomial.X 0); (awayX0Equiv O).symm.toRingHom))
            (PrimeSpectrum.comap ψ 𝔭)) := by
      intro 𝔭
      letI := awayAlgebra K (MvPolynomial.X (0 : Fin 2))
      letI := awayAlgebra O (MvPolynomial.X (0 : Fin 2))
      have hcomp_mor : (projLineCover K).f 0 ≫ ((projLineShift K t).hom ≫ projLineMap O.subtype) =
          Spec.map (CommRingCat.ofHom ((p1ShiftAwayX0 K t).comp (p1AwayMap O.subtype 0))) ≫
            (projLineCover O).f 0 := by
        rw [← Category.assoc, awayι_X0_comp_projLineShift, Category.assoc,
          awayι_comp_projLineMap, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hring : ((p1ShiftAwayX0 K t).comp (p1AwayMap O.subtype 0)).comp (awayX0Equiv O).toRingHom =
          (awayX0Equiv K).toRingHom.comp ψ := by
        rw [RingHom.comp_assoc, awayMap_comp_equiv_X0 O.subtype, ← RingHom.comp_assoc,
          p1ShiftAwayX0_comp_equiv K t, RingHom.comp_assoc]
      have hring' : (awayX0Equiv K).symm.toRingHom.comp ((p1ShiftAwayX0 K t).comp (p1AwayMap O.subtype 0)) =
          ψ.comp (awayX0Equiv O).symm.toRingHom := by
        apply RingHom.ext
        intro x
        apply (awayX0Equiv K).injective
        have h1 := congrArg (fun φ : O[X] →+* Away (P1Graded K) (MvPolynomial.X 0) => φ ((awayX0Equiv O).symm x)) hring
        simpa using h1
      have hpt := congrArg (fun g : Spec (.of (Away (P1Graded K) (MvPolynomial.X 0))) ⟶ projLine O =>
          g.base (PrimeSpectrum.comap (awayX0Equiv K).symm.toRingHom 𝔭)) hcomp_mor
      change ((projLineCover K).f 0 ≫ ((projLineShift K t).hom ≫ projLineMap O.subtype)).base
        (PrimeSpectrum.comap (awayX0Equiv K).symm.toRingHom 𝔭) = _
      rw [hpt]
      change ((projLineCover O).f 0).base
        (PrimeSpectrum.comap ((p1ShiftAwayX0 K t).comp (p1AwayMap O.subtype 0))
          (PrimeSpectrum.comap (awayX0Equiv K).symm.toRingHom 𝔭)) = _
      congr 1
      apply PrimeSpectrum.ext
      change Ideal.comap ((p1ShiftAwayX0 K t).comp (p1AwayMap O.subtype 0))
        (Ideal.comap (awayX0Equiv K).symm.toRingHom 𝔭.asIdeal) =
        Ideal.comap (awayX0Equiv O).symm.toRingHom (Ideal.comap ψ 𝔭.asIdeal)
      rw [Ideal.comap_comap, Ideal.comap_comap, hring']
    ext y
    simp only [Set.mem_preimage, hrange_z, Set.mem_union, Set.mem_insert_iff, Finset.mem_coe]
    rcases mem_basicOpen_X0_or_eq_inftyPoint (y : projLine K) with hy0 | hy_inf
    · have hy_ne_inf : y ≠ (inftyPoint K).centre := fun h => by
        have h' : (y : projLine K) = (inftyPoint K).centre := h
        rw [h'] at hy0
        exact inftySection_notMem_basicOpen_X0 K (IsLocalRing.closedPoint K) hy0
      have hiy0 : i.base y ∈ Proj.basicOpen (P1Graded O) (MvPolynomial.X (0 : Fin 2)) := by
        have : (y : projLine K) ∈ i.base ⁻¹' (Proj.basicOpen (P1Graded O) (MvPolynomial.X (0 : Fin 2)) : Set (projLine O)) := by
          rw [hi_pre_U0]; exact hy0
        exact this
      have hiy_not_z2 : i.base y ∉ Set.range z₂.base := by
        rintro ⟨p₂, hp₂⟩
        rw [← hp₂] at hiy0
        exact inftySection_notMem_basicOpen_X0 O p₂ hiy0
      simp only [hy_ne_inf, false_or, hiy_not_z2, or_false]
      obtain ⟨𝔭, h𝔭⟩ := (mem_basicOpen_X0_iff_mem_range_chart0Map (y : projLine K)).mp hy0
      let y0 : (projLineCurve K).X := chart0Map K 𝔭
      have hy_eq : y = y0 := h𝔭.symm
      rw [hy_eq, Set.Finite.mem_toFinset]
      change i.base (chart0Map K 𝔭) ∈ Set.range z₁.base ↔ y0 ∈ polyDivisorSet K f
      rw [hchart_comm 𝔭]
      constructor
      · rintro ⟨q, hq⟩
        have hq' : PrimeSpectrum.comap
            ((letI := awayAlgebra O (MvPolynomial.X 0); (Ideal.Quotient.mk (Ideal.span {g})).comp (awayX0Equiv O).symm.toRingHom)) q =
            PrimeSpectrum.comap (letI := awayAlgebra O (MvPolynomial.X 0); (awayX0Equiv O).symm.toRingHom)
              (PrimeSpectrum.comap ψ 𝔭) :=
          ((projLineCover O).f 0).isOpenEmbedding.injective hq
        letI := awayAlgebra O (MvPolynomial.X (0 : Fin 2))
        have hcomap : Ideal.comap (Ideal.Quotient.mk (Ideal.span {g})) q.asIdeal = Ideal.comap ψ 𝔭.asIdeal := by
          ext p
          have h1 := congrArg (fun r : PrimeSpectrum (Away (P1Graded O) (MvPolynomial.X 0)) =>
            (awayX0Equiv O) p ∈ r.asIdeal) hq'
          have h1' : (Ideal.Quotient.mk (Ideal.span {g})) ((awayX0Equiv O).symm ((awayX0Equiv O) p)) ∈ q.asIdeal ↔
              ψ ((awayX0Equiv O).symm ((awayX0Equiv O) p)) ∈ 𝔭.asIdeal := eq_iff_iff.mp h1
          simpa only [Ideal.mem_comap, AlgEquiv.symm_apply_apply] using h1'
        have hg_in : g ∈ Ideal.comap ψ 𝔭.asIdeal := by
          rw [← hcomap, Ideal.mem_comap]
          have : Ideal.Quotient.mk (Ideal.span {g}) g = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          rw [this]; exact q.asIdeal.zero_mem
        have hf_in : f ∈ 𝔭.asIdeal := by
          rw [← hψ_g]; exact hg_in
        exact ⟨𝔭, hf_in, rfl⟩
      · rintro ⟨𝔭', hf_in, hEq⟩
        have h𝔭eq : 𝔭' = 𝔭 := chart0Map_injective K hEq
        rw [h𝔭eq] at hf_in
        have hg_in : g ∈ Ideal.comap ψ 𝔭.asIdeal := by
          change ψ g ∈ 𝔭.asIdeal; rwa [hψ_g]
        have hle : Ideal.span ({g} : Set O[X]) ≤ Ideal.comap ψ 𝔭.asIdeal :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg_in)
        have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {g})) ≤ Ideal.comap ψ 𝔭.asIdeal := by
          rwa [Ideal.mk_ker]
        let q : PrimeSpectrum Q :=
          ⟨Ideal.map (Ideal.Quotient.mk (Ideal.span {g})) (Ideal.comap ψ 𝔭.asIdeal),
            Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])⟩
        refine ⟨q, ?_⟩
        letI := awayAlgebra O (MvPolynomial.X (0 : Fin 2))
        dsimp only [z₁, polyClosedSection]
        change ((projLineCover O).f 0).base (PrimeSpectrum.comap
          ((Ideal.Quotient.mk (Ideal.span {g})).comp (awayX0Equiv O).symm.toRingHom) q) = _
        congr 1
        apply PrimeSpectrum.ext
        change Ideal.comap ((Ideal.Quotient.mk (Ideal.span {g})).comp (awayX0Equiv O).symm.toRingHom) q.asIdeal =
          Ideal.comap (awayX0Equiv O).symm.toRingHom (Ideal.comap ψ 𝔭.asIdeal)
        rw [← Ideal.comap_comap]
        congr 1
        exact (Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective _).trans
          (sup_eq_left.mpr hker)
    · -- y = (inftyPoint K).centre
      have hy_eq : y = (inftyPoint K).centre := hy_inf
      rw [hy_eq]
      simp only [true_or, iff_true]
      right
      have h_inf_shift : (projLineShift K t).hom.base (inftyPoint K).centre = (inftyPoint K).centre := by
        have hnot : (projLineShift K t).hom.base (inftyPoint K).centre ∉
            Proj.basicOpen (P1Graded K) (MvPolynomial.X (0 : Fin 2)) := by
          intro hmem
          have hpre : (inftyPoint K).centre ∈
              (((projLineShift K t).hom ⁻¹ᵁ Proj.basicOpen (P1Graded K) (MvPolynomial.X (0 : Fin 2))) : Set (projLine K)) := hmem
          dsimp only [projLineShift] at hpre
          rw [Proj.map_preimage_basicOpen, projLineShift_X0] at hpre
          exact inftySection_notMem_basicOpen_X0 K (IsLocalRing.closedPoint K) hpre
        rcases mem_basicOpen_X0_or_eq_inftyPoint ((projLineShift K t).hom.base (inftyPoint K).centre) with h0 | h1
        · exact False.elim (hnot h0)
        · exact h1
      have h_inf_nat : inftySection K ≫ projLineMap O.subtype = Spec.map (CommRingCat.ofHom O.subtype) ≫ inftySection O := by
        dsimp only [inftySection]
        rw [Category.assoc, awayι_comp_projLineMap, ← Category.assoc, ← Category.assoc,
          ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
        congr 1
        congr 1
        apply CommRingCat.hom_ext
        letI := awayAlgebra O (MvPolynomial.X (1 : Fin 2))
        letI := awayAlgebra K (MvPolynomial.X (1 : Fin 2))
        apply RingHom.ext
        intro x
        obtain ⟨p, rfl⟩ := (awayX1Equiv O).surjective x
        have h1 := congrArg (fun φ : O[X] →+* Away (P1Graded K) (MvPolynomial.X 1) => φ p)
          (awayMap_comp_equiv_X1 O.subtype)
        simp only [RingHom.comp_apply] at h1 ⊢
        change evalZeroAwayX1 K (p1AwayMap O.subtype 1 ((awayX1Equiv O) p)) =
          O.subtype (evalZeroAwayX1 O ((awayX1Equiv O) p))
        have h1' : p1AwayMap O.subtype 1 ((awayX1Equiv O) p) = (awayX1Equiv K) (p.map O.subtype) := h1
        rw [h1']
        dsimp only [evalZeroAwayX1, RingHom.comp_apply]
        change Polynomial.eval 0 ((awayX1Equiv K).symm ((awayX1Equiv K) (p.map O.subtype))) =
          O.subtype (Polynomial.eval 0 ((awayX1Equiv O).symm ((awayX1Equiv O) p)))
        simp [Polynomial.eval_map, Polynomial.coeff_zero_eq_eval_zero]
      refine ⟨(Spec.map (CommRingCat.ofHom O.subtype)).base (IsLocalRing.closedPoint K), ?_⟩
      change (inftySection O).base ((Spec.map (CommRingCat.ofHom O.subtype)).base (IsLocalRing.closedPoint K)) =
        (projLineMap O.subtype).base ((projLineShift K t).hom.base (inftyPoint K).centre)
      rw [h_inf_shift]
      exact (congrArg (fun g : Spec (.of K) ⟶ projLine O => g.base (IsLocalRing.closedPoint K)) h_inf_nat).symm

/-! #### 4.4 Main Height Bridge Theorem (`line_diffHeight_bound`) -/

/-- Height bound for roots of a monic separable polynomial `f : K[X]` with good reduction outside `S`,
deduced from the explicit hypothesis `SharpMordell.SharpMordellLineHeight` (the `LineHeightWith`
component of Alpöge's sharp Mordell theorem). -/
theorem line_diffHeight_bound
    {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    (hAlpoge : SharpMordell.SharpMordellLineHeight)
    {n s : ℕ} (hns : n ≤ s) (hKs : Module.finrank ℚ K ≤ s)
    (f : K[X]) (hf_monic : f.Monic) (hf_sep : f.Separable)
    (α : Fin n → E)
    (hf_split : f.map (algebraMap K E) = ∏ i, (Polynomial.X - Polynomial.C (α i)))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (hgood : ∀ l ∉ S, ∃ (t : K) (g : (l.valuation K).valuationSubring[X]),
      g.Monic ∧ IsCoprime g g.derivative ∧
      g.map (l.valuation K).valuationSubring.subtype = f.comp (Polynomial.X - Polynomial.C t)) :
    SharpMordell.diffHeight α / Module.finrank K E ≤
      SharpMordell.bound S
        (1 + 1 / ((s : ℝ) + 1)) (1 + 1 / ((s : ℝ) + 1)) (ack 16 (s + 5)) := by
  have hLH := hAlpoge s n hns
  refine hLH K E (polyPair K f hf_monic) (stdCoord K) f α S hKs
    (polyPair_isPolynomial K f hf_monic hf_sep) hf_split ?_
  intro l hl
  obtain ⟨t, g, hg_monic, hg_cop, hg_eq⟩ := hgood l hl
  exact polyPair_isGoodAt f hf_monic (l.valuation K).valuationSubring t g hg_monic hg_cop hg_eq

end

end SilvermanElliptic
