# Review guide: Elliptic curves of bounded height with an integral point: a three-term asymptotic with period constants

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25552531](https://doi.org/10.5281/zenodo.25552531)
- **Pinned toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577fe`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 52 | `e0b472a284602410c061be4a0667124f5135962e3067eff71ca0f2cee9576f63` |
| [`comparator.json`](comparator.json) | 6 | `68172b6a3efc4c064fe4b901b93836feb33f0dc00977d2855662f18e06a686da` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `SilvermanElliptic.main_target`
- **Permitted axioms:** `Alpoge.SharpMordellConjecture.statement`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # Silverman's 1986 conjecture: `0%` of elliptic curves ordered by height have an integral point

Target (docket `#507 SilvermanElliptic`; framework of M. Bhargava–A. Shankar, *Binary quartic
forms having bounded invariants, and the boundedness of the average rank of elliptic curves*,
`arXiv:1006.1002`, where elliptic curves over `ℚ` are the short Weierstrass models
`E_{A,B} : y² = x³ + A x + B` with `(A, B) ∈ ℤ²`, `4A³ + 27B² ≠ 0`, ordered by naive height
`H(E_{A,B}) = max(4|A|³, 27B²)`; here we use the box `|A| ≤ X^{1/3}`, `|B| ≤ X^{1/2}` exactly as in
the problem specification): there is an absolute constant `C > 0` such that for every real
`X ≥ 1`, the number of pairs `(A, B)` in the box whose curve `E_{A,B}` has an integral point is at
most `C · X^{3/4}`.  Since the box contains `4 X^{5/6} + O(X^{1/2})` curves, this says `0%` of
curves have an integral point, with power saving `X^{-1/12}`.

Notation dictionary:
* `curvesUpTo X = 𝓔(X) = {(A, B) ∈ ℤ² : 4A³ + 27B² ≠ 0, |A| ≤ X^{1/3}, |B| ≤ X^{1/2}}`.
* `HasIntegralPoint A B`: `∃ (x, y) ∈ ℤ², y² = x³ + A x + B`.
* `integralCurvesUpTo X = 𝓔_int(X) = {(A, B) ∈ 𝓔(X) : HasIntegralPoint A B}`.
* Exponents `X^{1/3}`, `X^{1/2}`, `X^{3/4}` are real powers (`Real.rpow`) of `X ≥ 1`.
* The target also asserts finiteness of `𝓔_int(X)`, so `Set.ncard` carries no junk value.
-/

namespace SilvermanElliptic

/-- The curve `E_{A,B} : y² = x³ + A x + B` has an integral point `(x, y) ∈ ℤ²`. -/
def HasIntegralPoint (A B : ℤ) : Prop :=
  ∃ x y : ℤ, y ^ 2 = x ^ 3 + A * x + B

/-- `𝓔(X)`: nonsingular short Weierstrass pairs `(A, B) ∈ ℤ²` with `4A³ + 27B² ≠ 0`,
`|A| ≤ X^{1/3}` and `|B| ≤ X^{1/2}`. -/
def curvesUpTo (X : ℝ) : Set (ℤ × ℤ) :=
  {p | 4 * p.1 ^ 3 + 27 * p.2 ^ 2 ≠ 0 ∧
    |(p.1 : ℝ)| ≤ X ^ ((1 : ℝ) / 3) ∧ |(p.2 : ℝ)| ≤ X ^ ((1 : ℝ) / 2)}

/-- `𝓔_int(X)`: the pairs `(A, B) ∈ 𝓔(X)` whose curve `E_{A,B}` has an integral point. -/
def integralCurvesUpTo (X : ℝ) : Set (ℤ × ℤ) :=
  {p | p ∈ curvesUpTo X ∧ HasIntegralPoint p.1 p.2}

/-- Silverman's conjecture with power saving: there is an absolute constant `C > 0` such that for
all real `X ≥ 1`, `𝓔_int(X)` is finite and `#𝓔_int(X) ≤ C · X^{3/4}`. -/
theorem main_target :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      (integralCurvesUpTo X).Finite ∧
        ((integralCurvesUpTo X).ncard : ℝ) ≤ C * X ^ ((3 : ℝ) / 4) := by
  sorry

end SilvermanElliptic
```

## 2. Dictionary to the paper and mechanization boundary

| Lean | Paper |
|---|---|
| `SilvermanElliptic.curvesUpTo` | E(X) |
| `SilvermanElliptic.integralCurvesUpTo` | E_int(X) |
| `SilvermanElliptic.main_target` | Theorem 1.1, uniform bound #E_int(X) ≤ C X^{3/4} for all X ≥ 1 |
| `SilvermanElliptic.coreCurves` | curves with an integral point of abscissa ≤ 2X^{1/6} (crude version of the range of Proposition 3.2) |
| `SilvermanElliptic.midCurves` | curves with an integral point of abscissa in (2X^{1/6}, X^{1/2}] (crude version of Proposition 3.2 and Lemma 3.1) |
| `SilvermanElliptic.divisorCurves` | divisor locus D(X), Proposition 7.1(a) |
| `SilvermanElliptic.deepCurves` | curves all of whose integral points have x > X^{1/2} (Proposition 7.5) |
| `SilvermanElliptic.descentForm` | 2-descent quartic of Proposition 7.1(b) |
| `SilvermanElliptic.deepGeneric_count` | O(X^{3/4}) bound for deepCurves \ divisorCurves (weaker than Proposition 7.5's O_ε(X^{5/8+ε}); proved via O(X^{7/10}) shell bounds) |
| `SilvermanElliptic.SharpMordell.sharpMordellLineHeight_of_alpoge` | Hypothesis H (derived from Alpoge.SharpMordellConjecture.statement) |

- **Formalized scope:** Lean proves: there is C > 0 such that for all real X ≥ 1 the set E_int(X) is finite and #E_int(X) ≤ C·X^{3/4}, assuming Alpoge.SharpMordellConjecture.statement. This is the uniform bound stated at the end of Theorem 1.1. The three-term asymptotic is not formalized.
- **Mechanization boundary:** Mechanized: the uniform bound #E_int(X) ≤ C X^{3/4} for all X ≥ 1, conditional on Alpoge.SharpMordellConjecture.statement (Alpöge, Anonymous and Claude, Formal proofs of 41 statements, https://alpo.ge/), checked with a Lean comparator allowing only the standard axioms propext, Quot.sound, Classical.choice plus that statement. Prose only: the exact three-term asymptotic #E_int(X) = c_Silv X^{3/4} − c_2^* X^{2/3} log X + c_3^* X^{2/3} + O(X^{2/3−1/432}), the constants c_Silv, c_2^*, c_3^*, the density expansion, and the sharper deep-tail bound O_ε(X^{5/8+ε}). Imported results: Hypothesis H (Alpöge et al. 2026), Landau's inequality, standard divisor and exponential-sum lemmas (Fejér kernel, Kusmin–Landau, van der Corput).
- **Statement divergences from source paper:** Lean formalizes only the uniform bound #E_int(X) ≤ C X^{3/4}. It bounds the range x ≤ X^{1/2} by direct crude counts (core x ≤ 2X^{1/6} and intermediate 2X^{1/6} < x ≤ X^{1/2}) instead of the first-moment evaluation (Proposition 3.2), and it does not formalize the deficit reduction, pinch-window bound, pair and collinear-triple asymptotics, inclusion–exclusion bridge or non-collinear triple bound (Sections 4–6), so none of the constants c_Silv, c_2^*, c_3^* is formalized. For the deep tail, Deep.lean proves #(deepCurves X \ divisorCurves X) = O(X^{3/4}) via O(X^{7/10}) shell bounds at s_* = 49, not the paper's sharper O_ε(X^{5/8+ε}) bound of Proposition 7.5. Lean uses only the no-integer-root half of the irreducibility argument. Reduction and shell constants are explicit in Lean (e.g. |a_i| ≤ 400 X^{1/6} s^{2i−4}).

## 3. Proof architecture and module map

Fix β = 1/150, W_1 = X^{1/3+β}, U_0 = 8X^{1/210}·X^{1/6}. (1) The first moment S_+(X;W_1) of integral points with |x| ≤ W_1, y > 0 is evaluated by lattice counting in fibres over x, giving c_Silv X^{3/4} + O(X^{2/3−β/2}). (2) The overcount S_+ − #E_int^{≤W} is monotone in W; its increase from U_0 to W_1 is bounded by pairs with one point beyond U_0, controlled by fibre counts plus, in the pinch window x_1 ≈ x_2 ≈ X^{1/3}, Fejér detection of the chord integrality conditions and a Wronskian-based van der Corput bound, giving X^{13/21+16β/3}. (3) At U_0 an exact inclusion–exclusion inequality sandwiches the overcount between M_+ − M_3^col and the same minus non-collinear triples. M_+ is counted by the chord bijection (x_1,q,g,m_2,m_1) with Möbius/parity weight σ_*(k), lattice-to-area via clipped variation, the Jacobian identity Area = ½X^{1/3}W, and a hyperbola asymptotic for Σσ_*, giving c_2^* X^{2/3} log X + c_{2,0} X^{2/3}. Collinear triples are lattice points in a 4D region whose volume equals c_col by an S_3-invariance of the chord measure on E_{a,b}(R)^2. Non-collinear triples are O(X^{2/3−1/432}) by an ellipse identity and six chord congruences. (4) Abscissae in (W_1, X^{1/2}] are counted crudely. (5) For curves whose points all exceed X^{1/2}, the point of least abscissa gives the irreducible 2-descent quartic (off rational 2-torsion and the divisor locus); a skewed GL_2(Z) reduction gives a form representing 1 at a primitive vector of skewed size U with x ≪ H_0^2 U^4; Hypothesis H caps U ≪ X^{11/24+ε}; and a dyadic count of (form, vector) pairs, using divisors of a_0 x_1^4 − 1 in the large-U regime, gives O(X^{5/8+ε}).

Total Lean source: **22 modules** (**9,444 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`AlpogeBridge.lean`](AlpogeBridge.lean) | 40 | AlpogeBridge: the `LineHeightWith` input from Alpöge's sharp Mordell theorem — `sharpMordellLineHeight_of_alpoge` (L21) |
| [`Basic.lean`](Basic.lean) | 114 | Basic: shared definitions for the `O(X^{3/4})` bound on elliptic curves with an integral point — `HasIntegralPoint` (L28), `curvesUpTo` (L33), `integralCurvesUpTo` (L38), `coreCurves` (L44), `midCurves` (L50), `deepCurves` (L56), +10 more |
| [`Challenge.lean`](Challenge.lean) | 52 | Silverman's 1986 conjecture: `0%` of elliptic curves ordered by height have an integral point — `HasIntegralPoint` (L31), `curvesUpTo` (L36), `integralCurvesUpTo` (L41), `main_target` (L46) |
| [`CoreCount.lean`](CoreCount.lean) | 283 | CoreCount: curves with an integral point of abscissa `x ≤ 2 X^{1/6}` (core range of — `coreCurves_count` (L166) |
| [`Deep.lean`](Deep.lean) | 274 | Deep: the generic deep tail `𝓔_int^{> X^{1/2}}(X) \ 𝒟(X)` has `O(X^{3/4})` elements — `deepGeneric_count` (L221) |
| [`DeepCount.lean`](DeepCount.lean) | 268 | DeepCount: Proposition 6.1 — dyadic decomposition in skewness `s` and skewed size `U_sk` — `deep_count` (L127) |
| [`Descent.lean`](Descent.lean) | 236 | Descent: the `\|x_*\|`-minimal integral `2`-descent (Proposition 5.1(2)) — minimal integral — `deep_exists_min_point` (L14), `descent_real_root` (L28), `descent_no_int_root` (L134) |
| [`DivisorBound.lean`](DivisorBound.lean) | 76 | DivisorBound: the divisor bound `τ(m) ≤ C_ε m^ε` (Lemma 1.1(3), (1.11)) — `card_divisors_le_rpow` (L41) |
| [`DivisorLocus.lean`](DivisorLocus.lean) | 155 | DivisorLocus: the divisor locus `𝒟(X)` has `O(X^{3/4})` elements (Proposition 5.1(1)) — `divisorCurves_count` (L27) |
| [`HeightCap.lean`](HeightCap.lean) | 1805 | HeightCap: the `LineHeightWith` height cap of Proposition 5.3(2) — `height_cap` (L1167) |
| [`LatticeReduction.lean`](LatticeReduction.lean) | 291 | LatticeReduction: Gauss reduction of a unimodular planar lattice (Proposition 5.3(1)) — — `lattice_reduction` (L156) |
| [`MidCount.lean`](MidCount.lean) | 562 | MidCount: curves with an integral point of abscissa `2 X^{1/6} < x ≤ X^{1/2}` — `midCurves_count` (L370) |
| [`Prelims.lean`](Prelims.lean) | 105 | Prelims: finiteness and size of the box `𝓔(X)`, the four-piece cover of `𝓔_int(X)`, and the — `curvesUpTo_finite` (L14), `curvesUpTo_mono` (L42), `integralCurves_subset_union` (L50), `bound_of_eventually` (L69) |
| [`ProjLineHeight.lean`](ProjLineHeight.lean) | 2483 | Section 1: Projective Line `ℙ¹_R` and Standard Affine Charts — `P1Graded` (L17), `projLine` (L26), `degZeroEquiv` (L30), `degZeroEquiv_apply_val` (L55), `projLineToSpec` (L59), `X0_mem_deg1` (L62), +83 more |
| [`QuarticAlgebra.lean`](QuarticAlgebra.lean) | 428 | QuarticAlgebra: polynomial identities for binary quartic forms — substitution covariance — `qeval_qcomp` (L61), `qI_qcomp` (L194), `qJ_qcomp` (L207), `qD_qcomp` (L220), `qK_qcomp` (L226), `qeval_descentForm_one_zero` (L243), +7 more |
| [`QuotientBound.lean`](QuotientBound.lean) | 273 | QuotientBound: skewed Dedekind–Gauss quotients (Lemma 5.2(2)) — two forms representing `1` at — `quotient_bound` (L88) |
| [`RealNormalForm.lean`](RealNormalForm.lean) | 212 | RealNormalForm: `SL₂^±(ℝ)`-normal form `H (x³ y - I/(3H²) x y³ - J/(27H³) y⁴)` of a real — `rqeval` (L14), `real_normal_form` (L92) |
| [`Reduction.lean`](Reduction.lean) | 459 | Reduction: self-contained real-root `GL₂(ℤ)` reduction (Proposition 5.3(1)) — every — `gl2_reduction` (L346) |
| [`SharpMordellDefs.lean`](SharpMordellDefs.lean) | 152 | SharpMordellDefs: the `LineHeightWith` component of Alpöge's sharp Mordell theorem — `diffHeight` (L40), `constants` (L45), `localRing` (L50), `SmoothCurve` (L55), `SmoothCurve.isIntegral` (L68), `SmoothCurve.field` (L74), +11 more |
| [`ShellLarge.lean`](ShellLarge.lean) | 641 | ShellLarge: Regime E of Proposition 6.1 — shells with `W ≥ 10⁶ X^{1/6}` (so `q₀ = q₁ = 0` and — `shell_large_count` (L269) |
| [`ShellSmall.lean`](ShellSmall.lean) | 474 | ShellSmall: Regime A1 of Proposition 6.1 — shells with `U_sk ∈ [W, 2W)`, — `shell_small_count` (L368) |
| [`Solution.lean`](Solution.lean) | 61 | Solution: `0%` of elliptic curves ordered by height have an integral point — `main_target` (L28) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=22 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`fc4f59e577`), `plausible` (`054b228ce0`), `LeanSearchClient` (`4fb58e749e`), `importGraph` (`8370c640af`), `proofwidgets` (`2f0f3520da`), `aesop` (`66ff77cf0c`), `Qq` (`ff055a2fcc`), `batteries` (`b4b25a3886`), `Cli` (`50810f72af`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.36.0` kernel.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

This formalization uses Lean's standard axioms plus the following explicitly declared external axioms: `Alpoge.SharpMordellConjecture.statement`. There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms SilvermanElliptic.main_target'
```
