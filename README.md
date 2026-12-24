# Elliptic curves of bounded height with an integral point: a three-term asymptotic with period constants

[![Palomar Verified (PALOMAR-2026-12-24-000253)](https://img.shields.io/badge/Palomar-Verified-2ea44f)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000253&version=1) [![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/silverman-1986-elliptic-curves-zero-percent-integral-points/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/silverman-1986-elliptic-curves-zero-percent-integral-points/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Palomar Registry (Lean-verified):** [PALOMAR-2026-12-24-000253](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000253&version=1)  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25552531](https://doi.org/10.5281/zenodo.25552531)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md) · [Palomar Registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000253&version=1)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/silverman-1986-elliptic-curves-zero-percent-integral-points/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/silverman-1986-elliptic-curves-zero-percent-integral-points/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25552531)

Silverman's 1986 textbook records the expectation that almost no elliptic curve y^2 = x^3 + Ax + B over Q has an integral point. Order the 4X^{5/6} + O(X^{1/2}) curves with |A| ≤ X^{1/3} and |B| ≤ X^{1/2} by height, and let E_int(X) be the set of those with an integral point. Lean verifies (SilvermanElliptic.main_target) finiteness and a conditional uniform upper bound: assuming the explicit hypothesis SharpMordellLineHeight, which restates the line-height component of the sharp height bound of Alpöge et al. (2026), there is an absolute C > 0 such that for every real X ≥ 1 the set E_int(X) is finite and #E_int(X) ≤ C X^{3/4}. This is a uniform form of the upper bound in Theorem D of the author's earlier note (Zenodo 10.5281/zenodo.25541027). The accompanying prose manuscript (RESEARCH_NOTE.pdf), not formalized in Lean, proves under the degree-4 case of that height bound over Q (Hypothesis H) the three-term expansion #E_int(X) = c_Silv X^{3/4} − c_2* X^{2/3} log X + c_3* X^{2/3} + O(X^{2/3 − 1/432}). In the manuscript, the period constant c_Silv is half the integral of the real period over (a, b) ∈ [−1, 1]^2, c_2* > 0 is a multiple of the mean square of the real period, and c_3* is given by an explicit integral formula involving a logarithmic energy of real points; the main term is the first moment of small integral points, the second and third terms come from pairs of points and from collinear triples, and curves whose integral points are all large are handled by 2-descent and a skewed reduction of binary quartic forms.

- **Conditional.** `SilvermanElliptic.main_target` takes one explicit `Prop` hypothesis ([`SharpMordell.SharpMordellLineHeight`](Challenge.lean#L179)) defined in [`Challenge.lean`](Challenge.lean), assumed rather than proved (see [Trust base](#trust-base)).
- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.36.0` (`leanprover/lean4:v4.36.0`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Size.** 21 Lean modules (9,549 lines total), including the 195-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (195 lines, SHA-256 `ae05bd69fc2e7b17…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks the proof modules. The checked theorem is an implication: `SilvermanElliptic.main_target` takes the explicit hypothesis [`SharpMordell.SharpMordellLineHeight`](Challenge.lean#L179) as a `Prop` argument, and Lean's kernel checks only that it implies the conclusion. Reading it as an unconditional result additionally requires establishing, as a mathematical obligation outside Lean, that this exact Lean formulation is true (for example, that it follows from the cited published theorem it restates); Lean, Comparator, and the anti-cheating scan do not check this.

| declaration | role | module |
|---|---|---|
| `SilvermanElliptic.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `SilvermanElliptic.curvesUpTo` | E(X) |
| `SilvermanElliptic.integralCurvesUpTo` | E_int(X) |
| `SilvermanElliptic.main_target` | final clause of Theorem 1.1 (uniform bound #E_int(X) ≤ C X^{3/4} for all X ≥ 1, plus finiteness of E_int(X)), under SharpMordellLineHeight instead of Hypothesis H; a uniform form of the upper bound in Le26 Theorem D |
| `SilvermanElliptic.coreCurves` | curves with an integral point of abscissa ≤ 2X^{1/6} (crude version of the range of Proposition 3.2) |
| `SilvermanElliptic.midCurves` | curves with an integral point of abscissa in (2X^{1/6}, X^{1/2}] (crude version of Proposition 3.2 and Lemma 3.1) |
| `SilvermanElliptic.divisorCurves` | divisor locus D(X), Proposition 7.1(a) |
| `SilvermanElliptic.deepCurves` | curves all of whose integral points have x > X^{1/2} (Proposition 7.5) |
| `SilvermanElliptic.descentForm` | 2-descent quartic of Proposition 7.1(b) |
| `SilvermanElliptic.deepGeneric_count` | O(X^{3/4}) bound for deepCurves \ divisorCurves (weaker than Proposition 7.5's O_ε(X^{5/8+ε}); proved via O(X^{7/10}) shell bounds) |
| `SilvermanElliptic.SharpMordell.SharpMordellLineHeight` | explicit hypothesis hAl of main_target (not an axiom): the LineHeightWith component of Alpöge et al. (2026) for all n ≤ s over number fields of degree ≤ s; broader than Hypothesis H |
| `SilvermanElliptic.line_diffHeight_bound` | height bound for the roots of a monic separable polynomial with good reduction outside S, deduced from SharpMordellLineHeight (the role Hypothesis H plays in the note, without irreducibility) |
| `SilvermanElliptic.height_cap` | Proposition 7.3 (skewed height cap), at s_* = 49 with exponent 7/24 + 1/100, for integral quartics with a_0 ≠ 0 and Δ(F) ≠ 0 (irreducibility not assumed) |

**Scope:** Lean proves SilvermanElliptic.main_target: assuming the explicit hypothesis SharpMordellLineHeight (stated in Challenge.lean; the LineHeightWith component of Alpöge's sharp height bound), there is C > 0 such that for every real X ≥ 1 the set E_int(X) is finite and #E_int(X) ≤ C·X^{3/4}. Comparator's permitted axioms are propext, Quot.sound and Classical.choice; there are no custom axioms. This is a uniform form of the upper bound in Le26 Theorem D, and the final clause of Theorem 1.1 of the accompanying note under a broader height hypothesis. The three-term asymptotic is not formalized.

**Mechanization boundary:** Mechanized: SilvermanElliptic.main_target, which takes hAl : SilvermanElliptic.SharpMordell.SharpMordellLineHeight as an explicit hypothesis of the checked theorem and proves that there is C > 0 such that for every real X ≥ 1 the set E_int(X) is finite and #E_int(X) ≤ C X^{3/4}. SharpMordellLineHeight is a proposition defined in Challenge.lean with the same definitional content as the LineHeightWith component (first conjunct of HeightAckermannBounds) of Alpoge.SharpMordellConjecture.statement (Alpöge, Anonymous and Claude, Formal proofs of 41 statements, https://alpo.ge/). It is not an axiom, and this repository neither imports Alpöge's development nor derives the hypothesis from it (the AlpogeBridge module named in the SharpMordellDefs.lean docstring is not part of this repository), so the result is verified conditionally on this hypothesis. Comparator's permitted axioms are exactly three: propext; Quot.sound; Classical.choice. Prose only: the exact three-term asymptotic #E_int(X) = c_Silv X^{3/4} − c_2^* X^{2/3} log X + c_3^* X^{2/3} + O(X^{2/3−1/432}), the constants c_Silv, c_2^*, c_3^*, the density expansion, and the sharper deep-tail bound O_ε(X^{5/8+ε}). Imported in the prose manuscript: Hypothesis H (Alpöge et al. 2026), Landau's inequality, standard divisor and exponential-sum lemmas (Fejér kernel, Kusmin–Landau, van der Corput).

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Palomar Registry | VERIFIED — independently re-checked and registered as [`PALOMAR-2026-12-24-000253`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000253&version=1). |
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=21 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `ae05bd69fc2e7b17…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).

```bash
git clone https://github.com/linh-math-proofs/silverman-1986-elliptic-curves-zero-percent-integral-points
cd silverman-1986-elliptic-curves-zero-percent-integral-points
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms SilvermanElliptic.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`Basic.lean`](Basic.lean), [`CoreCount.lean`](CoreCount.lean), [`Deep.lean`](Deep.lean), [`DeepCount.lean`](DeepCount.lean), [`Descent.lean`](Descent.lean), [`DivisorBound.lean`](DivisorBound.lean), +13 more | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.36.0` kernel;
- Mathlib (`fc4f59e577fe`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses;
- for an unconditional reading only: the truth of the explicit hypothesis [`SharpMordell.SharpMordellLineHeight`](Challenge.lean#L179) as formulated in [`Challenge.lean`](Challenge.lean).

All proof modules are compiled from source and checked by Lean's kernel.

**Conditional result.** The checked theorem is an implication: `SilvermanElliptic.main_target` takes the explicit hypothesis [`SharpMordell.SharpMordellLineHeight`](Challenge.lean#L179) as a `Prop` argument, and Lean's kernel checks only that it implies the conclusion. Reading it as an unconditional result additionally requires establishing, as a mathematical obligation outside Lean, that this exact Lean formulation is true (for example, that it follows from the cited published theorem it restates); Lean, Comparator, and the anti-cheating scan do not check this.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_silverman_1986_elliptic_curves_zero_percent_integral_points,
  author       = {Linh V. H. Le},
  title        = {Elliptic curves of bounded height with an integral point: a three-term asymptotic with period constants},
  year         = {2026},
  doi          = {10.5281/zenodo.25552531},
  url          = {https://doi.org/10.5281/zenodo.25552531}
}
```
