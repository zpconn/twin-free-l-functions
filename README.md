# Twin-Free Prime Weightings Preserving All Dirichlet $L$-Function Zeros and Non-Gap-2 Affine Constellations

This repository contains a complete, self-contained **Lean 4** formalization (zero `sorry`, zero custom axioms; relying strictly on `propext`, `Quot.sound`, and `Classical.choice`) together with the accompanying manuscript ([`paper/main.tex`](paper/main.tex) / [`paper/main.pdf`](paper/main.pdf)), **Erasing twin primes while preserving all Dirichlet $L$-function zeros and non-gap-2 affine constellations**.

Zach Conn directed the research program, selected this result for standalone formalization, and maintains the repository and manuscript. AI research and coding systems developed the proof strategy, Lean 4 formalization, and manuscript text under the author's direction; see [`formalization.yaml`](formalization.yaml), [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md), and the Appendix of [`paper/main.pdf`](paper/main.pdf).

## Main Results

Given any countable sequence $`(b_j)_{j \ge 0}`$ of bounded complex functions on $\mathbb{N}$ and any countable family $`\mathcal{G} = (g_{d,m})_{d,m \ge 0}`$ of uniformly bounded complex tuple weights on $\mathbb{Z}^d$, there exists a deterministic prime weighting $`w : \mathbb{N} \to \{0, 1, 2\}`$ supported strictly on the genuine primes $\mathbb{P}$ such that simultaneously:

**(1) No twin primes in support & exact local structure.** $w(n) = 0$ for $n \notin \mathbb{P}$, $`w(n) \in \{0, 1, 2\}`$, $w(n) w(n+2) = 0$ for all $n \in \mathbb{N}$, $w(2) = w(3) = w(7) = 1$, $w(5) = 0$, $w(p) = 1$ on every isolated prime $p > 7$ (and whenever $p > 7$ is prime, $p + 2$ is composite, and $3 \nmid p + 2$), and $w(p) + w(p+2) = 2$ on every twin edge $`(p, p+2)`$ with $p > 7$.

**(2) Exact preservation of all Dirichlet $L$-function zeros and poles in $\Re s > 0$.** For every modulus $q \ge 1$ and every Dirichlet character $\chi \pmod q$ (including $q = 1$, i.e., $`\zeta(s)`$), there is a holomorphic function $`H_\chi`$ on $`\{s \in \mathbb{C} : \Re s > 0\}`$ such that on $\Re s > 1$, the modified Euler product converges to

```math
L_w(s, \chi) := \prod_{p \in \mathbb{P}} \left(1 - \chi(p) p^{-s}\right)^{-w(p)} = L(s, \chi)\exp\left(H_\chi(s)\right),
```

and throughout $\Re s > 0$, $`L_w(s, \chi) = 0 \iff L(s, \chi) = 0`$ and $`\mathrm{ord}_s L_w(\cdot, \chi) = \mathrm{ord}_s L(\cdot, \chi)`$.

**(3) Arbitrary countable linear prime tests to $O(x^\varepsilon)$.** For every $j \ge 0$ and every $\varepsilon > 0$,

```math
\sum_{\substack{p \le N \\ p \in \mathbb{P}}} \left(w(p) - 1\right) b_j(p) = O_{j,\varepsilon}\left((N+1)^\varepsilon\right).
```

**(4) All non-gap-2 affine prime constellations (unconditional).** For every $d \ge 1$, $k \ge 0$, every gap-2-free system $`L_1, \dots, L_k : \mathbb{Z}^d \to \mathbb{Z}`$ of nonconstant integer affine forms (no two identically equal or differing identically by $`\pm 2`$), every rational box $0 < c < C$, every weight $`g \in \{\mathbf{1}\} \cup \{g_{d,m}\}`$, and every $A > 0$,

```math
\sum_{\mathbf{n} \in \mathcal{D}_X} g(\mathbf{n})\left[\prod_{i=1}^k w\left(L_i(\mathbf{n})\right) - \prod_{i=1}^k \mathbf{1}_{\mathbb{P}}\left(L_i(\mathbf{n})\right)\right] = O\left(X^d \exp\left(-\frac{1}{4}\sqrt{\log X}\right)\right) = O_A\left(\frac{X^d}{(\log X)^A}\right).
```

**Corollary 1.2 (Full-interval prime gaps).** For every fixed integer shift $h \ge 1$ with $h \neq 2$ and every $A > 0$,

```math
\sum_{n=1}^X w(n) w(n+h) = \left|\{1 \le n \le X : n,\; n+h \in \mathbb{P}\}\right| + O_{h,A}\left(\frac{X}{(\log X)^A}\right) \qquad (X \ge 2).
```

**Propositions 5.1 & 5.2 (Boundaries of the construction).** For every character $\chi \pmod q$, $`\lim_{\sigma \to +\infty} 5^\sigma H_\chi(\sigma) = -\chi(5)`$ (so $`H_\chi(\sigma) \neq 0`$, $`\exp(H_\chi(\sigma)) \neq 1`$, and $`L_w(\sigma, \chi) \neq L(\sigma, \chi)`$ for all large real $\sigma$ whenever $5 \nmid q$, in particular for $`\zeta(s)`$). Moreover, for the reflected base-2 exponential gcds $`G_+(n) = \gcd(n + 2, 2^{n+1} - 1)`$ and $`G_-(n) = \gcd(n - 2, 2^{n-1} - 1)`$, every twin pair $`(p, p+2)`$ with $p \ge 3$ satisfies $`G_+(p) = p + 2`$ (and $`G_-(p+2) = 1`$ for $p > 3$) while $w(p) w(p+2) = 0$.

See [Formal Challenge](#formal-challenge) for the Mathlib-only formal specification and verification commands.

## Dependencies

This project depends solely on [Mathlib](https://github.com/leanprover-community/mathlib4):

- **Lean toolchain:** `leanprover/lean4:v4.35.0` ([`lean-toolchain`](lean-toolchain))
- **Mathlib revision:** [`56a005855ea1`](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679) (pinned in [`lake-manifest.json`](lake-manifest.json), with `autoImplicit = false` and `relaxedAutoImplicit = false`)

## Formal Challenge

A self-contained formal challenge file certifying that this repository formalizes all headline results above is located at [`Challenge/Basic.lean`](Challenge/Basic.lean). It imports **only Mathlib**, uses zero project-local definitions or custom structures, and states Theorem 1.1, Corollary 1.2, Proposition 5.1, and Proposition 5.2 with intentional `sorry` placeholders.

[`Solution/Basic.lean`](Solution/Basic.lean) proves the exact theorem statements of [`Challenge/Basic.lean`](Challenge/Basic.lean) from [`TwinFreeLFunctions`](TwinFreeLFunctions.lean) with zero `sorry` and strictly Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice`).

### Build and verify

```sh
lake exe cache get
lake build
lake build Challenge Solution
lake env lean VerifyAxioms.lean
```

Every theorem audited in [`VerifyAxioms.lean`](VerifyAxioms.lean) (both comparator targets in `Solution.Basic` and all 23 library headline theorems) reports strictly `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero custom axioms, and zero `native_decide`.

### Verify with `comparator`

This repository can also be verified externally against [`Challenge/Basic.lean`](Challenge/Basic.lean) using [`leanprover/comparator`](https://github.com/leanprover/comparator):

```sh
lake env comparator Comparator/comparator.json
```

## Manuscript (arXiv & Hexagon Math)

The complete 18-page AMS LaTeX manuscript is in [`paper/main.tex`](paper/main.tex) (compiled PDF: [`paper/main.pdf`](paper/main.pdf)), configured with [`paper/00README.json`](paper/00README.json) for direct arXiv / Hexagon Math TeX compilation.

```sh
cd paper
make            # builds main.pdf
make submission # builds flat TeX-only arxiv-submission.tar.gz (main.tex + 00README.json)
```

## Paper-to-Lean Correspondence

| Paper Result (`paper/main.tex`) | Lean 4 Module | Key Declaration(s) |
|---|---|---|
| Mathlib-only certificate (Thm. 1.1, Cor. 1.2, Props. 5.1, 5.2(c)) | [`Solution/Basic.lean`](Solution/Basic.lean) | `TwinFreeLFunctions.Challenge.exists_twin_free_weighting` |
| Mathlib-only certificate (Prop. 5.2(a)–(b)) | [`Solution/Basic.lean`](Solution/Basic.lean) | `TwinFreeLFunctions.Challenge.fermat_gcd_reflection_laws` |
| Theorem 1.1 (Main Theorem) | [`Main.lean`](TwinFreeLFunctions/Main.lean) | `exists_twin_free_weighting`, `TwinFreeModel` |
| Theorem 1.1 (unweighted / core) | [`Main.lean`](TwinFreeLFunctions/Main.lean) | `exists_twin_free_weighting_unweighted`, `exists_twin_free_weighting_core` |
| Corollary 1.2 (all prime gaps $h \neq 2$) | [`Main.lean`](TwinFreeLFunctions/Main.lean) | `prime_gap_preservation_full` |
| Lemma 2.1 (disjointness mod 6) | [`TwinEdges.lean`](TwinFreeLFunctions/TwinEdges.lean) | `IsLargeTwinStart.mod_six`, `IsLargeTwinStart.ne_add_two` |
| Proposition 2.2 (local properties & pairing) | [`TwinEdges.lean`](TwinFreeLFunctions/TwinEdges.lean) | `twinFreeWeight_no_twins`, `twinFreeWeight_eq_one_of_not_prime_not_dvd_three`, `sum_twinFreeWeight_sub_one_eq` |
| Theorem 2.3 (online vector prefix balancing) | [`PrefixBalancing.lean`](TwinFreeLFunctions/PrefixBalancing.lean) | `online_prefix_balancing` |
| Proposition 2.4 & Corollary 2.5 (linear tests) | [`LinearTests.lean`](TwinFreeLFunctions/LinearTests.lean) | `linear_test_prefix_bound`, `linear_test_rpow_bound` |
| Lemma 3.1 & Proposition 3.2 ($F_{w,\chi,k}$) | [`DirichletL.lean`](TwinFreeLFunctions/DirichletL.lean) | `norm_nat_cpow_neg_sub_succ_le`, `differentiableOn_dirichletPowerSeries`, `dirichletPowerSeries_eq_prime_tsum` |
| Theorem 3.3 ($H_\chi$ holomorphic on $\Re s > 0$) | [`DirichletL.lean`](TwinFreeLFunctions/DirichletL.lean) | `differentiableOn_logRatioSeries` |
| Theorem 3.4 (Euler product & zero/pole orders) | [`DirichletL.lean`](TwinFreeLFunctions/DirichletL.lean) | `hasProd_modifiedLFunction`, `hasProd_modifiedRiemannZeta`, `modifiedLFunction_eq_zero_iff`, `meromorphicOrderAt_modifiedLFunction` |
| Theorem 4.1 (McDiarmid & Rademacher measure) | [`McDiarmid.lean`](TwinFreeLFunctions/McDiarmid.lean) | `mcdiarmid_fin`, `rademacherMeasure_preimage_fin`, `avgFin_prod_distinct_coords`, `exists_avoiding_countable_bad_sets` |
| Lemma 4.2 & Proposition 4.3 (affine zeros & expectation) | [`AffineConstellations.lean`](TwinFreeLFunctions/AffineConstellations.lean) | `card_boxTupleSet_eval_eq_zero_le`, `card_badTuples_le`, `avgFin_goodTuple_prod_eq`, `expectation_discrepancy_le` |
| Proposition 4.4 (union bound & $4/X^2$ decay) | [`AffineConstellations.lean`](TwinFreeLFunctions/AffineConstellations.lean) | `rademacherMeasure_constellationBadEvent_le`, `exists_tail_threshold` |
| Theorem 4.5 (universal coins $\eta_*$ & log bound) | [`AffineConstellations.lean`](TwinFreeLFunctions/AffineConstellations.lean) | `exists_universal_coins_for_constellations`, `exp_neg_quarter_sqrt_le_div_rpow`, `constellation_error_of_exp_sqrt_log` |
| Proposition 5.1 ($`5^\sigma H_\chi(\sigma) \to -\chi(5)`$, $`L_w \neq L`$) | [`Boundaries.lean`](TwinFreeLFunctions/Boundaries.lean) | `tendsto_five_cpow_mul_logRatioSeries`, `twinFreeModel_logRatio_nontrivial`, `twinFreeModel_modifiedRiemannZeta_ne` |
| Proposition 5.2 (Fermat gcds $`G_\pm`$ & twin decoupling) | [`Boundaries.lean`](TwinFreeLFunctions/Boundaries.lean) | `fermatGcdPlus_eq_self_of_prime`, `fermatGcdMinus_eq_one_of_prime_gt_five`, `odd_prime_dvd_two_pow_succ_sub_one_iff`, `odd_prime_dvd_two_pow_pred_sub_one_iff`, `twinFreeModel_decouples_fermatGcd` |

## Repository Layout

- [`TwinFreeLFunctions/`](TwinFreeLFunctions/) & [`TwinFreeLFunctions.lean`](TwinFreeLFunctions.lean) — Complete Lean 4 formalization (8 modules, 6,095 lines).
- [`Challenge/Basic.lean`](Challenge/Basic.lean), [`Solution/Basic.lean`](Solution/Basic.lean), [`Comparator/comparator.json`](Comparator/comparator.json) — Mathlib-only formal challenge, zero-sorry solution, and comparator verification config.
- [`VerifyAxioms.lean`](VerifyAxioms.lean) — Reproducible `#print axioms` audit script across all 25 headline declarations.
- [`paper/main.tex`](paper/main.tex), [`paper/main.pdf`](paper/main.pdf), [`paper/00README.json`](paper/00README.json), [`paper/Makefile`](paper/Makefile) — Publication-ready AMS LaTeX manuscript and arXiv / Hexagon submission config.
- [`formalization.yaml`](formalization.yaml), [`CITATION.cff`](CITATION.cff), [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md) — Palomar v0.4 formalization metadata, citation metadata, and AI provenance disclosure.
- [`LICENSE`](LICENSE), [`NOTICE`](NOTICE) — Apache License 2.0.

## Citation & License

Citation metadata is provided in [`CITATION.cff`](CITATION.cff). This repository is released under the [Apache License 2.0](LICENSE).
