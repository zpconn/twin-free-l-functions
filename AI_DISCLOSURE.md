# AI Usage Disclosure

This repository and its accompanying manuscript were produced with extensive use of generative AI systems. This file records how AI tools were used so that the provenance can be disclosed accurately under journal and preprint-server policies.

## Roles

- **Investigator: Zach Conn.** Directed the research program, selected this result for standalone extraction and formalization, and is the responsible human party for this repository and manuscript.
- **AI systems.** Developed the mathematical proof strategy, wrote the Lean 4 formalization, and drafted the natural-language manuscript and repository documentation. AI systems are not listed as authors.

## What AI Did

1. **Mathematical proof development.**
   The core twin-free weighting construction—combining disjointness of twin edges modulo $6$, Bárány–Doerr online vector prefix balancing, McDiarmid's bounded-differences inequality, and holomorphic continuation of $\log(L_w/L)$ on $\Re s > 0$—was developed with AI research agents under the investigator's direction.

2. **Lean 4 formalization and manuscript (28 November 2026).**
   Authored by **Antigravity** (Google DeepMind agentic coding assistant) at the investigator's request. This included:
   - drafting the standalone mathematical specification (`research_goal.md`);
   - writing all 8 Lean 4 modules in `TwinFreeLFunctions/` (6,095 lines total), the Mathlib-only comparator pair (`Challenge/Basic.lean`, `Solution/Basic.lean`, `Comparator/comparator.json`), `VerifyAxioms.lean`, and `formalization.yaml`, including self-contained zero-axiom formalizations of online vector prefix balancing (`PrefixBalancing.lean`), McDiarmid's inequality on finite Boolean cubes and infinite fair Rademacher product measure (`McDiarmid.lean`), dyadic linear test balancing (`LinearTests.lean`), holomorphic continuation of $`\log(L_w(s,\chi)/L(s,\chi))`$ and exact preservation of zeros/poles/multiplicities across all Dirichlet $L$-functions in $\Re s > 0$ (`DirichletL.lean`), universal initial coins protecting all non-gap-2 affine constellations against all block flips (`AffineConstellations.lean`), the bundled main theorem plus full-interval prime-gap corollary (`Main.lean`), and the boundary propositions on non-triviality of $`H_\chi`$ and Fermat/reflected exponential gcd decoupling (`Boundaries.lean`);
   - verifying every theorem mechanically with the Lean 4 kernel (`leanprover/lean4:v4.35.0`, Mathlib `56a00585`) with zero `sorry` in the library and `Solution.Basic` and strictly `[propext, Classical.choice, Quot.sound]` in `#print axioms`;
   - writing and compiling the self-contained AMS LaTeX manuscript (`paper/main.tex`, `paper/main.pdf`, `paper/00README.json`, and `paper/Makefile`), updating `README.md`, and writing this disclosure.

## Verification Status

- **Formal proofs (Sections 1–5 of `paper/main.tex`):** 100% machine-checked by the Lean 4 kernel with zero `sorry` and zero custom axioms. Every theorem, proposition, lemma, and corollary in Sections 1–5 maps directly to a verified declaration in `TwinFreeLFunctions/` and `Solution/Basic.lean` (see Table 1 of `paper/main.tex`, `formalization.yaml`, and `README.md`).
- **Prose, bibliography, and interpretive commentary:** Checked structurally and cross-checked against the Lean statements and published citation metadata, but not yet independently reviewed by a human mathematician.
