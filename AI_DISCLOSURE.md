# AI Usage Disclosure

This repository and its accompanying manuscript were produced with extensive use of generative AI systems. This file records how AI tools were used so that the provenance can be disclosed accurately under journal and preprint-server policies.

## Roles

- **Investigator: Zach Conn.** Directed the research program, selected this result for standalone extraction and formalization, and is the responsible human party for this repository and manuscript.
- **AI systems.** Generated the upstream research note, wrote the Lean 4 formalization, and drafted the natural-language manuscript and repository documentation. AI systems are not listed as authors.

## What AI Did

1. **Upstream mathematical proof (`~/code/gap-two/notes/TWINS-168.md`).**
   The core twin-free weighting construction—combining disjointness of twin edges modulo $6$, Bárány–Doerr online vector prefix balancing, McDiarmid's bounded-differences inequality, and holomorphic continuation of $\log(L_w/L)$ on $\Re s > 0$—originated in note `TWINS-168` of the investigator's `gap-two` research notebook, developed with AI research agents.

2. **Lean 4 formalization and manuscript (28 November 2026).**
   Authored by **Antigravity** (Google DeepMind agentic coding assistant) at the investigator's request. This included:
   - extracting the standalone specification (`research_goal.md`) from the upstream notes;
   - writing all 7 Lean 4 modules in `lean/TwinFreeLFunctions/` (5,536 lines total) plus `lean/VerifyAxioms.lean`, including self-contained zero-axiom formalizations of online vector prefix balancing (`PrefixBalancing.lean`), McDiarmid's inequality on finite Boolean cubes and infinite fair Rademacher product measure (`McDiarmid.lean`), dyadic linear test balancing (`LinearTests.lean`), holomorphic continuation of $\log(L_w(s,\chi)/L(s,\chi))$ and exact preservation of zeros/poles/multiplicities across all Dirichlet $L$-functions in $\Re s > 0$ (`DirichletL.lean`), universal initial coins protecting all non-gap-2 affine constellations against all block flips (`AffineConstellations.lean`), and the bundled main theorem plus full-interval prime-gap corollary (`Main.lean`);
   - verifying every theorem mechanically with the Lean 4 kernel (`leanprover/lean4:v4.35.0`, Mathlib `56a00585`) with zero `sorry` and strictly `[propext, Classical.choice, Quot.sound]` in `#print axioms`;
   - writing the self-contained AMS LaTeX manuscript (`paper/main.tex` and `paper/Makefile`), updating `README.md`, and writing this disclosure.

## Verification Status

- **Formal proofs (Sections 1–4 of `paper/main.tex`):** 100% machine-checked by the Lean 4 kernel with zero `sorry` and zero custom axioms. Every theorem, proposition, lemma, and corollary in Sections 1–4 maps directly to a verified declaration in `lean/TwinFreeLFunctions/` (see Table 1 of `paper/main.tex` and `README.md`).
- **Prose, bibliography, and Section 5 commentary:** Checked structurally and cross-checked against the Lean statements and published citation metadata, but not yet independently reviewed by a human mathematician.
