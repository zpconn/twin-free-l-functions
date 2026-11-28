# Research Goal: Twin-Free Prime Weightings Preserving All Dirichlet $L$-Function Zeros and Non-Gap-2 Affine Constellations

## 1. Objective

Produce a **100% machine-checked Lean 4 formalization** (zero `sorry`, zero custom axioms; `#print axioms` showing only `[propext, Classical.choice, Quot.sound]`) together with a **self-contained natural-language LaTeX manuscript** (`paper/main.tex`) proving that one can deterministically reweight the genuine prime numbers with weights $`w(p) \in \{0, 1, 2\}`$ so that **all twin prime pairs are erased**, while *simultaneously* preserving:

1. **Every zero and pole (with exact multiplicity) of every Dirichlet $L$-function $L(s, \chi)$ in the half-plane $\Re s > 0$** (including $`\zeta(s)`$),
2. **Every test in any prescribed countable family of bounded linear statistics on the primes** up to $`O_{j,\epsilon}(x^\epsilon)`$, and
3. **The exact prime constellation count for every fixed non-gap-2 system of affine integer linear forms** up to $`O_A(X^d / \log^A X)`$ (in fact $`O(X^d \exp(-\frac{1}{4}\sqrt{\log X}))`$), without assuming Hardy–Littlewood or even the Prime Number Theorem.

The entire proof is elementary, self-contained, and requires zero heavy analytic black boxes beyond standard Dirichlet series and basic probability/linear algebra already close to Mathlib.

---

## 2. Exact Mathematical Statements to Prove & Formalize

### Main Theorem (Simultaneous Twin-Free Euler-Product & Constellation Model)
Given any countable sequence $`(b_j)_{j \ge 1}`$ of bounded complex functions on the set of primes $\mathbb{P}$ (and optionally any countable collection of bounded deterministic tuple weights on affine boxes), there exists a deterministic function $`w : \mathbb{P} \to \{0, 1, 2\}`$ (extended by $0$ off $\mathbb{P}$) such that:

**(1) No twin primes in support.** For every prime $p$, $w(p) w(p+2) = 0$. Moreover, $w(p) = 1$ for every isolated prime $p > 7$ (primes with neither $p-2$ nor $p+2$ prime), and on every twin edge $`(p, p+2)`$ with $p > 7$, $`\{w(p), w(p+2)\} = \{0, 2\}`$ with $w(p)+w(p+2) = 2$.

**(2) Exact preservation of all Dirichlet $L$-function zeros and poles in $\Re s > 0$.** For every Dirichlet character $\chi$ (of every modulus $q \ge 1$, including the trivial character mod $1$), the modified Euler product

```math
L_w(s, \chi) := \prod_{p} \left(1 - \chi(p) p^{-s}\right)^{-w(p)} \qquad (\Re s > 1)
```

satisfies

```math
L_w(s, \chi) = L(s, \chi) \exp\left(H_\chi(s)\right) \qquad (\Re s > 0),
```

where $`H_\chi`$ extends to a holomorphic function throughout $\Re s > 0$. In particular, $`L_w(s, \chi)`$ has analytic/meromorphic continuation to $\Re s > 0$ with the **exact same zeros and poles, with identical multiplicities**, as $L(s, \chi)$.

**(3) Arbitrary countable linear tests to $O(x^\epsilon)$.** For every $j \ge 1$ and every $\epsilon > 0$,

```math
\sum_{p \le x} \left(w(p) - 1\right) b_j(p) = O_{j,\epsilon}(x^\epsilon).
```

**(4) All non-gap-2 affine prime constellations.** For every $d, k \ge 1$, every fixed system of nonconstant integer affine forms $`L_1, \dots, L_k : \mathbb{Z}^d \to \mathbb{Z}`$ such that no two forms are identically equal and no two differ identically by $\pm 2$, every rational box scale $0 < c < C$, and every $A > 0$, setting $`\mathcal{D}_X = \{\mathbf{n} \in [1, X]^d \cap \mathbb{Z}^d : cX \le L_i(\mathbf{n}) \le CX \quad \forall i\}`$,

```math
\sum_{\mathbf{n} \in \mathcal{D}_X} \left[\prod_{i=1}^k w\left(L_i(\mathbf{n})\right) - \prod_{i=1}^k \mathbf{1}_{\mathbb{P}}\left(L_i(\mathbf{n})\right)\right] = O_{A, c, C, L_1, \dots, L_k}\left(\frac{X^d}{\log^A X}\right)
```

(and indeed with error $`O(X^d \exp(-\frac{1}{4}\sqrt{\log X}))`$).

### Key Supporting Lemmas to Expose as Reusable Lean Modules
* **Lemma 1 (Disjointness of twin edges $> 7$):** Every twin prime pair $`(p, p+2)`$ with $p > 7$ satisfies $p \equiv 5 \pmod 6$, so twin edges $> 7$ are pairwise vertex-disjoint. (With $w(5)=0$, $w(2)=w(3)=w(7)=1$, setting $`w(p)=1+\epsilon_p, w(p+2)=1-\epsilon_p`$ erases all twins.)
* **Lemma 2 (Online Vector Prefix Balancing, Bárány–Doerr type):** Let $`v_1, \dots, v_M \in \mathbb{R}^{d'}`$ satisfy $`\|v_k\|_\infty \le R`$. Then there exist signs $`\delta_1, \dots, \delta_M \in \{\pm 1\}`$ such that every prefix sum satisfies $`\|\sum_{k=1}^r \delta_k v_k\|_\infty \le 2 d' R`$ for all $1 \le r \le M$. *(5-line linear-algebra proof via maintaining at most $`d'`$ free fractional variables in $`(-1, 1)`$ with total zero.)*
* **Lemma 3 (McDiarmid / Bounded-Differences Concentration):** For independent Rademacher signs $`\eta_1, \dots, \eta_N`$ and a function $`f : \{\pm 1\}^N \to \mathbb{R}`$ with $`|f(\eta) - f(\eta^{(i)})| \le c_i`$, $`\mathbb{P}(|f(\eta) - \mathbb{E}f(\eta)| \ge t) \le 2\exp(-2t^2 / \sum_{i=1}^N c_i^2)`$.
* **Lemma 4 (Analytic continuation of $`\log(L_w / L)`$ on $\Re s > 0$):** Partial summation + locally uniform convergence of $`H_\chi(s) = \sum_{j \ge 1} \frac{1}{j}\sum_p (w(p)-1)\chi(p)^j p^{-js}`$ on compact subsets of $\Re s > 0$ from (3).

### Boundary Results (Section 5, Formalized in `Boundaries.lean`)
* **Non-triviality of $`\exp(H_\chi)`$:** Leading asymptotic $`\lim_{\sigma \to +\infty} 5^\sigma H_\chi(\sigma) = -\chi(5)`$, proving that for every modulus $q$ with $5 \nmid q$ (in particular $`\zeta(s)`$), $`H_\chi(\sigma) \neq 0`$, $`\exp(H_\chi(\sigma)) \neq 1`$, and $`L_w(\sigma, \chi) \neq L(\sigma, \chi)`$ for all sufficiently large real $\sigma > 1$.
* **Fermat congruences and reflected base-2 exponential gcds:** Setting $`G_+(n) = \gcd(n + 2, 2^{n+1} - 1)`$ and $`G_-(n) = \gcd(n - 2, 2^{n-1} - 1)`$, proving the prime asymmetry ($`G_+(n) = n + 2`$ for $n + 2$ prime vs. $`G_-(p) = 1`$ for $p > 5$, $p - 2$ prime), the exact multiplicative-order reflection law, and the pointwise decoupling of $w$ from Fermat's congruence $q \mid 2^{q-1} - 1$ on every twin pair.

---

## 3. Lean 4 Formalization Plan (100% Zero-Axiom Target)

* **Toolchain:** `leanprover/lean4:v4.35.0`, Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (`autoImplicit = false`, `relaxedAutoImplicit = false`).
* **Axiom audit requirement:** Every main theorem must pass `#print axioms` with strictly `[propext, Classical.choice, Quot.sound]` and zero `sorry` / `native_decide`, certified via `Challenge/Basic.lean`, `Solution/Basic.lean`, and `Comparator/comparator.json`.
* **Module architecture (`TwinFreeLFunctions/`):**
  1. `TwinEdges.lean` — Disjointness of twin prime pairs above $7$ ($`p \equiv 5 \bmod 6`$), weight definition $`w(\epsilon) \in \{0, 1, 2\}`$, exact twin erasure $w(p)w(p+2) = 0$.
  2. `PrefixBalancing.lean` — Reusable Mathlib-style proof of Lemma 2 (online linear-dependence freezing in $\mathbb{R}^{d'}$, prefix bound $2 d' R$).
  3. `McDiarmid.lean` — Reusable proof of McDiarmid's bounded-differences inequality for product Rademacher spaces (clean martingale/Azuma–Hoeffding proof via `MeasureTheory`).
  4. `AffineConstellations.lean` — Deterministic expectation deviation $O(X^{d-1})$ when no two forms coincide or differ by $\pm 2$, bounded-difference sensitivity $O(X^{d-1})$ per twin sign, union bound over all $2^{O(X/h)}$ block-flip vectors with $h_Y = \lceil \exp(\sqrt{\log Y})\rceil$, Borel–Cantelli existence of a single universal choice of initial signs $(\eta_p)$ valid simultaneously for all countable systems and all subsequent block flips $(\delta_D)$.
  5. `LinearTests.lean` — Dyadic block construction ($2m$ real coordinates on $`[2^m, 2^{m+1})`$), application of `PrefixBalancing.lean`, proof of property (3) $`\sum_{p\le x}(w(p)-1)b_j(p) = O_{j,\epsilon}(x^\epsilon)`$.
  6. `DirichletL.lean` — Inclusion of $\chi(p)^j$ for all Dirichlet characters $\chi$ and $j \ge 1$ in the countable family $(b_j)$, locally uniform convergence of $H_\chi(s)$ on $\Re s > 0$, verification of Euler-product identity $L_w(s,\chi) = L(s,\chi)\exp H_\chi(s)$ on $\Re s > 1$, hence holomorphic continuation and exact equality of zeros and poles with multiplicity on $\Re s > 0$ (connecting directly to Mathlib's `DirichletCharacter.LFunction`).
  7. `Main.lean` — Single bundled theorem `exists_twin_free_weighting` combining properties (1)–(4), plus full-interval prime-gap corollary `prime_gap_preservation_full`.
  8. `Boundaries.lean` — Machine-checked proofs of the Section 5 boundary propositions (non-triviality of $H_\chi$ / $\exp(H_\chi)$ / $L_w \neq L$, and Fermat-congruence / reflected exponential gcd decoupling).

---

## 4. Natural-Language Manuscript Plan (`paper/main.tex`)

Target a crisp, self-contained AMS-style paper:
1. **Introduction:** Context from Grosswald–Schnitzer (1978), statement of Main Theorem, and what it implies about spectral / $L$-function-zero / non-gap-2-pattern obstructions to twin primes.
2. **Disjoint Twin Edges and Online Prefix Balancing:** Proof of Lemmas 1–2 and the dyadic block-balancing bound for countable linear prime tests.
3. **Preserving All Dirichlet $L$-Function Zeros in $\Re s > 0$:** Proof of property (2) via $H_\chi(s)$ and partial summation.
4. **Protecting Non-Gap-2 Affine Constellations Against All Block Flips:** Proof of property (4) via McDiarmid's inequality, union bound over block flips, and Borel–Cantelli.
5. **Boundaries of the Construction:** Machine-checked proofs of the leading asymptotic / non-triviality of $H_\chi$ (functional-equation obstruction) and Fermat-congruence / reflected base-2 exponential gcd decoupling.
6. **Formal Verification in Lean 4:** Summary of the zero-axiom Lean 4 formalization and exact mapping from paper theorems to Lean declarations.

---

## 5. Published Literature

* E. Grosswald & F. J. Schnitzer, *A class of modified $`\zeta`$ and $`L`$-functions*, Pacific J. Math. **74** (1978), 357–362.
* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics, 1989, LMS Lecture Note Ser. **141**, Cambridge Univ. Press, 1989, pp. 148–188.
* I. Bárány & B. Doerr, *Balanced partitions of vector sequences*, Linear Algebra Appl. **414** (2006), 464–469.
