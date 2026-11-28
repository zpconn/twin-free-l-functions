import TwinFreeLFunctions.LinearTests
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Preservation of All Dirichlet `L`-Function Zeros and Poles in `Re s > 0`

This file enumerates all powers `χ(p)^k` (`q ≥ 1`, `χ : DirichletCharacter ℂ q`, `k ≥ 1`),
interleaves them with any prescribed countable family `b : ℕ → ℕ → ℂ` of bounded linear tests,
and proves that any weighting `w : ℕ → ℕ` taking values in `{0, 1, 2}` and satisfying
`∑_{p ≤ N prime} (w(p) - 1) χ(p)^k = O_{χ, k, ε}((N + 1)^ε)` for every `ε > 0` produces a
holomorphic function `logRatioSeries w χ : ℂ → ℂ` on `{s : ℂ | 0 < s.re}` such that:

1. On `{s : ℂ | 1 < s.re}`, the modified Euler product converges to
   `DirichletCharacter.LFunction χ s * Complex.exp (logRatioSeries w χ s)` (and explicitly to
   `riemannZeta s * Complex.exp (logRatioSeries w 1 s)` when `q = 1`).
2. Setting `modifiedLFunction w χ s := DirichletCharacter.LFunction χ s * Complex.exp (logRatioSeries w χ s)`,
   for every `s` with `0 < s.re`,
   `modifiedLFunction w χ s = 0 ↔ DirichletCharacter.LFunction χ s = 0` and
   `meromorphicOrderAt (modifiedLFunction w χ) s = meromorphicOrderAt (DirichletCharacter.LFunction χ) s`.
-/

namespace TwinFreeLFunctions

open Complex Filter Topology

/-! ### Countable enumeration of all Dirichlet character powers -/

/-- Index type for all triples `(q, χ, k)` with `q ≥ 1`, `χ` a Dirichlet character mod `q`,
and exponent `k ≥ 1`. -/
abbrev CharPowerIdx := Σ q : ℕ+, DirichletCharacter ℂ q.val × ℕ+

instance instCountableCharPowerIdx : Countable CharPowerIdx := by
  have : ∀ q : ℕ+, Countable (DirichletCharacter ℂ q.val × ℕ+) := fun q => inferInstance
  exact inferInstance

instance instNonemptyCharPowerIdx : Nonempty CharPowerIdx :=
  ⟨⟨⟨1, Nat.one_pos⟩, (1, ⟨1, Nat.one_pos⟩)⟩⟩

/-- Surjective enumeration of all Dirichlet character powers `(q, χ, k)`. -/
noncomputable def enumCharPower : ℕ → CharPowerIdx :=
  Classical.choose (exists_surjective_nat CharPowerIdx)

lemma enumCharPower_surjective : Function.Surjective enumCharPower :=
  Classical.choose_spec (exists_surjective_nat CharPowerIdx)

/-- The test function `n ↦ (χ n) ^ k` associated to a `CharPowerIdx`. -/
noncomputable def charPowerTest (idx : CharPowerIdx) (n : ℕ) : ℂ :=
  (idx.2.1 n) ^ idx.2.2.val

lemma norm_charPowerTest_le_one (idx : CharPowerIdx) (n : ℕ) :
    ‖charPowerTest idx n‖ ≤ 1 := by
  unfold charPowerTest
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (idx.2.1.norm_le_one n)

/-- Master countable test family interleaving a user-supplied bounded family `b` (at even indices)
with all Dirichlet character powers `χ(n)^k` (at odd indices). -/
noncomputable def masterTestFamily (b : ℕ → ℕ → ℂ) (j : ℕ) : ℕ → ℂ :=
  if j % 2 = 0 then b (j / 2) else charPowerTest (enumCharPower (j / 2))

lemma isBoundedTestFamily_master {b : ℕ → ℕ → ℂ} (hb : IsBoundedTestFamily b) :
    IsBoundedTestFamily (masterTestFamily b) := by
  intro j
  unfold masterTestFamily
  split_ifs
  · exact hb (j / 2)
  · exact ⟨1, zero_le_one, fun n => norm_charPowerTest_le_one _ n⟩

lemma masterTestFamily_even (b : ℕ → ℕ → ℂ) (j : ℕ) :
    masterTestFamily b (2 * j) = b j := by
  ext n
  unfold masterTestFamily
  have hmod : (2 * j) % 2 = 0 := by omega
  have hdiv : (2 * j) / 2 = j := by omega
  simp [hmod, hdiv]

lemma exists_idx_charPower (b : ℕ → ℕ → ℂ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {k : ℕ} (hk : 1 ≤ k) :
    ∃ j : ℕ, masterTestFamily b j = fun n : ℕ => (χ n) ^ k := by
  let idx : CharPowerIdx := ⟨⟨q, NeZero.pos q⟩, (χ, ⟨k, hk⟩)⟩
  obtain ⟨m, hm⟩ := enumCharPower_surjective idx
  refine ⟨2 * m + 1, ?_⟩
  ext n
  unfold masterTestFamily
  have hmod : ¬ (2 * m + 1) % 2 = 0 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp only [hmod, ↓reduceIte, hdiv, hm]
  rfl

/-! ### Elementary complex-power difference estimate and finite Abel summation -/

/-- Mean-value bound for `(n : ℂ)^(-z) - (n + 1 : ℂ)^(-z)` when `n ≥ 1` and `0 < z.re`. -/
lemma norm_nat_cpow_neg_sub_succ_le {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : 0 < z.re) :
    ‖(n : ℂ) ^ (-z) - ((n + 1 : ℕ) : ℂ) ^ (-z)‖ ≤ ‖z‖ * (n : ℝ) ^ (-z.re - 1) := by
  let g : ℝ → ℂ := fun x => Complex.exp ((Real.log x : ℂ) * (-z))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hgn : g (n : ℝ) = (n : ℂ) ^ (-z) := by
    dsimp only [g]
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  have hgn1 : g ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℂ) ^ (-z) := by
    dsimp only [g]
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_natCast, Complex.ofReal_log hpos]
  have hderiv : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivWithinAt g (g x * (((x⁻¹ : ℝ) : ℂ) * (-z)))
        (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_pos.ne'
    have hlogC : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
      hlog.ofReal_comp
    have hmul : HasDerivAt (fun t : ℝ => (Real.log t : ℂ) * (-z)) (((x⁻¹ : ℝ) : ℂ) * (-z)) x :=
      hlogC.mul_const (-z)
    exact hmul.cexp.hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      ‖g x * (((x⁻¹ : ℝ) : ℂ) * (-z))‖ ≤ ‖z‖ * (n : ℝ) ^ (-z.re - 1) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    have hre : ((Real.log x : ℂ) * (-z)).re = Real.log x * (-z.re) := by
      simp
    have hnorm_g : ‖g x‖ = x ^ (-z.re) := by
      dsimp only [g]
      rw [Complex.norm_exp, hre, Real.rpow_def_of_pos hx_pos]
    rw [norm_mul, norm_mul, hnorm_g, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), norm_neg]
    have hpow : x ^ (-z.re) * x⁻¹ = x ^ (-z.re - 1) := by
      rw [sub_eq_add_neg, Real.rpow_add hx_pos, Real.rpow_neg_one]
    have hmono : x ^ (-z.re - 1) ≤ (n : ℝ) ^ (-z.re - 1) :=
      Real.rpow_le_rpow_of_nonpos hn_pos hx.1 (by linarith)
    calc x ^ (-z.re) * (x⁻¹ * ‖z‖)
        = ‖z‖ * (x ^ (-z.re) * x⁻¹) := by ring
      _ = ‖z‖ * x ^ (-z.re - 1) := by rw [hpow]
      _ ≤ ‖z‖ * (n : ℝ) ^ (-z.re - 1) := mul_le_mul_of_nonneg_left hmono (norm_nonneg _)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ))
    (f := g)
    (f' := fun x => g x * (((x⁻¹ : ℝ) : ℂ) * (-z)))
    (C := ‖z‖ * (n : ℝ) ^ (-z.re - 1))
    hderiv hbound (convex_Icc _ _)
    ⟨le_rfl, by exact_mod_cast Nat.le_succ n⟩
    ⟨by exact_mod_cast Nat.le_succ n, le_rfl⟩
  rw [hgn, hgn1, norm_sub_rev] at hmv
  have hdist : ‖((n + 1 : ℕ) : ℝ) - (n : ℝ)‖ = 1 := by
    push_cast
    simp
  simpa [hdist] using hmv

/-- Finite summation by parts for sequences `a : ℕ → ℂ` with `a 0 = 0`. -/
lemma finite_abel_summation (a f : ℕ → ℂ) (ha0 : a 0 = 0) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), a n * f n =
      (∑ n ∈ Finset.range M,
          if n = 0 then 0
          else (∑ i ∈ Finset.range (n + 1), a i) * (f n - f (n + 1))) +
        (∑ i ∈ Finset.range (M + 1), a i) * f M := by
  induction M with
  | zero =>
    simp [ha0]
  | succ M ih =>
    have hL : ∑ n ∈ Finset.range (M + 1 + 1), a n * f n =
        (∑ n ∈ Finset.range (M + 1), a n * f n) + a (M + 1) * f (M + 1) :=
      Finset.sum_range_succ _ _
    have hR1 :
        ∑ n ∈ Finset.range (M + 1),
          (if n = 0 then (0 : ℂ) else (∑ i ∈ Finset.range (n + 1), a i) * (f n - f (n + 1))) =
        (∑ n ∈ Finset.range M,
          if n = 0 then (0 : ℂ) else (∑ i ∈ Finset.range (n + 1), a i) * (f n - f (n + 1))) +
        (if M = 0 then (0 : ℂ) else (∑ i ∈ Finset.range (M + 1), a i) * (f M - f (M + 1))) :=
      Finset.sum_range_succ _ _
    have hR2 : ∑ i ∈ Finset.range (M + 1 + 1), a i =
        (∑ i ∈ Finset.range (M + 1), a i) + a (M + 1) :=
      Finset.sum_range_succ _ _
    rw [hL, ih, hR1, hR2]
    by_cases hM : M = 0
    · subst hM
      simp [ha0]
    · simp only [hM, ↓reduceIte]
      ring

/-! ### Definition and holomorphicity of `F_k` and `H_χ` on `Re s > 0` -/

/-- Hypothesis bundle: `w : ℕ → ℕ` takes values in `{0, 1, 2}` and satisfies the `O(x^ε)` bound
against every Dirichlet character power `χ(p)^k`. -/
structure IsCharPowerBalanced (w : ℕ → ℕ) : Prop where
  le_two : ∀ n, w n ≤ 2
  rpow_bound :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (k : ℕ), 1 ≤ k →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
        ‖∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, ((w p : ℂ) - 1) * (χ p) ^ k‖ ≤
          C * ((N + 1 : ℝ) ^ ε)

/-- Every `w` built by `balancingFlips` on `masterTestFamily b` satisfies `IsCharPowerBalanced`. -/
theorem isCharPowerBalanced_of_master {b : ℕ → ℕ → ℂ} (hb : IsBoundedTestFamily b)
    (η : ℕ → Bool) :
    IsCharPowerBalanced
      (twinFreeWeight (combinedSign (balancingFlips (isBoundedTestFamily_master hb) η) η)) := by
  refine ⟨?_, ?_⟩
  · intro n
    exact twinFreeWeight_le_two
      (combinedSign_isSignFn (balancingFlips_sign (isBoundedTestFamily_master hb) η) η) n
  · intro q _ χ k hk ε hε
    obtain ⟨j, hj⟩ := exists_idx_charPower b χ hk
    obtain ⟨C, hCpos, hC⟩ := linear_test_rpow_bound (isBoundedTestFamily_master hb) η j hε
    refine ⟨C, hCpos, fun N => ?_⟩
    simpa [hj] using hC N

/-- Prefix sum `A_{w, χ, k}(N) = ∑_{p ≤ N prime} (w(p) - 1) χ(p)^k`. -/
noncomputable def primeTestSum (w : ℕ → ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (k N : ℕ) : ℂ :=
  ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, ((w p : ℂ) - 1) * (χ p) ^ k

/-- The `n`-th Abel-summation term for `F_{w, χ, k}(s)`. -/
noncomputable def abelTerm (w : ℕ → ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (k : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else primeTestSum w χ k n *
    ((n : ℂ) ^ (-(k : ℂ) * s) - ((n + 1 : ℕ) : ℂ) ^ (-(k : ℂ) * s))

/-- Analytic continuation of `∑_p (w(p) - 1) χ(p)^k p^{-k s}` to `Re s > 0` via Abel summation. -/
noncomputable def dirichletPowerSeries (w : ℕ → ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (k : ℕ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, abelTerm w χ k s n

/-- Analytic continuation of `log(L_w(s, χ) / L(s, χ))` to `Re s > 0`. -/
noncomputable def logRatioSeries (w : ℕ → ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑' m : ℕ, (1 / ((m + 1 : ℕ) : ℂ)) * dirichletPowerSeries w χ (m + 1) s

/-- The modified Dirichlet `L`-function `L_w(s, χ) = L(s, χ) * exp(H_χ(s))`. -/
noncomputable def modifiedLFunction (w : ℕ → ℕ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  DirichletCharacter.LFunction χ s * Complex.exp (logRatioSeries w χ s)

lemma norm_weight_sub_one_le_one {w : ℕ → ℕ} (hw : ∀ n, w n ≤ 2) (n : ℕ) :
    ‖(w n : ℂ) - 1‖ ≤ 1 := by
  have hle := hw n
  have hcases : w n = 0 ∨ w n = 1 ∨ w n = 2 := by omega
  rcases hcases with h | h | h
  · simp [h]
  · simp [h]
  · simp only [h, Nat.cast_ofNat]
    norm_num

/-- Reusable helper: for `1 < s.re` and every prime `p`, `‖χ(p) p^{-s}‖ ≤ (p^{s.re})⁻¹ ≤ 1/2`. -/
private lemma prime_rpow_inv_le_half {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    (((p : ℕ) : ℝ) ^ s.re)⁻¹ ≤ 1 / 2 := by
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
  have h2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ s.re := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.le
      _ ≤ ((p : ℕ) : ℝ) ^ s.re := Real.rpow_le_rpow (by norm_num) hp2 (by linarith)
  rw [one_div]
  exact inv_anti₀ (by norm_num) h2

private lemma norm_char_mul_prime_cpow_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (s : ℂ) (p : Nat.Primes) :
    ‖χ p * ((p : ℕ) : ℂ) ^ (-s)‖ ≤ (((p : ℕ) : ℝ) ^ s.re)⁻¹ := by
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos,
    neg_re, Real.rpow_neg hp_pos.le]
  exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one p)

private lemma norm_char_mul_prime_cpow_le_half {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    ‖χ p * ((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 2 :=
  (norm_char_mul_prime_cpow_le χ s p).trans (prime_rpow_inv_le_half hs p)

/-- Uniform Weierstrass bound for `abelTerm w χ k s n` on any ball `Metric.ball s₀ (s₀.re / 2)`
inside `{s : ℂ | 0 < s.re}`. -/
private lemma abelTerm_uniform_bound {w : ℕ → ℕ} (hw : IsCharPowerBalanced w)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {k : ℕ} (hk : 1 ≤ k)
    {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ s ∈ Metric.ball s₀ (s₀.re / 2),
      ‖abelTerm w χ k s n‖ ≤ M * ((n : ℝ) ^ (1 + s₀.re / 4))⁻¹ := by
  have hε : 0 < s₀.re / 4 := by linarith
  obtain ⟨C, hCpos, hC⟩ := hw.rpow_bound q χ k hk (s₀.re / 4) hε
  let R : ℝ := ‖s₀‖ + s₀.re / 2
  let M : ℝ := C * (2 : ℝ) ^ (s₀.re / 4) * ((k : ℝ) * R)
  have hR_nonneg : 0 ≤ R := by dsimp [R]; positivity
  have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M, hM_nonneg, fun n s hs => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [abelTerm]
    positivity
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hdist : ‖s - s₀‖ < s₀.re / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hs_re : s₀.re / 2 < s.re := by
      have h1 : |s.re - s₀.re| < s₀.re / 2 :=
        lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)) hdist
      have h2 := (abs_lt.mp h1).1
      linarith
    have hs_norm : ‖s‖ ≤ R := by
      have htri : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by
        simpa using norm_add_le (s - s₀) s₀
      dsimp [R]; linarith
    have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hks_re : (k : ℝ) * (s₀.re / 2) ≤ ((k : ℂ) * s).re := by
      have hre : ((k : ℂ) * s).re = (k : ℝ) * s.re := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_left hs_re.le (by positivity)
    have hks_pos : 0 < ((k : ℂ) * s).re := by
      have : 0 < (k : ℝ) * (s₀.re / 2) := by positivity
      linarith
    have hdiff := norm_nat_cpow_neg_sub_succ_le hn1 hks_pos
    have hpow_neg : -(k : ℂ) * s = -((k : ℂ) * s) := by ring
    unfold abelTerm
    simp only [hn0, ↓reduceIte, norm_mul, hpow_neg]
    have hA : ‖primeTestSum w χ k n‖ ≤ C * ((n + 1 : ℝ) ^ (s₀.re / 4)) := hC n
    have hn1_le_2n : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hA' : ‖primeTestSum w χ k n‖ ≤ C * (2 : ℝ) ^ (s₀.re / 4) * (n : ℝ) ^ (s₀.re / 4) := by
      calc ‖primeTestSum w χ k n‖ ≤ C * ((n + 1 : ℝ) ^ (s₀.re / 4)) := hA
        _ ≤ C * ((2 * (n : ℝ)) ^ (s₀.re / 4)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn1_le_2n hε.le) hCpos.le
        _ = C * ((2 : ℝ) ^ (s₀.re / 4) * (n : ℝ) ^ (s₀.re / 4)) := by
            rw [Real.mul_rpow (by positivity) hn_pos.le]
        _ = C * (2 : ℝ) ^ (s₀.re / 4) * (n : ℝ) ^ (s₀.re / 4) := by ring
    have hks_norm : ‖(k : ℂ) * s‖ ≤ (k : ℝ) * R := by
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left hs_norm (Nat.cast_nonneg k)
    have hexp_le : -((k : ℂ) * s).re - 1 ≤ -(s₀.re / 2) - 1 := by
      have : s₀.re / 2 ≤ (k : ℝ) * (s₀.re / 2) := by nlinarith
      linarith
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hrpow_mono : (n : ℝ) ^ (-((k : ℂ) * s).re - 1) ≤ (n : ℝ) ^ (-(s₀.re / 2) - 1) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge_one hexp_le
    have hdiff' : ‖(n : ℂ) ^ (-((k : ℂ) * s)) - ((n + 1 : ℕ) : ℂ) ^ (-((k : ℂ) * s))‖ ≤
        (k : ℝ) * R * (n : ℝ) ^ (-(s₀.re / 2) - 1) := by
      calc ‖(n : ℂ) ^ (-((k : ℂ) * s)) - ((n + 1 : ℕ) : ℂ) ^ (-((k : ℂ) * s))‖
          ≤ ‖(k : ℂ) * s‖ * (n : ℝ) ^ (-((k : ℂ) * s).re - 1) := hdiff
        _ ≤ ((k : ℝ) * R) * (n : ℝ) ^ (-(s₀.re / 2) - 1) :=
            mul_le_mul hks_norm hrpow_mono (Real.rpow_nonneg hn_pos.le _) (by positivity)
    calc ‖primeTestSum w χ k n‖ *
            ‖(n : ℂ) ^ (-((k : ℂ) * s)) - ((n + 1 : ℕ) : ℂ) ^ (-((k : ℂ) * s))‖
        ≤ (C * (2 : ℝ) ^ (s₀.re / 4) * (n : ℝ) ^ (s₀.re / 4)) *
            ((k : ℝ) * R * (n : ℝ) ^ (-(s₀.re / 2) - 1)) :=
          mul_le_mul hA' hdiff' (norm_nonneg _) (by positivity)
      _ = M * ((n : ℝ) ^ (s₀.re / 4) * (n : ℝ) ^ (-(s₀.re / 2) - 1)) := by dsimp [M]; ring
      _ = M * (n : ℝ) ^ (-(1 + s₀.re / 4)) := by
          rw [← Real.rpow_add hn_pos]
          congr 2; ring
      _ = M * ((n : ℝ) ^ (1 + s₀.re / 4))⁻¹ := by
          rw [Real.rpow_neg hn_pos.le]

/-- Each `abelTerm w χ k · n` is entire in `s`. -/
private lemma differentiable_abelTerm (w : ℕ → ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (k n : ℕ) : Differentiable ℂ (fun s => abelTerm w χ k s n) := by
  unfold abelTerm
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have h1 : Differentiable ℂ (fun s : ℂ => (n : ℂ) ^ (-(k : ℂ) * s)) := by
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      intro s
      exact (differentiableAt_id.const_mul (-(k : ℂ))).const_cpow (Or.inl hne)
    have h2 : Differentiable ℂ (fun s : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-(k : ℂ) * s)) := by
      have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      intro s
      exact (differentiableAt_id.const_mul (-(k : ℂ))).const_cpow (Or.inl hne)
    exact (h1.sub h2).const_mul _

/-- Each `dirichletPowerSeries w χ k` (`k ≥ 1`) is holomorphic on `{s : ℂ | 0 < s.re}`. -/
theorem differentiableOn_dirichletPowerSeries {w : ℕ → ℕ} (hw : IsCharPowerBalanced w)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {k : ℕ} (hk : 1 ≤ k) :
    DifferentiableOn ℂ (dirichletPowerSeries w χ k) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  change 0 < s₀.re at hs₀
  obtain ⟨M, _, hM⟩ := abelTerm_uniform_bound hw χ hk hs₀
  have hu : Summable (fun n : ℕ => M * ((n : ℝ) ^ (1 + s₀.re / 4))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + s₀.re / 4)).mul_left M
  have hunif : TendstoUniformlyOn
      (fun N s => ∑ n ∈ Finset.range N, abelTerm w χ k s n)
      (dirichletPowerSeries w χ k) atTop (Metric.ball s₀ (s₀.re / 2)) :=
    tendstoUniformlyOn_tsum_nat hu (fun n s hs => hM n s hs)
  have hpart_diff : ∀ N : ℕ,
      DifferentiableOn ℂ (fun s => ∑ n ∈ Finset.range N, abelTerm w χ k s n)
        (Metric.ball s₀ (s₀.re / 2)) := by
    intro N
    exact (Differentiable.fun_sum fun n _ => differentiable_abelTerm w χ k n).differentiableOn
  have hdiff_ball : DifferentiableOn ℂ (dirichletPowerSeries w χ k) (Metric.ball s₀ (s₀.re / 2)) :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hpart_diff)
      Metric.isOpen_ball
  exact (hdiff_ball.differentiableAt (Metric.ball_mem_nhds s₀ (by linarith))).differentiableWithinAt

/-- Summability of `abelTerm w χ k s` for every `s` with `0 < s.re`. -/
lemma summable_abelTerm {w : ℕ → ℕ} (hw : IsCharPowerBalanced w)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {k : ℕ} (hk : 1 ≤ k)
    {s : ℂ} (hs : 0 < s.re) :
    Summable (abelTerm w χ k s) := by
  obtain ⟨M, _, hM⟩ := abelTerm_uniform_bound hw χ hk hs
  have hu : Summable (fun n : ℕ => M * ((n : ℝ) ^ (1 + s.re / 4))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + s.re / 4)).mul_left M
  exact Summable.of_norm_bounded hu (fun n => hM n s (Metric.mem_ball_self (by linarith)))

/-- Norm-summability of the raw prime series `∑_p (w(p) - 1) χ(p)^k p^{-ks}` when `1 < k * s.re`. -/
lemma summable_norm_primePowerTerm {w : ℕ → ℕ} (hw : ∀ n, w n ≤ 2)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {k : ℕ} {s : ℂ} (hks : 1 < (k : ℝ) * s.re) :
    Summable (fun n : ℕ =>
      ‖if n.Prime then ((w n : ℂ) - 1) * (χ n) ^ k * (n : ℂ) ^ (-(k : ℂ) * s) else 0‖) := by
  have hu : Summable (fun n : ℕ => ((n : ℝ) ^ ((k : ℝ) * s.re))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hks
  refine hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  split_ifs with hp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hp.pos
    rw [norm_mul, norm_mul]
    have h1 : ‖(w n : ℂ) - 1‖ ≤ 1 := norm_weight_sub_one_le_one hw n
    have h2 : ‖(χ n) ^ k‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (χ.norm_le_one n)
    have h3 : ‖(n : ℂ) ^ (-(k : ℂ) * s)‖ = ((n : ℝ) ^ ((k : ℝ) * s.re))⁻¹ := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre : (-(k : ℂ) * s).re = -((k : ℝ) * s.re) := by simp
      rw [hre, Real.rpow_neg hn_pos.le]
    rw [h3]
    have h12 : ‖(w n : ℂ) - 1‖ * ‖(χ n) ^ k‖ ≤ 1 := by
      calc ‖(w n : ℂ) - 1‖ * ‖(χ n) ^ k‖ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact mul_le_of_le_one_left (by positivity) h12
  · simp; positivity

/-- On `1 < k * s.re`, the Abel-summed function `dirichletPowerSeries w χ k s` equals the raw
prime sum `∑' p : Nat.Primes, ((w p : ℂ) - 1) * (χ p)^k * (p : ℂ)^(-k * s)`. -/
theorem dirichletPowerSeries_eq_prime_tsum {w : ℕ → ℕ} (hw : IsCharPowerBalanced w)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {k : ℕ} (hk : 1 ≤ k)
    {s : ℂ} (hks : 1 < (k : ℝ) * s.re) :
    dirichletPowerSeries w χ k s =
      ∑' p : Nat.Primes, ((w p : ℂ) - 1) * (χ p) ^ k * ((p : ℕ) : ℂ) ^ (-(k : ℂ) * s) := by
  have hs_pos : 0 < s.re := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    nlinarith
  let a : ℕ → ℂ := fun n => if n.Prime then ((w n : ℂ) - 1) * (χ n) ^ k else 0
  let f : ℕ → ℂ := fun n => (n : ℂ) ^ (-(k : ℂ) * s)
  have ha0 : a 0 = 0 := by simp [a, Nat.not_prime_zero]
  have hA_eq : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), a i = primeTestSum w χ k n := by
    intro n
    simp [a, primeTestSum, Finset.sum_filter]
  have hsum_af : Summable (fun n : ℕ => a n * f n) := by
    have hnorm := summable_norm_primePowerTerm hw.le_two χ hks
    have heq : (fun n : ℕ => ‖a n * f n‖) =
        (fun n : ℕ => ‖if n.Prime then ((w n : ℂ) - 1) * (χ n) ^ k * (n : ℂ) ^ (-(k : ℂ) * s) else 0‖) := by
      ext n; dsimp only [a, f]; split_ifs <;> simp
    exact (heq ▸ hnorm).of_norm
  have htend_lhs : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), a n * f n) atTop
      (𝓝 (∑' n : ℕ, a n * f n)) :=
    (hsum_af.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hsum_abel : Summable (abelTerm w χ k s) := summable_abelTerm hw χ hk hs_pos
  have htend_abel : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, abelTerm w χ k s n) atTop
      (𝓝 (dirichletPowerSeries w χ k s)) :=
    hsum_abel.hasSum.tendsto_sum_nat
  have htend_bdry : Tendsto (fun M : ℕ => primeTestSum w χ k M * f M) atTop (𝓝 0) := by
    have hε : 0 < ((k : ℝ) * s.re) / 2 := by linarith
    obtain ⟨C, hCpos, hC⟩ := hw.rpow_bound q χ k hk (((k : ℝ) * s.re) / 2) hε
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun M : ℕ => C * (2 : ℝ) ^ (((k : ℝ) * s.re) / 2) *
        ((M : ℝ) ^ (((k : ℝ) * s.re) / 2))⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => ((M : ℝ) ^ (((k : ℝ) * s.re) / 2))⁻¹) atTop (𝓝 0) := by
        refine ((tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop).congr fun M => ?_
        exact Real.rpow_neg (Nat.cast_nonneg M) _
      simpa using h1.const_mul (C * (2 : ℝ) ^ (((k : ℝ) * s.re) / 2))
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hM1_le : (M + 1 : ℝ) ≤ 2 * (M : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hfn : ‖f M‖ = (M : ℝ) ^ (-((k : ℝ) * s.re)) := by
      dsimp only [f]
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM_pos]
      have hre : (-(k : ℂ) * s).re = -((k : ℝ) * s.re) := by simp
      rw [hre]
    rw [norm_norm, norm_mul, hfn]
    calc ‖primeTestSum w χ k M‖ * (M : ℝ) ^ (-((k : ℝ) * s.re))
        ≤ (C * ((M + 1 : ℝ) ^ (((k : ℝ) * s.re) / 2))) * (M : ℝ) ^ (-((k : ℝ) * s.re)) :=
          mul_le_mul_of_nonneg_right (hC M) (Real.rpow_nonneg hM_pos.le _)
      _ ≤ (C * ((2 * (M : ℝ)) ^ (((k : ℝ) * s.re) / 2))) * (M : ℝ) ^ (-((k : ℝ) * s.re)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hM1_le hε.le) hCpos.le)
            (Real.rpow_nonneg hM_pos.le _)
      _ = C * (2 : ℝ) ^ (((k : ℝ) * s.re) / 2) *
            ((M : ℝ) ^ (((k : ℝ) * s.re) / 2) * (M : ℝ) ^ (-((k : ℝ) * s.re))) := by
          rw [Real.mul_rpow (by positivity) hM_pos.le]; ring
      _ = C * (2 : ℝ) ^ (((k : ℝ) * s.re) / 2) * ((M : ℝ) ^ (((k : ℝ) * s.re) / 2))⁻¹ := by
          rw [← Real.rpow_add hM_pos]
          have : ((k : ℝ) * s.re) / 2 + -((k : ℝ) * s.re) = -(((k : ℝ) * s.re) / 2) := by ring
          rw [this, Real.rpow_neg hM_pos.le]
  have heq_seq : (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), a n * f n) =
      (fun M : ℕ => (∑ n ∈ Finset.range M, abelTerm w χ k s n) + primeTestSum w χ k M * f M) := by
    ext M
    rw [finite_abel_summation a f ha0 M]
    simp [abelTerm, hA_eq, f]
  have htend_rhs : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), a n * f n) atTop
      (𝓝 (dirichletPowerSeries w χ k s + 0)) := by
    rw [heq_seq]
    exact htend_abel.add htend_bdry
  have hlim : dirichletPowerSeries w χ k s = ∑' n : ℕ, a n * f n := by
    have := tendsto_nhds_unique htend_rhs htend_lhs
    simpa using this
  rw [hlim]
  have hif : (fun n : ℕ => a n * f n) =
      Set.indicator {n : ℕ | n.Prime}
        (fun n => ((w n : ℂ) - 1) * (χ n) ^ k * (n : ℂ) ^ (-(k : ℂ) * s)) := by
    ext n
    by_cases hp : n.Prime
    · simp [a, f, hp]
    · simp [a, f, hp]
  rw [hif]
  exact (tsum_subtype {n : ℕ | n.Prime}
    (fun n => ((w n : ℂ) - 1) * (χ n) ^ k * (n : ℂ) ^ (-(k : ℂ) * s))).symm

/-- **Holomorphic continuation of `H_χ(s) = logRatioSeries w χ s` to `{s : ℂ | 0 < s.re}`.** -/
theorem differentiableOn_logRatioSeries {w : ℕ → ℕ} (hw : IsCharPowerBalanced w)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    DifferentiableOn ℂ (logRatioSeries w χ) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  change 0 < s₀.re at hs₀
  let σ₀ : ℝ := s₀.re / 2
  have hσ₀ : 0 < σ₀ := by dsimp [σ₀]; linarith
  let k₀ : ℕ := Nat.ceil (2 / σ₀) + 1
  have hk₀_mul : (2 : ℝ) ≤ (k₀ : ℝ) * σ₀ := by
    have h1 : 2 / σ₀ ≤ (Nat.ceil (2 / σ₀) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / σ₀) : ℝ) ≤ (k₀ : ℝ) := by
      dsimp [k₀]; push_cast; linarith
    exact (div_le_iff₀ hσ₀).mp (h1.trans h2)
  let r : ℝ := (2 : ℝ) ^ (-σ₀)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr_lt_one : r < 1 := by
    dsimp [r]
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hσ₀)
  let Z₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹
  have hZ₂_sum : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hZ₂_prime_le : ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ ≤ Z₂ := by
    have hsub : ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ =
        ∑' n : ℕ, Set.indicator {n : ℕ | n.Prime} (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) n := by
      exact tsum_subtype {n : ℕ | n.Prime} (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹)
    rw [hsub]
    refine (hZ₂_sum.indicator {n : ℕ | n.Prime}).tsum_le_tsum (fun n => ?_) hZ₂_sum
    by_cases hp : n.Prime
    · simp [hp]
    · simp only [Set.indicator_of_notMem, Set.mem_ofPred_eq, hp, not_false_eq_true]
      positivity
  let u : ℕ → ℝ := fun m => Z₂ * r ^ (m + 1 - k₀)
  have hu : Summable u := by
    have hshift : Summable (fun j : ℕ => u (j + k₀)) := by
      have : (fun j : ℕ => u (j + k₀)) = (fun j : ℕ => (Z₂ * r) * r ^ j) := by
        ext j
        dsimp only [u]
        have hsub : j + k₀ + 1 - k₀ = j + 1 := by omega
        rw [hsub, pow_succ]
        ring
      rw [this]
      exact (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left (Z₂ * r)
    exact (summable_nat_add_iff k₀).mp hshift
  have hbound : ∀ᶠ m in atTop, ∀ s ∈ Metric.ball s₀ σ₀,
      ‖(1 / ((m + 1 : ℕ) : ℂ)) * dirichletPowerSeries w χ (m + 1) s‖ ≤ u m := by
    filter_upwards [eventually_ge_atTop k₀] with m hm s hs
    have hdist : ‖s - s₀‖ < σ₀ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hs_re : σ₀ < s.re := by
      have h1 : |s.re - s₀.re| < σ₀ :=
        lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)) hdist
      have h2 := (abs_lt.mp h1).1
      dsimp [σ₀] at *; linarith
    have hm1_ge_k0 : (k₀ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k₀ ≤ m + 1)
    have hks : 1 < ((m + 1 : ℕ) : ℝ) * s.re := by
      have : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * s.re := by
        calc (2 : ℝ) ≤ (k₀ : ℝ) * σ₀ := hk₀_mul
          _ ≤ ((m + 1 : ℕ) : ℝ) * s.re :=
            mul_le_mul hm1_ge_k0 hs_re.le hσ₀.le (Nat.cast_nonneg _)
      linarith
    rw [dirichletPowerSeries_eq_prime_tsum hw χ (Nat.succ_pos m) hks]
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hinv_le : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
      have hpos : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      exact (div_le_one (by positivity)).mpr hpos
    have hsum_prime : Summable (fun p : Nat.Primes =>
        ‖((w p : ℂ) - 1) * (χ p) ^ (m + 1) * ((p : ℕ) : ℂ) ^ (-((m + 1 : ℕ) : ℂ) * s)‖) := by
      have hnat := summable_norm_primePowerTerm hw.le_two χ hks
      exact (hnat.subtype Nat.Prime).congr (fun p => by simp [p.prop])
    have hprime_le : ∀ p : Nat.Primes,
        ‖((w p : ℂ) - 1) * (χ p) ^ (m + 1) * ((p : ℕ) : ℂ) ^ (-((m + 1 : ℕ) : ℂ) * s)‖ ≤
          (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ * r ^ (m + 1 - k₀) := by
      intro p
      have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
      have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
      rw [norm_mul, norm_mul]
      have h1 : ‖(w p : ℂ) - 1‖ ≤ 1 := norm_weight_sub_one_le_one hw.le_two p
      have h2 : ‖(χ p) ^ (m + 1)‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (χ.norm_le_one p)
      have h12 : ‖(w p : ℂ) - 1‖ * ‖(χ p) ^ (m + 1)‖ ≤ 1 := by
        calc ‖(w p : ℂ) - 1‖ * ‖(χ p) ^ (m + 1)‖ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have h3 : ‖((p : ℕ) : ℂ) ^ (-((m + 1 : ℕ) : ℂ) * s)‖ =
          ((p : ℕ) : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * s.re)) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
        have hre : (-((m + 1 : ℕ) : ℂ) * s).re = -(((m + 1 : ℕ) : ℝ) * s.re) := by
          simp; ring
        rw [hre]
      rw [h3]
      have hexp_split : 2 + ((m + 1 - k₀ : ℕ) : ℝ) * σ₀ ≤ ((m + 1 : ℕ) : ℝ) * s.re := by
        have hadd : (k₀ : ℝ) + ((m + 1 - k₀ : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k₀ + (m + 1 - k₀) = m + 1)
        calc 2 + ((m + 1 - k₀ : ℕ) : ℝ) * σ₀
            ≤ (k₀ : ℝ) * σ₀ + ((m + 1 - k₀ : ℕ) : ℝ) * σ₀ := by linarith
          _ = ((m + 1 : ℕ) : ℝ) * σ₀ := by rw [← add_mul, hadd]
          _ ≤ ((m + 1 : ℕ) : ℝ) * s.re := mul_le_mul_of_nonneg_left hs_re.le (Nat.cast_nonneg _)
      have hpow_le : ((p : ℕ) : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * s.re)) ≤
          (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ * r ^ (m + 1 - k₀) := by
        have hstep1 : ((p : ℕ) : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * s.re)) ≤
            ((p : ℕ) : ℝ) ^ (-(2 + ((m + 1 - k₀ : ℕ) : ℝ) * σ₀)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have hstep2 : ((p : ℕ) : ℝ) ^ (-(2 + ((m + 1 - k₀ : ℕ) : ℝ) * σ₀)) =
            (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ * ((p : ℕ) : ℝ) ^ (-(((m + 1 - k₀ : ℕ) : ℝ) * σ₀)) := by
          rw [neg_add, Real.rpow_add hp_pos, Real.rpow_neg hp_pos.le]
        have hstep3 : ((p : ℕ) : ℝ) ^ (-(((m + 1 - k₀ : ℕ) : ℝ) * σ₀)) ≤ r ^ (m + 1 - k₀) := by
          have hbase : ((p : ℕ) : ℝ) ^ (-(((m + 1 - k₀ : ℕ) : ℝ) * σ₀)) ≤
              (2 : ℝ) ^ (-(((m + 1 - k₀ : ℕ) : ℝ) * σ₀)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by
              have : 0 ≤ ((m + 1 - k₀ : ℕ) : ℝ) * σ₀ := by positivity
              linarith)
          have hrpow : (2 : ℝ) ^ (-(((m + 1 - k₀ : ℕ) : ℝ) * σ₀)) = r ^ (m + 1 - k₀) := by
            dsimp [r]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
          exact hbase.trans_eq hrpow
        calc ((p : ℕ) : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * s.re))
            ≤ ((p : ℕ) : ℝ) ^ (-(2 + ((m + 1 - k₀ : ℕ) : ℝ) * σ₀)) := hstep1
          _ = (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ * ((p : ℕ) : ℝ) ^ (-(((m + 1 - k₀ : ℕ) : ℝ) * σ₀)) := hstep2
          _ ≤ (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ * r ^ (m + 1 - k₀) :=
              mul_le_mul_of_nonneg_left hstep3 (by positivity)
      exact (mul_le_of_le_one_left (Real.rpow_nonneg hp_pos.le _) h12).trans hpow_le
    have htsum_bd :
        ‖∑' p : Nat.Primes, ((w p : ℂ) - 1) * (χ p) ^ (m + 1) * ((p : ℕ) : ℂ) ^ (-((m + 1 : ℕ) : ℂ) * s)‖ ≤
          u m := by
      calc ‖∑' p : Nat.Primes, ((w p : ℂ) - 1) * (χ p) ^ (m + 1) * ((p : ℕ) : ℂ) ^ (-((m + 1 : ℕ) : ℂ) * s)‖
          ≤ ∑' p : Nat.Primes, ‖((w p : ℂ) - 1) * (χ p) ^ (m + 1) * ((p : ℕ) : ℂ) ^ (-((m + 1 : ℕ) : ℂ) * s)‖ :=
            norm_tsum_le_tsum_norm hsum_prime
        _ ≤ ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ * r ^ (m + 1 - k₀) :=
            hsum_prime.tsum_le_tsum hprime_le ((hZ₂_sum.subtype Nat.Prime).mul_right _)
        _ = (∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) * r ^ (m + 1 - k₀) := tsum_mul_right
        _ ≤ Z₂ * r ^ (m + 1 - k₀) :=
            mul_le_mul_of_nonneg_right hZ₂_prime_le (pow_nonneg hr_nonneg _)
    exact (mul_le_of_le_one_left (norm_nonneg _) hinv_le).trans htsum_bd
  have hunif : TendstoUniformlyOn
      (fun N s => ∑ m ∈ Finset.range N, (1 / ((m + 1 : ℕ) : ℂ)) * dirichletPowerSeries w χ (m + 1) s)
      (logRatioSeries w χ) atTop (Metric.ball s₀ σ₀) :=
    tendstoUniformlyOn_tsum_nat_eventually hu hbound
  have hsub : Metric.ball s₀ σ₀ ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    have hdist : ‖s - s₀‖ < σ₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have h1 : |s.re - s₀.re| < σ₀ :=
      lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)) hdist
    have h2 := (abs_lt.mp h1).1
    dsimp [σ₀] at *; linarith
  have hpart_diff : ∀ N : ℕ,
      DifferentiableOn ℂ
        (fun s => ∑ m ∈ Finset.range N, (1 / ((m + 1 : ℕ) : ℂ)) * dirichletPowerSeries w χ (m + 1) s)
        (Metric.ball s₀ σ₀) := by
    intro N
    refine DifferentiableOn.fun_sum fun m _ => ?_
    exact ((differentiableOn_dirichletPowerSeries hw χ (Nat.succ_pos m)).mono hsub).const_mul _
  have hdiff_ball : DifferentiableOn ℂ (logRatioSeries w χ) (Metric.ball s₀ σ₀) :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hpart_diff)
      Metric.isOpen_ball
  exact (hdiff_ball.differentiableAt (Metric.ball_mem_nhds s₀ hσ₀)).differentiableWithinAt

/-! ### Euler product identity on `Re s > 1` and exact preservation of zeros and poles -/

/-- General `(m, p)` term of the double Taylor-log series for `logRatioSeries`. -/
private noncomputable def doubleLogTerm (w : ℕ → ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (s : ℂ) (m : ℕ) (p : Nat.Primes) : ℂ :=
  ((w p : ℂ) - 1) * ((χ p * ((p : ℕ) : ℂ) ^ (-s)) ^ (m + 1) / ((m + 1 : ℕ) : ℂ))

/-- Absolute summability of the double Taylor-log series on `ℕ × Nat.Primes` for `1 < s.re`. -/
private lemma summable_doubleLogTerm {w : ℕ → ℕ} (hw : ∀ n, w n ≤ 2)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Summable (Function.uncurry (doubleLogTerm w χ s)) := by
  let ρ : Nat.Primes → ℝ := fun p => (((p : ℕ) : ℝ) ^ s.re)⁻¹
  have hρ_nonneg : ∀ p : Nat.Primes, 0 ≤ ρ p := fun p => by dsimp [ρ]; positivity
  have hρ_half : ∀ p : Nat.Primes, ρ p ≤ 1 / 2 := prime_rpow_inv_le_half hs
  have hg_norm_le : ∀ (m : ℕ) (p : Nat.Primes),
      ‖doubleLogTerm w χ s m p‖ ≤ (ρ p) ^ (m + 1) := by
    intro m p
    unfold doubleLogTerm
    dsimp only [ρ]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    have hw1 : ‖(w p : ℂ) - 1‖ ≤ 1 := norm_weight_sub_one_le_one hw p
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hbase := norm_char_mul_prime_cpow_le χ s p
    calc ‖(w p : ℂ) - 1‖ * (‖χ p * ((p : ℕ) : ℂ) ^ (-s)‖ ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
        ≤ 1 * (‖χ p * ((p : ℕ) : ℂ) ^ (-s)‖ ^ (m + 1) / 1) :=
          mul_le_mul hw1 (div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _) zero_lt_one hm1)
            (by positivity) zero_le_one
      _ = ‖χ p * ((p : ℕ) : ℂ) ^ (-s)‖ ^ (m + 1) := by ring
      _ ≤ ((((p : ℕ) : ℝ) ^ s.re)⁻¹) ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg _) hbase _
  have hsum_dom_swapped : Summable (fun y : Nat.Primes × ℕ => (ρ y.1) ^ (y.2 + 1)) := by
    rw [summable_prod_of_nonneg (fun y => pow_nonneg (hρ_nonneg y.1) _)]
    refine ⟨fun p => ?_, ?_⟩
    · have hlt : ρ p < 1 := lt_of_le_of_lt (hρ_half p) (by norm_num)
      have h0 := (summable_geometric_of_lt_one (hρ_nonneg p) hlt).mul_left (ρ p)
      exact h0.congr (fun m => (pow_succ' (ρ p) m).symm)
    · have hprime_sum : Summable (fun p : Nat.Primes => 2 * ρ p) :=
        ((Real.summable_nat_rpow_inv.mpr hs).subtype Nat.Prime).mul_left 2
      refine hprime_sum.of_nonneg_of_le (fun p => tsum_nonneg fun _ => pow_nonneg (hρ_nonneg p) _)
        (fun p => ?_)
      have hlt : ρ p < 1 := lt_of_le_of_lt (hρ_half p) (by norm_num)
      have htsum : ∑' m : ℕ, (ρ p) ^ (m + 1) = ρ p * (1 - ρ p)⁻¹ := by
        calc ∑' m : ℕ, (ρ p) ^ (m + 1)
            = ∑' m : ℕ, ρ p * (ρ p) ^ m := tsum_congr (fun m => pow_succ' (ρ p) m)
          _ = ρ p * ∑' m : ℕ, (ρ p) ^ m := tsum_mul_left
          _ = ρ p * (1 - ρ p)⁻¹ := by rw [tsum_geometric_of_lt_one (hρ_nonneg p) hlt]
      rw [htsum]
      have hsub : (1 / 2 : ℝ) ≤ 1 - ρ p := by linarith [hρ_half p]
      have hinv : (1 - ρ p)⁻¹ ≤ 2 := by
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hsub
        norm_num at this
        exact this
      calc ρ p * (1 - ρ p)⁻¹ ≤ ρ p * 2 := mul_le_mul_of_nonneg_left hinv (hρ_nonneg p)
        _ = 2 * ρ p := by ring
  have hsum_dom : Summable (fun x : ℕ × Nat.Primes => (ρ x.2) ^ (x.1 + 1)) :=
    (hsum_dom_swapped.comp_injective (Equiv.prodComm ℕ Nat.Primes).injective).congr fun _ => rfl
  have hnorm_g : Summable (fun x : ℕ × Nat.Primes => ‖Function.uncurry (doubleLogTerm w χ s) x‖) :=
    hsum_dom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => hg_norm_le x.1 x.2)
  exact hnorm_g.of_norm

/-- On `Re s > 1`, `logRatioSeries w χ s = ∑'_p (w(p) - 1) * (-log (1 - χ(p) p^{-s}))`. -/
lemma logRatioSeries_eq_tsum_log {w : ℕ → ℕ} (hw : IsCharPowerBalanced w)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    logRatioSeries w χ s =
      ∑' p : Nat.Primes,
        ((w p : ℂ) - 1) * (-Complex.log (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))) := by
  have hsum_g : Summable (Function.uncurry (doubleLogTerm w χ s)) :=
    summable_doubleLogTerm hw.le_two χ hs
  have hlhs : logRatioSeries w χ s = ∑' m : ℕ, ∑' p : Nat.Primes, doubleLogTerm w χ s m p := by
    unfold logRatioSeries
    refine tsum_congr fun m => ?_
    have hks : 1 < ((m + 1 : ℕ) : ℝ) * s.re := by
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    rw [dirichletPowerSeries_eq_prime_tsum hw χ (by omega : 1 ≤ m + 1) hks, ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    unfold doubleLogTerm
    have hcpow : (((p : ℕ) : ℂ) ^ (-s)) ^ (m + 1) =
        ((p : ℕ) : ℂ) ^ (-((m + 1 : ℕ) : ℂ) * s) := by
      rw [← Complex.cpow_nat_mul]
      congr 1; ring
    rw [mul_pow, hcpow]
    ring
  have hrhs : ∑' p : Nat.Primes, ∑' m : ℕ, doubleLogTerm w χ s m p =
      ∑' p : Nat.Primes, ((w p : ℂ) - 1) * (-Complex.log (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))) := by
    refine tsum_congr fun p => ?_
    unfold doubleLogTerm
    rw [tsum_mul_left]
    congr 1
    have hlt1 : ‖χ p * ((p : ℕ) : ℂ) ^ (-s)‖ < 1 :=
      lt_of_le_of_lt (norm_char_mul_prime_cpow_le_half χ hs p) (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Complex.hasSum_taylorSeries_neg_log' hlt1).tsum_eq
  exact hlhs.trans (hsum_g.tsum_comm.symm.trans hrhs)

/-- Summability of `p ↦ ((w p : ℂ) - 1) * (-log (1 - χ p * p^{-s}))` for `1 < s.re`. -/
private lemma summable_weight_sub_one_mul_neg_log {w : ℕ → ℕ} (hw : ∀ n, w n ≤ 2)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes =>
      ((w p : ℂ) - 1) * (-Complex.log (1 - χ p * ((p : ℕ) : ℂ) ^ (-s)))) := by
  have hdom : Summable (fun p : Nat.Primes => (3 / 2 : ℝ) * (((p : ℕ) : ℝ) ^ s.re)⁻¹) :=
    ((Real.summable_nat_rpow_inv.mpr hs).subtype Nat.Prime).mul_left (3 / 2)
  have hnorm : Summable (fun p : Nat.Primes =>
      ‖((w p : ℂ) - 1) * (-Complex.log (1 - χ p * ((p : ℕ) : ℂ) ^ (-s)))‖) := by
    refine hdom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
    rw [norm_mul, norm_neg]
    have hlog_bd : ‖Complex.log (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))‖ ≤
        (3 / 2 : ℝ) * (((p : ℕ) : ℝ) ^ s.re)⁻¹ := by
      have hhalf := norm_char_mul_prime_cpow_le_half χ hs p
      have hbd := Complex.norm_log_one_add_half_le_self (z := -(χ p * ((p : ℕ) : ℂ) ^ (-s)))
        (by rw [norm_neg]; exact hhalf)
      have hsub : (1 : ℂ) + -(χ p * ((p : ℕ) : ℂ) ^ (-s)) =
          1 - χ p * ((p : ℕ) : ℂ) ^ (-s) := by ring
      rw [← hsub]
      refine hbd.trans ?_
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_left (norm_char_mul_prime_cpow_le χ s p) (by norm_num)
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_weight_sub_one_le_one hw p)).trans hlog_bd
  exact hnorm.of_norm

/-- **Modified Euler product identity on `{s : ℂ | 1 < s.re}` (Property 2a of Main Theorem):**
for every `q ≥ 1`, every `χ : DirichletCharacter ℂ q`, and every `s` with `1 < s.re`,
`HasProd (fun p : Nat.Primes => (1 - χ p * p ^ (-s))⁻¹ ^ w p) (modifiedLFunction w χ s)`. -/
theorem hasProd_modifiedLFunction {w : ℕ → ℕ} (hw : IsCharPowerBalanced w)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun p : Nat.Primes => (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))⁻¹ ^ w p)
      (modifiedLFunction w χ s) := by
  have hsum_dir := summable_dirichletSummand χ hs
  have hsum_log : Summable (fun p : Nat.Primes =>
      -Complex.log (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))) := by
    have h1 := hsum_dir.of_norm.clog_one_sub.neg.subtype Nat.Prime
    refine h1.congr fun p => ?_
    simp [dirichletSummandHom]
  have hsum_wlog : Summable (fun p : Nat.Primes =>
      ((w p : ℂ) - 1) * (-Complex.log (1 - χ p * ((p : ℕ) : ℂ) ^ (-s)))) :=
    summable_weight_sub_one_mul_neg_log hw.le_two χ hs
  have hsum_total : HasSum
      (fun p : Nat.Primes => (w p : ℂ) * (-Complex.log (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))))
      ((∑' p : Nat.Primes, -Complex.log (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))) +
        logRatioSeries w χ s) := by
    rw [logRatioSeries_eq_tsum_log hw χ hs]
    exact (hsum_log.hasSum.add hsum_wlog.hasSum).congr_fun fun p => by ring
  have hprod := hsum_total.cexp
  have hL_eq : Complex.exp (∑' p : Nat.Primes, -Complex.log (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))) =
      DirichletCharacter.LFunction χ s := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LSeries_eulerProduct_exp_log χ hs
  have htarget : Complex.exp
      ((∑' p : Nat.Primes, -Complex.log (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))) +
        logRatioSeries w χ s) = modifiedLFunction w χ s := by
    rw [Complex.exp_add, hL_eq]
    rfl
  rw [htarget] at hprod
  refine hprod.congr_fun fun p => ?_
  have hp_ne : 1 - χ p * ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := by
    intro h0
    have h1 : ‖χ p * ((p : ℕ) : ℂ) ^ (-s)‖ = 1 := by
      have : χ p * ((p : ℕ) : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one]
    have hle := norm_char_mul_prime_cpow_le_half χ hs p
    linarith
  simp only [Function.comp_apply]
  rw [Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_log hp_ne]

/-- Explicit Riemann zeta corollary (`q = 1`, `χ = 1`) on `{s : ℂ | 1 < s.re}`. -/
theorem hasProd_modifiedRiemannZeta {w : ℕ → ℕ} (hw : IsCharPowerBalanced w)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ ^ w p)
      (riemannZeta s * Complex.exp (logRatioSeries w (1 : DirichletCharacter ℂ 1) s)) := by
  have h := hasProd_modifiedLFunction hw (1 : DirichletCharacter ℂ 1) hs
  rw [modifiedLFunction, DirichletCharacter.LFunction_modOne_eq] at h
  refine h.congr_fun fun p => ?_
  have h1 : (1 : DirichletCharacter ℂ 1) p = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  simp [h1]

/-- **Exact preservation of zeros in `{s : ℂ | 0 < s.re}` (Property 2b):** -/
theorem modifiedLFunction_eq_zero_iff (w : ℕ → ℕ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    modifiedLFunction w χ s = 0 ↔ DirichletCharacter.LFunction χ s = 0 := by
  unfold modifiedLFunction
  simp [Complex.exp_ne_zero]

/-- **Exact preservation of zero and pole multiplicities throughout `{s : ℂ | 0 < s.re}` (Property 2c):** -/
theorem meromorphicOrderAt_modifiedLFunction {w : ℕ → ℕ} (hw : IsCharPowerBalanced w)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    meromorphicOrderAt (modifiedLFunction w χ) s =
      meromorphicOrderAt (DirichletCharacter.LFunction χ) s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hexp_diff : DifferentiableOn ℂ (fun z => Complex.exp (logRatioSeries w χ z))
      {z : ℂ | 0 < z.re} :=
    (differentiableOn_logRatioSeries hw χ).cexp
  have hexp_ana : AnalyticAt ℂ (fun z => Complex.exp (logRatioSeries w χ z)) s :=
    hexp_diff.analyticOnNhd hopen s hs
  have hfun : modifiedLFunction w χ =
      (fun z => Complex.exp (logRatioSeries w χ z)) * DirichletCharacter.LFunction χ := by
    ext z
    simp [modifiedLFunction, mul_comm]
  rw [hfun]
  exact meromorphicOrderAt_mul_of_ne_zero hexp_ana (Complex.exp_ne_zero _)

end TwinFreeLFunctions
