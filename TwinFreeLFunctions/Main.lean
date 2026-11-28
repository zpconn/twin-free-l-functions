import TwinFreeLFunctions.TwinEdges
import TwinFreeLFunctions.PrefixBalancing
import TwinFreeLFunctions.McDiarmid
import TwinFreeLFunctions.LinearTests
import TwinFreeLFunctions.DirichletL
import TwinFreeLFunctions.AffineConstellations
import Mathlib.Tactic

/-!
# Main Theorem: Twin-Free Prime Weightings Preserving All Dirichlet `L`-Functions and Affine Constellations

This file assembles the components from:
* `TwinFreeLFunctions.TwinEdges` (disjoint twin edges `> 7` and weight `w ∈ {0, 1, 2}`),
* `TwinFreeLFunctions.PrefixBalancing` (Bárány–Doerr online vector prefix balancing),
* `TwinFreeLFunctions.McDiarmid` (bounded-differences concentration & product measure avoidance),
* `TwinFreeLFunctions.LinearTests` (dyadic block balancing for arbitrary countable linear tests),
* `TwinFreeLFunctions.DirichletL` (holomorphic `H_χ` on `Re s > 0` and exact zero/pole preservation),
* `TwinFreeLFunctions.AffineConstellations` (preservation of all non-gap-2 affine constellations),

into the headline theorem `exists_twin_free_weighting`, together with unweighted/core specializations
and the explicit prime-gap preservation corollary on both dyadic boxes `[cX, CX]` and full
intervals `{1, ..., X}` for every non-twin shift `h ≠ 0, 2`.
-/

namespace TwinFreeLFunctions

/-- Complete package of properties satisfied simultaneously by a twin-free prime weighting
`w : ℕ → ℕ` relative to a countable bounded linear test family `b` and a countable bounded
tuple-weight family `Gfam`. -/
structure TwinFreeModel (b : ℕ → ℕ → ℂ) (Gfam : (d : ℕ) → ℕ → (Fin d → ℤ) → ℂ)
    (w : ℕ → ℕ) : Prop where
  /-- Vanishes off the genuine prime numbers. -/
  zero_of_not_prime : ∀ n : ℕ, ¬ n.Prime → w n = 0
  /-- Takes values strictly in `{0, 1, 2}`. -/
  mem_zero_one_two : ∀ n : ℕ, w n = 0 ∨ w n = 1 ∨ w n = 2
  /-- Completely erases all twin-prime pairs (`w(n) w(n + 2) = 0` for all `n`). -/
  no_twins : ∀ n : ℕ, w n * w (n + 2) = 0
  /-- Explicit values on small primes `2, 3, 5, 7`. -/
  small_primes : w 2 = 1 ∧ w 3 = 1 ∧ w 5 = 0 ∧ w 7 = 1
  /-- Every isolated prime `p > 7` retains exact weight `1`. -/
  isolated_eq_one : ∀ p : ℕ, 7 < p → p.Prime → ¬ (p + 2).Prime → ¬ (p - 2).Prime → w p = 1
  /-- On every large twin edge `(p, p + 2)` (`p > 7`), the endpoint weights sum to `2`. -/
  large_twin_sum_two : ∀ p : ℕ, IsLargeTwinStart p → w p + w (p + 2) = 2
  /-- Exact invariance for every prime `p > 7` with `p + 2` composite and `¬ (3 ∣ p + 2)`. -/
  not_prime_not_dvd_three_eq_one :
    ∀ p : ℕ, 7 < p → p.Prime → ¬ (p + 2).Prime → ¬ (3 ∣ p + 2) → w p = 1
  /-- Character-power balance hypothesis (`w ≤ 2` and `O((N + 1)^ε)` against every `χ(p)^k`). -/
  charPowerBalanced : IsCharPowerBalanced w
  /-- For every Dirichlet character `χ` (of every modulus `q ≥ 1`), `logRatioSeries w χ` is
  holomorphic throughout `{s : ℂ | 0 < s.re}`. -/
  logRatio_holomorphic :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      DifferentiableOn ℂ (logRatioSeries w χ) {s : ℂ | 0 < s.re}
  /-- On `{s : ℂ | 1 < s.re}`, the modified Euler product converges to
  `modifiedLFunction w χ s = DirichletCharacter.LFunction χ s * exp(logRatioSeries w χ s)`. -/
  eulerProduct_hasProd :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}, 1 < s.re →
      HasProd
        (fun p : Nat.Primes => (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))⁻¹ ^ w p)
        (modifiedLFunction w χ s)
  /-- Explicit Riemann zeta Euler product specialization (`q = 1`). -/
  riemannZeta_hasProd :
    ∀ {s : ℂ}, 1 < s.re →
      HasProd
        (fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ ^ w p)
        (riemannZeta s * Complex.exp (logRatioSeries w (1 : DirichletCharacter ℂ 1) s))
  /-- Exact preservation of zeros of every Dirichlet `L`-function. -/
  zeros_iff :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      modifiedLFunction w χ s = 0 ↔ DirichletCharacter.LFunction χ s = 0
  /-- Exact preservation of zero and pole multiplicities throughout `{s : ℂ | 0 < s.re}`. -/
  meromorphicOrderAt_eq :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}, 0 < s.re →
      meromorphicOrderAt (modifiedLFunction w χ) s =
        meromorphicOrderAt (DirichletCharacter.LFunction χ) s
  /-- Every linear test `b j` matches the genuine primes up to `O_{j, ε}((N + 1)^ε)`. -/
  linear_tests :
    ∀ (j : ℕ) {ε : ℝ}, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
        ‖∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, ((w p : ℂ) - 1) * b j p‖ ≤
          C * ((N + 1 : ℝ) ^ ε)
  /-- Every non-gap-2 affine constellation matches the genuine primes to
  `O(X^d * exp(-(1/4) * √(log X)))`. -/
  affine_constellations_exp :
    ∀ (d : ℕ), 1 ≤ d → ∀ (k : ℕ) (S : Fin k → AffineForm d), GapTwoFree S →
      ∀ (c C : ℚ), 0 < c → c < C →
        ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X →
          ‖weightedConstellationSum S c C X w (fun _ => 1) -
            primeConstellationSum S c C X (fun _ => 1)‖ ≤
            K * (X : ℝ) ^ d * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ)))
  /-- Every non-gap-2 affine constellation matches the genuine primes to
  `O_A(X^d / (log X)^A)` for every `A > 0`. -/
  affine_constellations_log :
    ∀ (d : ℕ), 1 ≤ d → ∀ (k : ℕ) (S : Fin k → AffineForm d), GapTwoFree S →
      ∀ (c C : ℚ), 0 < c → c < C → ∀ (A : ℝ), 0 < A →
        ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
          ‖weightedConstellationSum S c C X w (fun _ => 1) -
            primeConstellationSum S c C X (fun _ => 1)‖ ≤
            K * ((X : ℝ) ^ d / (Real.log (X : ℝ)) ^ A)
  /-- Every weighted non-gap-2 affine constellation with weight `Gfam d m` matches the genuine
  primes to `O(X^d * exp(-(1/4) * √(log X)))`. -/
  weighted_affine_constellations_exp :
    ∀ (d : ℕ), 1 ≤ d → ∀ (k : ℕ) (S : Fin k → AffineForm d), GapTwoFree S →
      ∀ (c C : ℚ), 0 < c → c < C → ∀ (m : ℕ),
        ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X →
          ‖weightedConstellationSum S c C X w (Gfam d m) -
            primeConstellationSum S c C X (Gfam d m)‖ ≤
            K * (X : ℝ) ^ d * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ)))
  /-- Every weighted non-gap-2 affine constellation with weight `Gfam d m` matches the genuine
  primes to `O_A(X^d / (log X)^A)` for every `A > 0`. -/
  weighted_affine_constellations_log :
    ∀ (d : ℕ), 1 ≤ d → ∀ (k : ℕ) (S : Fin k → AffineForm d), GapTwoFree S →
      ∀ (c C : ℚ), 0 < c → c < C → ∀ (m : ℕ) (A : ℝ), 0 < A →
        ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
          ‖weightedConstellationSum S c C X w (Gfam d m) -
            primeConstellationSum S c C X (Gfam d m)‖ ≤
            K * ((X : ℝ) ^ d / (Real.log (X : ℝ)) ^ A)

/-- **Main Theorem (Simultaneous Twin-Free Euler-Product & Affine-Constellation Model):**
Given any countable sequence `b : ℕ → ℕ → ℂ` of bounded linear tests on `ℕ` and any countable
family `Gfam` of uniformly bounded complex tuple weights on `ℤ^d`, there exists a deterministic
prime weighting `w : ℕ → ℕ` satisfying every property in `TwinFreeModel b Gfam w` simultaneously. -/
theorem exists_twin_free_weighting
    {b : ℕ → ℕ → ℂ} (hb : IsBoundedTestFamily b)
    {Gfam : (d : ℕ) → ℕ → (Fin d → ℤ) → ℂ} (hG : IsBoundedTupleWeightFamily Gfam) :
    ∃ w : ℕ → ℕ, TwinFreeModel b Gfam w := by
  -- Step 1: Select universal initial coins `η_*` valid against ALL block flips `δ`.
  obtain ⟨η, hη⟩ := exists_universal_coins_for_constellations hG
  -- Step 2: Apply online dyadic prefix balancing to `masterTestFamily b` on top of `η_*`.
  let hbM := isBoundedTestFamily_master hb
  let δ := balancingFlips hbM η
  have hδ : ∀ m blk, δ m blk = 1 ∨ δ m blk = -1 := balancingFlips_sign hbM η
  let ε := combinedSign δ η
  have hε : IsSignFn ε := combinedSign_isSignFn hδ η
  let w := twinFreeWeight ε
  have hw_bal : IsCharPowerBalanced w := isCharPowerBalanced_of_master hb η
  refine ⟨w, ?_⟩
  refine
    { zero_of_not_prime := fun n hn => twinFreeWeight_eq_zero_of_not_prime ε hn
      mem_zero_one_two := fun n => twinFreeWeight_mem_zero_one_two hε n
      no_twins := fun n => twinFreeWeight_no_twins hε n
      small_primes := ⟨twinFreeWeight_two ε, twinFreeWeight_three ε,
        twinFreeWeight_five ε, twinFreeWeight_seven ε⟩
      isolated_eq_one := fun p h7 hp hp2 hm2 => twinFreeWeight_isolated ε h7 hp hp2 hm2
      large_twin_sum_two := fun p hp => twinFreeWeight_large_twin_sum hε hp
      not_prime_not_dvd_three_eq_one := fun p h7 hp hp2 h3 =>
        twinFreeWeight_eq_one_of_not_prime_not_dvd_three ε h7 hp hp2 h3
      charPowerBalanced := hw_bal
      logRatio_holomorphic := fun q _ χ => differentiableOn_logRatioSeries hw_bal χ
      eulerProduct_hasProd := fun q _ χ {_s} hs => hasProd_modifiedLFunction hw_bal χ hs
      riemannZeta_hasProd := fun {_s} hs => hasProd_modifiedRiemannZeta hw_bal hs
      zeros_iff := fun q _ χ s => modifiedLFunction_eq_zero_iff w χ s
      meromorphicOrderAt_eq := fun q _ χ {_s} hs => meromorphicOrderAt_modifiedLFunction hw_bal χ hs
      linear_tests := fun j {_ε} hεpos => ?_
      affine_constellations_exp := fun d hd k S hS c C hc hC => ?_
      affine_constellations_log := fun d hd k S hS c C hc hC A hA => ?_
      weighted_affine_constellations_exp := fun d hd k S hS c C hc hC m => ?_
      weighted_affine_constellations_log := fun d hd k S hS c C hc hC m A hA => ?_ }
  · obtain ⟨C, hCpos, hC⟩ := linear_test_rpow_bound hbM η (2 * j) hεpos
    refine ⟨C, hCpos, fun N => ?_⟩
    simpa only [masterTestFamily_even] using hC N
  · obtain ⟨K, hKpos, hK⟩ := hη d hd k S hS c C hc hC 0
    exact ⟨K, hKpos, fun X hX => hK δ hδ X hX⟩
  · obtain ⟨K, hKpos, hK⟩ := hη d hd k S hS c C hc hC 0
    exact constellation_error_of_exp_sqrt_log hKpos (fun X hX => hK δ hδ X hX) hA
  · obtain ⟨K, hKpos, hK⟩ := hη d hd k S hS c C hc hC (m + 1)
    exact ⟨K, hKpos, fun X hX => hK δ hδ X hX⟩
  · obtain ⟨K, hKpos, hK⟩ := hη d hd k S hS c C hc hC (m + 1)
    exact constellation_error_of_exp_sqrt_log hKpos (fun X hX => hK δ hδ X hX) hA

/-- Unweighted specialization: given only a countable bounded linear test family `b`, there exists
a twin-free weighting `w` satisfying `TwinFreeModel b (fun _ _ _ => 1) w`. -/
theorem exists_twin_free_weighting_unweighted
    {b : ℕ → ℕ → ℂ} (hb : IsBoundedTestFamily b) :
    ∃ w : ℕ → ℕ, TwinFreeModel b (fun _ _ _ => 1) w :=
  exists_twin_free_weighting hb (fun _ _ => ⟨1, zero_le_one, fun _ => by simp⟩)

/-- Parameter-free specialization: existence of a universal twin-free prime weighting preserving
all Dirichlet `L`-function zeros/poles in `Re s > 0` and all non-gap-2 affine constellations. -/
theorem exists_twin_free_weighting_core :
    ∃ w : ℕ → ℕ, TwinFreeModel (fun _ _ => 0) (fun _ _ _ => 1) w :=
  exists_twin_free_weighting_unweighted (fun _ => ⟨0, le_rfl, fun _ => by simp⟩)

/-! ### Explicit prime-gap preservation corollary on full intervals `{1, ..., X}` -/

/-- The 1D two-form affine system `(L₀(n) = n, L₁(n) = n + h)` for any shift `h : ℕ`. -/
private def gapSystem (h : ℕ) : Fin 2 → AffineForm 1 :=
  fun i => if i = 0 then ⟨fun _ => 1, 0⟩ else ⟨fun _ => 1, (h : ℤ)⟩

private lemma gapTwoFree_gapSystem {h : ℕ} (h0 : h ≠ 0) (h2 : h ≠ 2) :
    GapTwoFree (gapSystem h) := by
  refine ⟨fun i => ⟨0, by fin_cases i <;> simp [gapSystem]⟩, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨_, hconst⟩ <;> simp [gapSystem] at hconst <;> omega
  · refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨_, hconst⟩ <;> simp [gapSystem] at hconst <;> omega
  · exact absurd rfl hij

/-- On `[1, Y]` with `Y ≥ max h 1`, the affine box `affineBox (gapSystem h) (1/2) 2 Y` matches
the exact dyadic interval `Icc ((Y + 1) / 2) Y`. -/
private lemma gapSystem_box_diff_eq {h Y : ℕ} (hY1 : 1 ≤ Y) (hYh : h ≤ Y) (w : ℕ → ℕ) :
    weightedConstellationSum (gapSystem h) (1 / 2) 2 Y w (fun _ => 1) -
      primeConstellationSum (gapSystem h) (1 / 2) 2 Y (fun _ => 1) =
    (((∑ n ∈ Finset.Icc ((Y + 1) / 2) Y,
        ((w n * w (n + h) : ℝ) - (if n.Prime ∧ (n + h).Prime then (1 : ℝ) else 0))) : ℝ) : ℂ) := by
  unfold weightedConstellationSum primeConstellationSum
  rw [← Finset.sum_sub_distrib, Complex.ofReal_sum]
  refine Finset.sum_bij (fun (n : Fin 1 → ℤ) _ => (n 0).toNat) ?_ ?_ ?_ ?_
  · intro n hn
    have hmem := Finset.mem_filter.mp hn
    have hbox := mem_boxTupleSet_iff.mp hmem.1 0
    have h0 := hmem.2 0
    simp only [gapSystem, ↓reduceIte, AffineForm.eval, Fin.sum_univ_one, one_mul, add_zero] at h0
    have hpos : 0 ≤ n 0 := by omega
    have hto : ((n 0).toNat : ℤ) = n 0 := Int.toNat_of_nonneg hpos
    have hlo : (Y + 1) / 2 ≤ (n 0).toNat := by
      have hq : (1 / 2 : ℚ) * (Y : ℚ) ≤ ((n 0).toNat : ℚ) := by
        have : ((n 0).toNat : ℚ) = (n 0 : ℚ) := by exact_mod_cast hto
        rw [this]; exact h0.1
      have h2n : (Y : ℚ) ≤ 2 * ((n 0).toNat : ℚ) := by linarith
      have h2n_nat : Y ≤ 2 * (n 0).toNat := by exact_mod_cast h2n
      omega
    have hhi : (n 0).toNat ≤ Y := by omega
    exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    have hb1 := mem_boxTupleSet_iff.mp (affineBox_subset_boxTupleSet _ _ _ _ hn₁) 0
    have hb2 := mem_boxTupleSet_iff.mp (affineBox_subset_boxTupleSet _ _ _ _ hn₂) 0
    ext r
    fin_cases r
    change n₁ 0 = n₂ 0
    have h1 : ((n₁ 0).toNat : ℤ) = n₁ 0 := Int.toNat_of_nonneg (by omega)
    have h2 : ((n₂ 0).toNat : ℤ) = n₂ 0 := Int.toNat_of_nonneg (by omega)
    omega
  · intro m hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    let n : Fin 1 → ℤ := fun _ => (m : ℤ)
    refine ⟨n, ?_, by simp [n]⟩
    refine Finset.mem_filter.mpr ⟨mem_boxTupleSet_iff.mpr fun r => ?_, fun i => ?_⟩
    · fin_cases r
      have hm1 : 1 ≤ m := by omega
      dsimp only [n]
      exact ⟨by exact_mod_cast hm1, by exact_mod_cast hhi⟩
    · have h2m : Y ≤ 2 * m := by omega
      have h2m_q : (1 / 2 : ℚ) * (Y : ℚ) ≤ (m : ℚ) := by
        have : (Y : ℚ) ≤ 2 * (m : ℚ) := by exact_mod_cast h2m
        linarith
      have hm_le : (m : ℚ) ≤ 2 * (Y : ℚ) := by
        have : (m : ℚ) ≤ (Y : ℚ) := by exact_mod_cast hhi
        linarith
      have hmh_le : ((m + h : ℕ) : ℚ) ≤ 2 * (Y : ℚ) := by
        have : m + h ≤ 2 * Y := by omega
        exact_mod_cast this
      fin_cases i
      · have heval : (gapSystem h 0).eval n = (m : ℤ) := by
          simp [gapSystem, AffineForm.eval, n]
        change (1 / 2 : ℚ) * (Y : ℚ) ≤ (((gapSystem h 0).eval n) : ℚ) ∧
          (((gapSystem h 0).eval n) : ℚ) ≤ 2 * (Y : ℚ)
        rw [heval, Int.cast_natCast]
        exact ⟨h2m_q, hm_le⟩
      · have heval : (gapSystem h 1).eval n = ((m + h : ℕ) : ℤ) := by
          simp [gapSystem, AffineForm.eval, n]
        change (1 / 2 : ℚ) * (Y : ℚ) ≤ (((gapSystem h 1).eval n) : ℚ) ∧
          (((gapSystem h 1).eval n) : ℚ) ≤ 2 * (Y : ℚ)
        rw [heval]
        have hcast : ((((m + h : ℕ) : ℤ)) : ℚ) = ((m + h : ℕ) : ℚ) := by push_cast; rfl
        rw [hcast]
        refine ⟨?_, hmh_le⟩
        have : (m : ℚ) ≤ ((m + h : ℕ) : ℚ) := by exact_mod_cast Nat.le_add_right m h
        linarith
  · intro n hn
    have hb := mem_boxTupleSet_iff.mp (affineBox_subset_boxTupleSet _ _ _ _ hn) 0
    have hto : ((n 0).toNat : ℤ) = n 0 := Int.toNat_of_nonneg (by omega)
    have hto_h : (n 0 + (h : ℤ)).toNat = (n 0).toNat + h := by omega
    have he0 : (gapSystem h 0).eval n = n 0 := by simp [gapSystem, AffineForm.eval]
    have he1 : (gapSystem h 1).eval n = n 0 + (h : ℤ) := by simp [gapSystem, AffineForm.eval]
    rw [one_mul, one_mul, Fin.prod_univ_two, Fin.prod_univ_two, he0, he1, hto_h]
    push_cast
    by_cases hp1 : (n 0).toNat.Prime <;> by_cases hp2 : ((n 0).toNat + h).Prime <;>
      simp [hp1, hp2]

/-- **Full-interval prime-gap preservation corollary:**
For any `TwinFreeModel b Gfam w`, any non-twin positive integer gap `h ≠ 0, 2` (for example,
cousin primes `h = 4`, sexy primes `h = 6`, or any even gap `2m ≥ 4`), and any `A > 0`, the
weighted prime-pair count over the full interval `{1, ..., X}` matches the genuine prime-pair
count to `O_{h, A}(X / (log X)^A)`. -/
theorem prime_gap_preservation_full
    {b : ℕ → ℕ → ℂ} {Gfam : (d : ℕ) → ℕ → (Fin d → ℤ) → ℂ} {w : ℕ → ℕ}
    (hw : TwinFreeModel b Gfam w) {h : ℕ} (h0 : h ≠ 0) (h2 : h ≠ 2)
    {A : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
      |(∑ n ∈ Finset.Icc 1 X, (w n * w (n + h) : ℝ)) -
        (∑ n ∈ Finset.Icc 1 X, if n.Prime ∧ (n + h).Prime then (1 : ℝ) else 0)| ≤
        K * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
  obtain ⟨K₁, hK₁_pos, hK₁⟩ :=
    hw.affine_constellations_log 1 le_rfl 2 (gapSystem h) (gapTwoFree_gapSystem h0 h2)
      (1 / 2) 2 (by norm_num) (by norm_num) A hA
  let err : ℕ → ℝ := fun Y =>
    ∑ n ∈ Finset.Icc 1 Y,
      ((w n * w (n + h) : ℝ) - (if n.Prime ∧ (n + h).Prime then (1 : ℝ) else 0))
  have hterm_le_four : ∀ n : ℕ,
      |(w n * w (n + h) : ℝ) - (if n.Prime ∧ (n + h).Prime then (1 : ℝ) else 0)| ≤ 4 := by
    intro n
    have hw1 : (w n : ℝ) ≤ 2 := by
      rcases hw.mem_zero_one_two n with h' | h' | h' <;> simp [h']
    have hw2 : (w (n + h) : ℝ) ≤ 2 := by
      rcases hw.mem_zero_one_two (n + h) with h' | h' | h' <;> simp [h']
    have hprod_nonneg : 0 ≤ (w n * w (n + h) : ℝ) := by positivity
    have hprod_le : (w n * w (n + h) : ℝ) ≤ 4 := by nlinarith
    split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have herr_triv : ∀ Y : ℕ, |err Y| ≤ 4 * (Y : ℝ) := by
    intro Y
    calc |err Y|
        ≤ ∑ n ∈ Finset.Icc 1 Y,
            |(w n * w (n + h) : ℝ) - (if n.Prime ∧ (n + h).Prime then (1 : ℝ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 Y, (4 : ℝ) := Finset.sum_le_sum fun n _ => hterm_le_four n
      _ = ((Finset.Icc 1 Y).card : ℝ) * 4 := by simp
      _ = 4 * (Y : ℝ) := by rw [Nat.card_Icc]; simp; ring
  -- Dyadic strong-induction bound: for any `M ≥ max h 2` and any `Y : ℕ`,
  -- `|err Y| ≤ 4 * M + 2 * K₁ * Y / (log M)^A`.
  have hdyadic : ∀ (M : ℕ), max h 2 ≤ M → ∀ Y : ℕ,
      |err Y| ≤ 4 * (M : ℝ) + 2 * K₁ * ((Y : ℝ) / (Real.log (M : ℝ)) ^ A) := by
    intro M hM
    have hM2 : 2 ≤ M := (le_max_right h 2).trans hM
    have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    intro Y
    induction Y using Nat.strong_induction_on with
    | h Y ih =>
      by_cases hYM : Y ≤ M
      · have h1 : 4 * (Y : ℝ) ≤ 4 * (M : ℝ) := by
          have : (Y : ℝ) ≤ (M : ℝ) := by exact_mod_cast hYM
          linarith
        have h2 : 0 ≤ 2 * K₁ * ((Y : ℝ) / (Real.log (M : ℝ)) ^ A) := by positivity
        linarith [herr_triv Y]
      · have hY_gt_M : M < Y := by omega
        have hY1 : 1 ≤ Y := by omega
        have hY2 : 2 ≤ Y := by omega
        have hYh : h ≤ Y := (le_max_left h 2).trans (hM.trans (le_of_lt hY_gt_M))
        let Y' := (Y - 1) / 2
        have hY'_lt : Y' < Y := by dsimp [Y']; omega
        have hsplit_set : Finset.Icc 1 Y = Finset.Icc 1 Y' ∪ Finset.Icc ((Y + 1) / 2) Y := by
          ext n
          simp only [Finset.mem_Icc, Finset.mem_union]
          dsimp [Y']
          omega
        have hdisj : Disjoint (Finset.Icc 1 Y') (Finset.Icc ((Y + 1) / 2) Y) := by
          rw [Finset.disjoint_left]
          intro n h1 h2
          simp only [Finset.mem_Icc] at h1 h2
          dsimp [Y'] at h1
          omega
        have herr_split : err Y = err Y' +
            ∑ n ∈ Finset.Icc ((Y + 1) / 2) Y,
              ((w n * w (n + h) : ℝ) - (if n.Prime ∧ (n + h).Prime then (1 : ℝ) else 0)) := by
          dsimp only [err]
          rw [hsplit_set, Finset.sum_union hdisj]
        have hupper : |∑ n ∈ Finset.Icc ((Y + 1) / 2) Y,
              ((w n * w (n + h) : ℝ) - (if n.Prime ∧ (n + h).Prime then (1 : ℝ) else 0))| ≤
            K₁ * ((Y : ℝ) / (Real.log (M : ℝ)) ^ A) := by
          have heq := gapSystem_box_diff_eq hY1 hYh w
          have hnorm : ‖weightedConstellationSum (gapSystem h) (1 / 2) 2 Y w (fun _ => 1) -
              primeConstellationSum (gapSystem h) (1 / 2) 2 Y (fun _ => 1)‖ =
              |∑ n ∈ Finset.Icc ((Y + 1) / 2) Y,
                ((w n * w (n + h) : ℝ) - (if n.Prime ∧ (n + h).Prime then (1 : ℝ) else 0))| := by
            rw [heq, Complex.norm_real, Real.norm_eq_abs]
          have hbox := hK₁ Y hY2
          rw [hnorm, pow_one] at hbox
          have hlog_mono : (Real.log (M : ℝ)) ^ A ≤ (Real.log (Y : ℝ)) ^ A :=
            Real.rpow_le_rpow hlogM_pos.le
              (Real.log_le_log (by positivity) (by exact_mod_cast hY_gt_M.le)) hA.le
          exact hbox.trans (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Nat.cast_nonneg Y) (Real.rpow_pos_of_pos hlogM_pos A) hlog_mono)
            hK₁_pos.le)
        have hY'_bd : 2 * (Y' : ℝ) + (Y : ℝ) ≤ 2 * (Y : ℝ) := by
          have : 2 * Y' + Y ≤ 2 * Y := by dsimp [Y']; omega
          exact_mod_cast this
        have hih := ih Y' hY'_lt
        have htri : |err Y| ≤ |err Y'| +
            |∑ n ∈ Finset.Icc ((Y + 1) / 2) Y,
              ((w n * w (n + h) : ℝ) - (if n.Prime ∧ (n + h).Prime then (1 : ℝ) else 0))| := by
          rw [herr_split]; exact abs_add_le _ _
        have hcomb : 2 * K₁ * ((Y' : ℝ) / (Real.log (M : ℝ)) ^ A) +
            K₁ * ((Y : ℝ) / (Real.log (M : ℝ)) ^ A) ≤
            2 * K₁ * ((Y : ℝ) / (Real.log (M : ℝ)) ^ A) := by
          have hfac : 2 * K₁ * ((Y' : ℝ) / (Real.log (M : ℝ)) ^ A) +
              K₁ * ((Y : ℝ) / (Real.log (M : ℝ)) ^ A) =
              K₁ * ((2 * (Y' : ℝ) + (Y : ℝ)) / (Real.log (M : ℝ)) ^ A) := by ring
          rw [hfac]
          have hdiv := div_le_div_of_nonneg_right hY'_bd (Real.rpow_nonneg hlogM_pos.le A)
          have hmul := mul_le_mul_of_nonneg_left hdiv hK₁_pos.le
          have hmul_eq : K₁ * (2 * (Y : ℝ) / (Real.log (M : ℝ)) ^ A) =
              2 * K₁ * ((Y : ℝ) / (Real.log (M : ℝ)) ^ A) := by ring
          linarith
        linarith
  -- Choose cutoff `X₀` so that for all `X ≥ X₀`, `X / (log X)^A ≥ max (max h 2 + 1) (√X + 1)`.
  -- Since `log X ≤ (4 * A) * X^(1/(4*A))` -> even simpler: `(log X)^A ≤ (4 * A)^A * X^(1/4)`!
  -- Wait: for `u = log X > 0`: `log u ≤ u`? Use `exp(-(1/4) * √(log X))` or `log X ≤ (4 * A) * X^(1/(4*A))`!
  -- Specifically: `Real.log (X^(1/(4*A))) ≤ X^(1/(4*A))` gives `log X ≤ (4 * A) * X^(1/(4*A))`,
  -- so `(log X)^A ≤ (4 * A)^A * X^(1/4)`!
  let C_log : ℝ := (4 * A) ^ A
  have hC_log_pos : 0 < C_log := by dsimp [C_log]; positivity
  let Bmax : ℝ := max (max (h : ℝ) 2 + 2) (2 * C_log)
  let X₀ : ℕ := max 16 (Nat.ceil (Bmax ^ 4) + 2)
  have hlarge : ∀ X : ℕ, X₀ ≤ X →
      |err X| ≤ (4 + 2 * K₁ * (2 : ℝ) ^ A) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
    intro X hX
    have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hlog_pow_le : (Real.log (X : ℝ)) ^ A ≤ C_log * (X : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Real.log ((X : ℝ) ^ (1 / (4 * A))) ≤ (X : ℝ) ^ (1 / (4 * A)) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hXpos (1 / (4 * A)))]
      rw [Real.log_rpow hXpos] at h1
      have h2 : Real.log (X : ℝ) ≤ (4 * A) * (X : ℝ) ^ (1 / (4 * A)) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * A)
        have hcancel : (4 * A) * (1 / (4 * A) * Real.log (X : ℝ)) = Real.log (X : ℝ) := by
          field_simp [hA.ne']
        linarith
      have h3 := Real.rpow_le_rpow hlogX_pos.le h2 hA.le
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hXpos.le] at h3
      have hexp : 1 / (4 * A) * A = 1 / 4 := by field_simp [hA.ne']
      rwa [hexp] at h3
    have hX_quarter : Bmax ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Bmax ^ 4 ≤ (X : ℝ) := by
        have hle : (Nat.ceil (Bmax ^ 4) + 2 : ℕ) ≤ X :=
          (le_max_right _ _).trans hX
        have hle_r : (Nat.ceil (Bmax ^ 4) : ℝ) ≤ (X : ℝ) := by
          have : Nat.ceil (Bmax ^ 4) ≤ X := by omega
          exact_mod_cast this
        exact (Nat.le_ceil _).trans hle_r
      have hnonneg : 0 ≤ Bmax := le_trans (by positivity) (le_max_right _ _)
      have h2 := Real.rpow_le_rpow (pow_nonneg hnonneg 4) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg] at h2
      norm_num at h2
      exact h2
    have hratio_ge : (X : ℝ) ^ (1 / 2 : ℝ) + 1 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have hC2 : 2 * C_log ≤ (X : ℝ) ^ (1 / 4 : ℝ) := (le_max_right _ _).trans hX_quarter
      have hX_half_ge : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      have h1 : 2 * (X : ℝ) ^ (1 / 2 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogX_pos A)]
        calc 2 * (X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ A
            ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) * (C_log * (X : ℝ) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_pow_le (by positivity)
          _ = (2 * C_log) * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_right hC2 (by positivity)
          _ = (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ ((1 / 2 : ℝ) + 1 / 4) := by
              rw [← Real.rpow_add hXpos]
          _ = (X : ℝ) ^ ((1 / 4 : ℝ) + ((1 / 2 : ℝ) + 1 / 4)) := (Real.rpow_add hXpos _ _).symm
          _ = (X : ℝ) := by norm_num
      linarith
    let M : ℕ := Nat.floor ((X : ℝ) / (Real.log (X : ℝ)) ^ A)
    have hM_le : (M : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
      Nat.floor_le (by positivity)
    have hM_ge_sqrt : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((X : ℝ) / (Real.log (X : ℝ)) ^ A)
      dsimp only [M]; linarith
    have hM_ge_max : max h 2 ≤ M := by
      have h1 : max (h : ℝ) 2 + 2 ≤ (X : ℝ) ^ (1 / 4 : ℝ) := (le_max_left _ _).trans hX_quarter
      have h2 : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      have h3 : ((max h 2 : ℕ) : ℝ) ≤ (M : ℝ) := by
        have hcast : ((max h 2 : ℕ) : ℝ) = max (h : ℝ) 2 := by push_cast; rfl
        rw [hcast]; linarith
      exact_mod_cast h3
    have hlogM_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (M : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hM_ge_sqrt
      rwa [Real.log_rpow hXpos] at h1
    have hlogM_pow : ((Real.log (M : ℝ)) ^ A)⁻¹ ≤ (2 : ℝ) ^ A / (Real.log (X : ℝ)) ^ A := by
      have h1 : ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ A ≤ (Real.log (M : ℝ)) ^ A :=
        Real.rpow_le_rpow (by positivity) hlogM_ge hA.le
      rw [Real.mul_rpow (by norm_num) hlogX_pos.le] at h1
      have hinv := inv_anti₀ (by positivity : 0 < (1 / 2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ A) h1
      refine hinv.trans_eq ?_
      rw [mul_inv, one_div, Real.inv_rpow (by norm_num), inv_inv, div_eq_mul_inv]
    have hbd := hdyadic M hM_ge_max X
    calc |err X|
        ≤ 4 * (M : ℝ) + 2 * K₁ * ((X : ℝ) / (Real.log (M : ℝ)) ^ A) := hbd
      _ ≤ 4 * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) +
            2 * K₁ * ((X : ℝ) * ((2 : ℝ) ^ A / (Real.log (X : ℝ)) ^ A)) := by
          apply add_le_add (by linarith)
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlogM_pow (Nat.cast_nonneg X)) (by positivity)
      _ = (4 + 2 * K₁ * (2 : ℝ) ^ A) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) := by ring
  -- Absorb finitely many small `2 ≤ X < X₀` into `K`.
  let K : ℝ := max (4 + 2 * K₁ * (2 : ℝ) ^ A) (4 * (Real.log (X₀ : ℝ)) ^ A)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K, hK_pos, fun X hX2 => ?_⟩
  have heq_err : (∑ n ∈ Finset.Icc 1 X, (w n * w (n + h) : ℝ)) -
      (∑ n ∈ Finset.Icc 1 X, if n.Prime ∧ (n + h).Prime then (1 : ℝ) else 0) = err X := by
    dsimp only [err]
    rw [Finset.sum_sub_distrib]
  rw [heq_err]
  by_cases hX : X₀ ≤ X
  · exact (hlarge X hX).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hXlt : X ≤ X₀ := by omega
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hlog_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X₀ : ℝ)) ^ A :=
      Real.rpow_le_rpow hlogX_pos.le
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) (by exact_mod_cast hXlt)) hA.le
    calc |err X|
        ≤ 4 * (X : ℝ) := herr_triv X
      _ = 4 * (Real.log (X : ℝ)) ^ A * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
          have hne : (Real.log (X : ℝ)) ^ A ≠ 0 := (Real.rpow_pos_of_pos hlogX_pos A).ne'
          field_simp [hne]
      _ ≤ 4 * (Real.log (X₀ : ℝ)) ^ A * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ K * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end TwinFreeLFunctions
