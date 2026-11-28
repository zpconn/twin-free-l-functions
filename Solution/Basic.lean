import TwinFreeLFunctions

/-!
# Satisfying the Formal Challenge

This module proves the exact theorems stated in `Challenge/Basic.lean` using the zero-axiom
development in `TwinFreeLFunctions`, with no `sorry` and only Lean's three standard foundational
axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace TwinFreeLFunctions.Challenge

open Complex Filter Topology

theorem exists_twin_free_weighting
    {b : ℕ → ℕ → ℂ} (hb : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖b j n‖ ≤ B)
    {Gfam : (d : ℕ) → ℕ → (Fin d → ℤ) → ℂ}
    (hG : ∀ (d m : ℕ), ∃ B : ℝ, 0 ≤ B ∧ ∀ n : Fin d → ℤ, ‖Gfam d m n‖ ≤ B) :
    ∃ (w : ℕ → ℕ) (H : (q : ℕ) → [NeZero q] → DirichletCharacter ℂ q → ℂ → ℂ),
      -- (1) Twin-free support on genuine primes & exact local structure
      (∀ n : ℕ, ¬ n.Prime → w n = 0) ∧
      (∀ n : ℕ, w n = 0 ∨ w n = 1 ∨ w n = 2) ∧
      (∀ n : ℕ, w n * w (n + 2) = 0) ∧
      (w 2 = 1 ∧ w 3 = 1 ∧ w 5 = 0 ∧ w 7 = 1) ∧
      (∀ p : ℕ, 7 < p → p.Prime → ¬ (p + 2).Prime → ¬ (p - 2).Prime → w p = 1) ∧
      (∀ p : ℕ, 7 < p → p.Prime → (p + 2).Prime → w p + w (p + 2) = 2) ∧
      (∀ p : ℕ, 7 < p → p.Prime → ¬ (p + 2).Prime → ¬ (3 ∣ p + 2) → w p = 1) ∧
      -- (2) Exact preservation of all Dirichlet L-function zeros and poles in Re s > 0
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        DifferentiableOn ℂ (H q χ) {s : ℂ | 0 < s.re}) ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}, 1 < s.re →
        HasProd
          (fun p : Nat.Primes => (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))⁻¹ ^ w p)
          (DirichletCharacter.LFunction χ s * Complex.exp (H q χ s))) ∧
      (∀ {s : ℂ}, 1 < s.re →
        HasProd
          (fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ ^ w p)
          (riemannZeta s * Complex.exp (H 1 (1 : DirichletCharacter ℂ 1) s))) ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        DirichletCharacter.LFunction χ s * Complex.exp (H q χ s) = 0 ↔
          DirichletCharacter.LFunction χ s = 0) ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}, 0 < s.re →
        meromorphicOrderAt
          (fun z => DirichletCharacter.LFunction χ z * Complex.exp (H q χ z)) s =
          meromorphicOrderAt (DirichletCharacter.LFunction χ) s) ∧
      -- (3) Arbitrary countable linear prime tests to O((N + 1)^ε)
      (∀ (j : ℕ) {ε : ℝ}, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
          ‖∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, ((w p : ℂ) - 1) * b j p‖ ≤
            C * ((N + 1 : ℝ) ^ ε)) ∧
      -- (4a) Unweighted non-gap-2 affine prime constellations (exp(-1/4 √log X) and log^(-A))
      (∀ (d : ℕ), 1 ≤ d → ∀ (k : ℕ) (coeff : Fin k → Fin d → ℤ) (const : Fin k → ℤ),
        (∀ i : Fin k, ∃ r : Fin d, coeff i r ≠ 0) →
        (∀ i j : Fin k, i ≠ j →
          ¬ (coeff i = coeff j ∧ const i - const j = 0) ∧
          ¬ (coeff i = coeff j ∧ const i - const j = 2) ∧
          ¬ (coeff i = coeff j ∧ const i - const j = -2)) →
        ∀ (c C : ℚ), 0 < c → c < C →
          (∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X →
            ‖(∑ n ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc (1 : ℤ) (X : ℤ))).filter
                  (fun n => ∀ i : Fin k,
                    c * (X : ℚ) ≤ (((∑ r : Fin d, coeff i r * n r) + const i) : ℚ) ∧
                    (((∑ r : Fin d, coeff i r * n r) + const i) : ℚ) ≤ C * (X : ℚ)),
                ∏ i : Fin k, (w ((∑ r : Fin d, coeff i r * n r) + const i).toNat : ℂ)) -
              (∑ n ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc (1 : ℤ) (X : ℤ))).filter
                  (fun n => ∀ i : Fin k,
                    c * (X : ℚ) ≤ (((∑ r : Fin d, coeff i r * n r) + const i) : ℚ) ∧
                    (((∑ r : Fin d, coeff i r * n r) + const i) : ℚ) ≤ C * (X : ℚ)),
                ∏ i : Fin k,
                  (if ((∑ r : Fin d, coeff i r * n r) + const i).toNat.Prime
                    then (1 : ℂ) else 0))‖ ≤
              K * (X : ℝ) ^ d * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ)))) ∧
          (∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
            ‖(∑ n ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc (1 : ℤ) (X : ℤ))).filter
                  (fun n => ∀ i : Fin k,
                    c * (X : ℚ) ≤ (((∑ r : Fin d, coeff i r * n r) + const i) : ℚ) ∧
                    (((∑ r : Fin d, coeff i r * n r) + const i) : ℚ) ≤ C * (X : ℚ)),
                ∏ i : Fin k, (w ((∑ r : Fin d, coeff i r * n r) + const i).toNat : ℂ)) -
              (∑ n ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc (1 : ℤ) (X : ℤ))).filter
                  (fun n => ∀ i : Fin k,
                    c * (X : ℚ) ≤ (((∑ r : Fin d, coeff i r * n r) + const i) : ℚ) ∧
                    (((∑ r : Fin d, coeff i r * n r) + const i) : ℚ) ≤ C * (X : ℚ)),
                ∏ i : Fin k,
                  (if ((∑ r : Fin d, coeff i r * n r) + const i).toNat.Prime
                    then (1 : ℂ) else 0))‖ ≤
              K * ((X : ℝ) ^ d / (Real.log (X : ℝ)) ^ A))) ∧
      -- (4b) Weighted non-gap-2 affine prime constellations with weights `Gfam d m`
      (∀ (d : ℕ), 1 ≤ d → ∀ (k : ℕ) (coeff : Fin k → Fin d → ℤ) (const : Fin k → ℤ),
        (∀ i : Fin k, ∃ r : Fin d, coeff i r ≠ 0) →
        (∀ i j : Fin k, i ≠ j →
          ¬ (coeff i = coeff j ∧ const i - const j = 0) ∧
          ¬ (coeff i = coeff j ∧ const i - const j = 2) ∧
          ¬ (coeff i = coeff j ∧ const i - const j = -2)) →
        ∀ (c C : ℚ), 0 < c → c < C → ∀ (m : ℕ),
          (∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X →
            ‖(∑ n ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc (1 : ℤ) (X : ℤ))).filter
                  (fun n => ∀ i : Fin k,
                    c * (X : ℚ) ≤ (((∑ r : Fin d, coeff i r * n r) + const i) : ℚ) ∧
                    (((∑ r : Fin d, coeff i r * n r) + const i) : ℚ) ≤ C * (X : ℚ)),
                Gfam d m n *
                  ∏ i : Fin k, (w ((∑ r : Fin d, coeff i r * n r) + const i).toNat : ℂ)) -
              (∑ n ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc (1 : ℤ) (X : ℤ))).filter
                  (fun n => ∀ i : Fin k,
                    c * (X : ℚ) ≤ (((∑ r : Fin d, coeff i r * n r) + const i) : ℚ) ∧
                    (((∑ r : Fin d, coeff i r * n r) + const i) : ℚ) ≤ C * (X : ℚ)),
                Gfam d m n *
                  ∏ i : Fin k,
                    (if ((∑ r : Fin d, coeff i r * n r) + const i).toNat.Prime
                      then (1 : ℂ) else 0))‖ ≤
              K * (X : ℝ) ^ d * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ)))) ∧
          (∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
            ‖(∑ n ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc (1 : ℤ) (X : ℤ))).filter
                  (fun n => ∀ i : Fin k,
                    c * (X : ℚ) ≤ (((∑ r : Fin d, coeff i r * n r) + const i) : ℚ) ∧
                    (((∑ r : Fin d, coeff i r * n r) + const i) : ℚ) ≤ C * (X : ℚ)),
                Gfam d m n *
                  ∏ i : Fin k, (w ((∑ r : Fin d, coeff i r * n r) + const i).toNat : ℂ)) -
              (∑ n ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc (1 : ℤ) (X : ℤ))).filter
                  (fun n => ∀ i : Fin k,
                    c * (X : ℚ) ≤ (((∑ r : Fin d, coeff i r * n r) + const i) : ℚ) ∧
                    (((∑ r : Fin d, coeff i r * n r) + const i) : ℚ) ≤ C * (X : ℚ)),
                Gfam d m n *
                  ∏ i : Fin k,
                    (if ((∑ r : Fin d, coeff i r * n r) + const i).toNat.Prime
                      then (1 : ℂ) else 0))‖ ≤
              K * ((X : ℝ) ^ d / (Real.log (X : ℝ)) ^ A))) ∧
      -- (5) Full-interval prime-gap preservation corollary (Corollary 1.2)
      (∀ (h : ℕ), h ≠ 0 → h ≠ 2 → ∀ {A : ℝ}, 0 < A →
        ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
          |(∑ n ∈ Finset.Icc 1 X, (w n * w (n + h) : ℝ)) -
            (∑ n ∈ Finset.Icc 1 X, if n.Prime ∧ (n + h).Prime then (1 : ℝ) else 0)| ≤
            K * ((X : ℝ) / (Real.log (X : ℝ)) ^ A)) ∧
      -- (6) Boundary properties: non-triviality of H_χ (Prop. 5.1) & Fermat decoupling (Prop. 5.2(c))
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        Tendsto (fun σ : ℝ => (5 : ℂ) ^ (σ : ℂ) * H q χ (σ : ℂ)) atTop (𝓝 (-χ 5))) ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ¬ (5 ∣ q) →
        ∀ᶠ σ : ℝ in atTop,
          H q χ (σ : ℂ) ≠ 0 ∧
          Complex.exp (H q χ (σ : ℂ)) ≠ 1 ∧
          DirichletCharacter.LFunction χ (σ : ℂ) * Complex.exp (H q χ (σ : ℂ)) ≠
            DirichletCharacter.LFunction χ (σ : ℂ)) ∧
      (∀ p : ℕ, 3 ≤ p → p.Prime → (p + 2).Prime →
        Nat.gcd (p + 2) (2 ^ (p + 1) - 1) = p + 2 ∧
        (3 < p → Nat.gcd p (2 ^ (p + 1) - 1) = 1) ∧
        ∃ q : ℕ, (q = p ∨ q = p + 2) ∧ q.Prime ∧ q ∣ 2 ^ (q - 1) - 1 ∧ w q = 0) := by
  obtain ⟨w, hw⟩ := TwinFreeLFunctions.exists_twin_free_weighting hb hG
  refine ⟨w, fun _ _ χ => logRatioSeries w χ,
    hw.zero_of_not_prime,
    hw.mem_zero_one_two,
    hw.no_twins,
    hw.small_primes,
    hw.isolated_eq_one,
    fun p h7 hp hp2 => hw.large_twin_sum_two p ⟨h7, hp, hp2⟩,
    hw.not_prime_not_dvd_three_eq_one,
    fun q _ χ => hw.logRatio_holomorphic q χ,
    fun q _ χ {_s} hs => hw.eulerProduct_hasProd q χ hs,
    fun {_s} hs => hw.riemannZeta_hasProd hs,
    fun q _ χ s => hw.zeros_iff q χ s,
    fun q _ χ {_s} hs => hw.meromorphicOrderAt_eq q χ hs,
    fun j {_ε} hε => hw.linear_tests j hε,
    ?_, ?_,
    fun h h0 h2 {_A} hA => prime_gap_preservation_full hw h0 h2 hA,
    fun q _ χ => tendsto_five_cpow_mul_logRatioSeries hw.charPowerBalanced
      hw.small_primes.1 hw.small_primes.2.1 hw.small_primes.2.2.1 χ,
    fun q _ χ h5q => twinFreeModel_logRatio_nontrivial hw χ h5q,
    fun p hp3 hp hp2 => by
      simpa [fermatGcdPlus, fermatGcdMinus] using twinFreeModel_decouples_fermatGcd hw hp3 hp hp2⟩
  · intro d hd k coeff const hnc hdiff c C hc hC
    let S : Fin k → AffineForm d := fun i => ⟨coeff i, const i⟩
    have hS : GapTwoFree S := ⟨hnc, hdiff⟩
    refine ⟨?_, fun A hA => ?_⟩
    · simpa [S, weightedConstellationSum, primeConstellationSum, affineBox, boxTupleSet,
        AffineForm.eval] using hw.affine_constellations_exp d hd k S hS c C hc hC
    · simpa [S, weightedConstellationSum, primeConstellationSum, affineBox, boxTupleSet,
        AffineForm.eval] using hw.affine_constellations_log d hd k S hS c C hc hC A hA
  · intro d hd k coeff const hnc hdiff c C hc hC m
    let S : Fin k → AffineForm d := fun i => ⟨coeff i, const i⟩
    have hS : GapTwoFree S := ⟨hnc, hdiff⟩
    refine ⟨?_, fun A hA => ?_⟩
    · simpa [S, weightedConstellationSum, primeConstellationSum, affineBox, boxTupleSet,
        AffineForm.eval] using hw.weighted_affine_constellations_exp d hd k S hS c C hc hC m
    · simpa [S, weightedConstellationSum, primeConstellationSum, affineBox, boxTupleSet,
        AffineForm.eval] using hw.weighted_affine_constellations_log d hd k S hS c C hc hC m A hA

theorem fermat_gcd_reflection_laws :
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 2 ^ (q - 1) - 1) ∧
    (∀ n : ℕ, 1 ≤ n → (n + 2).Prime → Nat.gcd (n + 2) (2 ^ (n + 1) - 1) = n + 2) ∧
    (∀ p : ℕ, 5 < p → (p - 2).Prime → Nat.gcd (p - 2) (2 ^ (p - 1) - 1) = 1) ∧
    (∀ q n c : ℕ, q.Prime → q ≠ 2 → 1 ≤ c → n + 2 = q * c →
      (q ∣ 2 ^ (n + 1) - 1 ↔ orderOf (2 : ZMod q) ∣ c - 1)) ∧
    (∀ q n c : ℕ, q.Prime → q ≠ 2 → 2 ≤ n → n - 2 = q * c →
      (q ∣ 2 ^ (n - 1) - 1 ↔ orderOf (2 : ZMod q) ∣ c + 1)) :=
  ⟨fun _ hq hq2 => odd_prime_dvd_two_pow_pred_sub_one hq hq2,
   fun _ hn hp2 => fermatGcdPlus_eq_self_of_prime hn hp2,
   fun _ hp5 hm2 => fermatGcdMinus_eq_one_of_prime_gt_five hp5 hm2,
   fun _ _ _ hq hq2 hc hfac => odd_prime_dvd_two_pow_succ_sub_one_iff hq hq2 hc hfac,
   fun _ _ _ hq hq2 hn hfac => odd_prime_dvd_two_pow_pred_sub_one_iff hq hq2 hn hfac⟩

end TwinFreeLFunctions.Challenge
