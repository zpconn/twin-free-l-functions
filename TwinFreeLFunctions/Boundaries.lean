import TwinFreeLFunctions.Main
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Boundaries of the Twin-Free Prime Weighting Construction

This file formalizes two complementary boundary results illustrating precisely what arithmetic
structure separates the twin-free prime weighting `w` of `exists_twin_free_weighting` from the
genuine prime indicator `1_ℙ`:

1. **Non-triviality of the holomorphic factor `exp(H_χ)` (Proposition 5.1):**
   For any `TwinFreeModel b Gfam w` and any Dirichlet character `χ` modulo `q` with `¬ (5 ∣ q)`
   (in particular for the Riemann zeta function, `q = 1`),
   `lim_{σ → +∞} 5^σ * H_χ(σ) = -χ(5) ≠ 0`.
   Consequently, `H_χ` is not identically zero on `{s : ℂ | 0 < s.re}`, `exp(H_χ)` is not
   identically `1`, and `modifiedLFunction w χ σ ≠ DirichletCharacter.LFunction χ σ` for all
   sufficiently large real `σ > 1`.

2. **Fermat congruences and reflected base-2 exponential gcds (Proposition 5.2):**
   Setting `fermatGcdPlus n = gcd(n + 2, 2^(n + 1) - 1)` and
   `fermatGcdMinus n = gcd(n - 2, 2^(n - 1) - 1)`:
   - Every odd prime `q` satisfies `q ∣ 2^(q - 1) - 1`, so `fermatGcdPlus p = p + 2` on every
     twin start `p ≥ 3`, while `fermatGcdMinus p = 1` whenever `p > 5` and `p - 2` is prime.
   - For any odd prime `q` dividing `n + 2 = q * c` (resp. `n - 2 = q * c`), we have the exact
     order equivalences `q ∣ 2^(n + 1) - 1 ↔ orderOf (2 : ZMod q) ∣ c - 1` and
     `q ∣ 2^(n - 1) - 1 ↔ orderOf (2 : ZMod q) ∣ c + 1`.
   - On every twin prime pair `(p, p + 2)` (`p ≥ 3`), `fermatGcdPlus p = p + 2` holds
     unconditionally while `w(p) * w(p + 2) = 0`, showing how prime reweighting decouples the
     prime support indicator from Fermat's congruence.
-/

namespace TwinFreeLFunctions

open Complex Filter Topology

/-! ### Part 1: Leading asymptotic and non-triviality of `H_χ` and `exp(H_χ)` -/

/-- Quadratic remainder bound for `log(1 - z) + z` when `‖z‖ ≤ 1 / 2`. -/
private lemma norm_log_one_sub_add_self_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 - z) + z‖ ≤ 2 * ‖z‖ ^ 2 := by
  have hz_lt1 : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have hsum : HasSum (fun m : ℕ => z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) (-Complex.log (1 - z)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Complex.hasSum_taylorSeries_neg_log' hz_lt1
  have hsplit : -Complex.log (1 - z) = z + ∑' m : ℕ, z ^ (m + 2) / ((m + 2 : ℕ) : ℂ) := by
    rw [← hsum.tsum_eq, hsum.summable.tsum_eq_zero_add]
    simp only [zero_add, pow_one, Nat.cast_one, div_one]
  have heq : Complex.log (1 - z) + z = -(∑' m : ℕ, z ^ (m + 2) / ((m + 2 : ℕ) : ℂ)) := by
    linear_combination -hsplit
  rw [heq, norm_neg]
  have hdom : Summable (fun m : ℕ => ‖z‖ ^ (m + 2)) := by
    have h := (summable_geometric_of_lt_one (norm_nonneg z) hz_lt1).mul_left (‖z‖ ^ 2)
    exact h.congr fun m => by rw [pow_add, mul_comm]
  have hnorm_sum : Summable (fun m : ℕ => ‖z ^ (m + 2) / ((m + 2 : ℕ) : ℂ)‖) := by
    refine hdom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_self (pow_nonneg (norm_nonneg z) _) (by exact_mod_cast (by omega : 1 ≤ m + 2))
  calc ‖∑' m : ℕ, z ^ (m + 2) / ((m + 2 : ℕ) : ℂ)‖
      ≤ ∑' m : ℕ, ‖z ^ (m + 2) / ((m + 2 : ℕ) : ℂ)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, ‖z‖ ^ (m + 2) :=
        hnorm_sum.tsum_le_tsum (fun m => by
          rw [norm_div, norm_pow, Complex.norm_natCast]
          exact div_le_self (pow_nonneg (norm_nonneg z) _)
            (by exact_mod_cast (by omega : 1 ≤ m + 2))) hdom
    _ = ‖z‖ ^ 2 * ∑' m : ℕ, ‖z‖ ^ m := by
        rw [← tsum_mul_left]
        exact tsum_congr fun m => by rw [pow_add, mul_comm]
    _ = ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ := by
        rw [tsum_geometric_of_lt_one (norm_nonneg z) hz_lt1]
    _ ≤ ‖z‖ ^ 2 * 2 := by
        have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (1 / 2 : ℝ) ≤ 1 - ‖z‖)
          norm_num at this
          exact this
        exact mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
    _ = 2 * ‖z‖ ^ 2 := by ring

/-- Every prime `p` other than `2`, `3`, `5` satisfies `7 ≤ p`. -/
private lemma seven_le_of_prime_ne_two_three_five {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) : 7 ≤ p := by
  by_contra hlt
  have hle : p ≤ 6 := by omega
  have hge : 2 ≤ p := hp.two_le
  have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact h2 rfl
  · exact h3 rfl
  · norm_num at hp
  · exact h5 rfl
  · norm_num at hp

/-- **Proposition 5.1 (Leading asymptotic of `H_χ` as `σ → +∞`):**
If `w` is character-power balanced with `w(2) = w(3) = 1` and `w(5) = 0`, then for every
modulus `q ≥ 1` and every Dirichlet character `χ : DirichletCharacter ℂ q`,
`5^σ * H_χ(σ) → -χ(5)` as `σ → +∞` along the real axis. -/
theorem tendsto_five_cpow_mul_logRatioSeries {w : ℕ → ℕ} (hw : IsCharPowerBalanced w)
    (hw2 : w 2 = 1) (hw3 : w 3 = 1) (hw5 : w 5 = 0)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Tendsto (fun σ : ℝ => (5 : ℂ) ^ (σ : ℂ) * logRatioSeries w χ (σ : ℂ))
      atTop (𝓝 (-χ 5)) := by
  let Z₂ : ℝ := ∑' n : ℕ, (((n : ℝ) ^ (2 : ℝ))⁻¹)
  have hZ₂_sum : Summable (fun n : ℕ => (((n : ℝ) ^ (2 : ℝ))⁻¹)) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hZ₂_prime_sum : Summable (fun p : Nat.Primes => (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
    hZ₂_sum.subtype Nat.Prime
  have hZ₂_nonneg : 0 ≤ ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ :=
    tsum_nonneg fun _ => by positivity
  let Ctail : ℝ := (3 / 2 : ℝ) * 25 * (∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹)
  have hCtail_nonneg : 0 ≤ Ctail := by dsimp [Ctail]; positivity
  -- Bound `‖5^σ * H_χ(σ) - (-χ 5)‖ ≤ 2 * 5^(-σ) + Ctail * (5/7)^(σ - 2)` for all `σ ≥ 2`.
  have hbound : ∀ σ : ℝ, 2 ≤ σ →
      ‖(5 : ℂ) ^ (σ : ℂ) * logRatioSeries w χ (σ : ℂ) - (-χ 5)‖ ≤
        2 * (5 : ℝ) ^ (-σ) + Ctail * (5 / 7 : ℝ) ^ (σ - 2) := by
    intro σ hσ
    have hσ1 : (1 : ℝ) < ((σ : ℂ)).re := by simpa using (by linarith : (1 : ℝ) < σ)
    rw [logRatioSeries_eq_tsum_log hw χ hσ1]
    let f : Nat.Primes → ℂ := fun p =>
      ((w p : ℂ) - 1) * (-Complex.log (1 - χ p * ((p : ℕ) : ℂ) ^ (-(σ : ℂ))))
    have hf_le : ∀ p : Nat.Primes, ‖f p‖ ≤ (3 / 2 : ℝ) * (((p : ℕ) : ℝ) ^ σ)⁻¹ := by
      intro p
      dsimp only [f]
      rw [norm_mul, norm_neg]
      have hw1 : ‖(w p : ℂ) - 1‖ ≤ 1 := norm_weight_sub_one_le_one hw.le_two p
      have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
      have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
      have hterm_le : ‖χ p * ((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖ ≤ (((p : ℕ) : ℝ) ^ σ)⁻¹ := by
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
        have hre : (-(σ : ℂ)).re = -σ := by simp
        rw [hre, Real.rpow_neg hp_pos.le]
        exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one p)
      have hhalf : ‖-(χ p * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))‖ ≤ 1 / 2 := by
        rw [norm_neg]
        refine hterm_le.trans ?_
        have h2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ σ := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ ≤ ((p : ℕ) : ℝ) ^ σ := Real.rpow_le_rpow (by norm_num) hp2 (by linarith)
        rw [one_div]
        exact inv_anti₀ (by norm_num) h2
      have hlog := Complex.norm_log_one_add_half_le_self hhalf
      have hsub : (1 : ℂ) + -(χ p * ((p : ℕ) : ℂ) ^ (-(σ : ℂ))) =
          1 - χ p * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) := by ring
      rw [hsub, norm_neg] at hlog
      exact (mul_le_of_le_one_left (norm_nonneg _) hw1).trans
        (hlog.trans (mul_le_mul_of_nonneg_left hterm_le (by norm_num)))
    have hf_sum : Summable f := by
      have hdom : Summable (fun p : Nat.Primes => (3 / 2 : ℝ) * (((p : ℕ) : ℝ) ^ σ)⁻¹) :=
        ((Real.summable_nat_rpow_inv.mpr (by linarith : (1 : ℝ) < σ)).subtype Nat.Prime).mul_left (3 / 2)
      exact (hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hf_le).of_norm
    let p₅ : Nat.Primes := ⟨5, by decide⟩
    have hf_split : ∑' p : Nat.Primes, f p =
        f p₅ + ∑' p : Nat.Primes, (if p = p₅ then (0 : ℂ) else f p) := by
      let g : Nat.Primes → ℂ := fun p => if p = p₅ then f p₅ else 0
      let h : Nat.Primes → ℂ := fun p => if p = p₅ then 0 else f p
      have hgh : f = fun p => g p + h p := by
        ext p
        dsimp only [g, h]
        split_ifs with hp
        · subst hp; simp
        · simp
      have hg_sum : Summable g := summable_of_ne_finset_zero (s := {p₅}) fun p hp => by
        have hne : p ≠ p₅ := by simpa using hp
        simp [g, hne]
      have hh_norm : Summable (fun p : Nat.Primes => ‖h p‖) := by
        refine hf_sum.norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
        dsimp only [h]
        split_ifs
        · simp
        · exact le_rfl
      have hh_sum : Summable h := hh_norm.of_norm
      have hg_eq : ∑' p : Nat.Primes, g p = f p₅ := by
        rw [tsum_eq_single p₅]
        · simp [g]
        · intro p hp; simp [g, hp]
      calc ∑' p : Nat.Primes, f p
          = ∑' p : Nat.Primes, (g p + h p) := by rw [hgh]
        _ = (∑' p : Nat.Primes, g p) + ∑' p : Nat.Primes, h p := hg_sum.tsum_add hh_sum
        _ = f p₅ + ∑' p : Nat.Primes, h p := by rw [hg_eq]
    rw [hf_split, mul_add]
    have hnorm_5 : ‖(5 : ℂ) ^ (σ : ℂ)‖ = (5 : ℝ) ^ σ := by
      have h5 : (5 : ℂ) = ((5 : ℝ) : ℂ) := by norm_num
      rw [h5, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      simp
    -- Step A: `p = 5` main term + remainder `≤ 2 * 5^(-σ)`.
    have hfive_err : ‖(5 : ℂ) ^ (σ : ℂ) * f p₅ - (-χ 5)‖ ≤ 2 * (5 : ℝ) ^ (-σ) := by
      have hfp5 : f p₅ = Complex.log (1 - χ 5 * (5 : ℂ) ^ (-(σ : ℂ))) := by
        dsimp only [f, p₅]
        rw [hw5]
        simp
      have h5pow_mul : (5 : ℂ) ^ (σ : ℂ) * (5 : ℂ) ^ (-(σ : ℂ)) = 1 := by
        rw [← Complex.cpow_add _ _ (by norm_num : (5 : ℂ) ≠ 0)]
        simp
      have hdiff : (5 : ℂ) ^ (σ : ℂ) * f p₅ - (-χ 5) =
          (5 : ℂ) ^ (σ : ℂ) *
            (Complex.log (1 - χ 5 * (5 : ℂ) ^ (-(σ : ℂ))) + χ 5 * (5 : ℂ) ^ (-(σ : ℂ))) := by
        rw [hfp5, mul_add]
        have hmul : (5 : ℂ) ^ (σ : ℂ) * (χ 5 * (5 : ℂ) ^ (-(σ : ℂ))) = χ 5 := by
          calc (5 : ℂ) ^ (σ : ℂ) * (χ 5 * (5 : ℂ) ^ (-(σ : ℂ)))
              = χ 5 * ((5 : ℂ) ^ (σ : ℂ) * (5 : ℂ) ^ (-(σ : ℂ))) := by ring
            _ = χ 5 := by rw [h5pow_mul, mul_one]
        rw [hmul]
        ring
      have hz_norm : ‖χ 5 * (5 : ℂ) ^ (-(σ : ℂ))‖ ≤ (5 : ℝ) ^ (-σ) := by
        rw [norm_mul]
        have h5 : (5 : ℂ) = ((5 : ℝ) : ℂ) := by norm_num
        rw [h5, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
        have hre : (-(σ : ℂ)).re = -σ := by simp
        rw [hre]
        exact mul_le_of_le_one_left (Real.rpow_nonneg (by norm_num) _) (χ.norm_le_one 5)
      have hz_half : ‖χ 5 * (5 : ℂ) ^ (-(σ : ℂ))‖ ≤ 1 / 2 := by
        refine hz_norm.trans ?_
        have h1 : (5 : ℝ) ^ (-σ) ≤ (5 : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h2 : (5 : ℝ) ^ (-(2 : ℝ)) ≤ 1 / 2 := by norm_num
        exact h1.trans h2
      rw [hdiff, norm_mul, hnorm_5]
      have hrem := norm_log_one_sub_add_self_le hz_half
      calc (5 : ℝ) ^ σ * ‖Complex.log (1 - χ 5 * (5 : ℂ) ^ (-(σ : ℂ))) +
              χ 5 * (5 : ℂ) ^ (-(σ : ℂ))‖
          ≤ (5 : ℝ) ^ σ * (2 * ‖χ 5 * (5 : ℂ) ^ (-(σ : ℂ))‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hrem (Real.rpow_nonneg (by norm_num) _)
        _ ≤ (5 : ℝ) ^ σ * (2 * ((5 : ℝ) ^ (-σ)) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) hz_norm 2) (by norm_num))
              (Real.rpow_nonneg (by norm_num) _)
        _ = 2 * ((5 : ℝ) ^ σ * (5 : ℝ) ^ (-σ)) * (5 : ℝ) ^ (-σ) := by ring
        _ = 2 * (5 : ℝ) ^ (-σ) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 5), add_neg_cancel, Real.rpow_zero, mul_one]
    -- Step B: tail over primes `p ≠ 5` (`p = 2, 3` vanish since `w 2 = w 3 = 1`, so `p ≥ 7`).
    have htail_err :
        ‖(5 : ℂ) ^ (σ : ℂ) * ∑' p : Nat.Primes, (if p = p₅ then (0 : ℂ) else f p)‖ ≤
          Ctail * (5 / 7 : ℝ) ^ (σ - 2) := by
      rw [norm_mul, hnorm_5]
      have hterm_tail : ∀ p : Nat.Primes,
          (5 : ℝ) ^ σ * ‖if p = p₅ then (0 : ℂ) else f p‖ ≤
            (3 / 2 : ℝ) * 25 * (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ * (5 / 7 : ℝ) ^ (σ - 2) := by
        intro p
        by_cases hp5 : p = p₅
        · subst hp5
          simp only [↓reduceIte, norm_zero, mul_zero]
          positivity
        · simp only [hp5, ↓reduceIte]
          by_cases hp2 : (p : ℕ) = 2
          · have hfp : f p = 0 := by dsimp only [f]; rw [hp2, hw2]; simp
            rw [hfp, norm_zero, mul_zero]; positivity
          · by_cases hp3 : (p : ℕ) = 3
            · have hfp : f p = 0 := by dsimp only [f]; rw [hp3, hw3]; simp
              rw [hfp, norm_zero, mul_zero]; positivity
            · have hp5' : (p : ℕ) ≠ 5 := fun h => hp5 (Subtype.ext h)
              have hp7 : 7 ≤ (p : ℕ) := seven_le_of_prime_ne_two_three_five p.prop hp2 hp3 hp5'
              have hp7_r : (7 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp7
              have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
              have hratio_le : (5 : ℝ) / ((p : ℕ) : ℝ) ≤ 5 / 7 :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp7_r
              have hratio_pow : ((5 : ℝ) / ((p : ℕ) : ℝ)) ^ (σ - 2) ≤ (5 / 7 : ℝ) ^ (σ - 2) :=
                Real.rpow_le_rpow (by positivity) hratio_le (by linarith)
              have hsplit_pow : (5 : ℝ) ^ σ * (((p : ℕ) : ℝ) ^ σ)⁻¹ =
                  25 * (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ * ((5 : ℝ) / ((p : ℕ) : ℝ)) ^ (σ - 2) := by
                rw [← div_eq_mul_inv, ← Real.div_rpow (by norm_num) hp_pos.le]
                have hexp : σ = 2 + (σ - 2) := by ring
                conv_lhs => rw [hexp]
                rw [Real.rpow_add (by positivity), Real.div_rpow (by norm_num) hp_pos.le,
                  div_eq_mul_inv]
                norm_num
              calc (5 : ℝ) ^ σ * ‖f p‖
                  ≤ (5 : ℝ) ^ σ * ((3 / 2 : ℝ) * (((p : ℕ) : ℝ) ^ σ)⁻¹) :=
                    mul_le_mul_of_nonneg_left (hf_le p) (Real.rpow_nonneg (by norm_num) _)
                _ = (3 / 2 : ℝ) * ((5 : ℝ) ^ σ * (((p : ℕ) : ℝ) ^ σ)⁻¹) := by ring
                _ = (3 / 2 : ℝ) * (25 * (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ *
                      ((5 : ℝ) / ((p : ℕ) : ℝ)) ^ (σ - 2)) := by rw [hsplit_pow]
                _ ≤ (3 / 2 : ℝ) * (25 * (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ *
                      (5 / 7 : ℝ) ^ (σ - 2)) := by
                    gcongr
                _ = (3 / 2 : ℝ) * 25 * (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ * (5 / 7 : ℝ) ^ (σ - 2) := by
                    ring
      have hsub_norm : Summable (fun p : Nat.Primes => ‖if p = p₅ then (0 : ℂ) else f p‖) := by
        refine hf_sum.norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
        split_ifs
        · simp
        · exact le_rfl
      have hdom_tail : Summable (fun p : Nat.Primes =>
          (3 / 2 : ℝ) * 25 * (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ * (5 / 7 : ℝ) ^ (σ - 2)) :=
        ((hZ₂_prime_sum.mul_left ((3 / 2 : ℝ) * 25)).mul_right ((5 / 7 : ℝ) ^ (σ - 2))).congr
          fun p => by ring
      calc (5 : ℝ) ^ σ * ‖∑' p : Nat.Primes, (if p = p₅ then (0 : ℂ) else f p)‖
          ≤ (5 : ℝ) ^ σ * ∑' p : Nat.Primes, ‖if p = p₅ then (0 : ℂ) else f p‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsub_norm)
              (Real.rpow_nonneg (by norm_num) _)
        _ = ∑' p : Nat.Primes, (5 : ℝ) ^ σ * ‖if p = p₅ then (0 : ℂ) else f p‖ :=
            tsum_mul_left.symm
        _ ≤ ∑' p : Nat.Primes,
              (3 / 2 : ℝ) * 25 * (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ * (5 / 7 : ℝ) ^ (σ - 2) :=
            (hsub_norm.mul_left _).tsum_le_tsum hterm_tail hdom_tail
        _ = Ctail * (5 / 7 : ℝ) ^ (σ - 2) := by
            dsimp only [Ctail]
            rw [tsum_mul_right, tsum_mul_left]
    calc ‖(5 : ℂ) ^ (σ : ℂ) * f p₅ +
            (5 : ℂ) ^ (σ : ℂ) * ∑' p : Nat.Primes, (if p = p₅ then (0 : ℂ) else f p) - (-χ 5)‖
        = ‖((5 : ℂ) ^ (σ : ℂ) * f p₅ - (-χ 5)) +
            (5 : ℂ) ^ (σ : ℂ) * ∑' p : Nat.Primes, (if p = p₅ then (0 : ℂ) else f p)‖ := by
          congr 1; ring
      _ ≤ ‖(5 : ℂ) ^ (σ : ℂ) * f p₅ - (-χ 5)‖ +
            ‖(5 : ℂ) ^ (σ : ℂ) * ∑' p : Nat.Primes, (if p = p₅ then (0 : ℂ) else f p)‖ :=
          norm_add_le _ _
      _ ≤ 2 * (5 : ℝ) ^ (-σ) + Ctail * (5 / 7 : ℝ) ^ (σ - 2) :=
          add_le_add hfive_err htail_err
  -- Both upper-bound terms tend to `0` as `σ → +∞`.
  have htend1 : Tendsto (fun σ : ℝ => (5 : ℝ) ^ (-σ)) atTop (𝓝 0) := by
    have hlog : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hlin : Tendsto (fun σ : ℝ => -(Real.log 5 * σ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlog)
    exact (Real.tendsto_exp_atBot.comp hlin).congr fun σ => by
      dsimp only [Function.comp_apply]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5)]
      congr 1; ring
  have htend2 : Tendsto (fun σ : ℝ => (5 / 7 : ℝ) ^ (σ - 2)) atTop (𝓝 0) := by
    have hlog : Real.log (5 / 7 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hlin : Tendsto (fun σ : ℝ => Real.log (5 / 7 : ℝ) * (σ - 2)) atTop atBot := by
      have hpos : 0 < -Real.log (5 / 7 : ℝ) := by linarith
      have h1 : Tendsto (fun σ : ℝ => σ - 2) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_id
      have h2 : Tendsto (fun σ : ℝ => (-Real.log (5 / 7 : ℝ)) * (σ - 2)) atTop atTop :=
        h1.const_mul_atTop hpos
      exact (tendsto_neg_atTop_atBot.comp h2).congr fun σ => by
        dsimp only [Function.comp_apply]; ring
    exact (Real.tendsto_exp_atBot.comp hlin).congr fun σ => by
      dsimp only [Function.comp_apply]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5 / 7)]
  have htend_rhs : Tendsto (fun σ : ℝ => 2 * (5 : ℝ) ^ (-σ) + Ctail * (5 / 7 : ℝ) ^ (σ - 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun σ : ℝ => 2 * (5 : ℝ) ^ (-σ)) atTop (𝓝 0) := by
      simpa using htend1.const_mul (2 : ℝ)
    have h2 : Tendsto (fun σ : ℝ => Ctail * (5 / 7 : ℝ) ^ (σ - 2)) atTop (𝓝 0) := by
      simpa using htend2.const_mul Ctail
    simpa using h1.add h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ htend_rhs
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with σ hσ
  simpa using hbound σ hσ

/-- Any Dirichlet character `χ` mod `q` with `¬ (5 ∣ q)` satisfies `χ 5 ≠ 0`. -/
lemma dirichletCharacter_five_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (h5q : ¬ (5 ∣ q)) : χ 5 ≠ 0 := by
  have hcop : Nat.Coprime 5 q := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h5q
  have hu : IsUnit ((5 : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime 5 q).mpr hcop
  simpa using (hu.map χ.toMonoidHom).ne_zero

/-- If `z ≠ 0` and `‖z‖ < 1`, then `Complex.exp z ≠ 1`. -/
private lemma exp_ne_one_of_ne_zero_of_norm_lt_one {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    Complex.exp z ≠ 1 := by
  intro hexp
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨k, rfl⟩ := hexp
  by_cases hk : k = 0
  · subst hk
    exact hz0 (by simp)
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      exact_mod_cast this
    have hnorm : ‖(k : ℂ) * (2 * ↑Real.pi * Complex.I)‖ = |(k : ℝ)| * (2 * Real.pi) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    rw [hnorm] at hz1
    nlinarith

/-- **Proposition 5.1 (Consequences for any `TwinFreeModel`):**
For every `TwinFreeModel b Gfam w` and every Dirichlet character `χ` mod `q` with `¬ (5 ∣ q)`
(in particular for `ζ(s)` with `q = 1`), for all sufficiently large real `σ > 1`:
1. `H_χ(σ) ≠ 0`,
2. `exp(H_χ(σ)) ≠ 1`, and
3. `L_w(σ, χ) ≠ L(σ, χ)`. -/
theorem twinFreeModel_logRatio_nontrivial
    {b : ℕ → ℕ → ℂ} {Gfam : (d : ℕ) → ℕ → (Fin d → ℤ) → ℂ} {w : ℕ → ℕ}
    (hw : TwinFreeModel b Gfam w) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (h5q : ¬ (5 ∣ q)) :
    ∀ᶠ σ : ℝ in atTop,
      logRatioSeries w χ (σ : ℂ) ≠ 0 ∧
      Complex.exp (logRatioSeries w χ (σ : ℂ)) ≠ 1 ∧
      modifiedLFunction w χ (σ : ℂ) ≠ DirichletCharacter.LFunction χ (σ : ℂ) := by
  have hχ5 : -χ 5 ≠ 0 := neg_ne_zero.mpr (dirichletCharacter_five_ne_zero χ h5q)
  have htend := tendsto_five_cpow_mul_logRatioSeries hw.charPowerBalanced
    hw.small_primes.1 hw.small_primes.2.1 hw.small_primes.2.2.1 χ
  -- `5^σ * H_χ(σ)` is eventually nonzero (since its limit `-χ 5` is nonzero).
  have hmul_ne : ∀ᶠ σ : ℝ in atTop, (5 : ℂ) ^ (σ : ℂ) * logRatioSeries w χ (σ : ℂ) ≠ 0 :=
    htend.eventually_ne hχ5
  -- `H_χ(σ) = 5^(-σ) * (5^σ * H_χ(σ)) → 0` as `σ → +∞`.
  have htend_inv : Tendsto (fun σ : ℝ => (5 : ℂ) ^ (-(σ : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlog : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hlin : Tendsto (fun σ : ℝ => -(Real.log 5 * σ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlog)
    exact (Real.tendsto_exp_atBot.comp hlin).congr fun σ => by
      dsimp only [Function.comp_apply]
      have h5 : (5 : ℂ) = ((5 : ℝ) : ℂ) := by norm_num
      rw [h5, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      have hre : (-(σ : ℂ)).re = -σ := by simp
      rw [hre, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5)]
      congr 1; ring
  have htend_H : Tendsto (fun σ : ℝ => logRatioSeries w χ (σ : ℂ)) atTop (𝓝 0) := by
    have hprod := htend_inv.mul htend
    simp only [zero_mul] at hprod
    refine hprod.congr fun σ => ?_
    rw [← mul_assoc, ← Complex.cpow_add _ _ (by norm_num : (5 : ℂ) ≠ 0), neg_add_cancel,
      Complex.cpow_zero, one_mul]
  have hnorm_lt : ∀ᶠ σ : ℝ in atTop, ‖logRatioSeries w χ (σ : ℂ)‖ < 1 := by
    have h := (tendsto_zero_iff_norm_tendsto_zero.mp htend_H).eventually (gt_mem_nhds zero_lt_one)
    exact h
  filter_upwards [hmul_ne, hnorm_lt, eventually_gt_atTop (1 : ℝ)] with σ hmul hlt hσ1
  have hH_ne : logRatioSeries w χ (σ : ℂ) ≠ 0 := right_ne_zero_of_mul hmul
  have hexp_ne : Complex.exp (logRatioSeries w χ (σ : ℂ)) ≠ 1 :=
    exp_ne_one_of_ne_zero_of_norm_lt_one hH_ne hlt
  have hL_ne : DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
    have hs : (1 : ℝ) < ((σ : ℂ)).re := by simpa using hσ1
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
      ← DirichletCharacter.LSeries_eulerProduct_exp_log χ hs]
    exact Complex.exp_ne_zero _
  refine ⟨hH_ne, hexp_ne, ?_⟩
  unfold modifiedLFunction
  intro heq
  have : Complex.exp (logRatioSeries w χ (σ : ℂ)) = 1 :=
    mul_left_cancel₀ hL_ne (by simpa [mul_one] using heq)
  exact hexp_ne this

/-- Explicit Riemann zeta specialization (`q = 1`): `modifiedLFunction w 1 ≠ DirichletCharacter.LFunction 1`
(equivalently, `∃ s, 1 < s.re ∧ modifiedLFunction w 1 s ≠ riemannZeta s`). -/
theorem twinFreeModel_modifiedRiemannZeta_ne
    {b : ℕ → ℕ → ℂ} {Gfam : (d : ℕ) → ℕ → (Fin d → ℤ) → ℂ} {w : ℕ → ℕ}
    (hw : TwinFreeModel b Gfam w) :
    ∃ s : ℂ, 1 < s.re ∧
      modifiedLFunction w (1 : DirichletCharacter ℂ 1) s ≠ riemannZeta s := by
  have hev := twinFreeModel_logRatio_nontrivial hw (1 : DirichletCharacter ℂ 1) (by decide)
  obtain ⟨σ, hσ1, _, _, hne⟩ := (eventually_gt_atTop (1 : ℝ) |>.and hev).exists
  refine ⟨(σ : ℂ), by simpa using hσ1, ?_⟩
  rwa [DirichletCharacter.LFunction_modOne_eq] at hne

/-! ### Part 2: Fermat congruences and reflected base-2 exponential gcds -/

/-- Forward base-2 exponential gcd `G_+(n) = gcd(n + 2, 2^(n + 1) - 1)`. -/
def fermatGcdPlus (n : ℕ) : ℕ :=
  Nat.gcd (n + 2) (2 ^ (n + 1) - 1)

/-- Reflected base-2 exponential gcd `G_-(n) = gcd(n - 2, 2^(n - 1) - 1)`. -/
def fermatGcdMinus (n : ℕ) : ℕ :=
  Nat.gcd (n - 2) (2 ^ (n - 1) - 1)

/-- Fermat's Little Theorem in base `2`: every odd prime `q` divides `2^(q - 1) - 1`. -/
theorem odd_prime_dvd_two_pow_pred_sub_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    q ∣ 2 ^ (q - 1) - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    exact hq2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hq.ne_one)
  have hflt : (2 : ZMod q) ^ (q - 1) = 1 := by
    simpa [ZMod.card] using ZMod.pow_card_sub_one_eq_one h2_ne
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
  simp [hflt]

/-- Order criterion for `q ∣ 2^m - 1`. -/
private lemma dvd_two_pow_sub_one_iff {q m : ℕ} :
    q ∣ 2 ^ m - 1 ↔ orderOf (2 : ZMod q) ∣ m := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
  simp [sub_eq_zero]

/-- **Proposition 5.2(a), forward side:** for every `n ≥ 1` with `n + 2` prime,
`G_+(n) = gcd(n + 2, 2^(n + 1) - 1) = n + 2`. -/
theorem fermatGcdPlus_eq_self_of_prime {n : ℕ} (hn : 1 ≤ n) (hp2 : (n + 2).Prime) :
    fermatGcdPlus n = n + 2 := by
  unfold fermatGcdPlus
  have hne2 : n + 2 ≠ 2 := by omega
  have hdvd : n + 2 ∣ 2 ^ (n + 1) - 1 := by
    simpa using odd_prime_dvd_two_pow_pred_sub_one hp2 hne2
  exact Nat.gcd_eq_left hdvd

/-- **Proposition 5.2(a), reflected side:** for every `p > 5` with `p - 2` prime,
`G_-(p) = gcd(p - 2, 2^(p - 1) - 1) = 1` (since `2^(p - 1) - 1 ≡ 3 ≢ 0 (mod p - 2)`). -/
theorem fermatGcdMinus_eq_one_of_prime_gt_five {p : ℕ} (hp5 : 5 < p) (hm2 : (p - 2).Prime) :
    fermatGcdMinus p = 1 := by
  unfold fermatGcdMinus
  set q := p - 2
  have : Fact q.Prime := ⟨hm2⟩
  have hq3 : 3 < q := by omega
  have hq2 : q ≠ 2 := by omega
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    exact hq2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hm2.ne_one)
  have hflt : (2 : ZMod q) ^ (q - 1) = 1 := by
    simpa [ZMod.card] using ZMod.pow_card_sub_one_eq_one h2_ne
  have hnot_dvd : ¬ (q ∣ 2 ^ (p - 1) - 1) := by
    intro hdvd
    have h0 : ((2 ^ (p - 1) - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))] at h0
    have hexp : p - 1 = (q - 1) + 2 := by omega
    rw [hexp, Nat.cast_pow, Nat.cast_ofNat, pow_add, hflt, one_mul, Nat.cast_one] at h0
    have h3 : (3 : ZMod q) = 0 := by
      have : ((2 : ZMod q) ^ 2 - 1) = (3 : ZMod q) := by norm_num
      rwa [this] at h0
    have hq_dvd_3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h3)
    have hle3 : q ≤ 3 := Nat.le_of_dvd (by norm_num) hq_dvd_3
    omega
  exact (hm2.coprime_iff_not_dvd.mpr hnot_dvd).gcd_eq_one

/-- **Proposition 5.2(b), forward reflection law:** if `q` is an odd prime and `n + 2 = q * c`
with `1 ≤ c`, then `q ∣ 2^(n + 1) - 1 ↔ orderOf (2 : ZMod q) ∣ c - 1`. -/
theorem odd_prime_dvd_two_pow_succ_sub_one_iff {q n c : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hc : 1 ≤ c) (hfac : n + 2 = q * c) :
    q ∣ 2 ^ (n + 1) - 1 ↔ orderOf (2 : ZMod q) ∣ c - 1 := by
  rw [dvd_two_pow_sub_one_iff]
  have ht : orderOf (2 : ZMod q) ∣ q - 1 :=
    dvd_two_pow_sub_one_iff.mp (odd_prime_dvd_two_pow_pred_sub_one hq hq2)
  have hmul : (q - 1) * c + c = q * c := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left c hq.pos)]
  have hdecomp : n + 1 = (q - 1) * c + (c - 1) := by omega
  rw [hdecomp]
  exact Nat.dvd_add_right (dvd_mul_of_dvd_left ht c)

/-- **Proposition 5.2(b), backward reflection law:** if `q` is an odd prime and `n - 2 = q * c`
with `2 ≤ n`, then `q ∣ 2^(n - 1) - 1 ↔ orderOf (2 : ZMod q) ∣ c + 1`. -/
theorem odd_prime_dvd_two_pow_pred_sub_one_iff {q n c : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hn : 2 ≤ n) (hfac : n - 2 = q * c) :
    q ∣ 2 ^ (n - 1) - 1 ↔ orderOf (2 : ZMod q) ∣ c + 1 := by
  rw [dvd_two_pow_sub_one_iff]
  have ht : orderOf (2 : ZMod q) ∣ q - 1 :=
    dvd_two_pow_sub_one_iff.mp (odd_prime_dvd_two_pow_pred_sub_one hq hq2)
  have hmul : (q - 1) * c + c = q * c := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left c hq.pos)]
  have hdecomp : n - 1 = (q - 1) * c + (c + 1) := by omega
  rw [hdecomp]
  exact Nat.dvd_add_right (dvd_mul_of_dvd_left ht c)

/-- **Proposition 5.2(c) (Decoupling of Fermat congruences from `w` on every twin pair):**
For every `TwinFreeModel b Gfam w` and every twin prime pair `(p, p + 2)` with `p ≥ 3`:
- `G_+(p) = p + 2` (and if `p > 3`, `G_-(p + 2) = 1`),
- yet `w(p) * w(p + 2) = 0`, so at least one prime `q ∈ {p, p + 2}` satisfies Fermat's
  congruence `q ∣ 2^(q - 1) - 1` while being erased (`w(q) = 0`). -/
theorem twinFreeModel_decouples_fermatGcd
    {b : ℕ → ℕ → ℂ} {Gfam : (d : ℕ) → ℕ → (Fin d → ℤ) → ℂ} {w : ℕ → ℕ}
    (hw : TwinFreeModel b Gfam w) {p : ℕ} (hp3 : 3 ≤ p) (hp : p.Prime) (hp2 : (p + 2).Prime) :
    fermatGcdPlus p = p + 2 ∧
    (3 < p → fermatGcdMinus (p + 2) = 1) ∧
    ∃ q : ℕ, (q = p ∨ q = p + 2) ∧ q.Prime ∧ q ∣ 2 ^ (q - 1) - 1 ∧ w q = 0 := by
  refine ⟨fermatGcdPlus_eq_self_of_prime (by omega) hp2, ?_, ?_⟩
  · intro hgt
    exact fermatGcdMinus_eq_one_of_prime_gt_five (by omega) (by simpa using hp)
  · have hprod : w p * w (p + 2) = 0 := hw.no_twins p
    rcases mul_eq_zero.mp hprod with h0 | h0
    · exact ⟨p, Or.inl rfl, hp, odd_prime_dvd_two_pow_pred_sub_one hp (by omega), h0⟩
    · exact ⟨p + 2, Or.inr rfl, hp2, odd_prime_dvd_two_pow_pred_sub_one hp2 (by omega), h0⟩

end TwinFreeLFunctions
