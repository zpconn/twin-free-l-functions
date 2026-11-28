import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# McDiarmid's Bounded-Differences Inequality and Infinite Rademacher Product Measure

This file gives a self-contained, elementary proof of McDiarmid's inequality on finite
Rademacher cubes `Fin n → Bool` (by induction on `n` via `Real.cosh u ≤ Real.exp (u ^ 2 / 2)`),
together with the infinite fair product measure `rademacherMeasure` on `ℕ → Bool` and a
countable-union avoidance lemma (`exists_avoiding_countable_bad_sets`).
-/

namespace TwinFreeLFunctions

/-! ### Elementary Hoeffding / hyperbolic-cosine inequality -/

/-- `sinh u ≤ u * cosh u` for `u ≥ 0`. -/
lemma sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  let g : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hderiv : ∀ x, HasDerivAt g (x * Real.sinh x) x := fun x => by
    have h1 : HasDerivAt (fun t => t * Real.cosh t) (1 * Real.cosh x + x * Real.sinh x) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
    have h2 := h1.sub (Real.hasDerivAt_sinh x)
    convert h2 using 1
    ring
  have hdiff : Differentiable ℝ g := fun x => (hderiv x).differentiableAt
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact hdiff.continuous.continuousOn
    · exact fun x _ => (hdiff x).differentiableWithinAt
    · intro x hx
      rw [(hderiv x).deriv]
      rw [interior_Ici] at hx
      have hx0 : 0 ≤ x := le_of_lt hx
      exact mul_nonneg hx0 (Real.sinh_nonneg_iff.mpr hx0)
  have h0 : g 0 ≤ g u := hmono (le_rfl : (0 : ℝ) ≤ 0) hu hu
  simp only [g, zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

/-- Sharp symmetric Hoeffding inequality: `cosh u ≤ exp (u ^ 2 / 2)` for all `u : ℝ`. -/
theorem cosh_le_exp_half_sq (u : ℝ) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) by
    rcases le_total 0 u with hu | hu
    · exact hnonneg u hu
    · have := hnonneg (-u) (neg_nonneg.mpr hu)
      simpa [Real.cosh_neg] using this
  intro x hx
  let f : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * Real.cosh t
  have hderiv : ∀ t, HasDerivAt f (Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t)) t := by
    intro t
    have hpow : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have := (hsq.div_const 2).neg
      convert this using 1
      ring
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2 / 2)))
        (Real.exp (-(t ^ 2 / 2)) * (-t)) t := hpow.exp
    have hprod := hexp.mul (Real.hasDerivAt_cosh t)
    convert hprod using 1
    ring
  have hdiff : Differentiable ℝ f := fun t => (hderiv t).differentiableAt
  have hanti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact hdiff.continuous.continuousOn
    · exact fun t _ => (hdiff t).differentiableWithinAt
    · intro t ht
      rw [(hderiv t).deriv]
      rw [interior_Ici] at ht
      have ht0 : 0 ≤ t := le_of_lt ht
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
        (sub_nonpos.mpr (sinh_le_mul_cosh ht0))
  have hfx : f x ≤ f 0 := hanti (le_rfl : (0 : ℝ) ≤ 0) hx hx
  simp only [f, zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero,
    Real.cosh_zero, mul_one] at hfx
  have hmul := mul_le_mul_of_nonneg_left hfx (Real.exp_nonneg (x ^ 2 / 2))
  rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

/-- Two-point symmetric Hoeffding bound:
`(exp (t * a) + exp (t * b)) / 2 ≤ exp (t * ((a + b) / 2) + t ^ 2 * (b - a) ^ 2 / 8)`. -/
lemma two_point_mgf_le (t a b : ℝ) :
    (Real.exp (t * a) + Real.exp (t * b)) / 2 ≤
      Real.exp (t * ((a + b) / 2) + t ^ 2 * (b - a) ^ 2 / 8) := by
  let m := (a + b) / 2
  let δ := (b - a) / 2
  have ha : a = m - δ := by dsimp [m, δ]; ring
  have hb : b = m + δ := by dsimp [m, δ]; ring
  have hstep : (Real.exp (t * a) + Real.exp (t * b)) / 2 =
      Real.exp (t * m) * Real.cosh (t * δ) := by
    rw [Real.cosh_eq, ha, hb]
    have h1 : t * (m - δ) = t * m + -(t * δ) := by ring
    have h2 : t * (m + δ) = t * m + t * δ := by ring
    rw [h1, h2, Real.exp_add, Real.exp_add]
    ring
  rw [hstep]
  calc Real.exp (t * m) * Real.cosh (t * δ)
      ≤ Real.exp (t * m) * Real.exp ((t * δ) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq (t * δ)) (Real.exp_nonneg _)
    _ = Real.exp (t * m + (t * δ) ^ 2 / 2) := (Real.exp_add _ _).symm
    _ = Real.exp (t * ((a + b) / 2) + t ^ 2 * (b - a) ^ 2 / 8) := by
        congr 1; dsimp [m, δ]; ring

/-! ### Finite Rademacher expectations and McDiarmid's inequality -/

/-- Non-dependent `Fin.cons` for `Bool` tuples. -/
def consBool {n : ℕ} (b : Bool) (τ : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cons (α := fun _ => Bool) b τ

@[simp] lemma consBool_zero {n : ℕ} (b : Bool) (τ : Fin n → Bool) :
    consBool b τ 0 = b := rfl

@[simp] lemma consBool_succ {n : ℕ} (b : Bool) (τ : Fin n → Bool) (i : Fin n) :
    consBool b τ i.succ = τ i := rfl

/-- Canonical equivalence `Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool)`. -/
def consBoolEquiv (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun := fun p => consBool p.1 p.2
  invFun := fun σ => (σ 0, fun i => σ i.succ)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun σ => by
    ext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl

/-- Uniform expectation over the finite Boolean cube `Fin n → Bool`. -/
noncomputable def avgFin (n : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ σ : Fin n → Bool, f σ) / (2 : ℝ) ^ n

lemma avgFin_zero (f : (Fin 0 → Bool) → ℝ) : avgFin 0 f = f Fin.elim0 := by
  simp only [avgFin, pow_zero, div_one]
  rw [Fintype.sum_unique]
  congr 1

lemma avgFin_succ (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) :
    avgFin (n + 1) f =
      avgFin n (fun τ => (f (consBool false τ) + f (consBool true τ)) / 2) := by
  unfold avgFin
  have hsum : ∑ σ : Fin (n + 1) → Bool, f σ =
      ∑ τ : Fin n → Bool, (f (consBool false τ) + f (consBool true τ)) := by
    rw [← Equiv.sum_comp (consBoolEquiv n)]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Fintype.sum_bool]
    simp only [consBoolEquiv, Equiv.coe_fn_mk, add_comm]
  rw [hsum, ← Finset.sum_div, pow_succ]
  ring

/-- Inductive MGF bound for bounded-differences functions on `Fin n → Bool`. -/
theorem mgf_bound_fin : ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ) (c : Fin n → ℝ),
    (∀ i, 0 ≤ c i) →
    (∀ σ i b, |f σ - f (Function.update σ i b)| ≤ c i) →
    ∀ t : ℝ,
      avgFin n (fun σ => Real.exp (t * (f σ - avgFin n f))) ≤
        Real.exp (t ^ 2 / 8 * ∑ i : Fin n, (c i) ^ 2)
  | 0, f, c, _, _, t => by
      simp [avgFin_zero]
  | n + 1, f, c, hc, hbd, t => by
      let g0 : (Fin n → Bool) → ℝ := fun τ => f (consBool false τ)
      let g1 : (Fin n → Bool) → ℝ := fun τ => f (consBool true τ)
      let h : (Fin n → Bool) → ℝ := fun τ => (g0 τ + g1 τ) / 2
      have havg : avgFin (n + 1) f = avgFin n h := avgFin_succ n f
      -- Bounded differences for the conditional average `h` on `Fin n → Bool`.
      have hh_bd : ∀ τ (i : Fin n) (b : Bool),
          |h τ - h (Function.update τ i b)| ≤ c i.succ := by
        intro τ i b
        have hcons_upd : ∀ (b0 : Bool),
            consBool b0 (Function.update τ i b) =
              Function.update (consBool b0 τ) i.succ b := by
          intro b0
          ext j
          refine Fin.cases ?_ ?_ j
          · simp [(Fin.succ_ne_zero i).symm]
          · intro j'
            by_cases hj : j' = i
            · subst hj; simp
            · simp [hj]
        have h0 : |g0 τ - g0 (Function.update τ i b)| ≤ c i.succ := by
          dsimp [g0]
          rw [hcons_upd false]
          exact hbd (consBool false τ) i.succ b
        have h1 : |g1 τ - g1 (Function.update τ i b)| ≤ c i.succ := by
          dsimp [g1]
          rw [hcons_upd true]
          exact hbd (consBool true τ) i.succ b
        have hdiff : h τ - h (Function.update τ i b) =
            ((g0 τ - g0 (Function.update τ i b)) + (g1 τ - g1 (Function.update τ i b))) / 2 := by
          dsimp [h]; ring
        rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := abs_add_le (g0 τ - g0 (Function.update τ i b)) (g1 τ - g1 (Function.update τ i b))
        linarith
      -- Pointwise Hoeffding bound on the first coordinate `0`.
      have hpt : ∀ τ : Fin n → Bool,
          (Real.exp (t * (g0 τ - avgFin n h)) + Real.exp (t * (g1 τ - avgFin n h))) / 2 ≤
            Real.exp (t ^ 2 / 8 * (c 0) ^ 2) * Real.exp (t * (h τ - avgFin n h)) := by
        intro τ
        have hg_diff : |g1 τ - g0 τ| ≤ c 0 := by
          have hupd : Function.update (consBool true τ) 0 false = consBool false τ := by
            ext j; refine Fin.cases ?_ ?_ j <;> simp
          have := hbd (consBool true τ) 0 false
          simpa [g0, g1, hupd] using this
        have hsq : (g1 τ - g0 τ) ^ 2 ≤ (c 0) ^ 2 := by
          rw [← sq_abs (g1 τ - g0 τ), ← sq_abs (c 0), abs_of_nonneg (hc 0)]
          exact pow_le_pow_left₀ (abs_nonneg _) hg_diff 2
        have h2pt := two_point_mgf_le t (g0 τ - avgFin n h) (g1 τ - avgFin n h)
        have hmid : ((g0 τ - avgFin n h) + (g1 τ - avgFin n h)) / 2 = h τ - avgFin n h := by
          dsimp [h]; ring
        have hsub : (g1 τ - avgFin n h) - (g0 τ - avgFin n h) = g1 τ - g0 τ := by ring
        rw [hmid, hsub] at h2pt
        calc (Real.exp (t * (g0 τ - avgFin n h)) + Real.exp (t * (g1 τ - avgFin n h))) / 2
            ≤ Real.exp (t * (h τ - avgFin n h) + t ^ 2 * (g1 τ - g0 τ) ^ 2 / 8) := h2pt
          _ ≤ Real.exp (t * (h τ - avgFin n h) + t ^ 2 * (c 0) ^ 2 / 8) := by
              apply Real.exp_le_exp.mpr
              have ht2 : 0 ≤ t ^ 2 / 8 := by positivity
              nlinarith
          _ = Real.exp (t ^ 2 / 8 * (c 0) ^ 2) * Real.exp (t * (h τ - avgFin n h)) := by
              rw [← Real.exp_add]; congr 1; ring
      -- Combine with the inductive hypothesis for `h`.
      rw [avgFin_succ, havg]
      have hle_avg :
          avgFin n (fun τ => (Real.exp (t * (g0 τ - avgFin n h)) +
              Real.exp (t * (g1 τ - avgFin n h))) / 2) ≤
          Real.exp (t ^ 2 / 8 * (c 0) ^ 2) *
            avgFin n (fun τ => Real.exp (t * (h τ - avgFin n h))) := by
        unfold avgFin
        rw [← mul_div_assoc, Finset.mul_sum]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun τ _ => hpt τ) (by positivity)
      have ih := mgf_bound_fin n h (fun i => c i.succ) (fun i => hc i.succ) hh_bd t
      calc avgFin n (fun τ => (Real.exp (t * (g0 τ - avgFin n h)) +
              Real.exp (t * (g1 τ - avgFin n h))) / 2)
          ≤ Real.exp (t ^ 2 / 8 * (c 0) ^ 2) *
              avgFin n (fun τ => Real.exp (t * (h τ - avgFin n h))) := hle_avg
        _ ≤ Real.exp (t ^ 2 / 8 * (c 0) ^ 2) *
              Real.exp (t ^ 2 / 8 * ∑ i : Fin n, (c i.succ) ^ 2) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
        _ = Real.exp (t ^ 2 / 8 * ((c 0) ^ 2 + ∑ i : Fin n, (c i.succ) ^ 2)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = Real.exp (t ^ 2 / 8 * ∑ i : Fin (n + 1), (c i) ^ 2) := by
            rw [Fin.sum_univ_succ]

/-- One-sided McDiarmid tail bound on `Fin n → Bool`. -/
theorem mcdiarmid_fin_upper {n : ℕ} {f : (Fin n → Bool) → ℝ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i)
    (hbd : ∀ σ i b, |f σ - f (Function.update σ i b)| ≤ c i)
    {V : ℝ} (hVpos : 0 < V) (hV : ∑ i : Fin n, (c i) ^ 2 ≤ V)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ((Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ f σ - avgFin n f)).card : ℝ) /
        (2 : ℝ) ^ n ≤ Real.exp (-2 * lam ^ 2 / V) := by
  classical
  let t : ℝ := 4 * lam / V
  have ht : 0 ≤ t := by positivity
  have hmarkov :
      ((Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ f σ - avgFin n f)).card : ℝ) *
          Real.exp (t * lam) ≤
        ∑ σ : Fin n → Bool, Real.exp (t * (f σ - avgFin n f)) := by
    calc ((Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ f σ - avgFin n f)).card : ℝ) *
            Real.exp (t * lam)
        = ∑ _σ ∈ Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ f σ - avgFin n f),
            Real.exp (t * lam) := by simp
      _ ≤ ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ f σ - avgFin n f),
            Real.exp (t * (f σ - avgFin n f)) := by
          refine Finset.sum_le_sum fun σ hσ => Real.exp_le_exp.mpr ?_
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hσ).2 ht
      _ ≤ ∑ σ : Fin n → Bool, Real.exp (t * (f σ - avgFin n f)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Real.exp_nonneg _
  have hmgf := mgf_bound_fin n f c hc hbd t
  unfold avgFin at hmgf
  have hdiv : ((Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ f σ - avgFin n f)).card : ℝ) /
      (2 : ℝ) ^ n * Real.exp (t * lam) ≤ Real.exp (t ^ 2 / 8 * V) := by
    calc ((Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ f σ - avgFin n f)).card : ℝ) /
            (2 : ℝ) ^ n * Real.exp (t * lam)
        = (((Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ f σ - avgFin n f)).card : ℝ) *
            Real.exp (t * lam)) / (2 : ℝ) ^ n := by ring
      _ ≤ (∑ σ : Fin n → Bool, Real.exp (t * (f σ - avgFin n f))) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right hmarkov (by positivity)
      _ ≤ Real.exp (t ^ 2 / 8 * ∑ i : Fin n, (c i) ^ 2) := hmgf
      _ ≤ Real.exp (t ^ 2 / 8 * V) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left hV (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg (-(t * lam)))
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at hmul
  convert hmul using 2
  dsimp [t]
  field_simp [hVpos.ne']
  ring

/-- Two-sided McDiarmid's bounded-differences inequality on `Fin n → Bool`. -/
theorem mcdiarmid_fin {n : ℕ} {f : (Fin n → Bool) → ℝ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i)
    (hbd : ∀ σ i b, |f σ - f (Function.update σ i b)| ≤ c i)
    {V : ℝ} (hVpos : 0 < V) (hV : ∑ i : Fin n, (c i) ^ 2 ≤ V)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ((Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ |f σ - avgFin n f|)).card : ℝ) /
        (2 : ℝ) ^ n ≤ 2 * Real.exp (-2 * lam ^ 2 / V) := by
  classical
  have hsub :
      Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ |f σ - avgFin n f|) ⊆
      Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ f σ - avgFin n f) ∪
      Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ (-f) σ - avgFin n (-f)) := by
    intro σ hσ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    have hneg_avg : avgFin n (-f) = -avgFin n f := by
      unfold avgFin
      simp [Finset.sum_neg_distrib, neg_div]
    rw [hneg_avg]
    rcases le_total 0 (f σ - avgFin n f) with h | h
    · left; rwa [abs_of_nonneg h] at hσ
    · right
      rw [abs_of_nonpos h] at hσ
      simp only [Pi.neg_apply]
      linarith
  have hcard :
      ((Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ |f σ - avgFin n f|)).card : ℝ) ≤
      ((Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ f σ - avgFin n f)).card : ℝ) +
      ((Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ (-f) σ - avgFin n (-f))).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hupper1 := mcdiarmid_fin_upper hc hbd hVpos hV hlam
  have hneg_bd : ∀ σ i b, |(-f) σ - (-f) (Function.update σ i b)| ≤ c i := fun σ i b => by
    have : (-f) σ - (-f) (Function.update σ i b) = -(f σ - f (Function.update σ i b)) := by
      simp [Pi.neg_apply]; ring
    rw [this, abs_neg]
    exact hbd σ i b
  have hupper2 := mcdiarmid_fin_upper hc hneg_bd hVpos hV hlam
  calc ((Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ |f σ - avgFin n f|)).card : ℝ) /
          (2 : ℝ) ^ n
      ≤ (((Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ f σ - avgFin n f)).card : ℝ) +
          ((Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ (-f) σ - avgFin n (-f))).card : ℝ)) /
          (2 : ℝ) ^ n := div_le_div_of_nonneg_right hcard (by positivity)
    _ = ((Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ f σ - avgFin n f)).card : ℝ) /
          (2 : ℝ) ^ n +
        ((Finset.univ.filter (fun σ : Fin n → Bool => lam ≤ (-f) σ - avgFin n (-f))).card : ℝ) /
          (2 : ℝ) ^ n := add_div _ _ _
    _ ≤ Real.exp (-2 * lam ^ 2 / V) + Real.exp (-2 * lam ^ 2 / V) := add_le_add hupper1 hupper2
    _ = 2 * Real.exp (-2 * lam ^ 2 / V) := by ring

/-! ### Infinite fair Rademacher product measure on `ℕ → Bool` -/

open MeasureTheory

/-- Fair Bernoulli(1/2) probability measure on `Bool`. -/
noncomputable def fairBoolMeasure : Measure Bool :=
  (2⁻¹ : ENNReal) • Measure.count

lemma fairBoolMeasure_singleton (b : Bool) : fairBoolMeasure {b} = (2⁻¹ : ENNReal) := by
  simp [fairBoolMeasure]

instance isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure where
  measure_univ := by
    have huniv : (Set.univ : Set Bool) = ↑({false, true} : Finset Bool) := by
      ext b; cases b <;> simp
    rw [huniv, fairBoolMeasure, Measure.smul_apply, smul_eq_mul, Measure.count_apply_finset]
    have hcard : ({false, true} : Finset Bool).card = 2 := by decide
    rw [hcard]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Infinite i.i.d. fair coin-flip probability measure on `ℕ → Bool`. -/
noncomputable def rademacherMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => fairBoolMeasure)

instance isProbabilityMeasure_rademacherMeasure : IsProbabilityMeasure rademacherMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => fairBoolMeasure)))

/-- Restriction map from `ℕ → Bool` to `Fin n → Bool`. -/
def restrictFin (n : ℕ) (η : ℕ → Bool) : Fin n → Bool :=
  fun i => η i.val

/-- The probability under `rademacherMeasure` of any finite cylinder event on the first `n`
coordinates equals its exact counting fraction on `Fin n → Bool`. -/
theorem rademacherMeasure_preimage_fin (n : ℕ) (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    rademacherMeasure {η : ℕ → Bool | P (restrictFin n η)} =
      ((Finset.univ.filter P).card : ENNReal) / (2 : ENNReal) ^ n := by
  classical
  let I : Finset ℕ := Finset.range n
  let e : (I → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun g i => g ⟨i.val, Finset.mem_range.mpr i.isLt⟩
      invFun := fun f x => f ⟨x.1, Finset.mem_range.mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let A : Set (I → Bool) := {g | P (e g)}
  have hpre : {η : ℕ → Bool | P (restrictFin n η)} = I.restrict ⁻¹' A := by
    ext η; rfl
  have hA_meas : MeasurableSet A := MeasurableSet.of_discrete
  rw [hpre, ← Measure.map_apply (Finset.measurable_restrict I) hA_meas]
  unfold rademacherMeasure
  rw [Measure.infinitePi_map_restrict]
  let S : Finset (I → Bool) := Finset.univ.filter (fun g : I → Bool => P (e g))
  have hA_eq : A = ⋃ g ∈ S, ({g} : Set (I → Bool)) := by
    ext g; simp [A, S]
  rw [hA_eq, measure_biUnion_finset]
  · have hsing : ∀ g : I → Bool,
        Measure.pi (fun _ : I => fairBoolMeasure) ({g} : Set (I → Bool)) =
          ((2 : ENNReal) ^ n)⁻¹ := by
      intro g
      have hpi : ({g} : Set (I → Bool)) = Set.univ.pi (fun i : I => {g i}) := by
        ext f; simp [funext_iff]
      rw [hpi, Measure.pi_pi]
      simp [fairBoolMeasure_singleton, I, ENNReal.inv_pow]
    have hcard : S.card = (Finset.univ.filter P).card := by
      refine Finset.card_bij (fun g _ => e g) ?_ ?_ ?_
      · intro g hg; simp [S] at hg ⊢; exact hg
      · intro g₁ _ g₂ _ h; exact e.injective h
      · intro f hf
        refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
        simp [S] at hf ⊢; simpa using hf
    simp only [hsing, Finset.sum_const, nsmul_eq_mul, hcard, div_eq_mul_inv]
  · intro g₁ _ g₂ _ hne
    exact Set.disjoint_singleton.mpr hne
  · intro g _
    exact MeasurableSet.singleton g

/-- Countable avoidance lemma: if a countable family of bad events `B m ⊆ (ℕ → Bool)` has
total Rademacher probability strictly less than `1`, then there exists a single deterministic
coin sequence `η : ℕ → Bool` avoiding `B m` for every `m : ℕ`. -/
theorem exists_avoiding_countable_bad_sets {B : ℕ → Set (ℕ → Bool)}
    (hsum : ∑' m : ℕ, rademacherMeasure (B m) < 1) :
    ∃ η : ℕ → Bool, ∀ m : ℕ, η ∉ B m := by
  have hunion_lt : rademacherMeasure (⋃ m : ℕ, B m) < 1 :=
    lt_of_le_of_lt (measure_iUnion_le B) hsum
  have hne : (⋃ m : ℕ, B m)ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    rw [hemp, measure_univ] at hunion_lt
    exact lt_irrefl 1 hunion_lt
  obtain ⟨η, hη⟩ := hne
  exact ⟨η, fun m hm => hη (Set.mem_iUnion.mpr ⟨m, hm⟩)⟩

/-- Helper for finite-cylinder expectation of a product of independent `Bool` coordinates:
if `k` factors `g i : Bool → ℝ` read pairwise distinct indices `idx i : Fin n`, then the
uniform expectation of `∏ i, g i (σ (idx i))` equals `∏ i, (g i false + g i true) / 2`. -/
theorem avgFin_prod_distinct_coords :
    ∀ {n k : ℕ} (idx : Fin k → Fin n), Function.Injective idx →
      ∀ (g : Fin k → Bool → ℝ),
      avgFin n (fun σ => ∏ i : Fin k, g i (σ (idx i))) =
        ∏ i : Fin k, (g i false + g i true) / 2 := by
  intro n
  induction n with
  | zero =>
    intro k idx _ g
    cases k with
    | zero => simp [avgFin_zero]
    | succ k' => exact Fin.elim0 (idx 0)
  | succ n ih =>
    intro k idx hidx g
    by_cases hhit : ∃ i₀ : Fin k, idx i₀ = 0
    · obtain ⟨i₀, hi₀⟩ := hhit
      have hcard : Fintype.card {i : Fin k // i ≠ i₀} = k - 1 := by
        simp [Fintype.card_subtype_compl]
      let restEquiv : {i : Fin k // i ≠ i₀} ≃ Fin (k - 1) :=
        Fintype.equivFinOfCardEq hcard
      let idx' : Fin (k - 1) → Fin n := fun j =>
        let i := (restEquiv.symm j).1
        (idx i).pred (fun h0 => (restEquiv.symm j).2 (hidx (h0.trans hi₀.symm)))
      have hidx' : Function.Injective idx' := by
        intro j₁ j₂ heq
        apply restEquiv.symm.injective
        apply Subtype.ext
        apply hidx
        have := congrArg Fin.succ heq
        simpa [idx', Fin.succ_pred] using this
      let g' : Fin (k - 1) → Bool → ℝ := fun j b => g (restEquiv.symm j).1 b
      have hfactor : ∀ (b : Bool) (τ : Fin n → Bool),
          (∏ i : Fin k, g i (consBool b τ (idx i))) =
            g i₀ b * ∏ j : Fin (k - 1), g' j (τ (idx' j)) := by
        intro b τ
        rw [← Finset.mul_prod_erase Finset.univ (fun i => g i (consBool b τ (idx i)))
          (Finset.mem_univ i₀)]
        rw [hi₀, consBool_zero]
        congr 1
        refine Finset.prod_bij (fun i hi => restEquiv ⟨i, (Finset.mem_erase.mp hi).1⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ heq
          exact congrArg Subtype.val (restEquiv.injective heq)
        · intro j _
          exact ⟨(restEquiv.symm j).1, Finset.mem_erase.mpr ⟨(restEquiv.symm j).2, Finset.mem_univ _⟩,
            by simp⟩
        · intro i hi
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          have hnz : idx i ≠ 0 := fun h0 => hne (hidx (h0.trans hi₀.symm))
          have hsucc : ((idx i).pred hnz).succ = idx i := Fin.succ_pred _ hnz
          dsimp only [g', idx']
          simp only [Equiv.symm_apply_apply]
          conv_lhs => rw [← hsucc]
          rw [consBool_succ]
      rw [avgFin_succ]
      have hinner : (fun τ : Fin n → Bool =>
          ((∏ i : Fin k, g i (consBool false τ (idx i))) +
            (∏ i : Fin k, g i (consBool true τ (idx i)))) / 2) =
          (fun τ : Fin n → Bool =>
            ((g i₀ false + g i₀ true) / 2) *
              ∏ j : Fin (k - 1), g' j (τ (idx' j))) := by
        ext τ
        rw [hfactor false τ, hfactor true τ]
        ring
      rw [hinner]
      have hpull : avgFin n (fun τ => ((g i₀ false + g i₀ true) / 2) *
            ∏ j : Fin (k - 1), g' j (τ (idx' j))) =
          ((g i₀ false + g i₀ true) / 2) *
            avgFin n (fun τ => ∏ j : Fin (k - 1), g' j (τ (idx' j))) := by
        unfold avgFin
        rw [← Finset.mul_sum, mul_div_assoc]
      rw [hpull, ih idx' hidx' g']
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (g i false + g i true) / 2)
        (Finset.mem_univ i₀)]
      congr 1
      symm
      refine Finset.prod_bij (fun i hi => restEquiv ⟨i, (Finset.mem_erase.mp hi).1⟩)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ heq
        exact congrArg Subtype.val (restEquiv.injective heq)
      · intro j _
        exact ⟨(restEquiv.symm j).1, Finset.mem_erase.mpr ⟨(restEquiv.symm j).2, Finset.mem_univ _⟩,
          by simp⟩
      · intro i _
        simp [g']
    · push Not at hhit
      let idx' : Fin k → Fin n := fun i => (idx i).pred (hhit i)
      have hidx' : Function.Injective idx' := by
        intro i₁ i₂ heq
        apply hidx
        have := congrArg Fin.succ heq
        simpa [idx', Fin.succ_pred] using this
      have hconst : ∀ (b : Bool) (τ : Fin n → Bool),
          (∏ i : Fin k, g i (consBool b τ (idx i))) =
            ∏ i : Fin k, g i (τ (idx' i)) := by
        intro b τ
        refine Finset.prod_congr rfl fun i _ => ?_
        have hsucc : (idx' i).succ = idx i := Fin.succ_pred _ (hhit i)
        conv_lhs => rw [← hsucc]
        rw [consBool_succ]
      rw [avgFin_succ]
      have hinner : (fun τ : Fin n → Bool =>
          ((∏ i : Fin k, g i (consBool false τ (idx i))) +
            (∏ i : Fin k, g i (consBool true τ (idx i)))) / 2) =
          (fun τ : Fin n → Bool => ∏ i : Fin k, g i (τ (idx' i))) := by
        ext τ
        rw [hconst false τ, hconst true τ]
        ring
      rw [hinner]
      exact ih idx' hidx' g

end TwinFreeLFunctions
