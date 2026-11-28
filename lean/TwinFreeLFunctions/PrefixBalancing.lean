import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Online Vector Prefix Balancing (Bárány–Doerr Type)

This file proves a self-contained linear-algebraic prefix balancing lemma (of Bárány–Doerr type):
given `M` vectors `v 0, …, v (M - 1) ∈ ℝ^{d'}` with sup-norm at most `R`, there exist signs
`δ : Fin M → ℤ` in `{1, -1}` such that every prefix sum `∑_{k < r} δ k • v k` has sup-norm
at most `2 * d' * R`.

The proof processes vectors sequentially, maintaining fractional coefficients `α k ∈ [-1, 1]`
with exact zero total `∑ α k • v k = 0` and at most `d'` free coordinates (`|α k| < 1`),
permanently freezing any coordinate that hits `±1`.
-/

namespace TwinFreeLFunctions

section PrefixBalancing

variable {d' M : ℕ} (v : Fin M → Fin d' → ℝ)

/-- The set of free coordinates strictly below `r`. -/
private noncomputable def freeSet (α : Fin M → ℝ) (r : ℕ) : Finset (Fin M) :=
  by
    classical
    exact Finset.univ.filter (fun k : Fin M => k.val < r ∧ |α k| < 1)

/-- Invariant maintained after processing the first `r` vectors. -/
private structure StepInv (α : Fin M → ℝ) (r : ℕ) : Prop where
  le_one : ∀ k : Fin M, |α k| ≤ 1
  zero_ge : ∀ k : Fin M, r ≤ k.val → α k = 0
  sum_zero : ∀ i : Fin d', ∑ k : Fin M, α k * v k i = 0
  card_free : (freeSet α r).card ≤ d'

/-- Single online step: process coordinate `r : Fin M`, preserving all frozen coordinates
(`|α k| = 1`) and all zero coordinates `k > r`, while keeping `≤ d'` free coordinates below `r + 1`. -/
private lemma online_step {α : Fin M → ℝ} {r : Fin M} (hα : StepInv v α r.val) :
    ∃ α' : Fin M → ℝ,
      StepInv v α' (r.val + 1) ∧
      (∀ k : Fin M, |α k| = 1 → α' k = α k) := by
  classical
  -- Candidate free set including the newly arrived coordinate `r` (which has `α r = 0`).
  let S : Finset (Fin M) := freeSet α (r.val + 1)
  have hS_sub : S ⊆ insert r (freeSet α r.val) := by
    intro k hk
    simp only [S, freeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hk ⊢
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk.1) with hlt | heq
    · exact Or.inr ⟨hlt, hk.2⟩
    · exact Or.inl (Fin.ext heq)
  have hS_card : S.card ≤ d' + 1 := by
    calc S.card ≤ (insert r (freeSet α r.val)).card := Finset.card_le_card hS_sub
      _ ≤ (freeSet α r.val).card + 1 := Finset.card_insert_le _ _
      _ ≤ d' + 1 := Nat.add_le_add_right hα.card_free 1
  -- Case 1: at most `d'` free coordinates already; keep `α` unchanged.
  by_cases hle : S.card ≤ d'
  · refine ⟨α, ⟨hα.le_one, fun k hk => hα.zero_ge k (by omega), hα.sum_zero, hle⟩, fun _ _ => rfl⟩
  -- Case 2: `S.card = d' + 1 > d'`, so there is a nontrivial linear dependence on `S`.
  have hgt : d' < S.card := Nat.lt_of_not_ge hle
  let T : (S → ℝ) →ₗ[ℝ] (Fin d' → ℝ) :=
    { toFun := fun w i => ∑ k : S, w k * v k.1 i
      map_add' := fun w₁ w₂ => by
        ext i
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    have hdom : Module.finrank ℝ (S → ℝ) = S.card := by
      simp [Fintype.card_coe]
    have hcod : Module.finrank ℝ (LinearMap.range T) ≤ d' := by
      calc Module.finrank ℝ (LinearMap.range T)
          ≤ Module.finrank ℝ (Fin d' → ℝ) := Submodule.finrank_le _
        _ = d' := by simp
    omega
  have hker_ne_bot : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hw_sum : ∀ i : Fin d', ∑ k : S, w k * v k.1 i = 0 := fun i => by
    have h0 : T w = 0 := LinearMap.mem_ker.mp hw_ker
    exact congrFun h0 i
  -- Nonempty set of active indices in `S` where `w k ≠ 0`.
  let Pos : Finset S := Finset.univ.filter (fun k : S => w k ≠ 0)
  have hPos_ne : Pos.Nonempty := by
    by_contra hemp
    apply hw_ne
    ext k
    by_contra hwk
    exact hemp ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hwk⟩⟩
  -- Positive step size to hit `±1` for each active `k ∈ Pos`.
  let stepLen : S → ℝ := fun k =>
    if 0 < w k then (1 - α k.1) / w k else (-1 - α k.1) / w k
  have hstepLen_pos : ∀ k ∈ Pos, 0 < stepLen k := by
    intro k hk
    have hwk : w k ≠ 0 := (Finset.mem_filter.mp hk).2
    have hlt1 : |α k.1| < 1 := (Finset.mem_filter.mp k.2).2.2
    have hα_bd := abs_lt.mp hlt1
    dsimp only [stepLen]
    split_ifs with hpos
    · exact div_pos (by linarith) hpos
    · have hneg : w k < 0 := lt_of_le_of_ne (not_lt.mp hpos) hwk
      exact div_pos_of_neg_of_neg (by linarith) hneg
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image Pos stepLen hPos_ne
  let t : ℝ := stepLen k₀
  have ht_pos : 0 < t := hstepLen_pos k₀ hk₀_mem
  let α' : Fin M → ℝ := fun k => if h : k ∈ S then α k + t * w ⟨k, h⟩ else α k
  refine ⟨α', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- `∀ k, |α' k| ≤ 1`
    intro k
    dsimp only [α']
    split_ifs with hk
    · have hlt1 : |α k| < 1 := (Finset.mem_filter.mp hk).2.2
      have hα_bd := abs_lt.mp hlt1
      by_cases hwk : w ⟨k, hk⟩ = 0
      · simp [hwk, hα.le_one k]
      · have hk_pos : ⟨k, hk⟩ ∈ Pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwk⟩
        have ht_le : t ≤ stepLen ⟨k, hk⟩ := hk₀_min ⟨k, hk⟩ hk_pos
        dsimp only [stepLen] at ht_le
        rw [abs_le]
        split_ifs at ht_le with hpos
        · have h1 : t * w ⟨k, hk⟩ ≤ 1 - α k := (le_div_iff₀ hpos).mp ht_le
          have h2 : 0 < t * w ⟨k, hk⟩ := mul_pos ht_pos hpos
          constructor <;> linarith
        · have hneg : w ⟨k, hk⟩ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hwk
          have h1 : -1 - α k ≤ t * w ⟨k, hk⟩ := (le_div_iff_of_neg hneg).mp ht_le
          have h2 : t * w ⟨k, hk⟩ < 0 := mul_neg_of_pos_of_neg ht_pos hneg
          constructor <;> linarith
    · exact hα.le_one k
  · -- `∀ k, r.val + 1 ≤ k.val → α' k = 0`
    intro k hk
    have hk_notS : k ∉ S := by
      simp only [S, freeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; omega
    dsimp only [α']
    rw [dite_eq_right_iff.mpr fun h => absurd h hk_notS]
    exact hα.zero_ge k (by omega)
  · -- `∀ i, ∑ k, α' k * v k i = 0`
    intro i
    have hsplit : ∑ k : Fin M, α' k * v k i =
        (∑ k : Fin M, α k * v k i) + t * (∑ k : S, w k * v k.1 i) := by
      have hsub : ∑ k : Fin M, α' k * v k i =
          ∑ k : Fin M, (α k * v k i + if h : k ∈ S then t * w ⟨k, h⟩ * v k i else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [α']
        split_ifs with h <;> ring
      rw [hsub, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin M => k ∈ S)]
      have hzero_out :
          ∑ k ∈ Finset.univ.filter (fun k : Fin M => k ∉ S),
            (if h : k ∈ S then t * w ⟨k, h⟩ * v k i else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hnot : k ∉ S := (Finset.mem_filter.mp hk).2
        simp [hnot]
      rw [hzero_out, add_zero]
      symm
      refine Finset.sum_bij (fun (k : S) _ => k.1) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k.1, k.2⟩
      · intro k₁ _ k₂ _ heq; exact Subtype.ext heq
      · intro k hk
        exact ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩
      · intro k _
        simp only [k.2, ↓reduceDIte]
        ring
    rw [hsplit, hα.sum_zero i, hw_sum i, mul_zero, add_zero]
  · -- `(freeSet α' (r.val + 1)).card ≤ d'`
    have hk₀_frozen : |α' k₀.1| = 1 := by
      have hwk₀ : w k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
      dsimp only [α']
      simp only [k₀.2, ↓reduceDIte]
      dsimp only [t, stepLen]
      split_ifs with hpos
      · have hcancel : (1 - α k₀.1) / w k₀ * w k₀ = 1 - α k₀.1 := div_mul_cancel₀ _ hwk₀
        have : α k₀.1 + (1 - α k₀.1) / w k₀ * w k₀ = 1 := by linarith
        rw [this, abs_one]
      · have hcancel : (-1 - α k₀.1) / w k₀ * w k₀ = -1 - α k₀.1 := div_mul_cancel₀ _ hwk₀
        have : α k₀.1 + (-1 - α k₀.1) / w k₀ * w k₀ = -1 := by linarith
        rw [this, abs_neg, abs_one]
    have hfree_sub : freeSet α' (r.val + 1) ⊆ S.erase k₀.1 := by
      intro k hk
      simp only [freeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro heq
        rw [heq, hk₀_frozen] at hk
        exact lt_irrefl 1 hk.2
      · by_contra hk_notS
        have hα'k : α' k = α k := by simp [α', hk_notS]
        rw [hα'k] at hk
        exact hk_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.1, hk.2⟩)
    calc (freeSet α' (r.val + 1)).card
        ≤ (S.erase k₀.1).card := Finset.card_le_card hfree_sub
      _ = S.card - 1 := Finset.card_erase_of_mem k₀.2
      _ ≤ d' := by omega
  · -- Frozen coordinates stay fixed.
    intro k hk_eq1
    have hk_notS : k ∉ S := by
      simp only [S, freeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; linarith [h.2]
    simp [α', hk_notS]

/-- History of fractional vectors through step `r ≤ M`, with frozen coordinates monotone. -/
private structure StepHist (r : ℕ) where
  vec : (s : ℕ) → s ≤ r → (Fin M → ℝ)
  inv : ∀ s (hs : s ≤ r), StepInv v (vec s hs) s
  mono : ∀ s₁ (hs₁ : s₁ ≤ r) s₂ (hs₂ : s₂ ≤ r), s₁ ≤ s₂ →
    ∀ k : Fin M, |vec s₁ hs₁ k| = 1 → vec s₂ hs₂ k = vec s₁ hs₁ k

private lemma exists_stepHist : ∀ r : ℕ, r ≤ M → Nonempty (StepHist v r)
  | 0, _ => by
      refine ⟨⟨fun _ _ _ => 0, ?_, ?_⟩⟩
      · intro s hs
        have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
        subst hs0
        refine ⟨fun _ => by norm_num, fun _ _ => rfl, fun _ => by simp, ?_⟩
        have : freeSet (fun _ : Fin M => (0 : ℝ)) 0 = ∅ := by
          ext k; simp [freeSet]
        rw [this, Finset.card_empty]
        exact Nat.zero_le _
      · intro _ _ _ _ _ _ _; rfl
  | r + 1, hr => by
      obtain ⟨H⟩ := exists_stepHist r (Nat.le_of_succ_le hr)
      have hαr : StepInv v (H.vec r le_rfl) r := H.inv r le_rfl
      obtain ⟨α', hα', hfreeze⟩ := online_step v (r := ⟨r, hr⟩) hαr
      refine ⟨⟨fun s hs => if h : s ≤ r then H.vec s h else α', ?_, ?_⟩⟩
      · intro s hs
        split_ifs with h
        · exact H.inv s h
        · have hsr : s = r + 1 := by omega
          subst hsr
          exact hα'
      · intro s₁ hs₁ s₂ hs₂ hs12 k hk1
        by_cases h1 : s₁ ≤ r
        · by_cases h2 : s₂ ≤ r
          · simp only [h1, h2, ↓reduceDIte] at hk1 ⊢
            exact H.mono s₁ h1 s₂ h2 hs12 k hk1
          · simp only [h1, h2, ↓reduceDIte] at hk1 ⊢
            have heq := H.mono s₁ h1 r le_rfl h1 k hk1
            have hkr : |H.vec r le_rfl k| = 1 := by rw [heq]; exact hk1
            rw [hfreeze k hkr, heq]
        · have h2 : ¬ s₂ ≤ r := by omega
          simp only [h1, h2, ↓reduceDIte]

/-- **Online Vector Prefix Balancing Theorem (Bárány–Doerr):**
Given `M` vectors `v 0, …, v (M - 1) ∈ ℝ^{d'}` with `∀ k i, |v k i| ≤ R` (`R ≥ 0`),
there exist signs `δ : Fin M → ℤ` in `{1, -1}` such that every prefix sum satisfies
`|∑_{k < r} (δ k : ℝ) * v k i| ≤ 2 * d' * R` for all `r ≤ M` and `i : Fin d'`. -/
theorem online_prefix_balancing {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ (k : Fin M) (i : Fin d'), |v k i| ≤ R) :
    ∃ δ : Fin M → ℤ,
      (∀ k : Fin M, δ k = 1 ∨ δ k = -1) ∧
      ∀ (r : ℕ), r ≤ M → ∀ i : Fin d',
        |∑ k ∈ Finset.univ.filter (fun k : Fin M => k.val < r), (δ k : ℝ) * v k i| ≤
          2 * (d' : ℝ) * R := by
  classical
  obtain ⟨H⟩ := exists_stepHist v M le_rfl
  let αM : Fin M → ℝ := H.vec M le_rfl
  let δ : Fin M → ℤ := fun k => if 0 ≤ αM k then 1 else -1
  refine ⟨δ, fun k => by dsimp only [δ]; split_ifs <;> simp, ?_⟩
  intro r hr i
  let αr : Fin M → ℝ := H.vec r hr
  have hinv_r : StepInv v αr r := H.inv r hr
  -- Exact zero sum of `αr` over coordinates `< r` (since `αr k = 0` for `k ≥ r`).
  have hsum_r : ∑ k ∈ Finset.univ.filter (fun k : Fin M => k.val < r), αr k * v k i = 0 := by
    have hfull := hinv_r.sum_zero i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin M => k.val < r)] at hfull
    have hrest : ∑ k ∈ Finset.univ.filter (fun k : Fin M => ¬ k.val < r), αr k * v k i = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hge : r ≤ k.val := Nat.le_of_not_lt (Finset.mem_filter.mp hk).2
      rw [hinv_r.zero_ge k hge, zero_mul]
    linarith
  -- Subtract zero (`hsum_r`) and observe frozen coordinates vanish identically.
  have hrew :
      ∑ k ∈ Finset.univ.filter (fun k : Fin M => k.val < r), (δ k : ℝ) * v k i =
      ∑ k ∈ freeSet αr r, ((δ k : ℝ) - αr k) * v k i := by
    have hsub :
        ∑ k ∈ Finset.univ.filter (fun k : Fin M => k.val < r), (δ k : ℝ) * v k i =
        ∑ k ∈ Finset.univ.filter (fun k : Fin M => k.val < r), ((δ k : ℝ) - αr k) * v k i := by
      rw [← sub_zero (∑ k ∈ Finset.univ.filter (fun k : Fin M => k.val < r), (δ k : ℝ) * v k i),
          ← hsum_r, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsub]
    symm
    refine Finset.sum_subset (fun k hk => ?_) (fun k hk hnot => ?_)
    · simp only [freeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.1
    · have hklt : k.val < r := (Finset.mem_filter.mp hk).2
      have hnotlt : ¬ |αr k| < 1 := fun hlt =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hklt, hlt⟩)
      have heq1 : |αr k| = 1 := le_antisymm (hinv_r.le_one k) (not_lt.mp hnotlt)
      have hstay : αM k = αr k := H.mono r hr M le_rfl hr k heq1
      have hδeq : (δ k : ℝ) = αr k := by
        dsimp only [δ]
        rw [hstay]
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq1 with h1 | hm1
        · rw [h1]; norm_num
        · rw [hm1]; norm_num
      rw [hδeq, sub_self, zero_mul]
  rw [hrew]
  calc |∑ k ∈ freeSet αr r, ((δ k : ℝ) - αr k) * v k i|
      ≤ ∑ k ∈ freeSet αr r, |((δ k : ℝ) - αr k) * v k i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ freeSet αr r, (2 * R) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        have hδ1 : |(δ k : ℝ)| ≤ 1 := by
          dsimp only [δ]; split_ifs <;> norm_num
        have hdiff : |(δ k : ℝ) - αr k| ≤ 2 := by
          calc |(δ k : ℝ) - αr k| ≤ |(δ k : ℝ)| + |αr k| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add hδ1 (hinv_r.le_one k)
            _ = 2 := by norm_num
        exact mul_le_mul hdiff (hv k i) (abs_nonneg _) (by norm_num)
    _ = ((freeSet αr r).card : ℝ) * (2 * R) := by simp
    _ ≤ (d' : ℝ) * (2 * R) := by
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hinv_r.card_free) (by linarith)
    _ = 2 * (d' : ℝ) * R := by ring

end PrefixBalancing

end TwinFreeLFunctions
