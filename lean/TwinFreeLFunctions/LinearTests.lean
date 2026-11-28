import TwinFreeLFunctions.TwinEdges
import TwinFreeLFunctions.PrefixBalancing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Dyadic Block Partitioning and Balancing Countable Linear Prime Tests

This file partitions large twin-prime starts (`p > 7`) into consecutive blocks of size
`hDyad m = max 1 ⌈exp(√(log (2^m)))⌉` inside each dyad `[2^m, 2^{m+1})`.

Given any initial coin assignment `η : ℕ → Bool` and any countable family `b : ℕ → ℕ → ℂ`
of bounded functions, applying `online_prefix_balancing` on each dyad produces block-flip
signs `δ` (independent of `x`, depending on `η` and `b`) such that the combined sign
`ε(p) = δ(block(p)) * ηSign(p)` makes
`∑_{p ≤ N, p prime} (w(ε, p) - 1) * b j p = O_{j, ε}((N + 1) ^ ε)`
for every `j : ℕ` and every `ε > 0`.
-/

namespace TwinFreeLFunctions

/-! ### Dyadic block sizes and elementary growth bounds -/

/-- Block length in dyad `m` (`[2^m, 2^{m+1})`): `max 1 ⌈exp(√(log(2^m)))⌉`. -/
noncomputable def hDyad (m : ℕ) : ℕ :=
  max 1 (Nat.ceil (Real.exp (Real.sqrt (Real.log ((2 : ℝ) ^ m)))))

lemma hDyad_pos (m : ℕ) : 0 < hDyad m := by
  unfold hDyad
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma hDyad_mono : Monotone hDyad := by
  intro m₁ m₂ hle
  unfold hDyad
  apply max_le_max_left 1
  apply Nat.ceil_mono
  apply Real.exp_le_exp.mpr
  apply Real.sqrt_le_sqrt
  apply Real.log_le_log (by positivity)
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle

lemma exp_sqrt_log_le_hDyad (m : ℕ) :
    Real.exp (Real.sqrt (Real.log ((2 : ℝ) ^ m))) ≤ (hDyad m : ℝ) := by
  unfold hDyad
  calc Real.exp (Real.sqrt (Real.log ((2 : ℝ) ^ m)))
      ≤ (Nat.ceil (Real.exp (Real.sqrt (Real.log ((2 : ℝ) ^ m)))) : ℝ) := Nat.le_ceil _
    _ ≤ ((max 1 (Nat.ceil (Real.exp (Real.sqrt (Real.log ((2 : ℝ) ^ m))))) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_max_right _ _)

lemma hDyad_le_exp_add_one (m : ℕ) :
    (hDyad m : ℝ) ≤ Real.exp (Real.sqrt (Real.log ((2 : ℝ) ^ m))) + 1 := by
  have hexp1 : (1 : ℝ) ≤ Real.exp (Real.sqrt (Real.log ((2 : ℝ) ^ m))) :=
    Real.one_le_exp (Real.sqrt_nonneg _)
  have hceil_ge : 1 ≤ Nat.ceil (Real.exp (Real.sqrt (Real.log ((2 : ℝ) ^ m)))) := by
    exact_mod_cast hexp1.trans (Nat.le_ceil _)
  unfold hDyad
  rw [max_eq_right hceil_ge]
  exact le_of_lt (Nat.ceil_lt_add_one (by linarith))

lemma hDyad_le_two_exp (m : ℕ) :
    (hDyad m : ℝ) ≤ 2 * Real.exp (Real.sqrt (Real.log ((2 : ℝ) ^ m))) := by
  have hexp1 : (1 : ℝ) ≤ Real.exp (Real.sqrt (Real.log ((2 : ℝ) ^ m))) :=
    Real.one_le_exp (Real.sqrt_nonneg _)
  linarith [hDyad_le_exp_add_one m]

/-- Elementary subpolynomial bound: for every `ε > 0`, there is a constant `C > 0` such that
`(Nat.log 2 (N + 1) + 1)^2 * hDyad (Nat.log 2 (N + 1)) ≤ C * (N + 1)^ε` for all `N : ℕ`. -/
theorem dyad_factor_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ((Nat.log 2 (N + 1) + 1 : ℝ) ^ 2) * (hDyad (Nat.log 2 (N + 1)) : ℝ) ≤
        C * ((N + 1 : ℝ) ^ ε) := by
  -- Use `√u ≤ (ε/2) u + 1/(2ε)` and `u ≤ (4/ε) exp((ε/4) u)`.
  let uOf : ℕ → ℝ := fun N => Real.log (N + 1 : ℝ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := 4 / (ε * Real.log 2) + 1
  let C : ℝ := 2 * A ^ 2 * Real.exp (1 / (2 * ε))
  have hA_pos : 0 < A := by positivity
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun N => ?_⟩
  let m := Nat.log 2 (N + 1)
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hpow_le : (2 : ℝ) ^ m ≤ (N + 1 : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero N)
  have hlog_pow_le : Real.log ((2 : ℝ) ^ m) ≤ uOf N :=
    Real.log_le_log (by positivity) hpow_le
  have hu_nonneg : 0 ≤ uOf N := Real.log_nonneg (by exact_mod_cast Nat.succ_pos N)
  have hm_le_u : (m : ℝ) ≤ uOf N / Real.log 2 := by
    have : (m : ℝ) * Real.log 2 ≤ uOf N := by
      simpa [Real.log_pow] using hlog_pow_le
    exact (le_div_iff₀ hlog2_pos).mpr this
  -- Bound `hDyad m ≤ 2 * exp((ε/2) u + 1/(2ε))`.
  have hsqrt : Real.sqrt (Real.log ((2 : ℝ) ^ m)) ≤ (ε / 2) * uOf N + 1 / (2 * ε) := by
    have hs1 : Real.sqrt (Real.log ((2 : ℝ) ^ m)) ≤ Real.sqrt (uOf N) :=
      Real.sqrt_le_sqrt hlog_pow_le
    have hsq : 0 ≤ (Real.sqrt (ε / 2) * Real.sqrt (uOf N) - 1 / Real.sqrt (2 * ε)) ^ 2 :=
      sq_nonneg _
    have hs2 : Real.sqrt (uOf N) ≤ (ε / 2) * uOf N + 1 / (2 * ε) := by
      have hsq1 : (Real.sqrt (ε / 2)) ^ 2 = ε / 2 := Real.sq_sqrt (by positivity)
      have hsq2 : (Real.sqrt (uOf N)) ^ 2 = uOf N := Real.sq_sqrt hu_nonneg
      have hsq3 : (Real.sqrt (2 * ε)) ^ 2 = 2 * ε := Real.sq_sqrt (by positivity)
      have hprod : Real.sqrt (ε / 2) / Real.sqrt (2 * ε) = 1 / 2 := by
        rw [← Real.sqrt_div (by positivity)]
        have : (ε / 2) / (2 * ε) = (1 / 2) ^ 2 := by field_simp
        rw [this, Real.sqrt_sq (by norm_num)]
      have hexpand :
          (Real.sqrt (ε / 2) * Real.sqrt (uOf N) - 1 / Real.sqrt (2 * ε)) ^ 2 =
          (ε / 2) * uOf N + 1 / (2 * ε) - Real.sqrt (uOf N) := by
        have hcross : 2 * (Real.sqrt (ε / 2) * Real.sqrt (uOf N)) * (1 / Real.sqrt (2 * ε)) =
            Real.sqrt (uOf N) := by
          calc 2 * (Real.sqrt (ε / 2) * Real.sqrt (uOf N)) * (1 / Real.sqrt (2 * ε))
              = 2 * (Real.sqrt (ε / 2) / Real.sqrt (2 * ε)) * Real.sqrt (uOf N) := by ring
            _ = 2 * (1 / 2) * Real.sqrt (uOf N) := by rw [hprod]
            _ = Real.sqrt (uOf N) := by ring
        calc (Real.sqrt (ε / 2) * Real.sqrt (uOf N) - 1 / Real.sqrt (2 * ε)) ^ 2
            = (Real.sqrt (ε / 2)) ^ 2 * (Real.sqrt (uOf N)) ^ 2 +
              1 / (Real.sqrt (2 * ε)) ^ 2 -
              2 * (Real.sqrt (ε / 2) * Real.sqrt (uOf N)) * (1 / Real.sqrt (2 * ε)) := by ring
          _ = (ε / 2) * uOf N + 1 / (2 * ε) - Real.sqrt (uOf N) := by
              rw [hsq1, hsq2, hsq3, hcross]
      linarith
    exact hs1.trans hs2
  have hh_bd : (hDyad m : ℝ) ≤ 2 * Real.exp (1 / (2 * ε)) * Real.exp ((ε / 2) * uOf N) := by
    calc (hDyad m : ℝ) ≤ 2 * Real.exp (Real.sqrt (Real.log ((2 : ℝ) ^ m))) := hDyad_le_two_exp m
      _ ≤ 2 * Real.exp ((ε / 2) * uOf N + 1 / (2 * ε)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsqrt) (by norm_num)
      _ = 2 * Real.exp (1 / (2 * ε)) * Real.exp ((ε / 2) * uOf N) := by
          rw [Real.exp_add]; ring
  -- Bound `m + 1 ≤ A * exp((ε / 4) * u)`.
  have hu_le_exp : uOf N ≤ (4 / ε) * Real.exp ((ε / 4) * uOf N) := by
    have h1 := Real.add_one_le_exp ((ε / 4) * uOf N)
    have h2 : (ε / 4) * uOf N ≤ Real.exp ((ε / 4) * uOf N) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 / ε)
    have hcancel : (4 / ε) * ((ε / 4) * uOf N) = uOf N := by field_simp
    linarith
  have hm1_le : (m : ℝ) + 1 ≤ A * Real.exp ((ε / 4) * uOf N) := by
    have hexp1 : 1 ≤ Real.exp ((ε / 4) * uOf N) := Real.one_le_exp (by positivity)
    calc (m : ℝ) + 1 ≤ uOf N / Real.log 2 + 1 := by linarith
      _ ≤ ((4 / ε) * Real.exp ((ε / 4) * uOf N)) / Real.log 2 +
            1 * Real.exp ((ε / 4) * uOf N) :=
          add_le_add (div_le_div_of_nonneg_right hu_le_exp hlog2_pos.le) (by linarith)
      _ = A * Real.exp ((ε / 4) * uOf N) := by dsimp [A]; ring
  have hm1_sq : ((m : ℝ) + 1) ^ 2 ≤ A ^ 2 * Real.exp ((ε / 2) * uOf N) := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) hm1_le 2
    calc ((m : ℝ) + 1) ^ 2 ≤ (A * Real.exp ((ε / 4) * uOf N)) ^ 2 := hsq
      _ = A ^ 2 * (Real.exp ((ε / 4) * uOf N) * Real.exp ((ε / 4) * uOf N)) := by ring
      _ = A ^ 2 * Real.exp ((ε / 2) * uOf N) := by
          rw [← Real.exp_add]; congr 2; ring
  -- Combine both factors and rewrite `exp(ε * log(N + 1)) = (N + 1)^ε`.
  calc ((m : ℝ) + 1) ^ 2 * (hDyad m : ℝ)
      ≤ (A ^ 2 * Real.exp ((ε / 2) * uOf N)) *
          (2 * Real.exp (1 / (2 * ε)) * Real.exp ((ε / 2) * uOf N)) :=
        mul_le_mul hm1_sq hh_bd (Nat.cast_nonneg _) (by positivity)
    _ = C * (Real.exp ((ε / 2) * uOf N) * Real.exp ((ε / 2) * uOf N)) := by dsimp [C]; ring
    _ = C * Real.exp (ε * uOf N) := by rw [← Real.exp_add]; congr 2; ring
    _ = C * ((N + 1 : ℝ) ^ ε) := by
        rw [Real.rpow_def_of_pos hN1_pos]
        congr 2; dsimp [uOf]; ring

/-! ### Sorting large twin starts inside each dyad and partitioning into blocks -/

/-- The sorted list of all large twin-prime starts in the dyad `[2^m, 2^{m+1})`. -/
def dyadTwinStarts (m : ℕ) : List ℕ :=
  ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter IsLargeTwinStart).sort (· ≤ ·)

lemma mem_dyadTwinStarts_iff {m p : ℕ} :
    p ∈ dyadTwinStarts m ↔ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1) ∧ IsLargeTwinStart p := by
  simp [dyadTwinStarts, Finset.mem_sort, Finset.mem_filter, Finset.mem_Ico, and_assoc]

lemma dyadTwinStarts_nodup (m : ℕ) : (dyadTwinStarts m).Nodup :=
  Finset.sort_nodup _ _

lemma dyadTwinStarts_sorted_lt (m : ℕ) : (dyadTwinStarts m).Pairwise (· < ·) :=
  ((Finset.pairwise_sort _ _).and (dyadTwinStarts_nodup m)).imp (fun h => lt_of_le_of_ne h.1 h.2)

lemma dyadTwinStarts_length_le (m : ℕ) : (dyadTwinStarts m).length ≤ 2 ^ m := by
  have h1 : (dyadTwinStarts m).length =
      ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter IsLargeTwinStart).card :=
    Finset.length_sort _
  rw [h1]
  calc ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter IsLargeTwinStart).card
      ≤ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card := Finset.card_filter_le _ _
    _ = 2 ^ (m + 1) - 2 ^ m := Nat.card_Ico _ _
    _ = 2 ^ m := by rw [pow_succ]; omega

/-- Number of consecutive blocks of length at most `hDyad m` in dyad `m`. -/
noncomputable def numBlocks (m : ℕ) : ℕ :=
  ((dyadTwinStarts m).length + hDyad m - 1) / hDyad m

lemma div_hDyad_lt_numBlocks {m idx : ℕ} (hidx : idx < (dyadTwinStarts m).length) :
    idx / hDyad m < numBlocks m := by
  unfold numBlocks
  have hh : 0 < hDyad m := hDyad_pos m
  rw [Nat.div_lt_iff_lt_mul hh]
  have h1 : idx / hDyad m * hDyad m ≤ idx := Nat.div_mul_le_self idx (hDyad m)
  have h2 : idx + 1 ≤ (dyadTwinStarts m).length := hidx
  have h3 : (dyadTwinStarts m).length + hDyad m - 1 <
      ((dyadTwinStarts m).length + hDyad m - 1) / hDyad m * hDyad m + hDyad m := by
    have := Nat.lt_div_mul_add (a := (dyadTwinStarts m).length + hDyad m - 1) hh
    linarith
  have h4 : (idx / hDyad m + 1) * hDyad m ≤
      ((dyadTwinStarts m).length + hDyad m - 1) / hDyad m * hDyad m := by
    have hle : idx / hDyad m + 1 ≤ ((dyadTwinStarts m).length + hDyad m - 1) / hDyad m := by
      have : idx / hDyad m * hDyad m + hDyad m ≤ (dyadTwinStarts m).length + hDyad m - 1 := by omega
      have hdiv := Nat.div_le_div_right (c := hDyad m) this
      rw [Nat.add_div_right _ hh, Nat.mul_div_cancel _ hh] at hdiv
      exact hdiv
    exact Nat.mul_le_mul_right _ hle
  omega

lemma numBlocks_le (m : ℕ) : numBlocks m ≤ 2 ^ m / hDyad m + 1 := by
  unfold numBlocks
  have hh : 0 < hDyad m := hDyad_pos m
  have hlen := dyadTwinStarts_length_le m
  have hle : (dyadTwinStarts m).length + hDyad m - 1 ≤ 2 ^ m + hDyad m := by omega
  calc ((dyadTwinStarts m).length + hDyad m - 1) / hDyad m
      ≤ (2 ^ m + hDyad m) / hDyad m := Nat.div_le_div_right hle
    _ = 2 ^ m / hDyad m + 1 := Nat.add_div_right _ hh

/-- The indices within `dyadTwinStarts m` belonging to block `blk`. -/
noncomputable def blockIndices (m : ℕ) (blk : Fin (numBlocks m)) :
    Finset (Fin (dyadTwinStarts m).length) :=
  Finset.univ.filter (fun idx => idx.val / hDyad m = blk.val)

lemma card_blockIndices_le (m : ℕ) (blk : Fin (numBlocks m)) :
    (blockIndices m blk).card ≤ hDyad m := by
  have hinj : Set.InjOn (fun idx : Fin (dyadTwinStarts m).length => idx.val % hDyad m)
      (blockIndices m blk : Set (Fin (dyadTwinStarts m).length)) := by
    intro a ha b hb heq
    have ha' : a.val / hDyad m = blk.val := (Finset.mem_filter.mp ha).2
    have hb' : b.val / hDyad m = blk.val := (Finset.mem_filter.mp hb).2
    dsimp only at heq
    apply Fin.ext
    have h1 := Nat.div_add_mod a.val (hDyad m)
    have h2 := Nat.div_add_mod b.val (hDyad m)
    rw [ha'] at h1
    rw [hb'] at h2
    omega
  have hsub : (blockIndices m blk).image (fun idx => idx.val % hDyad m) ⊆
      Finset.range (hDyad m) := by
    intro x hx
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.mod_lt _ (hDyad_pos m))
  calc (blockIndices m blk).card
      = ((blockIndices m blk).image (fun idx => idx.val % hDyad m)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (hDyad m)).card := Finset.card_le_card hsub
    _ = hDyad m := Finset.card_range _

/-- Every large twin start `p` lies in `dyadTwinStarts (Nat.log 2 p)`. -/
lemma mem_dyadTwinStarts_log {p : ℕ} (hp : IsLargeTwinStart p) :
    p ∈ dyadTwinStarts (Nat.log 2 p) := by
  rw [mem_dyadTwinStarts_iff]
  have hp0 : p ≠ 0 := by have := hp.1; omega
  exact ⟨Nat.pow_log_le_self 2 hp0, Nat.lt_pow_succ_log_self (by norm_num) p, hp⟩

/-- The unique index of a large twin start `p` inside `dyadTwinStarts (Nat.log 2 p)`. -/
noncomputable def twinIdxFin (p : ℕ) (hp : IsLargeTwinStart p) :
    Fin (dyadTwinStarts (Nat.log 2 p)).length :=
  ⟨(dyadTwinStarts (Nat.log 2 p)).idxOf p,
    List.idxOf_lt_length_iff.mpr (mem_dyadTwinStarts_log hp)⟩

/-- The unique block index of a large twin start `p` inside dyad `Nat.log 2 p`. -/
noncomputable def twinBlockFin (p : ℕ) (hp : IsLargeTwinStart p) :
    Fin (numBlocks (Nat.log 2 p)) :=
  ⟨(twinIdxFin p hp).val / hDyad (Nat.log 2 p),
    div_hDyad_lt_numBlocks (twinIdxFin p hp).isLt⟩

lemma twinIdxFin_getElem {m : ℕ} (idx : Fin (dyadTwinStarts m).length) :
    let p := (dyadTwinStarts m)[idx.val]
    have hp : IsLargeTwinStart p := (mem_dyadTwinStarts_iff.mp (List.getElem_mem idx.isLt)).2.2
    Nat.log 2 p = m ∧ (twinIdxFin p hp).val = idx.val := by
  intro p hp
  have hmem := mem_dyadTwinStarts_iff.mp (List.getElem_mem idx.isLt)
  have hlog : Nat.log 2 p = m := Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩) |>.mpr
    ⟨hmem.1, hmem.2.1⟩
  refine ⟨hlog, ?_⟩
  dsimp only [twinIdxFin]
  have hget : (dyadTwinStarts m).idxOf ((dyadTwinStarts m)[idx.val]) = idx.val :=
    List.Nodup.idxOf_getElem (dyadTwinStarts_nodup m) idx.val idx.isLt
  simpa [p, hlog] using hget

/-- Combined twin sign `ε(p) = δ(m(p), blk(p)) * ηSign(p)` from block flips `δ` and initial coins `η`. -/
noncomputable def combinedSign (δ : (m : ℕ) → Fin (numBlocks m) → ℤ) (η : ℕ → Bool) (p : ℕ) : ℤ :=
  if hp : IsLargeTwinStart p then
    δ (Nat.log 2 p) (twinBlockFin p hp) * boolToSign (η p)
  else 1

lemma combinedSign_isSignFn {δ : (m : ℕ) → Fin (numBlocks m) → ℤ}
    (hδ : ∀ m blk, δ m blk = 1 ∨ δ m blk = -1) (η : ℕ → Bool) :
    IsSignFn (combinedSign δ η) := by
  intro p
  unfold combinedSign
  split_ifs with hp
  · rcases hδ (Nat.log 2 p) (twinBlockFin p hp) with h1 | h1 <;>
    rcases boolToSign_eq_one_or_neg_one (η p) with h2 | h2 <;>
    simp [h1, h2]
  · exact Or.inl rfl

private lemma dep_fin_congr {F : ℕ → ℕ} (f : (m : ℕ) → Fin (F m) → ℤ)
    {m₁ m₂ : ℕ} (hm : m₁ = m₂) {b₁ : Fin (F m₁)} {b₂ : Fin (F m₂)} (hb : b₁.val = b₂.val) :
    f m₁ b₁ = f m₂ b₂ := by
  subst hm
  congr 1
  exact Fin.ext hb

lemma combinedSign_at_dyad_idx (δ : (m : ℕ) → Fin (numBlocks m) → ℤ) (η : ℕ → Bool)
    {m : ℕ} (idx : Fin (dyadTwinStarts m).length) :
    combinedSign δ η ((dyadTwinStarts m)[idx.val]) =
      δ m ⟨idx.val / hDyad m, div_hDyad_lt_numBlocks idx.isLt⟩ *
        boolToSign (η ((dyadTwinStarts m)[idx.val])) := by
  let p := (dyadTwinStarts m)[idx.val]
  have hp : IsLargeTwinStart p := (mem_dyadTwinStarts_iff.mp (List.getElem_mem idx.isLt)).2.2
  obtain ⟨hlog, hidx⟩ := twinIdxFin_getElem idx
  unfold combinedSign
  simp only [show IsLargeTwinStart (dyadTwinStarts m)[idx.val] from hp, ↓reduceDIte]
  congr 1
  refine dep_fin_congr δ hlog ?_
  dsimp only [twinBlockFin]
  rw [hidx, hlog]

/-! ### Existence of balancing block flips for any countable family of bounded tests -/

/-- A countable family of complex test functions on `ℕ` is bounded if each test is uniformly bounded. -/
def IsBoundedTestFamily (b : ℕ → ℕ → ℂ) : Prop :=
  ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖b j n‖ ≤ B

/-- Positive uniform bound `≥ 1` for the `j`-th test in a bounded family. -/
noncomputable def testBound {b : ℕ → ℕ → ℂ} (hb : IsBoundedTestFamily b) (j : ℕ) : ℝ :=
  max 1 (Classical.choose (hb j))

lemma one_le_testBound {b : ℕ → ℕ → ℂ} (hb : IsBoundedTestFamily b) (j : ℕ) :
    1 ≤ testBound hb j :=
  le_max_left _ _

lemma norm_le_testBound {b : ℕ → ℕ → ℂ} (hb : IsBoundedTestFamily b) (j n : ℕ) :
    ‖b j n‖ ≤ testBound hb j :=
  ((Classical.choose_spec (hb j)).2 n).trans (le_max_right _ _)

/-- Rescaled test function with uniform sup-norm `≤ 1`. -/
noncomputable def normTest {b : ℕ → ℕ → ℂ} (hb : IsBoundedTestFamily b) (j n : ℕ) : ℂ :=
  b j n / (testBound hb j : ℂ)

lemma norm_normTest_le_one {b : ℕ → ℕ → ℂ} (hb : IsBoundedTestFamily b) (j n : ℕ) :
    ‖normTest hb j n‖ ≤ 1 := by
  unfold normTest
  have hB : 0 < testBound hb j := lt_of_lt_of_le zero_lt_one (one_le_testBound hb j)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hB.le, div_le_one hB]
  exact norm_le_testBound hb j n

/-- Complex block sum for test `j` on block `blk` of dyad `m` under initial coins `η`. -/
noncomputable def complexBlockSum {b : ℕ → ℕ → ℂ} (hb : IsBoundedTestFamily b)
    (η : ℕ → Bool) (m : ℕ) (blk : Fin (numBlocks m)) (j : ℕ) : ℂ :=
  ∑ idx ∈ blockIndices m blk,
    (boolToSign (η ((dyadTwinStarts m)[idx.val])) : ℂ) *
      (normTest hb j ((dyadTwinStarts m)[idx.val]) -
        normTest hb j ((dyadTwinStarts m)[idx.val] + 2))

lemma norm_complexBlockSum_le {b : ℕ → ℕ → ℂ} (hb : IsBoundedTestFamily b)
    (η : ℕ → Bool) (m : ℕ) (blk : Fin (numBlocks m)) (j : ℕ) :
    ‖complexBlockSum hb η m blk j‖ ≤ 2 * (hDyad m : ℝ) := by
  unfold complexBlockSum
  calc ‖∑ idx ∈ blockIndices m blk,
          (boolToSign (η ((dyadTwinStarts m)[idx.val])) : ℂ) *
            (normTest hb j ((dyadTwinStarts m)[idx.val]) -
              normTest hb j ((dyadTwinStarts m)[idx.val] + 2))‖
      ≤ ∑ idx ∈ blockIndices m blk,
          ‖(boolToSign (η ((dyadTwinStarts m)[idx.val])) : ℂ) *
            (normTest hb j ((dyadTwinStarts m)[idx.val]) -
              normTest hb j ((dyadTwinStarts m)[idx.val] + 2))‖ := norm_sum_le _ _
    _ ≤ ∑ _idx ∈ blockIndices m blk, (2 : ℝ) := by
        refine Finset.sum_le_sum fun idx _ => ?_
        rw [norm_mul]
        have h1 : ‖(boolToSign (η ((dyadTwinStarts m)[idx.val])) : ℂ)‖ = 1 := by
          rcases boolToSign_eq_one_or_neg_one (η ((dyadTwinStarts m)[idx.val])) with h | h <;>
            simp [h]
        rw [h1, one_mul]
        calc ‖normTest hb j ((dyadTwinStarts m)[idx.val]) -
                normTest hb j ((dyadTwinStarts m)[idx.val] + 2)‖
            ≤ ‖normTest hb j ((dyadTwinStarts m)[idx.val])‖ +
                ‖normTest hb j ((dyadTwinStarts m)[idx.val] + 2)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (norm_normTest_le_one hb j _) (norm_normTest_le_one hb j _)
          _ = 2 := by norm_num
    _ = ((blockIndices m blk).card : ℝ) * 2 := by simp
    _ ≤ (hDyad m : ℝ) * 2 := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_blockIndices_le m blk)) (by norm_num)
    _ = 2 * (hDyad m : ℝ) := by ring

/-- **Dyad-level balancing lemma:** for every dyad `m` and any initial coin sequence `η`,
there exist block-flip signs `δ m : Fin (numBlocks m) → ℤ` in `{1, -1}` such that every
prefix of blocks in dyad `m` has complex sum bounded by `16 * m * hDyad m` for all `j < m`. -/
theorem exists_dyad_balancing {b : ℕ → ℕ → ℂ} (hb : IsBoundedTestFamily b)
    (η : ℕ → Bool) (m : ℕ) :
    ∃ δm : Fin (numBlocks m) → ℤ,
      (∀ blk, δm blk = 1 ∨ δm blk = -1) ∧
      ∀ (r : ℕ), r ≤ numBlocks m → ∀ j < m,
        ‖∑ blk ∈ Finset.univ.filter (fun blk : Fin (numBlocks m) => blk.val < r),
            (δm blk : ℂ) * complexBlockSum hb η m blk j‖ ≤
          16 * (m : ℝ) * (hDyad m : ℝ) := by
  let v : Fin (numBlocks m) → Fin (2 * m) → ℝ := fun blk coord =>
    if coord.val % 2 = 0 then
      (complexBlockSum hb η m blk (coord.val / 2)).re
    else
      (complexBlockSum hb η m blk (coord.val / 2)).im
  have hv : ∀ blk coord, |v blk coord| ≤ 2 * (hDyad m : ℝ) := by
    intro blk coord
    dsimp only [v]
    split_ifs
    · exact (Complex.abs_re_le_norm _).trans (norm_complexBlockSum_le hb η m blk _)
    · exact (Complex.abs_im_le_norm _).trans (norm_complexBlockSum_le hb η m blk _)
  obtain ⟨δm, hδm_sign, hδm_bd⟩ := online_prefix_balancing v
    (by positivity : (0 : ℝ) ≤ 2 * (hDyad m : ℝ)) hv
  refine ⟨δm, hδm_sign, fun r hr j hj => ?_⟩
  let cRe : Fin (2 * m) := ⟨2 * j, by omega⟩
  let cIm : Fin (2 * m) := ⟨2 * j + 1, by omega⟩
  have hre_eq :
      (∑ blk ∈ Finset.univ.filter (fun blk : Fin (numBlocks m) => blk.val < r),
          (δm blk : ℂ) * complexBlockSum hb η m blk j).re =
      ∑ blk ∈ Finset.univ.filter (fun blk : Fin (numBlocks m) => blk.val < r),
          (δm blk : ℝ) * v blk cRe := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun blk _ => ?_
    have hmod : cRe.val % 2 = 0 := by dsimp [cRe]; omega
    have hdiv : cRe.val / 2 = j := by dsimp [cRe]; omega
    simp [v, hmod, hdiv]
  have him_eq :
      (∑ blk ∈ Finset.univ.filter (fun blk : Fin (numBlocks m) => blk.val < r),
          (δm blk : ℂ) * complexBlockSum hb η m blk j).im =
      ∑ blk ∈ Finset.univ.filter (fun blk : Fin (numBlocks m) => blk.val < r),
          (δm blk : ℝ) * v blk cIm := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun blk _ => ?_
    have hmod : cIm.val % 2 ≠ 0 := by dsimp [cIm]; omega
    have hdiv : cIm.val / 2 = j := by dsimp [cIm]; omega
    simp [v, hmod, hdiv]
  have hre_bd := hδm_bd r hr cRe
  have him_bd := hδm_bd r hr cIm
  rw [← hre_eq] at hre_bd
  rw [← him_eq] at him_bd
  have htri := Complex.norm_le_abs_re_add_abs_im
    (∑ blk ∈ Finset.univ.filter (fun blk : Fin (numBlocks m) => blk.val < r),
      (δm blk : ℂ) * complexBlockSum hb η m blk j)
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rw [hcast] at hre_bd him_bd
  linarith

/-- Sum of `combinedSign δ η p * (normTest j p - normTest j (p+2))` over large twin starts
in dyad `m` that are `≤ N`, bounded when `j < m` using `δ m`. -/
private lemma dyad_prefix_sum_bound {b : ℕ → ℕ → ℂ} (hb : IsBoundedTestFamily b)
    (δ : (m : ℕ) → Fin (numBlocks m) → ℤ)
    (hδ : ∀ m blk, δ m blk = 1 ∨ δ m blk = -1)
    (η : ℕ → Bool)
    (hbal : ∀ (m : ℕ) (r : ℕ), r ≤ numBlocks m → ∀ j < m,
      ‖∑ blk ∈ Finset.univ.filter (fun blk : Fin (numBlocks m) => blk.val < r),
          (δ m blk : ℂ) * complexBlockSum hb η m blk j‖ ≤
        16 * (m : ℝ) * (hDyad m : ℝ))
    (m N j : ℕ) (hjm : j < m) :
    ‖∑ p ∈ ((Finset.range (N + 1)).filter IsLargeTwinStart).filter (fun p => Nat.log 2 p = m),
        (combinedSign δ η p : ℂ) * (normTest hb j p - normTest hb j (p + 2))‖ ≤
      (16 * (m : ℝ) + 2) * (hDyad m : ℝ) := by
  classical
  -- Reindex the `p`-sum to indices `idx : Fin (dyadTwinStarts m).length` with `p ≤ N`.
  let Sidx : Finset (Fin (dyadTwinStarts m).length) :=
    Finset.univ.filter (fun idx => (dyadTwinStarts m)[idx.val] ≤ N)
  have hrew :
      ∑ p ∈ ((Finset.range (N + 1)).filter IsLargeTwinStart).filter (fun p => Nat.log 2 p = m),
        (combinedSign δ η p : ℂ) * (normTest hb j p - normTest hb j (p + 2)) =
      ∑ idx ∈ Sidx,
        (δ m ⟨idx.val / hDyad m, div_hDyad_lt_numBlocks idx.isLt⟩ : ℂ) *
          ((boolToSign (η ((dyadTwinStarts m)[idx.val])) : ℂ) *
            (normTest hb j ((dyadTwinStarts m)[idx.val]) -
              normTest hb j ((dyadTwinStarts m)[idx.val] + 2))) := by
    symm
    refine Finset.sum_bij (fun idx _ => (dyadTwinStarts m)[idx.val]) ?_ ?_ ?_ ?_
    · intro idx hidx
      have hle : (dyadTwinStarts m)[idx.val] ≤ N := (Finset.mem_filter.mp hidx).2
      have hmem := mem_dyadTwinStarts_iff.mp (List.getElem_mem idx.isLt)
      have hlog := (twinIdxFin_getElem idx).1
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨by omega, hmem.2.2⟩, hlog⟩
    · intro idx₁ _ idx₂ _ heq
      exact Fin.ext (((dyadTwinStarts_nodup m).getElem_inj_iff
        (i := idx₁.val) (j := idx₂.val) (hi := idx₁.isLt) (hj := idx₂.isLt)).mp heq)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      have hpL : IsLargeTwinStart p := hp.1.2
      have hlog : Nat.log 2 p = m := hp.2
      have hmem : p ∈ dyadTwinStarts m := hlog ▸ mem_dyadTwinStarts_log hpL
      let idx : Fin (dyadTwinStarts m).length :=
        ⟨(dyadTwinStarts m).idxOf p, List.idxOf_lt_length_iff.mpr hmem⟩
      have hget : (dyadTwinStarts m)[idx.val] = p := List.getElem_idxOf idx.isLt
      refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hget⟩
    · intro idx _
      rw [combinedSign_at_dyad_idx δ η idx]
      push_cast
      ring
  rw [hrew]
  -- Because `dyadTwinStarts m` is strictly increasing, `Sidx` is an initial segment `idx < K`.
  let K : ℕ := Sidx.card
  have hSidx_eq : Sidx = Finset.univ.filter (fun idx : Fin (dyadTwinStarts m).length => idx.val < K) := by
    -- If `idx₁ < idx₂` and `idx₂ ∈ Sidx`, then `idx₁ ∈ Sidx` by strict monotonicity.
    have hdown : ∀ (a b : Fin (dyadTwinStarts m).length), a.val ≤ b.val → b ∈ Sidx → a ∈ Sidx := by
      intro a b hab hb
      simp only [Sidx, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rcases eq_or_lt_of_le hab with heq | hlt
      · simpa [Fin.ext heq] using hb
      · have hpw := List.pairwise_iff_getElem.mp (dyadTwinStarts_sorted_lt m)
        exact le_of_lt ((hpw a.val b.val a.isLt b.isLt hlt).trans_le hb)
    have hle_K : ∀ idx ∈ Sidx, idx.val < K := by
      intro idx hidx
      have hsub : Finset.univ.filter (fun a : Fin (dyadTwinStarts m).length => a.val ≤ idx.val) ⊆ Sidx := by
        intro a ha
        exact hdown a idx (Finset.mem_filter.mp ha).2 hidx
      have hcard_le : (Finset.univ.filter (fun a : Fin (dyadTwinStarts m).length => a.val ≤ idx.val)).card =
          idx.val + 1 := by
        have himg : (Finset.univ.filter (fun a : Fin (dyadTwinStarts m).length => a.val ≤ idx.val)).image
            Fin.val = Finset.range (idx.val + 1) := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          constructor
          · rintro ⟨a, ha, rfl⟩; omega
          · intro hx; exact ⟨⟨x, by omega⟩, by simp; omega, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
      have := Finset.card_le_card hsub
      dsimp only [K]
      omega
    have hK_le : K ≤ (dyadTwinStarts m).length := by
      calc K = Sidx.card := rfl
        _ ≤ Finset.univ.card := Finset.card_le_univ _
        _ = (dyadTwinStarts m).length := Fintype.card_fin _
    have hcard_lt : (Finset.univ.filter (fun idx : Fin (dyadTwinStarts m).length => idx.val < K)).card = K := by
      have himg : (Finset.univ.filter (fun idx : Fin (dyadTwinStarts m).length => idx.val < K)).image
          Fin.val = Finset.range K := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    exact Finset.eq_of_subset_of_card_le (fun idx hidx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hle_K idx hidx⟩) (by rw [hcard_lt])
  -- Split `idx < K` into complete blocks `blk < r` (`r = K / hDyad m`) and the partial block `blk = r`.
  let r : ℕ := K / hDyad m
  have hr_le : r ≤ numBlocks m := by
    have hK_le : K ≤ (dyadTwinStarts m).length := by
      calc K = Sidx.card := rfl
        _ ≤ Finset.univ.card := Finset.card_le_univ _
        _ = (dyadTwinStarts m).length := Fintype.card_fin _
    rcases eq_or_lt_of_le (Nat.zero_le K) with hK0 | hKpos
    · simp [r, ← hK0]
    · have : K - 1 < (dyadTwinStarts m).length := by omega
      have h1 : r = K / hDyad m := rfl
      unfold numBlocks
      have hh := hDyad_pos m
      have hle : K ≤ (dyadTwinStarts m).length + hDyad m - 1 := by omega
      exact Nat.div_le_div_right hle
  let fidx : Fin (dyadTwinStarts m).length → ℂ := fun idx =>
    (δ m ⟨idx.val / hDyad m, div_hDyad_lt_numBlocks idx.isLt⟩ : ℂ) *
      ((boolToSign (η ((dyadTwinStarts m)[idx.val])) : ℂ) *
        (normTest hb j ((dyadTwinStarts m)[idx.val]) -
          normTest hb j ((dyadTwinStarts m)[idx.val] + 2)))
  rw [hSidx_eq, ← Finset.sum_filter_add_sum_filter_not _ (fun idx => idx.val / hDyad m < r)]
  -- Part 1: complete blocks `blk < r`.
  have hcomp_eq :
      ∑ idx ∈ (Finset.univ.filter (fun idx : Fin (dyadTwinStarts m).length => idx.val < K)).filter
          (fun idx => idx.val / hDyad m < r), fidx idx =
      ∑ blk ∈ Finset.univ.filter (fun blk : Fin (numBlocks m) => blk.val < r),
          (δ m blk : ℂ) * complexBlockSum hb η m blk j := by
    have hset :
        (Finset.univ.filter (fun idx : Fin (dyadTwinStarts m).length => idx.val < K)).filter
            (fun idx => idx.val / hDyad m < r) =
        (Finset.univ.filter (fun blk : Fin (numBlocks m) => blk.val < r)).biUnion
            (fun blk => blockIndices m blk) := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, blockIndices]
      constructor
      · intro ⟨_, hlt⟩
        exact ⟨⟨idx.val / hDyad m, div_hDyad_lt_numBlocks idx.isLt⟩, hlt, rfl⟩
      · rintro ⟨blk, hblkr, heq⟩
        have hmul : idx.val < r * hDyad m := by
          have h1 : idx.val / hDyad m + 1 ≤ r := by omega
          have h2 := Nat.mul_le_mul_right (hDyad m) h1
          have h3 := Nat.lt_div_mul_add (a := idx.val) (hDyad_pos m)
          linarith
        have hrmul : r * hDyad m ≤ K := Nat.div_mul_le_self K (hDyad m)
        exact ⟨by omega, by omega⟩
    rw [hset, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun blk _ => ?_
      unfold complexBlockSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx hidx => ?_
      have heq : idx.val / hDyad m = blk.val := (Finset.mem_filter.mp hidx).2
      have hfin : (⟨idx.val / hDyad m, div_hDyad_lt_numBlocks idx.isLt⟩ : Fin (numBlocks m)) = blk :=
        Fin.ext heq
      simp only [fidx, hfin]
    · intro b₁ _ b₂ _ hne
      change Disjoint (blockIndices m b₁) (blockIndices m b₂)
      rw [Finset.disjoint_left]
      intro idx h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      exact hne (Fin.ext (by omega))
  -- Part 2: partial block `idx.val / hDyad m = r` and `idx.val < K` (at most `hDyad m` terms!).
  let Spart := (Finset.univ.filter (fun idx : Fin (dyadTwinStarts m).length => idx.val < K)).filter
      (fun idx => ¬ idx.val / hDyad m < r)
  have hpart_card : Spart.card ≤ hDyad m := by
    have hinj : Set.InjOn (fun idx : Fin (dyadTwinStarts m).length => idx.val % hDyad m)
        (Spart : Set (Fin (dyadTwinStarts m).length)) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, Spart, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hdiv_a : a.val / hDyad m = r := by
        have h1 : a.val / hDyad m ≤ r := Nat.div_le_div_right (le_of_lt ha.1)
        omega
      have hdiv_b : b.val / hDyad m = r := by
        have h1 : b.val / hDyad m ≤ r := Nat.div_le_div_right (le_of_lt hb.1)
        omega
      dsimp only at heq
      apply Fin.ext
      have h1 := Nat.div_add_mod a.val (hDyad m)
      have h2 := Nat.div_add_mod b.val (hDyad m)
      rw [hdiv_a] at h1
      rw [hdiv_b] at h2
      omega
    have hsub : Spart.image (fun idx => idx.val % hDyad m) ⊆ Finset.range (hDyad m) := by
      intro x hx
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ (hDyad_pos m))
    calc Spart.card
        = (Spart.image (fun idx => idx.val % hDyad m)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (hDyad m)).card := Finset.card_le_card hsub
      _ = hDyad m := Finset.card_range _
  have hpart_bd : ‖∑ idx ∈ Spart, fidx idx‖ ≤ 2 * (hDyad m : ℝ) := by
    calc ‖∑ idx ∈ Spart, fidx idx‖ ≤ ∑ idx ∈ Spart, ‖fidx idx‖ := norm_sum_le _ _
      _ ≤ ∑ _idx ∈ Spart, (2 : ℝ) := by
          refine Finset.sum_le_sum fun idx _ => ?_
          dsimp only [fidx]
          rw [norm_mul, norm_mul]
          have hδ_eq : ‖(δ m ⟨idx.val / hDyad m, div_hDyad_lt_numBlocks idx.isLt⟩ : ℂ)‖ = 1 := by
            rcases hδ m ⟨idx.val / hDyad m, div_hDyad_lt_numBlocks idx.isLt⟩ with h | h <;> simp [h]
          have hη_eq : ‖(boolToSign (η ((dyadTwinStarts m)[idx.val])) : ℂ)‖ = 1 := by
            rcases boolToSign_eq_one_or_neg_one (η ((dyadTwinStarts m)[idx.val])) with h | h <;>
              simp [h]
          rw [hδ_eq, hη_eq, one_mul, one_mul]
          calc ‖normTest hb j ((dyadTwinStarts m)[idx.val]) -
                  normTest hb j ((dyadTwinStarts m)[idx.val] + 2)‖
              ≤ ‖normTest hb j ((dyadTwinStarts m)[idx.val])‖ +
                  ‖normTest hb j ((dyadTwinStarts m)[idx.val] + 2)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (norm_normTest_le_one hb j _) (norm_normTest_le_one hb j _)
            _ = 2 := by norm_num
      _ = (Spart.card : ℝ) * 2 := by simp
      _ ≤ (hDyad m : ℝ) * 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hpart_card) (by norm_num)
      _ = 2 * (hDyad m : ℝ) := by ring
  rw [hcomp_eq]
  calc ‖(∑ blk ∈ Finset.univ.filter (fun blk : Fin (numBlocks m) => blk.val < r),
            (δ m blk : ℂ) * complexBlockSum hb η m blk j) + ∑ idx ∈ Spart, fidx idx‖
      ≤ ‖∑ blk ∈ Finset.univ.filter (fun blk : Fin (numBlocks m) => blk.val < r),
            (δ m blk : ℂ) * complexBlockSum hb η m blk j‖ +
        ‖∑ idx ∈ Spart, fidx idx‖ := norm_add_le _ _
    _ ≤ 16 * (m : ℝ) * (hDyad m : ℝ) + 2 * (hDyad m : ℝ) := add_le_add (hbal m r hr_le j hjm) hpart_bd
    _ = (16 * (m : ℝ) + 2) * (hDyad m : ℝ) := by ring

/-- Choice of balancing block-flip signs across all dyads `m : ℕ` for a bounded test family `b`
and an arbitrary initial coin assignment `η : ℕ → Bool`. -/
noncomputable def balancingFlips {b : ℕ → ℕ → ℂ} (hb : IsBoundedTestFamily b)
    (η : ℕ → Bool) (m : ℕ) : Fin (numBlocks m) → ℤ :=
  Classical.choose (exists_dyad_balancing hb η m)

lemma balancingFlips_sign {b : ℕ → ℕ → ℂ} (hb : IsBoundedTestFamily b) (η : ℕ → Bool) :
    ∀ m blk, balancingFlips hb η m blk = 1 ∨ balancingFlips hb η m blk = -1 :=
  fun m => (Classical.choose_spec (exists_dyad_balancing hb η m)).1

lemma balancingFlips_bound {b : ℕ → ℕ → ℂ} (hb : IsBoundedTestFamily b) (η : ℕ → Bool) :
    ∀ (m r : ℕ), r ≤ numBlocks m → ∀ j < m,
      ‖∑ blk ∈ Finset.univ.filter (fun blk : Fin (numBlocks m) => blk.val < r),
          (balancingFlips hb η m blk : ℂ) * complexBlockSum hb η m blk j‖ ≤
        16 * (m : ℝ) * (hDyad m : ℝ) :=
  fun m => (Classical.choose_spec (exists_dyad_balancing hb η m)).2

/-- **Explicit dyadic prefix bound for countable linear tests:** for every bounded test family `b`,
every initial coin assignment `η : ℕ → Bool`, every test index `j : ℕ`, and every cutoff `N : ℕ`,
the balanced twin-free weighting `w := twinFreeWeight (combinedSign (balancingFlips hb η) η)` satisfies
`‖∑_{p ≤ N prime} (w(p) - 1) b_j(p)‖ ≤ testBound(j) * (2^{j+2} + 20) * (log₂(N+1) + 1)^2 * hDyad(log₂(N+1))`. -/
theorem linear_test_prefix_bound {b : ℕ → ℕ → ℂ} (hb : IsBoundedTestFamily b)
    (η : ℕ → Bool) (j N : ℕ) :
    ‖∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        ((twinFreeWeight (combinedSign (balancingFlips hb η) η) p : ℂ) - 1) * b j p‖ ≤
      testBound hb j * ((2 : ℝ) ^ (j + 2) + 20) *
        ((Nat.log 2 (N + 1) : ℝ) + 1) ^ 2 * (hDyad (Nat.log 2 (N + 1)) : ℝ) := by
  let δ := balancingFlips hb η
  have hδ : ∀ m blk, δ m blk = 1 ∨ δ m blk = -1 := balancingFlips_sign hb η
  have hε : IsSignFn (combinedSign δ η) := combinedSign_isSignFn hδ η
  have hbal := balancingFlips_bound hb η
  let M := Nat.log 2 (N + 1)
  have hBpos : 0 < testBound hb j := lt_of_lt_of_le zero_lt_one (one_le_testBound hb j)
  -- Factor out `testBound hb j` to work with `normTest hb j`.
  have hscale :
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        ((twinFreeWeight (combinedSign δ η) p : ℂ) - 1) * b j p =
      (testBound hb j : ℂ) *
        ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
          ((twinFreeWeight (combinedSign δ η) p : ℂ) - 1) * normTest hb j p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold normTest
    have hBne : (testBound hb j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hBpos.ne'
    field_simp [hBne]
  rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg hBpos.le]
  -- Bound the normalized sum by `(2^{j+2} + 20) * (M + 1)^2 * hDyad M`.
  have hnorm_bd :
      ‖∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
          ((twinFreeWeight (combinedSign δ η) p : ℂ) - 1) * normTest hb j p‖ ≤
        ((2 : ℝ) ^ (j + 2) + 20) * ((M : ℝ) + 1) ^ 2 * (hDyad M : ℝ) := by
    rw [sum_twinFreeWeight_sub_one_eq hε (normTest hb j) N]
    -- Term 1: `p = 5` boundary term, norm ≤ 1.
    have ht1 : ‖if 5 ≤ N then -normTest hb j 5 else 0‖ ≤ 1 := by
      split_ifs
      · rw [norm_neg]; exact norm_normTest_le_one hb j 5
      · simp
    -- Term 3: cut-edge boundary term (`N < p + 2`), at most 1 element, norm ≤ 1.
    have ht3 :
        ‖∑ p ∈ ((Finset.range (N + 1)).filter IsLargeTwinStart).filter (fun p => N < p + 2),
            (combinedSign δ η p : ℂ) * normTest hb j (p + 2)‖ ≤ 1 := by
      calc ‖∑ p ∈ ((Finset.range (N + 1)).filter IsLargeTwinStart).filter (fun p => N < p + 2),
              (combinedSign δ η p : ℂ) * normTest hb j (p + 2)‖
          ≤ ∑ p ∈ ((Finset.range (N + 1)).filter IsLargeTwinStart).filter (fun p => N < p + 2),
              ‖(combinedSign δ η p : ℂ) * normTest hb j (p + 2)‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ ((Finset.range (N + 1)).filter IsLargeTwinStart).filter (fun p => N < p + 2),
              (1 : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [norm_mul]
            have hs : ‖(combinedSign δ η p : ℂ)‖ = 1 := by
              rcases hε p with h | h <;> simp [h]
            rw [hs, one_mul]
            exact norm_normTest_le_one hb j (p + 2)
        _ = ((((Finset.range (N + 1)).filter IsLargeTwinStart).filter (fun p => N < p + 2)).card : ℝ) := by
            simp
        _ ≤ 1 := by exact_mod_cast card_cut_large_twin_starts_le_one N
    -- Term 2: split large twin starts `p ≤ N` into `Nat.log 2 p ≤ j` and `j < Nat.log 2 p`.
    let S := (Finset.range (N + 1)).filter IsLargeTwinStart
    let g : ℕ → ℂ := fun p =>
      (combinedSign δ η p : ℂ) * (normTest hb j p - normTest hb j (p + 2))
    have hg_le : ∀ p, ‖g p‖ ≤ 2 := by
      intro p
      dsimp only [g]
      rw [norm_mul]
      have hs : ‖(combinedSign δ η p : ℂ)‖ = 1 := by
        rcases hε p with h | h <;> simp [h]
      rw [hs, one_mul]
      calc ‖normTest hb j p - normTest hb j (p + 2)‖
          ≤ ‖normTest hb j p‖ + ‖normTest hb j (p + 2)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (norm_normTest_le_one hb j p) (norm_normTest_le_one hb j (p + 2))
        _ = 2 := by norm_num
    have hsplit : ∑ p ∈ S, g p =
        (∑ p ∈ S.filter (fun p => Nat.log 2 p ≤ j), g p) +
        (∑ p ∈ S.filter (fun p => ¬ Nat.log 2 p ≤ j), g p) :=
      (Finset.sum_filter_add_sum_filter_not S (fun p => Nat.log 2 p ≤ j) g).symm
    -- Small dyads (`Nat.log 2 p ≤ j`): subset of `Finset.range (2^(j+1))`, norm ≤ `2^(j+2)`.
    have hsmall : ‖∑ p ∈ S.filter (fun p => Nat.log 2 p ≤ j), g p‖ ≤ (2 : ℝ) ^ (j + 2) := by
      have hsub : S.filter (fun p => Nat.log 2 p ≤ j) ⊆ Finset.range (2 ^ (j + 1)) := by
        intro p hp
        have hlog : Nat.log 2 p ≤ j := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_range]
        have hlt : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
        have hpow : 2 ^ (Nat.log 2 p + 1) ≤ 2 ^ (j + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        exact lt_of_lt_of_le hlt hpow
      calc ‖∑ p ∈ S.filter (fun p => Nat.log 2 p ≤ j), g p‖
          ≤ ∑ p ∈ S.filter (fun p => Nat.log 2 p ≤ j), ‖g p‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ S.filter (fun p => Nat.log 2 p ≤ j), (2 : ℝ) :=
            Finset.sum_le_sum fun p _ => hg_le p
        _ = ((S.filter (fun p => Nat.log 2 p ≤ j)).card : ℝ) * 2 := by simp
        _ ≤ ((Finset.range (2 ^ (j + 1))).card : ℝ) * 2 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by norm_num)
        _ = (2 : ℝ) ^ (j + 2) := by
            rw [Finset.card_range]
            push_cast
            ring
    -- Large dyads (`j < Nat.log 2 p ≤ M`): group by `m = Nat.log 2 p`.
    have hlarge : ‖∑ p ∈ S.filter (fun p => ¬ Nat.log 2 p ≤ j), g p‖ ≤
        18 * ((M : ℝ) + 1) ^ 2 * (hDyad M : ℝ) := by
      have hmaps : ∀ p ∈ S.filter (fun p => ¬ Nat.log 2 p ≤ j),
          Nat.log 2 p ∈ (Finset.range (M + 1)).filter (fun m => j < m) := by
        intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_range] at hp ⊢
        have hlog_le : Nat.log 2 p ≤ M := Nat.log_mono_right (by omega)
        exact ⟨by omega, by omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps g]
      calc ‖∑ m ∈ (Finset.range (M + 1)).filter (fun m => j < m),
              ∑ p ∈ (S.filter (fun p => ¬ Nat.log 2 p ≤ j)).filter (fun p => Nat.log 2 p = m), g p‖
          ≤ ∑ m ∈ (Finset.range (M + 1)).filter (fun m => j < m),
              ‖∑ p ∈ (S.filter (fun p => ¬ Nat.log 2 p ≤ j)).filter (fun p => Nat.log 2 p = m), g p‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _m ∈ (Finset.range (M + 1)).filter (fun m => j < m),
              (18 * ((M : ℝ) + 1) * (hDyad M : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            simp only [Finset.mem_filter, Finset.mem_range] at hm
            have hfilt :
                (S.filter (fun p => ¬ Nat.log 2 p ≤ j)).filter (fun p => Nat.log 2 p = m) =
                S.filter (fun p => Nat.log 2 p = m) := by
              ext p
              simp only [Finset.mem_filter]
              constructor
              · intro ⟨⟨hpS, _⟩, heq⟩; exact ⟨hpS, heq⟩
              · intro ⟨hpS, heq⟩; exact ⟨⟨hpS, by omega⟩, heq⟩
            rw [hfilt]
            have hbd := dyad_prefix_sum_bound hb δ hδ η hbal m N j hm.2
            have hm_le : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hm.1
            have hh_le : (hDyad m : ℝ) ≤ (hDyad M : ℝ) := by
              exact_mod_cast hDyad_mono (Nat.le_of_lt_succ hm.1)
            calc ‖∑ p ∈ S.filter (fun p => Nat.log 2 p = m), g p‖
                ≤ (16 * (m : ℝ) + 2) * (hDyad m : ℝ) := hbd
              _ ≤ (18 * ((M : ℝ) + 1)) * (hDyad M : ℝ) := by
                  apply mul_le_mul (by linarith) hh_le (Nat.cast_nonneg _) (by positivity)
              _ = 18 * ((M : ℝ) + 1) * (hDyad M : ℝ) := by ring
        _ = (((Finset.range (M + 1)).filter (fun m => j < m)).card : ℝ) *
              (18 * ((M : ℝ) + 1) * (hDyad M : ℝ)) := by simp
        _ ≤ ((Finset.range (M + 1)).card : ℝ) *
              (18 * ((M : ℝ) + 1) * (hDyad M : ℝ)) := by
            apply mul_le_mul_of_nonneg_right
            · exact_mod_cast Finset.card_filter_le _ _
            · positivity
        _ = 18 * ((M : ℝ) + 1) ^ 2 * (hDyad M : ℝ) := by
            rw [Finset.card_range]; push_cast; ring
    have ht2 : ‖∑ p ∈ S, g p‖ ≤ (2 : ℝ) ^ (j + 2) + 18 * ((M : ℝ) + 1) ^ 2 * (hDyad M : ℝ) := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add hsmall hlarge)
    have hfactor_ge_one : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ 2 * (hDyad M : ℝ) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
      have hMsq : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith
      have hh1 : (1 : ℝ) ≤ (hDyad M : ℝ) := by exact_mod_cast hDyad_pos M
      nlinarith
    have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 2) := by positivity
    calc ‖(if 5 ≤ N then -normTest hb j 5 else 0) + (∑ p ∈ S, g p) +
            ∑ p ∈ S.filter (fun p => N < p + 2), (combinedSign δ η p : ℂ) * normTest hb j (p + 2)‖
        ≤ ‖(if 5 ≤ N then -normTest hb j 5 else 0) + (∑ p ∈ S, g p)‖ +
          ‖∑ p ∈ S.filter (fun p => N < p + 2), (combinedSign δ η p : ℂ) * normTest hb j (p + 2)‖ :=
          norm_add_le _ _
      _ ≤ ‖if 5 ≤ N then -normTest hb j 5 else 0‖ + ‖∑ p ∈ S, g p‖ +
          ‖∑ p ∈ S.filter (fun p => N < p + 2), (combinedSign δ η p : ℂ) * normTest hb j (p + 2)‖ := by
          linarith [norm_add_le (if 5 ≤ N then -normTest hb j 5 else 0) (∑ p ∈ S, g p)]
      _ ≤ 1 + ((2 : ℝ) ^ (j + 2) + 18 * ((M : ℝ) + 1) ^ 2 * (hDyad M : ℝ)) + 1 := by
          linarith
      _ = ((2 : ℝ) ^ (j + 2) + 2) * 1 + 18 * ((M : ℝ) + 1) ^ 2 * (hDyad M : ℝ) := by ring
      _ ≤ ((2 : ℝ) ^ (j + 2) + 2) * (((M : ℝ) + 1) ^ 2 * (hDyad M : ℝ)) +
            18 * ((M : ℝ) + 1) ^ 2 * (hDyad M : ℝ) := by
          nlinarith
      _ = ((2 : ℝ) ^ (j + 2) + 20) * ((M : ℝ) + 1) ^ 2 * (hDyad M : ℝ) := by ring
  calc testBound hb j *
          ‖∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
              ((twinFreeWeight (combinedSign δ η) p : ℂ) - 1) * normTest hb j p‖
      ≤ testBound hb j * (((2 : ℝ) ^ (j + 2) + 20) * ((M : ℝ) + 1) ^ 2 * (hDyad M : ℝ)) :=
        mul_le_mul_of_nonneg_left hnorm_bd hBpos.le
    _ = testBound hb j * ((2 : ℝ) ^ (j + 2) + 20) *
          ((M : ℝ) + 1) ^ 2 * (hDyad M : ℝ) := by ring

/-- **Countable linear prime tests to `O_{j, ε}(x^ε)` (Property 3 of Main Theorem):**
for every bounded test family `b`, every initial coin sequence `η`, every test `j : ℕ`,
and every `ε > 0`, there exists `C > 0` such that
`‖∑_{p ≤ N prime} (w(p) - 1) b_j(p)‖ ≤ C * (N + 1)^ε` for all `N : ℕ`. -/
theorem linear_test_rpow_bound {b : ℕ → ℕ → ℂ} (hb : IsBoundedTestFamily b)
    (η : ℕ → Bool) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ‖∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
          ((twinFreeWeight (combinedSign (balancingFlips hb η) η) p : ℂ) - 1) * b j p‖ ≤
        C * ((N + 1 : ℝ) ^ ε) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := dyad_factor_le_rpow hε
  have hBpos : 0 < testBound hb j := lt_of_lt_of_le zero_lt_one (one_le_testBound hb j)
  let C : ℝ := testBound hb j * ((2 : ℝ) ^ (j + 2) + 20) * C₀
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun N => ?_⟩
  have h1 := linear_test_prefix_bound hb η j N
  have h2 := hC₀ N
  calc ‖∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
          ((twinFreeWeight (combinedSign (balancingFlips hb η) η) p : ℂ) - 1) * b j p‖
      ≤ (testBound hb j * ((2 : ℝ) ^ (j + 2) + 20)) *
          (((Nat.log 2 (N + 1) : ℝ) + 1) ^ 2 * (hDyad (Nat.log 2 (N + 1)) : ℝ)) := by
        linarith
    _ ≤ (testBound hb j * ((2 : ℝ) ^ (j + 2) + 20)) * (C₀ * ((N + 1 : ℝ) ^ ε)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C * ((N + 1 : ℝ) ^ ε) := by dsimp [C]; ring

end TwinFreeLFunctions
