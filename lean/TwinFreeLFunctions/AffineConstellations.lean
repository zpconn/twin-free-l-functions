import TwinFreeLFunctions.TwinEdges
import TwinFreeLFunctions.LinearTests
import TwinFreeLFunctions.McDiarmid
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-!
# Preservation of All Non-Gap-2 Affine Prime Constellations Against All Block Flips

This file proves Property (4) of the Main Theorem: there exists a single deterministic initial
coin sequence `η_* : ℕ → Bool` such that, for **every** subsequent choice of dyadic block-flip
signs `δ : (m : ℕ) → Fin (numBlocks m) → ℤ` in `{±1}`, **every** dimension `d ≥ 1`, **every**
`k : ℕ`, **every** gap-2-free system `S : Fin k → AffineForm d` of nonconstant integer affine
linear forms, **every** rational box `0 < c < C`, and **every** bounded tuple weight in a
prescribed countable family (including the unweighted case `g ≡ 1`), the weighted constellation
count on `affineBox S c C X` agrees with the genuine prime constellation count up to
`O(X^d * exp(-(1/4) * √(log X)))`, and hence up to `O_A(X^d / (log X)^A)` for every `A > 0`.
-/

namespace TwinFreeLFunctions

open MeasureTheory Filter Topology

/-! ### Integer affine linear forms, gap-2-freeness, and box domains -/

/-- An integer affine linear form `L(n) = ∑_r coeff(r) * n(r) + const` on `ℤ^d`. -/
@[ext]
structure AffineForm (d : ℕ) where
  coeff : Fin d → ℤ
  const : ℤ
  deriving DecidableEq

/-- Evaluation of an integer affine form at `n : Fin d → ℤ`. -/
def AffineForm.eval {d : ℕ} (L : AffineForm d) (n : Fin d → ℤ) : ℤ :=
  (∑ r : Fin d, L.coeff r * n r) + L.const

/-- An affine form is nonconstant if at least one linear coefficient is nonzero. -/
def AffineForm.IsNonconstant {d : ℕ} (L : AffineForm d) : Prop :=
  ∃ r : Fin d, L.coeff r ≠ 0

/-- Two affine forms differ identically by the constant `a : ℤ`. -/
def AffineForm.DiffByConst {d : ℕ} (L₁ L₂ : AffineForm d) (a : ℤ) : Prop :=
  L₁.coeff = L₂.coeff ∧ L₁.const - L₂.const = a

/-- Equivalence between `DiffByConst` and pointwise constant difference on `ℤ^d`. -/
lemma AffineForm.diffByConst_iff_forall_eval {d : ℕ} (L₁ L₂ : AffineForm d) (a : ℤ) :
    L₁.DiffByConst L₂ a ↔ ∀ n : Fin d → ℤ, L₁.eval n - L₂.eval n = a := by
  constructor
  · rintro ⟨hcoeff, hconst⟩ n
    simp only [AffineForm.eval, hcoeff]
    linarith
  · intro h
    have h0 : L₁.const - L₂.const = a := by
      simpa [AffineForm.eval] using h (fun _ => 0)
    refine ⟨?_, h0⟩
    ext r
    have hr := h (Function.update (fun _ => (0 : ℤ)) r 1)
    have hsum1 : ∑ i : Fin d, L₁.coeff i * Function.update (fun _ => (0 : ℤ)) r 1 i = L₁.coeff r := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro i _ hne; simp [Function.update_of_ne hne]
      · intro hmem; exact absurd (Finset.mem_univ r) hmem
    have hsum2 : ∑ i : Fin d, L₂.coeff i * Function.update (fun _ => (0 : ℤ)) r 1 i = L₂.coeff r := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro i _ hne; simp [Function.update_of_ne hne]
      · intro hmem; exact absurd (Finset.mem_univ r) hmem
    simp only [AffineForm.eval, hsum1, hsum2] at hr
    linarith

/-- A system `S : Fin k → AffineForm d` is gap-2-free if every form is nonconstant and no two
distinct forms are identically equal or differ identically by `±2`. -/
def GapTwoFree {d k : ℕ} (S : Fin k → AffineForm d) : Prop :=
  (∀ i : Fin k, (S i).IsNonconstant) ∧
  ∀ i j : Fin k, i ≠ j →
    ¬ (S i).DiffByConst (S j) 0 ∧
    ¬ (S i).DiffByConst (S j) 2 ∧
    ¬ (S i).DiffByConst (S j) (-2)

/-- The integer cube `{1, ..., X}^d`. -/
def boxTupleSet (d X : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (1 : ℤ) (X : ℤ))

lemma mem_boxTupleSet_iff {d X : ℕ} {n : Fin d → ℤ} :
    n ∈ boxTupleSet d X ↔ ∀ r : Fin d, (1 : ℤ) ≤ n r ∧ n r ≤ (X : ℤ) := by
  simp [boxTupleSet, Fintype.mem_piFinset, Finset.mem_Icc]

lemma card_boxTupleSet (d X : ℕ) : (boxTupleSet d X).card = X ^ d := by
  simp only [boxTupleSet, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  rw [Int.card_Icc]
  omega

/-- The affine box domain `D_X = {n ∈ {1, ..., X}^d | cX ≤ L_i(n) ≤ CX ∀ i}`. -/
def affineBox {d k : ℕ} (S : Fin k → AffineForm d) (c C : ℚ) (X : ℕ) : Finset (Fin d → ℤ) :=
  (boxTupleSet d X).filter (fun n =>
    ∀ i : Fin k, c * (X : ℚ) ≤ ((S i).eval n : ℚ) ∧ ((S i).eval n : ℚ) ≤ C * (X : ℚ))

lemma affineBox_subset_boxTupleSet {d k : ℕ} (S : Fin k → AffineForm d) (c C : ℚ) (X : ℕ) :
    affineBox S c C X ⊆ boxTupleSet d X :=
  Finset.filter_subset _ _

lemma card_affineBox_le {d k : ℕ} (S : Fin k → AffineForm d) (c C : ℚ) (X : ℕ) :
    (affineBox S c C X).card ≤ X ^ d :=
  (Finset.card_le_card (affineBox_subset_boxTupleSet S c C X)).trans_eq (card_boxTupleSet d X)

/-- Any affine equation `L(n) = 0` that is not identically `0 = 0` has at most `X^{d-1}` solutions
in `{1, ..., X}^d` (for `d ≥ 1`). -/
lemma card_boxTupleSet_eval_eq_zero_le {d : ℕ} (_hd : 1 ≤ d) (L : AffineForm d)
    (hL : L.IsNonconstant ∨ L.const ≠ 0) (X : ℕ) :
    ((boxTupleSet d X).filter (fun n => L.eval n = 0)).card ≤ X ^ (d - 1) := by
  classical
  by_cases hnc : L.IsNonconstant
  · obtain ⟨r₀, hr₀⟩ := hnc
    let proj : (Fin d → ℤ) → ({r : Fin d // r ≠ r₀} → ℤ) := fun n r => n r.val
    let target : Finset ({r : Fin d // r ≠ r₀} → ℤ) :=
      Fintype.piFinset (fun _ : {r : Fin d // r ≠ r₀} => Finset.Icc (1 : ℤ) (X : ℤ))
    have hinj : Set.InjOn proj (((boxTupleSet d X).filter (fun n => L.eval n = 0)) : Set (Fin d → ℤ)) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 : L.eval n₁ = 0 := (Finset.mem_filter.mp hn₁).2
      have h2 : L.eval n₂ = 0 := (Finset.mem_filter.mp hn₂).2
      have hrest : ∀ r : Fin d, r ≠ r₀ → n₁ r = n₂ r := fun r hr =>
        congrFun heq ⟨r, hr⟩
      have hsum_diff :
          (∑ r : Fin d, L.coeff r * n₁ r) - (∑ r : Fin d, L.coeff r * n₂ r) =
            L.coeff r₀ * (n₁ r₀ - n₂ r₀) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r₀]
        · ring
        · intro r _ hne
          rw [hrest r hne, sub_self]
        · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
      have hprod0 : L.coeff r₀ * (n₁ r₀ - n₂ r₀) = 0 := by
        simp only [AffineForm.eval] at h1 h2
        linarith
      have hr0_eq : n₁ r₀ = n₂ r₀ := by
        rcases mul_eq_zero.mp hprod0 with h | h
        · exact absurd h hr₀
        · linarith
      ext r
      by_cases hr : r = r₀
      · subst hr; exact hr0_eq
      · exact hrest r hr
    have hsub : ((boxTupleSet d X).filter (fun n => L.eval n = 0)).image proj ⊆ target := by
      intro y hy
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
      have hbox := mem_boxTupleSet_iff.mp (Finset.mem_filter.mp hn).1
      rw [Fintype.mem_piFinset]
      intro r
      exact Finset.mem_Icc.mpr (hbox r.val)
    have hcard_target : target.card = X ^ (d - 1) := by
      simp only [target, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_subtype_compl, Fintype.card_unique, Fintype.card_fin]
      congr 1
      rw [Int.card_Icc]
      omega
    calc ((boxTupleSet d X).filter (fun n => L.eval n = 0)).card
        = (((boxTupleSet d X).filter (fun n => L.eval n = 0)).image proj).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ target.card := Finset.card_le_card hsub
      _ = X ^ (d - 1) := hcard_target
  · have hconst : L.const ≠ 0 := hL.resolve_left hnc
    have hzero : ∀ r : Fin d, L.coeff r = 0 := by
      intro r
      by_contra hr
      exact hnc ⟨r, hr⟩
    have hemp : (boxTupleSet d X).filter (fun n => L.eval n = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _
      simp [AffineForm.eval, hzero, hconst]
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

/-- Solution bound for `L(n) = a` when `L` is nonconstant. -/
lemma card_boxTupleSet_eval_eq_const_le {d : ℕ} (hd : 1 ≤ d) {L : AffineForm d}
    (hL : L.IsNonconstant) (a : ℤ) (X : ℕ) :
    ((boxTupleSet d X).filter (fun n => L.eval n = a)).card ≤ X ^ (d - 1) := by
  let L' : AffineForm d := ⟨L.coeff, L.const - a⟩
  have hL' : L'.IsNonconstant ∨ L'.const ≠ 0 := Or.inl hL
  have hfilt : (boxTupleSet d X).filter (fun n => L.eval n = a) =
      (boxTupleSet d X).filter (fun n => L'.eval n = 0) := by
    refine Finset.filter_congr fun n _ => ?_
    dsimp only [AffineForm.eval, L']
    constructor <;> intro h <;> linarith
  rw [hfilt]
  exact card_boxTupleSet_eval_eq_zero_le hd L' hL' X

/-- Bad tuples in `affineBox S c C X`: those where two distinct forms evaluate to values
at distance `0`, `2`, or `-2`. -/
def isBadTuple {d k : ℕ} (S : Fin k → AffineForm d) (n : Fin d → ℤ) : Prop :=
  ∃ i j : Fin k, i ≠ j ∧
    ((S i).eval n - (S j).eval n = 0 ∨
     (S i).eval n - (S j).eval n = 2 ∨
     (S i).eval n - (S j).eval n = -2)

instance decidableIsBadTuple {d k : ℕ} (S : Fin k → AffineForm d) :
    DecidablePred (isBadTuple S) := fun n =>
  inferInstanceAs (Decidable (∃ i j : Fin k, i ≠ j ∧
    ((S i).eval n - (S j).eval n = 0 ∨
     (S i).eval n - (S j).eval n = 2 ∨
     (S i).eval n - (S j).eval n = -2)))

/-- For a gap-2-free system `S`, at most `3 * k^2 * X^{d-1}` tuples in `affineBox S c C X` are bad. -/
lemma card_badTuples_le {d k : ℕ} (hd : 1 ≤ d) {S : Fin k → AffineForm d}
    (hS : GapTwoFree S) (c C : ℚ) (X : ℕ) :
    ((affineBox S c C X).filter (isBadTuple S)).card ≤ 3 * k ^ 2 * X ^ (d - 1) := by
  classical
  let E : Fin k × Fin k → Fin 3 → Finset (Fin d → ℤ) := fun ij t =>
    if ij.1 = ij.2 then ∅
    else
      let a : ℤ := if t.val = 0 then 0 else if t.val = 1 then 2 else -2
      (boxTupleSet d X).filter (fun n => (S ij.1).eval n - (S ij.2).eval n = a)
  have hsub : (affineBox S c C X).filter (isBadTuple S) ⊆
      Finset.univ.biUnion (fun p : (Fin k × Fin k) × Fin 3 => E p.1 p.2) := by
    intro n hn
    obtain ⟨hbox, i, j, hij, hdist⟩ := Finset.mem_filter.mp hn
    have hbox' := affineBox_subset_boxTupleSet S c C X hbox
    rw [Finset.mem_biUnion]
    rcases hdist with h0 | h2 | hm2
    · refine ⟨((i, j), ⟨0, by decide⟩), Finset.mem_univ _, ?_⟩
      simp [E, hij, hbox', h0]
    · refine ⟨((i, j), ⟨1, by decide⟩), Finset.mem_univ _, ?_⟩
      simp [E, hij, hbox', h2]
    · refine ⟨((i, j), ⟨2, by decide⟩), Finset.mem_univ _, ?_⟩
      simp [E, hij, hbox', hm2]
  have hcard_each : ∀ p : (Fin k × Fin k) × Fin 3, (E p.1 p.2).card ≤ X ^ (d - 1) := by
    rintro ⟨⟨i, j⟩, t⟩
    dsimp only [E]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      let a : ℤ := if t.val = 0 then 0 else if t.val = 1 then 2 else -2
      let L : AffineForm d := ⟨fun r => (S i).coeff r - (S j).coeff r, (S i).const - (S j).const - a⟩
      have hL_nz : L.IsNonconstant ∨ L.const ≠ 0 := by
        by_contra h
        push Not at h
        have hcoeff : (S i).coeff = (S j).coeff := by
          ext r
          have : L.coeff r = 0 := by
            by_contra hr; exact h.1 ⟨r, hr⟩
          dsimp [L] at this; linarith
        have hconst : (S i).const - (S j).const = a := by
          dsimp [L] at h; linarith
        have hdiff : (S i).DiffByConst (S j) a := ⟨hcoeff, hconst⟩
        have hgap := hS.2 i j hij
        have ha_cases : a = 0 ∨ a = 2 ∨ a = -2 := by
          dsimp [a]; split_ifs <;> simp
        rcases ha_cases with ha | ha | ha <;> rw [ha] at hdiff
        · exact hgap.1 hdiff
        · exact hgap.2.1 hdiff
        · exact hgap.2.2 hdiff
      have hfilt : (boxTupleSet d X).filter (fun n => (S i).eval n - (S j).eval n = a) =
          (boxTupleSet d X).filter (fun n => L.eval n = 0) := by
        refine Finset.filter_congr fun n _ => ?_
        dsimp only [AffineForm.eval, L]
        have hsum : ∑ r : Fin d, ((S i).coeff r - (S j).coeff r) * n r =
            (∑ r : Fin d, (S i).coeff r * n r) - (∑ r : Fin d, (S j).coeff r * n r) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hsum]
        constructor <;> intro h <;> linarith
      change ((boxTupleSet d X).filter (fun n => (S i).eval n - (S j).eval n = a)).card ≤ X ^ (d - 1)
      rw [hfilt]
      exact card_boxTupleSet_eval_eq_zero_le hd L hL_nz X
  calc ((affineBox S c C X).filter (isBadTuple S)).card
      ≤ (Finset.univ.biUnion (fun p : (Fin k × Fin k) × Fin 3 => E p.1 p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p : (Fin k × Fin k) × Fin 3, (E p.1 p.2).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : (Fin k × Fin k) × Fin 3, X ^ (d - 1) := Finset.sum_le_sum fun p _ => hcard_each p
    _ = 3 * k ^ 2 * X ^ (d - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          smul_eq_mul]
        ring

/-- For a fixed integer `p : ℕ`, at most `2 * k * X^{d-1}` tuples `n ∈ affineBox S c C X`
have some form `S i` evaluating to `p` or `p + 2`. -/
lemma card_coin_dependent_tuples_le {d k : ℕ} (hd : 1 ≤ d) {S : Fin k → AffineForm d}
    (hS : ∀ i : Fin k, (S i).IsNonconstant) (c C : ℚ) (X p : ℕ) :
    ((affineBox S c C X).filter (fun n =>
      ∃ i : Fin k, (S i).eval n = (p : ℤ) ∨ (S i).eval n = ((p + 2 : ℕ) : ℤ))).card ≤
      2 * k * X ^ (d - 1) := by
  classical
  let E : Fin k × Bool → Finset (Fin d → ℤ) := fun ib =>
    (boxTupleSet d X).filter (fun n =>
      (S ib.1).eval n = if ib.2 then (p : ℤ) else ((p + 2 : ℕ) : ℤ))
  have hsub : (affineBox S c C X).filter (fun n =>
      ∃ i : Fin k, (S i).eval n = (p : ℤ) ∨ (S i).eval n = ((p + 2 : ℕ) : ℤ)) ⊆
      Finset.univ.biUnion E := by
    intro n hn
    obtain ⟨hbox, i, hval⟩ := Finset.mem_filter.mp hn
    have hbox' := affineBox_subset_boxTupleSet S c C X hbox
    rw [Finset.mem_biUnion]
    rcases hval with h1 | h2
    · exact ⟨(i, true), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hbox', h1⟩⟩
    · exact ⟨(i, false), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hbox', h2⟩⟩
  have hcard_each : ∀ ib : Fin k × Bool, (E ib).card ≤ X ^ (d - 1) := by
    rintro ⟨i, b⟩
    exact card_boxTupleSet_eval_eq_const_le hd (hS i) _ X
  calc ((affineBox S c C X).filter _).card
      ≤ (Finset.univ.biUnion E).card := Finset.card_le_card hsub
    _ ≤ ∑ ib : Fin k × Bool, (E ib).card := Finset.card_biUnion_le
    _ ≤ ∑ _ib : Fin k × Bool, X ^ (d - 1) := Finset.sum_le_sum fun ib _ => hcard_each ib
    _ = 2 * k * X ^ (d - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, smul_eq_mul]
        ring

/-- Reusable elementary bound: a product of `k` reals in `[0, 2]` is at most `2 ^ k`. -/
private lemma prod_fin_le_two_pow {k : ℕ} (a : Fin k → ℝ)
    (h0 : ∀ i, 0 ≤ a i) (h2 : ∀ i, a i ≤ 2) :
    ∏ i : Fin k, a i ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact mul_le_mul (h2 0)
      (ih (fun i => a i.succ) (fun i => h0 i.succ) (fun i => h2 i.succ))
      (Finset.prod_nonneg fun i _ => h0 i.succ) (by norm_num)

/-! ### Weighted affine constellation sums and exact expectation on good tuples -/

/-- Weighted affine constellation sum under a prime weighting `w : ℕ → ℕ`. -/
def weightedConstellationSum {d k : ℕ} (S : Fin k → AffineForm d) (c C : ℚ) (X : ℕ)
    (w : ℕ → ℕ) (g : (Fin d → ℤ) → ℂ) : ℂ :=
  ∑ n ∈ affineBox S c C X, g n * ∏ i : Fin k, (w ((S i).eval n).toNat : ℂ)

/-- Genuine prime affine constellation sum (corresponding to `w = 1_Prime`). -/
def primeConstellationSum {d k : ℕ} (S : Fin k → AffineForm d) (c C : ℚ) (X : ℕ)
    (g : (Fin d → ℤ) → ℂ) : ℂ :=
  ∑ n ∈ affineBox S c C X, g n * ∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℂ) else 0)

/-- Extend a finite Boolean assignment `σ : Fin N → Bool` to `ℕ → Bool` by `false` past `N`. -/
def extendFin {N : ℕ} (σ : Fin N → Bool) (p : ℕ) : Bool :=
  if h : p < N then σ ⟨p, h⟩ else false

lemma extendFin_restrictFin {N p : ℕ} (η : ℕ → Bool) (hp : p < N) :
    extendFin (restrictFin N η) p = η p := by
  simp [extendFin, restrictFin, hp]

/-- Lower bound `c * X ≥ 16` guarantees every `L_i(n)` in `affineBox S c C X` is `≥ 16 > 7`. -/
lemma eval_ge_sixteen_of_mem_affineBox {d k : ℕ} {S : Fin k → AffineForm d} {c C : ℚ} {X : ℕ}
    (hX : (16 : ℚ) ≤ c * (X : ℚ)) {n : Fin d → ℤ} (hn : n ∈ affineBox S c C X) (i : Fin k) :
    16 ≤ (S i).eval n := by
  have hmem := (Finset.mem_filter.mp hn).2 i
  have h1 : (16 : ℚ) ≤ ((S i).eval n : ℚ) := hX.trans hmem.1
  exact_mod_cast h1

lemma eval_toNat_bounds_of_mem_affineBox {d k : ℕ} {S : Fin k → AffineForm d} {c C : ℚ} {X : ℕ}
    (hX : (16 : ℚ) ≤ c * (X : ℚ)) {n : Fin d → ℤ} (hn : n ∈ affineBox S c C X) (i : Fin k) :
    16 ≤ ((S i).eval n).toNat ∧
    (((S i).eval n).toNat : ℤ) = (S i).eval n ∧
    ((S i).eval n).toNat ≤ Nat.ceil (C * (X : ℚ)) := by
  have hge16 := eval_ge_sixteen_of_mem_affineBox hX hn i
  have htoNat : (((S i).eval n).toNat : ℤ) = (S i).eval n := Int.toNat_of_nonneg (by omega)
  have hmem := (Finset.mem_filter.mp hn).2 i
  have hle : (((S i).eval n).toNat : ℚ) ≤ C * (X : ℚ) := by
    have : (((S i).eval n).toNat : ℚ) = ((S i).eval n : ℚ) := by exact_mod_cast htoNat
    rw [this]; exact hmem.2
  have hceil : ((S i).eval n).toNat ≤ Nat.ceil (C * (X : ℚ)) := by
    exact_mod_cast hle.trans (Nat.le_ceil (C * (X : ℚ)))
  exact ⟨by omega, htoNat, hceil⟩

/-- On any single good tuple `n ∈ affineBox S c C X` (with `c * X ≥ 16`), for any fixed
valid block-flip signs `δ`, the uniform expectation over `σ : Fin N → Bool` (where
`Nat.ceil (C * X) + 3 ≤ N`) of `∏_i w(combinedSign δ (extendFin σ), L_i(n))` equals
`∏_i 1_Prime(L_i(n))` identically! -/
lemma avgFin_goodTuple_prod_eq {d k : ℕ} {S : Fin k → AffineForm d} {c C : ℚ} {X N : ℕ}
    (hX : (16 : ℚ) ≤ c * (X : ℚ))
    (hN : Nat.ceil (C * (X : ℚ)) + 3 ≤ N)
    {δ : (m : ℕ) → Fin (numBlocks m) → ℤ} (hδ : ∀ m blk, δ m blk = 1 ∨ δ m blk = -1)
    {n : Fin d → ℤ} (hn : n ∈ affineBox S c C X) (hgood : ¬ isBadTuple S n) :
    avgFin N (fun σ => ∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) ((S i).eval n).toNat : ℝ)) =
      ∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℝ) else 0) := by
  classical
  let q : Fin k → ℕ := fun i => ((S i).eval n).toNat
  have hq_ge : ∀ i, 16 ≤ q i := fun i => (eval_toNat_bounds_of_mem_affineBox hX hn i).1
  have hq_int : ∀ i, (q i : ℤ) = (S i).eval n := fun i => (eval_toNat_bounds_of_mem_affineBox hX hn i).2.1
  have hq_le : ∀ i, q i ≤ Nat.ceil (C * (X : ℚ)) := fun i => (eval_toNat_bounds_of_mem_affineBox hX hn i).2.2
  -- Separate indices whose prime value lies on a large twin edge from those that are constant.
  let isVar : Fin k → Prop := fun i => IsLargeTwinStart (q i) ∨ IsLargeTwinStart (q i - 2)
  let V : Finset (Fin k) := Finset.univ.filter isVar
  let K : Finset (Fin k) := Finset.univ.filter (fun i => ¬ isVar i)
  -- For `i ∈ K`, `twinFreeWeight` does not depend on `σ` and equals `1_Prime(q i)`.
  have hconst_val : ∀ (σ : Fin N → Bool) (i : Fin k), ¬ isVar i →
      (twinFreeWeight (combinedSign δ (extendFin σ)) (q i) : ℝ) =
        if (q i).Prime then 1 else 0 := by
    intro σ i hi
    have hnotL : ¬ IsLargeTwinStart (q i) := fun h => hi (Or.inl h)
    have hnotU : ¬ IsLargeTwinStart (q i - 2) := fun h => hi (Or.inr h)
    have hne5 : q i ≠ 5 := by have := hq_ge i; omega
    unfold twinFreeWeight
    simp only [hne5, ↓reduceIte, hnotL, hnotU]
    split_ifs <;> simp
  -- For `i ∈ V`, define the unique coin index `coinIdx j : Fin N` and factor `fac j : Bool → ℝ`.
  let coinNat : Fin k → ℕ := fun i => if IsLargeTwinStart (q i) then q i else q i - 2
  have hcoin_lt : ∀ i : Fin k, coinNat i < N := by
    intro i
    have := hq_le i
    dsimp only [coinNat]
    split_ifs <;> omega
  let eV : ↥V ≃ Fin (Fintype.card ↥V) := Fintype.equivFin ↥V
  let coinIdx : Fin (Fintype.card ↥V) → Fin N := fun j =>
    let i := (eV.symm j).1
    ⟨coinNat i, hcoin_lt i⟩
  have hcoin_inj : Function.Injective coinIdx := by
    intro j₁ j₂ heq
    let i₁ := (eV.symm j₁).1
    let i₂ := (eV.symm j₂).1
    have hnat : coinNat i₁ = coinNat i₂ := congrArg Fin.val heq
    suffices hi : i₁ = i₂ by
      exact eV.symm.injective (Subtype.ext hi)
    by_contra hne
    have hnotbad : ¬ ((S i₁).eval n - (S i₂).eval n = 0 ∨
        (S i₁).eval n - (S i₂).eval n = 2 ∨ (S i₁).eval n - (S i₂).eval n = -2) :=
      fun h => hgood ⟨i₁, i₂, hne, h⟩
    have h1 := hq_int i₁
    have h2 := hq_int i₂
    have hge1 := hq_ge i₁
    have hge2 := hq_ge i₂
    dsimp only [coinNat] at hnat
    split_ifs at hnat <;> omega
  let fac : Fin (Fintype.card ↥V) → Bool → ℝ := fun j b =>
    let i := (eV.symm j).1
    if hL : IsLargeTwinStart (q i) then
      1 + ((δ (Nat.log 2 (q i)) (twinBlockFin (q i) hL) * boolToSign b : ℤ) : ℝ)
    else if hU : IsLargeTwinStart (q i - 2) then
      1 - ((δ (Nat.log 2 (q i - 2)) (twinBlockFin (q i - 2) hU) * boolToSign b : ℤ) : ℝ)
    else 1
  have hcast_add : ∀ s : ℤ, s = 1 ∨ s = -1 → (((1 + s).toNat : ℕ) : ℝ) = 1 + (s : ℝ) := by
    rintro s (rfl | rfl) <;> norm_num
  have hcast_sub : ∀ s : ℤ, s = 1 ∨ s = -1 → (((1 - s).toNat : ℕ) : ℝ) = 1 - (s : ℝ) := by
    rintro s (rfl | rfl) <;> norm_num
  have hsign_prod : ∀ (a b : ℤ), (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
      a * b = 1 ∨ a * b = -1 := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  have hfac_eq : ∀ (σ : Fin N → Bool) (j : Fin (Fintype.card ↥V)),
      let i := (eV.symm j).1
      (twinFreeWeight (combinedSign δ (extendFin σ)) (q i) : ℝ) = fac j (σ (coinIdx j)) := by
    intro σ j
    dsimp only [fac, coinIdx]
    have hiV : isVar (eV.symm j).1 := (Finset.mem_filter.mp (eV.symm j).2).2
    by_cases hL : IsLargeTwinStart (q (eV.symm j).1)
    · have hltN : q (eV.symm j).1 < N := by have := hq_le (eV.symm j).1; omega
      have hsign : combinedSign δ (extendFin σ) (q (eV.symm j).1) =
          δ (Nat.log 2 (q (eV.symm j).1)) (twinBlockFin (q (eV.symm j).1) hL) *
            boolToSign (σ ⟨q (eV.symm j).1, hltN⟩) := by
        unfold combinedSign
        simp only [hL, ↓reduceDIte]
        congr 2
        simp [extendFin, hltN]
      have hcoin_val : σ ⟨coinNat (eV.symm j).1, hcoin_lt (eV.symm j).1⟩ =
          σ ⟨q (eV.symm j).1, hltN⟩ := by
        congr 1; apply Fin.ext; simp [coinNat, hL]
      rw [twinFreeWeight_of_isLargeTwinStart _ hL, hsign]
      simp only [hL, ↓reduceDIte, hcoin_val]
      exact hcast_add _ (hsign_prod _ _ (hδ _ _) (boolToSign_eq_one_or_neg_one _))
    · have hU : IsLargeTwinStart (q (eV.symm j).1 - 2) := hiV.resolve_left hL
      have hge2 : 2 ≤ q (eV.symm j).1 := by have := hq_ge (eV.symm j).1; omega
      have hsub_add : q (eV.symm j).1 - 2 + 2 = q (eV.symm j).1 := Nat.sub_add_cancel hge2
      have htw : twinFreeWeight (combinedSign δ (extendFin σ)) (q (eV.symm j).1) =
          (1 - combinedSign δ (extendFin σ) (q (eV.symm j).1 - 2)).toNat := by
        conv_lhs => rw [← hsub_add]
        exact twinFreeWeight_of_isLargeTwinStart_add_two _ hU
      have hltN : q (eV.symm j).1 - 2 < N := by have := hq_le (eV.symm j).1; omega
      have hsign : combinedSign δ (extendFin σ) (q (eV.symm j).1 - 2) =
          δ (Nat.log 2 (q (eV.symm j).1 - 2)) (twinBlockFin (q (eV.symm j).1 - 2) hU) *
            boolToSign (σ ⟨q (eV.symm j).1 - 2, hltN⟩) := by
        unfold combinedSign
        simp only [hU, ↓reduceDIte]
        congr 2
        simp [extendFin, hltN]
      have hcoin_val : σ ⟨coinNat (eV.symm j).1, hcoin_lt (eV.symm j).1⟩ =
          σ ⟨q (eV.symm j).1 - 2, hltN⟩ := by
        congr 1; apply Fin.ext; simp [coinNat, hL]
      rw [htw, hsign]
      simp only [hL, ↓reduceDIte, hU, hcoin_val]
      exact hcast_sub _ (hsign_prod _ _ (hδ _ _) (boolToSign_eq_one_or_neg_one _))
  have hfac_avg : ∀ j : Fin (Fintype.card ↥V), (fac j false + fac j true) / 2 = 1 := by
    intro j
    dsimp only [fac]
    split_ifs with hL hU <;> (try simp only [boolToSign]) <;> push_cast <;> ring
  -- Factor `∏ i : Fin k` into `K` (constant) and `V` (independent coordinates).
  let constProd : ℝ := ∏ i ∈ K, (if (q i).Prime then (1 : ℝ) else 0)
  have hprod_split : ∀ σ : Fin N → Bool,
      (∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) (q i) : ℝ)) =
        constProd * ∏ j : Fin (Fintype.card ↥V), fac j (σ (coinIdx j)) := by
    intro σ
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ isVar]
    rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => hconst_val σ i (Finset.mem_filter.mp hi).2
    · refine Finset.prod_bij (fun i hi => eV ⟨i, hi⟩)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ h1 i₂ h2 heq
        exact congrArg Subtype.val (eV.injective heq)
      · intro j _
        exact ⟨(eV.symm j).1, (eV.symm j).2, by simp⟩
      · intro i hi
        have h := hfac_eq σ (eV ⟨i, hi⟩)
        simpa using h
  have hfun_eq : (fun σ : Fin N → Bool =>
        ∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) (q i) : ℝ)) =
      (fun σ : Fin N → Bool => constProd * ∏ j : Fin (Fintype.card ↥V), fac j (σ (coinIdx j))) :=
    funext hprod_split
  rw [hfun_eq]
  have hpull : avgFin N (fun σ => constProd * ∏ j : Fin (Fintype.card ↥V), fac j (σ (coinIdx j))) =
      constProd * avgFin N (fun σ => ∏ j : Fin (Fintype.card ↥V), fac j (σ (coinIdx j))) := by
    unfold avgFin
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [hpull, avgFin_prod_distinct_coords coinIdx hcoin_inj fac]
  have hones : ∏ j : Fin (Fintype.card ↥V), (fac j false + fac j true) / 2 = 1 :=
    Finset.prod_eq_one fun j _ => hfac_avg j
  rw [hones, mul_one]
  -- Every `i ∈ V` has `(q i).Prime`, so `constProd = ∏ i : Fin k, 1_Prime(q i)`.
  symm
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ isVar, mul_comm]
  have hV_prime : ∏ i ∈ V, (if (q i).Prime then (1 : ℝ) else 0) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hiV : isVar i := (Finset.mem_filter.mp hi).2
    have hprime : (q i).Prime := by
      rcases hiV with hL | hU
      · exact hL.2.1
      · have hge2 : 2 ≤ q i := by have := hq_ge i; omega
        have hp2 := hU.2.2
        rwa [Nat.sub_add_cancel hge2] at hp2
    simp [hprime]
  rw [hV_prime, mul_one]

/-! ### Active dyads and active blocks for a box `[cX, CX]` -/

/-- Lowest dyad index that can contain a large twin start affecting `[cX, CX]`. -/
noncomputable def mLo (c : ℚ) (X : ℕ) : ℕ :=
  Nat.log 2 (Nat.floor (c * (X : ℚ)) - 2)

/-- Highest dyad index that can contain a large twin start affecting `[cX, CX]`. -/
noncomputable def mHi (C : ℚ) (X : ℕ) : ℕ :=
  Nat.log 2 (Nat.ceil (C * (X : ℚ)))

/-- The finite set of all `(dyad, block)` pairs whose large twin starts can intersect `[cX - 2, CX]`. -/
noncomputable def activeBlocks (c C : ℚ) (X : ℕ) : Finset (Σ m : ℕ, Fin (numBlocks m)) :=
  (Finset.Icc (mLo c X) (mHi C X)).sigma (fun m => (Finset.univ : Finset (Fin (numBlocks m))))

/-- Upper bound on the number of active blocks in `[cX - 2, CX]`. -/
lemma card_activeBlocks_le {c C : ℚ} (hc : 0 < c) (hC : c < C) {X : ℕ} (hX1 : 1 ≤ X) :
    ((activeBlocks c C X).card : ℝ) ≤
      (2 * ((C : ℝ) + 1) * (X : ℝ)) / (hDyad (mLo c X) : ℝ) + ((mHi C X : ℝ) + 1) := by
  have hcard : (activeBlocks c C X).card =
      ∑ m ∈ Finset.Icc (mLo c X) (mHi C X), numBlocks m := by
    simp [activeBlocks]
  rw [hcard, Nat.cast_sum]
  have hpos_h : (0 : ℝ) < (hDyad (mLo c X) : ℝ) := by exact_mod_cast hDyad_pos (mLo c X)
  have hterm : ∀ m ∈ Finset.Icc (mLo c X) (mHi C X),
      (numBlocks m : ℝ) ≤ (2 : ℝ) ^ m / (hDyad (mLo c X) : ℝ) + 1 := by
    intro m hm
    have hm_ge : mLo c X ≤ m := (Finset.mem_Icc.mp hm).1
    have hh_le : (hDyad (mLo c X) : ℝ) ≤ (hDyad m : ℝ) := by
      exact_mod_cast hDyad_mono hm_ge
    have hnb : (numBlocks m : ℝ) ≤ ((2 ^ m / hDyad m : ℕ) : ℝ) + 1 := by
      exact_mod_cast numBlocks_le m
    have hdiv : ((2 ^ m / hDyad m : ℕ) : ℝ) ≤ (2 : ℝ) ^ m / (hDyad m : ℝ) := by
      have hhpos : (0 : ℝ) < (hDyad m : ℝ) := by exact_mod_cast hDyad_pos m
      rw [le_div_iff₀ hhpos]
      exact_mod_cast Nat.div_mul_le_self (2 ^ m) (hDyad m)
    have hmono : (2 : ℝ) ^ m / (hDyad m : ℝ) ≤ (2 : ℝ) ^ m / (hDyad (mLo c X) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hpos_h hh_le
    linarith
  have hsum_pow : ∑ m ∈ Finset.Icc (mLo c X) (mHi C X), (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (mHi C X + 1) := by
    have hsub : Finset.Icc (mLo c X) (mHi C X) ⊆ Finset.range (mHi C X + 1) := by
      intro m hm
      rw [Finset.mem_range]
      have := (Finset.mem_Icc.mp hm).2
      omega
    have hgeom : ∑ m ∈ Finset.range (mHi C X + 1), (2 : ℝ) ^ m = (2 : ℝ) ^ (mHi C X + 1) - 1 := by
      have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (mHi C X + 1)
      linarith
    calc ∑ m ∈ Finset.Icc (mLo c X) (mHi C X), (2 : ℝ) ^ m
        ≤ ∑ m ∈ Finset.range (mHi C X + 1), (2 : ℝ) ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (2 : ℝ) ^ (mHi C X + 1) - 1 := hgeom
      _ ≤ (2 : ℝ) ^ (mHi C X + 1) := by linarith
  have hpow_le : (2 : ℝ) ^ (mHi C X + 1) ≤ 2 * ((C : ℝ) + 1) * (X : ℝ) := by
    have hCpos : 0 < C := hc.trans hC
    have hceil_pos : 0 < Nat.ceil (C * (X : ℚ)) := by
      have hCX : (0 : ℚ) < C * (X : ℚ) := mul_pos hCpos (by exact_mod_cast hX1)
      exact Nat.ceil_pos.mpr hCX
    have hlog_le : (2 : ℝ) ^ (mHi C X) ≤ (Nat.ceil (C * (X : ℚ)) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hceil_pos.ne'
    have hceil_le : (Nat.ceil (C * (X : ℚ)) : ℝ) ≤ (C : ℝ) * (X : ℝ) + 1 := by
      have hq : (Nat.ceil (C * (X : ℚ)) : ℚ) < C * (X : ℚ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hCpos.le (Nat.cast_nonneg X))
      have hr : (Nat.ceil (C * (X : ℚ)) : ℝ) < (C : ℝ) * (X : ℝ) + 1 := by exact_mod_cast hq
      exact hr.le
    have hX1r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    rw [pow_succ']
    nlinarith
  have hcard_Icc : ((Finset.Icc (mLo c X) (mHi C X)).card : ℝ) ≤ (mHi C X : ℝ) + 1 := by
    have : (Finset.Icc (mLo c X) (mHi C X)).card ≤ mHi C X + 1 := by
      rw [Nat.card_Icc]; omega
    exact_mod_cast this
  calc ∑ m ∈ Finset.Icc (mLo c X) (mHi C X), (numBlocks m : ℝ)
      ≤ ∑ m ∈ Finset.Icc (mLo c X) (mHi C X), ((2 : ℝ) ^ m / (hDyad (mLo c X) : ℝ) + 1) :=
        Finset.sum_le_sum hterm
    _ = (∑ m ∈ Finset.Icc (mLo c X) (mHi C X), (2 : ℝ) ^ m) / (hDyad (mLo c X) : ℝ) +
          ((Finset.Icc (mLo c X) (mHi C X)).card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (2 : ℝ) ^ (mHi C X + 1) / (hDyad (mLo c X) : ℝ) + ((mHi C X : ℝ) + 1) :=
        add_le_add (div_le_div_of_nonneg_right hsum_pow hpos_h.le) hcard_Icc
    _ ≤ (2 * ((C : ℝ) + 1) * (X : ℝ)) / (hDyad (mLo c X) : ℝ) + ((mHi C X : ℝ) + 1) :=
        add_le_add (div_le_div_of_nonneg_right hpow_le hpos_h.le) le_rfl

/-- Expand a finite Boolean vector on `activeBlocks c C X` to a full block-flip sign function `δ`. -/
noncomputable def expandBlockFlips (c C : ℚ) (X : ℕ)
    (β : {x // x ∈ activeBlocks c C X} → Bool) (m : ℕ) (blk : Fin (numBlocks m)) : ℤ :=
  if h : (⟨m, blk⟩ : Σ m, Fin (numBlocks m)) ∈ activeBlocks c C X then
    boolToSign (β ⟨⟨m, blk⟩, h⟩)
  else 1

lemma expandBlockFlips_sign (c C : ℚ) (X : ℕ)
    (β : {x // x ∈ activeBlocks c C X} → Bool) :
    ∀ m blk, expandBlockFlips c C X β m blk = 1 ∨ expandBlockFlips c C X β m blk = -1 := by
  intro m blk
  unfold expandBlockFlips
  split_ifs
  · exact boolToSign_eq_one_or_neg_one _
  · exact Or.inl rfl

/-- Restrict any full block-flip sign function `δ` to `activeBlocks c C X`. -/
noncomputable def restrictBlockFlips (c C : ℚ) (X : ℕ)
    (δ : (m : ℕ) → Fin (numBlocks m) → ℤ) : {x // x ∈ activeBlocks c C X} → Bool :=
  fun x => decide (δ x.1.1 x.1.2 = 1)

private lemma expand_restrict_blockFlips_eq {c C : ℚ} {X : ℕ}
    {δ : (m : ℕ) → Fin (numBlocks m) → ℤ} (hδ : ∀ m blk, δ m blk = 1 ∨ δ m blk = -1)
    {m : ℕ} (hm_lo : mLo c X ≤ m) (hm_hi : m ≤ mHi C X) (blk : Fin (numBlocks m)) :
    expandBlockFlips c C X (restrictBlockFlips c C X δ) m blk = δ m blk := by
  have hact : (⟨m, blk⟩ : Σ m, Fin (numBlocks m)) ∈ activeBlocks c C X :=
    Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩, Finset.mem_univ _⟩
  unfold expandBlockFlips
  simp only [hact, ↓reduceDIte]
  unfold restrictBlockFlips
  rcases hδ m blk with h1 | h1 <;> simp [h1, boolToSign]

private lemma combinedSign_eq_restricted {c C : ℚ} {X p : ℕ}
    {δ : (m : ℕ) → Fin (numBlocks m) → ℤ} (hδ : ∀ m blk, δ m blk = 1 ∨ δ m blk = -1)
    (η : ℕ → Bool) (hp : IsLargeTwinStart p)
    (hp_lo : Nat.floor (c * (X : ℚ)) - 2 ≤ p) (hp_hi : p ≤ Nat.ceil (C * (X : ℚ))) :
    combinedSign δ η p =
      combinedSign (expandBlockFlips c C X (restrictBlockFlips c C X δ))
        (extendFin (restrictFin (Nat.ceil (C * (X : ℚ)) + 3) η)) p := by
  have hp_lt_N : p < Nat.ceil (C * (X : ℚ)) + 3 := by omega
  unfold combinedSign
  simp only [hp, ↓reduceDIte]
  rw [extendFin_restrictFin η hp_lt_N,
    expand_restrict_blockFlips_eq hδ (Nat.log_mono_right hp_lo) (Nat.log_mono_right hp_hi)]

private lemma twinFreeWeight_congr_at {ε₁ ε₂ : ℕ → ℤ} {q : ℕ} (hq5 : q ≠ 5)
    (hL : IsLargeTwinStart q → ε₁ q = ε₂ q)
    (hU : IsLargeTwinStart (q - 2) → ε₁ (q - 2) = ε₂ (q - 2)) :
    twinFreeWeight ε₁ q = twinFreeWeight ε₂ q := by
  unfold twinFreeWeight
  simp only [hq5, ↓reduceIte]
  split_ifs with h1 h2
  · rw [hL h1]
  · rw [hU h2]
  · rfl
  · rfl

/-- For `c * X ≥ 16` and `N = Nat.ceil (C * X) + 3`, `weightedConstellationSum` depends on `δ`
only through `restrictBlockFlips c C X δ` and on `η` only through `restrictFin N η`. -/
lemma weightedConstellationSum_eq_restricted {d k : ℕ} {S : Fin k → AffineForm d} {c C : ℚ}
    {X : ℕ} (hX : (16 : ℚ) ≤ c * (X : ℚ))
    {δ : (m : ℕ) → Fin (numBlocks m) → ℤ} (hδ : ∀ m blk, δ m blk = 1 ∨ δ m blk = -1)
    (η : ℕ → Bool) (g : (Fin d → ℤ) → ℂ) :
    weightedConstellationSum S c C X (twinFreeWeight (combinedSign δ η)) g =
      weightedConstellationSum S c C X
        (twinFreeWeight (combinedSign (expandBlockFlips c C X (restrictBlockFlips c C X δ))
          (extendFin (restrictFin (Nat.ceil (C * (X : ℚ)) + 3) η)))) g := by
  unfold weightedConstellationSum
  refine Finset.sum_congr rfl fun n hn => ?_
  refine congrArg (g n * ·) ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  refine congrArg (Nat.cast : ℕ → ℂ) ?_
  have hmem := (Finset.mem_filter.mp hn).2 i
  obtain ⟨hq16, hqint, hqle⟩ := eval_toNat_bounds_of_mem_affineBox hX hn i
  have hq_floor : Nat.floor (c * (X : ℚ)) ≤ ((S i).eval n).toNat := by
    have hq_ge : c * (X : ℚ) ≤ (((S i).eval n).toNat : ℚ) := by
      have : (((S i).eval n).toNat : ℚ) = ((S i).eval n : ℚ) := by exact_mod_cast hqint
      rw [this]; exact hmem.1
    exact Nat.floor_le_of_le hq_ge
  exact twinFreeWeight_congr_at (by omega)
    (fun hL => combinedSign_eq_restricted hδ η hL (by omega) hqle)
    (fun hU => combinedSign_eq_restricted hδ η hU (by omega) (by omega))

/-! ### Bounded differences and McDiarmid tail bound at scale `X` -/

/-- Sensitivity bound for `Re` and `Im` of `weightedConstellationSum` under flipping one coin `σ p`. -/
lemma weightedConstellationSum_bounded_diff {d k : ℕ} (hd : 1 ≤ d)
    {S : Fin k → AffineForm d} (hS : ∀ i, (S i).IsNonconstant) {c C : ℚ} {X : ℕ}
    (hX : (16 : ℚ) ≤ c * (X : ℚ))
    {δ : (m : ℕ) → Fin (numBlocks m) → ℤ} (hδ : ∀ m blk, δ m blk = 1 ∨ δ m blk = -1)
    {g : (Fin d → ℤ) → ℂ} {G : ℝ} (hG : ∀ n, ‖g n‖ ≤ G) (hG0 : 0 ≤ G)
    (σ : Fin (Nat.ceil (C * (X : ℚ)) + 3) → Bool)
    (p : Fin (Nat.ceil (C * (X : ℚ)) + 3)) (b : Bool) :
    let F := fun τ : Fin (Nat.ceil (C * (X : ℚ)) + 3) → Bool =>
      weightedConstellationSum S c C X (twinFreeWeight (combinedSign δ (extendFin τ))) g
    ‖F σ - F (Function.update σ p b)‖ ≤
      if IsLargeTwinStart p.val ∧ p.val ≤ Nat.ceil (C * (X : ℚ)) then
        2 * (k : ℝ) * (2 : ℝ) ^ k * G * (X : ℝ) ^ (d - 1)
      else 0 := by
  classical
  intro F
  let σ' := Function.update σ p b
  let w₁ := twinFreeWeight (combinedSign δ (extendFin σ))
  let w₂ := twinFreeWeight (combinedSign δ (extendFin σ'))
  have hε₁ : IsSignFn (combinedSign δ (extendFin σ)) := combinedSign_isSignFn hδ _
  have hε₂ : IsSignFn (combinedSign δ (extendFin σ')) := combinedSign_isSignFn hδ _
  -- Check when `w₁ q ≠ w₂ q`: only possible if `IsLargeTwinStart p.val` and `q ∈ {p.val, p.val + 2}`.
  have hw_eq : ∀ q : ℕ, 16 ≤ q →
      (¬ (IsLargeTwinStart p.val ∧ (q = p.val ∨ q = p.val + 2))) → w₁ q = w₂ q := by
    intro q hq16 hcond
    have hne5 : q ≠ 5 := by omega
    dsimp only [w₁, w₂]
    unfold twinFreeWeight
    simp only [hne5, ↓reduceIte]
    split_ifs with hL hU
    · have hne : q ≠ p.val := fun h => hcond ⟨h ▸ hL, Or.inl h⟩
      have hext : extendFin σ q = extendFin σ' q := by
        unfold extendFin
        split_ifs with hlt
        · have hfin_ne : (⟨q, hlt⟩ : Fin (Nat.ceil (C * (X : ℚ)) + 3)) ≠ p :=
            fun heq => hne (congrArg Fin.val heq)
          exact (Function.update_of_ne hfin_ne b σ).symm
        · rfl
      simp [combinedSign, hL, hext]
    · have hne : q - 2 ≠ p.val := fun h => hcond ⟨h ▸ hU, Or.inr (by omega)⟩
      have hext : extendFin σ (q - 2) = extendFin σ' (q - 2) := by
        unfold extendFin
        split_ifs with hlt
        · have hfin_ne : (⟨q - 2, hlt⟩ : Fin (Nat.ceil (C * (X : ℚ)) + 3)) ≠ p :=
            fun heq => hne (congrArg Fin.val heq)
          exact (Function.update_of_ne hfin_ne b σ).symm
        · rfl
      simp [combinedSign, hU, hext]
    · rfl
    · rfl
  -- If `p` is not an active large twin start `≤ Nat.ceil (C * X)`, then `F σ = F σ'`.
  by_cases hp_act : IsLargeTwinStart p.val ∧ p.val ≤ Nat.ceil (C * (X : ℚ))
  · simp only [hp_act]
    let D := (affineBox S c C X).filter (fun n =>
      ∃ i : Fin k, (S i).eval n = (p.val : ℤ) ∨ (S i).eval n = ((p.val + 2 : ℕ) : ℤ))
    have hdiff_eq : F σ - F σ' =
        ∑ n ∈ D, g n * ((∏ i : Fin k, (w₁ ((S i).eval n).toNat : ℂ)) -
          (∏ i : Fin k, (w₂ ((S i).eval n).toNat : ℂ))) := by
      dsimp only [F, weightedConstellationSum]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ n ∈ affineBox S c C X,
          g n * (∏ i : Fin k, (w₁ ((S i).eval n).toNat : ℂ)) -
            g n * (∏ i : Fin k, (w₂ ((S i).eval n).toNat : ℂ)) =
          if n ∈ D then
            g n * ((∏ i : Fin k, (w₁ ((S i).eval n).toNat : ℂ)) -
              (∏ i : Fin k, (w₂ ((S i).eval n).toNat : ℂ)))
          else 0 := by
        intro n hn
        split_ifs with hnD
        · ring
        · have hprod_eq : (∏ i : Fin k, (w₁ ((S i).eval n).toNat : ℂ)) =
              (∏ i : Fin k, (w₂ ((S i).eval n).toNat : ℂ)) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            obtain ⟨hq16, hqint, _⟩ := eval_toNat_bounds_of_mem_affineBox hX hn i
            congr 1
            refine hw_eq _ hq16 ?_
            rintro ⟨_, hq⟩
            apply hnD
            refine Finset.mem_filter.mpr ⟨hn, i, ?_⟩
            rcases hq with hq | hq <;> [left; right] <;> omega
          rw [hprod_eq, sub_self]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext n
      simp [D]
    rw [hdiff_eq]
    have hprod_le : ∀ (ε : ℕ → ℤ) (hε : IsSignFn ε) (n : Fin d → ℤ),
        0 ≤ (∏ i : Fin k, (twinFreeWeight ε ((S i).eval n).toNat : ℝ)) ∧
        (∏ i : Fin k, (twinFreeWeight ε ((S i).eval n).toNat : ℝ)) ≤ (2 : ℝ) ^ k := by
      intro ε hε n
      exact ⟨Finset.prod_nonneg fun i _ => Nat.cast_nonneg _,
        prod_fin_le_two_pow _ (fun i => Nat.cast_nonneg _)
          (fun i => by exact_mod_cast twinFreeWeight_le_two hε _)⟩
    have hterm_norm : ∀ n ∈ D,
        ‖g n * ((∏ i : Fin k, (w₁ ((S i).eval n).toNat : ℂ)) -
          (∏ i : Fin k, (w₂ ((S i).eval n).toNat : ℂ)))‖ ≤ (2 : ℝ) ^ k * G := by
      intro n _
      rw [norm_mul]
      have hreal : (∏ i : Fin k, (w₁ ((S i).eval n).toNat : ℂ)) -
          (∏ i : Fin k, (w₂ ((S i).eval n).toNat : ℂ)) =
          (((∏ i : Fin k, (w₁ ((S i).eval n).toNat : ℝ)) -
            (∏ i : Fin k, (w₂ ((S i).eval n).toNat : ℝ)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hreal, Complex.norm_real, Real.norm_eq_abs]
      have hb1 := hprod_le _ hε₁ n
      have hb2 := hprod_le _ hε₂ n
      have habs : |(∏ i : Fin k, (w₁ ((S i).eval n).toNat : ℝ)) -
          (∏ i : Fin k, (w₂ ((S i).eval n).toNat : ℝ))| ≤ (2 : ℝ) ^ k :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc ‖g n‖ * |(∏ i : Fin k, (w₁ ((S i).eval n).toNat : ℝ)) -
            (∏ i : Fin k, (w₂ ((S i).eval n).toNat : ℝ))|
          ≤ G * (2 : ℝ) ^ k := mul_le_mul (hG n) habs (abs_nonneg _) hG0
        _ = (2 : ℝ) ^ k * G := by ring
    have hD_card : (D.card : ℝ) ≤ 2 * (k : ℝ) * (X : ℝ) ^ (d - 1) := by
      exact_mod_cast card_coin_dependent_tuples_le hd hS c C X p.val
    calc ‖∑ n ∈ D, g n * ((∏ i : Fin k, (w₁ ((S i).eval n).toNat : ℂ)) -
            (∏ i : Fin k, (w₂ ((S i).eval n).toNat : ℂ)))‖
        ≤ ∑ n ∈ D, ‖g n * ((∏ i : Fin k, (w₁ ((S i).eval n).toNat : ℂ)) -
            (∏ i : Fin k, (w₂ ((S i).eval n).toNat : ℂ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ D, (2 : ℝ) ^ k * G := Finset.sum_le_sum hterm_norm
      _ = (D.card : ℝ) * ((2 : ℝ) ^ k * G) := by simp
      _ ≤ (2 * (k : ℝ) * (X : ℝ) ^ (d - 1)) * ((2 : ℝ) ^ k * G) :=
          mul_le_mul_of_nonneg_right hD_card (by positivity)
      _ = 2 * (k : ℝ) * (2 : ℝ) ^ k * G * (X : ℝ) ^ (d - 1) := by ring
  · simp only [hp_act, ↓reduceIte]
    have hFeq : F σ = F σ' := by
      dsimp only [F, weightedConstellationSum]
      refine Finset.sum_congr rfl fun n hn => ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      obtain ⟨hq16, _, hqle⟩ := eval_toNat_bounds_of_mem_affineBox hX hn i
      congr 1
      refine hw_eq _ hq16 ?_
      rintro ⟨hL, hq⟩
      apply hp_act
      refine ⟨hL, ?_⟩
      rcases hq with hq | hq <;> omega
    rw [hFeq]
    dsimp only [σ']
    simp

/-- Expectation discrepancy between `weightedConstellationSum` (averaged over `σ : Fin N → Bool`)
and `primeConstellationSum`, bounded by `3 * k^2 * 2^k * G * X^{d-1}`. -/
lemma expectation_discrepancy_le {d k : ℕ} (hd : 1 ≤ d)
    {S : Fin k → AffineForm d} (hS : GapTwoFree S) {c C : ℚ} {X : ℕ}
    (hX : (16 : ℚ) ≤ c * (X : ℚ))
    {δ : (m : ℕ) → Fin (numBlocks m) → ℤ} (hδ : ∀ m blk, δ m blk = 1 ∨ δ m blk = -1)
    {g : (Fin d → ℤ) → ℂ} {G : ℝ} (hG : ∀ n, ‖g n‖ ≤ G) (hG0 : 0 ≤ G) :
    let N := Nat.ceil (C * (X : ℚ)) + 3
    let F := fun σ : Fin N → Bool =>
      weightedConstellationSum S c C X (twinFreeWeight (combinedSign δ (extendFin σ))) g
    let E : ℂ := ⟨avgFin N (fun σ => (F σ).re), avgFin N (fun σ => (F σ).im)⟩
    ‖E - primeConstellationSum S c C X g‖ ≤ 3 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k * G * (X : ℝ) ^ (d - 1) := by
  classical
  intro N F E
  -- Write `E` as a sum over `n ∈ affineBox S c C X` using linearity of `avgFin`.
  have havg_sum : ∀ (s : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → (Fin N → Bool) → ℝ),
      avgFin N (fun σ => ∑ n ∈ s, h n σ) = ∑ n ∈ s, avgFin N (fun σ => h n σ) := by
    intro s h
    unfold avgFin
    rw [Finset.sum_comm, Finset.sum_div]
  have havg_mul : ∀ (a : ℝ) (h : (Fin N → Bool) → ℝ),
      avgFin N (fun σ => a * h σ) = a * avgFin N h := by
    intro a h
    unfold avgFin
    rw [← Finset.mul_sum, mul_div_assoc]
  have hE_eq : E = ∑ n ∈ affineBox S c C X,
      g n * (avgFin N (fun σ =>
        ∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) ((S i).eval n).toNat : ℝ)) : ℂ) := by
    apply Complex.ext
    · simp only [E, Complex.re_sum]
      have hFre : (fun σ : Fin N → Bool => (F σ).re) =
          (fun σ => ∑ n ∈ affineBox S c C X, (g n).re *
            ∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) ((S i).eval n).toNat : ℝ)) := by
        ext σ
        dsimp only [F, weightedConstellationSum]
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hprodC : (∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) ((S i).eval n).toNat : ℂ)) =
            ((∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) ((S i).eval n).toNat : ℝ) : ℝ) : ℂ) := by
          rw [Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun i _ => by simp
        rw [hprodC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hFre, havg_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [havg_mul, Complex.mul_re]
      simp
    · simp only [E, Complex.im_sum]
      have hFim : (fun σ : Fin N → Bool => (F σ).im) =
          (fun σ => ∑ n ∈ affineBox S c C X, (g n).im *
            ∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) ((S i).eval n).toNat : ℝ)) := by
        ext σ
        dsimp only [F, weightedConstellationSum]
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hprodC : (∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) ((S i).eval n).toNat : ℂ)) =
            ((∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) ((S i).eval n).toNat : ℝ) : ℝ) : ℂ) := by
          rw [Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun i _ => by simp
        rw [hprodC, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hFim, havg_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [havg_mul, Complex.mul_im]
      simp
  rw [hE_eq]
  unfold primeConstellationSum
  rw [← Finset.sum_sub_distrib]
  -- Good tuples cancel identically; only bad tuples survive.
  let B := (affineBox S c C X).filter (isBadTuple S)
  have hsub_eq :
      ∑ n ∈ affineBox S c C X,
        (g n * (avgFin N (fun σ =>
            ∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) ((S i).eval n).toNat : ℝ)) : ℂ) -
         g n * ∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℂ) else 0)) =
      ∑ n ∈ B,
        g n * (((avgFin N (fun σ =>
            ∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) ((S i).eval n).toNat : ℝ)) -
          ∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℝ) else 0) : ℝ) : ℂ)) := by
    have hrewrite : ∀ n ∈ affineBox S c C X,
        g n * (avgFin N (fun σ =>
            ∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) ((S i).eval n).toNat : ℝ)) : ℂ) -
        g n * ∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℂ) else 0) =
        if isBadTuple S n then
          g n * (((avgFin N (fun σ =>
              ∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) ((S i).eval n).toNat : ℝ)) -
            ∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℝ) else 0) : ℝ) : ℂ))
        else 0 := by
      intro n hn
      have hcastP : (∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℂ) else 0)) =
          ((∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℝ) else 0) : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
      rw [hcastP]
      split_ifs with hbad
      · push_cast; ring
      · rw [avgFin_goodTuple_prod_eq hX le_rfl hδ hn hbad, sub_self]
    rw [Finset.sum_congr rfl hrewrite, ← Finset.sum_filter]
  rw [hsub_eq]
  have hterm_bd : ∀ n ∈ B,
      ‖g n * (((avgFin N (fun σ =>
          ∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) ((S i).eval n).toNat : ℝ)) -
        ∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℝ) else 0) : ℝ) : ℂ))‖ ≤
        (2 : ℝ) ^ k * G := by
    intro n _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have havg_nonneg : 0 ≤ avgFin N (fun σ =>
        ∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) ((S i).eval n).toNat : ℝ)) := by
      unfold avgFin
      exact div_nonneg (Finset.sum_nonneg fun σ _ => Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)
        (by positivity)
    have havg_le : avgFin N (fun σ =>
        ∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) ((S i).eval n).toNat : ℝ)) ≤ (2 : ℝ) ^ k := by
      unfold avgFin
      have hsum : ∑ σ : Fin N → Bool,
          (∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) ((S i).eval n).toNat : ℝ)) ≤
          ∑ _σ : Fin N → Bool, (2 : ℝ) ^ k := by
        refine Finset.sum_le_sum fun σ _ => ?_
        exact prod_fin_le_two_pow _ (fun i => Nat.cast_nonneg _)
          (fun i => by exact_mod_cast twinFreeWeight_le_two (combinedSign_isSignFn hδ _) _)
      have hcard : (Fintype.card (Fin N → Bool) : ℝ) = (2 : ℝ) ^ N := by
        simp [Fintype.card_fin]
      calc (∑ σ : Fin N → Bool,
              ∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) ((S i).eval n).toNat : ℝ)) /
              (2 : ℝ) ^ N
          ≤ (∑ _σ : Fin N → Bool, (2 : ℝ) ^ k) / (2 : ℝ) ^ N :=
            div_le_div_of_nonneg_right hsum (by positivity)
        _ = ((2 : ℝ) ^ N * (2 : ℝ) ^ k) / (2 : ℝ) ^ N := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        _ = (2 : ℝ) ^ k := by field_simp
    have hP_nonneg : 0 ≤ ∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℝ) else 0) :=
      Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num
    have hP_le : ∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ k :=
      prod_fin_le_two_pow _ (fun i => by split_ifs <;> norm_num) (fun i => by split_ifs <;> norm_num)
    have habs : |avgFin N (fun σ =>
          ∏ i : Fin k, (twinFreeWeight (combinedSign δ (extendFin σ)) ((S i).eval n).toNat : ℝ)) -
        ∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℝ) else 0)| ≤ (2 : ℝ) ^ k :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc ‖g n‖ * |_| ≤ G * (2 : ℝ) ^ k := mul_le_mul (hG n) habs (abs_nonneg _) hG0
      _ = (2 : ℝ) ^ k * G := by ring
  have hB_card : (B.card : ℝ) ≤ 3 * (k : ℝ) ^ 2 * (X : ℝ) ^ (d - 1) := by
    exact_mod_cast card_badTuples_le hd hS c C X
  calc ‖∑ n ∈ B, _‖
      ≤ ∑ n ∈ B, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ B, (2 : ℝ) ^ k * G := Finset.sum_le_sum hterm_bd
    _ = (B.card : ℝ) * ((2 : ℝ) ^ k * G) := by simp
    _ ≤ (3 * (k : ℝ) ^ 2 * (X : ℝ) ^ (d - 1)) * ((2 : ℝ) ^ k * G) :=
        mul_le_mul_of_nonneg_right hB_card (by positivity)
    _ = 3 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k * G * (X : ℝ) ^ (d - 1) := by ring

/-! ### Single-scale union bound over all block flips and asymptotic decay -/

/-- The McDiarmid threshold `λ_X = X^d / (hDyad (mLo c X))^(1/4)`. -/
noncomputable def mcdThreshold (d : ℕ) (c : ℚ) (X : ℕ) : ℝ :=
  (X : ℝ) ^ d / Real.sqrt (Real.sqrt (hDyad (mLo c X) : ℝ))

/-- The bad coin event at scale `X`: there exists some block-flip choice `β` on `activeBlocks c C X`
for which either the real or imaginary part of `weightedConstellationSum` deviates from its
Rademacher mean by at least `mcdThreshold d c X`. -/
def constellationBadEvent {d k : ℕ} (S : Fin k → AffineForm d) (c C : ℚ)
    (g : (Fin d → ℤ) → ℂ) (X : ℕ) : Set (ℕ → Bool) :=
  let N := Nat.ceil (C * (X : ℚ)) + 3
  let lam := mcdThreshold d c X
  ⋃ β : {x // x ∈ activeBlocks c C X} → Bool,
    let δ := expandBlockFlips c C X β
    let F := fun σ : Fin N → Bool =>
      weightedConstellationSum S c C X (twinFreeWeight (combinedSign δ (extendFin σ))) g
    {η : ℕ → Bool | lam ≤ |(F (restrictFin N η)).re - avgFin N (fun σ => (F σ).re)|} ∪
    {η : ℕ → Bool | lam ≤ |(F (restrictFin N η)).im - avgFin N (fun σ => (F σ).im)|}

/-- Measure upper bound on `constellationBadEvent` via McDiarmid + union bound over `2^|activeBlocks|`. -/
lemma rademacherMeasure_constellationBadEvent_le {d k : ℕ} (hd : 1 ≤ d)
    {S : Fin k → AffineForm d} (hS : ∀ i, (S i).IsNonconstant)
    {c C : ℚ} (hc : 0 < c) (hC : c < C)
    {g : (Fin d → ℤ) → ℂ} {G : ℝ} (hG : ∀ n, ‖g n‖ ≤ G) (hG1 : 1 ≤ G)
    {X : ℕ} (hX1 : 1 ≤ X) (hX16 : (16 : ℚ) ≤ c * (X : ℚ)) :
    let K : ℝ := ((C : ℝ) + 2) * (2 * ((k : ℝ) + 1) * (2 : ℝ) ^ k * G) ^ 2
    rademacherMeasure (constellationBadEvent S c C g X) ≤
      ENNReal.ofReal (4 * Real.exp
        (((activeBlocks c C X).card : ℝ) * Real.log 2 -
          (2 / K) * ((X : ℝ) / Real.sqrt (hDyad (mLo c X) : ℝ)))) := by
  classical
  intro K
  let N := Nat.ceil (C * (X : ℚ)) + 3
  let lam := mcdThreshold d c X
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hc.trans hC
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hKpos : 0 < K := by dsimp [K]; positivity
  let V : ℝ := K * (X : ℝ) ^ (2 * d - 1)
  have hVpos : 0 < V := by dsimp [V]; positivity
  have hlam_nonneg : 0 ≤ lam := by dsimp [lam, mcdThreshold]; positivity
  -- Bound the probability for a fixed block-flip vector `β`.
  have hsingle : ∀ β : {x // x ∈ activeBlocks c C X} → Bool,
      let δ := expandBlockFlips c C X β
      let F := fun σ : Fin N → Bool =>
        weightedConstellationSum S c C X (twinFreeWeight (combinedSign δ (extendFin σ))) g
      rademacherMeasure
        ({η : ℕ → Bool | lam ≤ |(F (restrictFin N η)).re - avgFin N (fun σ => (F σ).re)|} ∪
         {η : ℕ → Bool | lam ≤ |(F (restrictFin N η)).im - avgFin N (fun σ => (F σ).im)|}) ≤
      ENNReal.ofReal (4 * Real.exp (-2 * lam ^ 2 / V)) := by
    intro β δ F
    let cs : Fin N → ℝ := fun p =>
      if IsLargeTwinStart p.val ∧ p.val ≤ Nat.ceil (C * (X : ℚ)) then
        2 * (k : ℝ) * (2 : ℝ) ^ k * G * (X : ℝ) ^ (d - 1)
      else 0
    have hcs_nonneg : ∀ p : Fin N, 0 ≤ cs p := by
      intro p; dsimp only [cs]; split_ifs <;> positivity
    have hbd_re : ∀ σ p b, |(F σ).re - (F (Function.update σ p b)).re| ≤ cs p := by
      intro σ p b
      have h1 : |(F σ).re - (F (Function.update σ p b)).re| ≤ ‖F σ - F (Function.update σ p b)‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (F σ - F (Function.update σ p b))
      exact h1.trans (weightedConstellationSum_bounded_diff hd hS hX16
        (expandBlockFlips_sign c C X β) hG (by linarith) σ p b)
    have hbd_im : ∀ σ p b, |(F σ).im - (F (Function.update σ p b)).im| ≤ cs p := by
      intro σ p b
      have h1 : |(F σ).im - (F (Function.update σ p b)).im| ≤ ‖F σ - F (Function.update σ p b)‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (F σ - F (Function.update σ p b))
      exact h1.trans (weightedConstellationSum_bounded_diff hd hS hX16
        (expandBlockFlips_sign c C X β) hG (by linarith) σ p b)
    have hsum_cs : ∑ p : Fin N, (cs p) ^ 2 ≤ V := by
      let A := Finset.univ.filter (fun p : Fin N =>
        IsLargeTwinStart p.val ∧ p.val ≤ Nat.ceil (C * (X : ℚ)))
      have hA_card : (A.card : ℝ) ≤ ((C : ℝ) + 2) * (X : ℝ) := by
        have hsub : A.image Fin.val ⊆ Finset.range (Nat.ceil (C * (X : ℚ)) + 1) := by
          intro x hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          have := (Finset.mem_filter.mp hp).2.2
          exact Finset.mem_range.mpr (by omega)
        have hle1 : A.card ≤ Nat.ceil (C * (X : ℚ)) + 1 := by
          rw [← Finset.card_image_of_injective A Fin.val_injective]
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
        have hceil_lt : (Nat.ceil (C * (X : ℚ)) : ℝ) ≤ (C : ℝ) * (X : ℝ) + 1 := by
          have hq : (Nat.ceil (C * (X : ℚ)) : ℚ) < C * (X : ℚ) + 1 :=
            Nat.ceil_lt_add_one (mul_nonneg (by exact_mod_cast hCpos.le) (Nat.cast_nonneg X))
          have hr : (Nat.ceil (C * (X : ℚ)) : ℝ) < (C : ℝ) * (X : ℝ) + 1 := by exact_mod_cast hq
          exact hr.le
        have hX1r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
        have hle2 : (A.card : ℝ) ≤ (Nat.ceil (C * (X : ℚ)) : ℝ) + 1 := by exact_mod_cast hle1
        nlinarith
      have hsum_eq : ∑ p : Fin N, (cs p) ^ 2 =
          (A.card : ℝ) * (2 * (k : ℝ) * (2 : ℝ) ^ k * G * (X : ℝ) ^ (d - 1)) ^ 2 := by
        have h1 : ∀ p : Fin N, (cs p) ^ 2 =
            if p ∈ A then (2 * (k : ℝ) * (2 : ℝ) ^ k * G * (X : ℝ) ^ (d - 1)) ^ 2 else 0 := by
          intro p
          dsimp only [cs, A]
          by_cases h : IsLargeTwinStart p.val ∧ p.val ≤ Nat.ceil (C * (X : ℚ))
          · simp [h]
          · simp [h]
        simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      have hk_le : (2 * (k : ℝ) * (2 : ℝ) ^ k * G) ^ 2 ≤
          (2 * ((k : ℝ) + 1) * (2 : ℝ) ^ k * G) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        have h1 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
      have hpow_X : (X : ℝ) * ((X : ℝ) ^ (d - 1)) ^ 2 = (X : ℝ) ^ (2 * d - 1) := by
        rw [← pow_mul, ← pow_succ']
        congr 1; omega
      calc (A.card : ℝ) * (2 * (k : ℝ) * (2 : ℝ) ^ k * G * (X : ℝ) ^ (d - 1)) ^ 2
          ≤ (((C : ℝ) + 2) * (X : ℝ)) *
              ((2 * ((k : ℝ) + 1) * (2 : ℝ) ^ k * G) ^ 2 * ((X : ℝ) ^ (d - 1)) ^ 2) := by
            have hfac : (2 * (k : ℝ) * (2 : ℝ) ^ k * G * (X : ℝ) ^ (d - 1)) ^ 2 =
                (2 * (k : ℝ) * (2 : ℝ) ^ k * G) ^ 2 * ((X : ℝ) ^ (d - 1)) ^ 2 := by ring
            rw [hfac]
            exact mul_le_mul hA_card (mul_le_mul_of_nonneg_right hk_le (by positivity))
              (by positivity) (by positivity)
        _ = K * ((X : ℝ) * ((X : ℝ) ^ (d - 1)) ^ 2) := by dsimp [K]; ring
        _ = V := by rw [hpow_X]
    have hmcd_re := mcdiarmid_fin hcs_nonneg hbd_re hVpos hsum_cs hlam_nonneg
    have hmcd_im := mcdiarmid_fin hcs_nonneg hbd_im hVpos hsum_cs hlam_nonneg
    have hmeas_re : rademacherMeasure
        {η : ℕ → Bool | lam ≤ |(F (restrictFin N η)).re - avgFin N (fun σ => (F σ).re)|} ≤
        ENNReal.ofReal (2 * Real.exp (-2 * lam ^ 2 / V)) := by
      rw [rademacherMeasure_preimage_fin N
        (fun σ => lam ≤ |(F σ).re - avgFin N (fun τ => (F τ).re)|)]
      have hcast : ((Finset.univ.filter (fun σ : Fin N → Bool =>
            lam ≤ |(F σ).re - avgFin N (fun σ => (F σ).re)|)).card : ENNReal) / (2 : ENNReal) ^ N =
          ENNReal.ofReal (((Finset.univ.filter (fun σ : Fin N → Bool =>
            lam ≤ |(F σ).re - avgFin N (fun σ => (F σ).re)|)).card : ℝ) / (2 : ℝ) ^ N) := by
        rw [ENNReal.ofReal_div_of_pos (by positivity)]
        simp [ENNReal.ofReal_pow]
      rw [hcast]
      exact ENNReal.ofReal_le_ofReal hmcd_re
    have hmeas_im : rademacherMeasure
        {η : ℕ → Bool | lam ≤ |(F (restrictFin N η)).im - avgFin N (fun σ => (F σ).im)|} ≤
        ENNReal.ofReal (2 * Real.exp (-2 * lam ^ 2 / V)) := by
      rw [rademacherMeasure_preimage_fin N
        (fun σ => lam ≤ |(F σ).im - avgFin N (fun τ => (F τ).im)|)]
      have hcast : ((Finset.univ.filter (fun σ : Fin N → Bool =>
            lam ≤ |(F σ).im - avgFin N (fun σ => (F σ).im)|)).card : ENNReal) / (2 : ENNReal) ^ N =
          ENNReal.ofReal (((Finset.univ.filter (fun σ : Fin N → Bool =>
            lam ≤ |(F σ).im - avgFin N (fun σ => (F σ).im)|)).card : ℝ) / (2 : ℝ) ^ N) := by
        rw [ENNReal.ofReal_div_of_pos (by positivity)]
        simp [ENNReal.ofReal_pow]
      rw [hcast]
      exact ENNReal.ofReal_le_ofReal hmcd_im
    calc rademacherMeasure (_ ∪ _)
        ≤ rademacherMeasure _ + rademacherMeasure _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * Real.exp (-2 * lam ^ 2 / V)) +
            ENNReal.ofReal (2 * Real.exp (-2 * lam ^ 2 / V)) := add_le_add hmeas_re hmeas_im
      _ = ENNReal.ofReal (4 * Real.exp (-2 * lam ^ 2 / V)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  -- Union bound over all `β : {x // x ∈ activeBlocks c C X} → Bool`.
  have hexp_eq : -2 * lam ^ 2 / V = -(2 / K) * ((X : ℝ) / Real.sqrt (hDyad (mLo c X) : ℝ)) := by
    have hhpos : (0 : ℝ) < (hDyad (mLo c X) : ℝ) := by exact_mod_cast hDyad_pos (mLo c X)
    have hsq : (Real.sqrt (Real.sqrt (hDyad (mLo c X) : ℝ))) ^ 2 =
        Real.sqrt (hDyad (mLo c X) : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hpow_X : ((X : ℝ) ^ d) ^ 2 / (X : ℝ) ^ (2 * d - 1) = (X : ℝ) := by
      rw [← pow_mul]
      have hne : (X : ℝ) ^ (2 * d - 1) ≠ 0 := pow_ne_zero _ hXpos.ne'
      rw [show d * 2 = (2 * d - 1) + 1 by omega, pow_succ, mul_div_cancel_left₀ _ hne]
    dsimp only [lam, mcdThreshold, V]
    rw [div_pow, hsq]
    have hsqrt_ne : Real.sqrt (hDyad (mLo c X) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hhpos).ne'
    have hXpow_ne : (X : ℝ) ^ (2 * d - 1) ≠ 0 := pow_ne_zero _ hXpos.ne'
    calc -2 * (((X : ℝ) ^ d) ^ 2 / Real.sqrt (hDyad (mLo c X) : ℝ)) / (K * (X : ℝ) ^ (2 * d - 1))
        = -(2 / K) * ((((X : ℝ) ^ d) ^ 2 / (X : ℝ) ^ (2 * d - 1)) /
            Real.sqrt (hDyad (mLo c X) : ℝ)) := by field_simp [hKpos.ne', hsqrt_ne, hXpow_ne]
      _ = -(2 / K) * ((X : ℝ) / Real.sqrt (hDyad (mLo c X) : ℝ)) := by rw [hpow_X]
  calc rademacherMeasure (constellationBadEvent S c C g X)
      ≤ ∑' β : {x // x ∈ activeBlocks c C X} → Bool,
          rademacherMeasure _ := measure_iUnion_le _
    _ = ∑ β : {x // x ∈ activeBlocks c C X} → Bool, rademacherMeasure _ := tsum_fintype _
    _ ≤ ∑ _β : {x // x ∈ activeBlocks c C X} → Bool,
          ENNReal.ofReal (4 * Real.exp (-2 * lam ^ 2 / V)) :=
        Finset.sum_le_sum fun β _ => hsingle β
    _ = (Fintype.card ({x // x ∈ activeBlocks c C X} → Bool) : ENNReal) *
          ENNReal.ofReal (4 * Real.exp (-2 * lam ^ 2 / V)) := by
        simp
    _ = ENNReal.ofReal ((2 : ℝ) ^ (activeBlocks c C X).card * (4 * Real.exp (-2 * lam ^ 2 / V))) := by
        have hcard : Fintype.card ({x // x ∈ activeBlocks c C X} → Bool) =
            2 ^ (activeBlocks c C X).card := by
          simp
        rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        simp
    _ = ENNReal.ofReal (4 * Real.exp
          (((activeBlocks c C X).card : ℝ) * Real.log 2 -
            (2 / K) * ((X : ℝ) / Real.sqrt (hDyad (mLo c X) : ℝ)))) := by
        congr 1
        rw [hexp_eq, sub_eq_add_neg, Real.exp_add]
        have h2pow : (2 : ℝ) ^ (activeBlocks c C X).card =
            Real.exp (((activeBlocks c C X).card : ℝ) * Real.log 2) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring_nf
        have hneg : -(2 / K * ((X : ℝ) / Real.sqrt (hDyad (mLo c X) : ℝ))) =
            -(2 / K) * ((X : ℝ) / Real.sqrt (hDyad (mLo c X) : ℝ)) := by ring
        rw [h2pow, hneg]
        ring

/-! ### Elementary asymptotic lemmas for `hDyad (mLo c X)` and summability in `X` -/

/-- For every `A > 0` and every `u > 0`, `exp(-(1/4) * √u) ≤ (64 * A^2)^A / u^A`. -/
lemma exp_neg_quarter_sqrt_le_div_rpow {A : ℝ} (hA : 0 < A) {u : ℝ} (hu : 0 < u) :
    Real.exp (-(1 / 4 : ℝ) * Real.sqrt u) ≤ ((64 * A ^ 2) ^ A) / (u ^ A) := by
  let t : ℝ := Real.sqrt u / (8 * A)
  have ht : 0 < t := by dsimp [t]; positivity
  have hlogt : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht]
  have hu_eq : u = (64 * A ^ 2) * t ^ 2 := by
    dsimp [t]
    have hsq : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu.le
    field_simp [hA.ne']
    nlinarith
  have hlogu : Real.log u ≤ Real.log (64 * A ^ 2) + Real.sqrt u / (4 * A) := by
    have hlog_eq : Real.log u = Real.log (64 * A ^ 2) + 2 * Real.log t := by
      conv_lhs => rw [hu_eq]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; rfl
    have h2t : 2 * t = Real.sqrt u / (4 * A) := by dsimp [t]; field_simp; ring
    linarith
  have hmul : A * Real.log u ≤ A * Real.log (64 * A ^ 2) + (1 / 4 : ℝ) * Real.sqrt u := by
    have h1 := mul_le_mul_of_nonneg_left hlogu hA.le
    have h2 : A * (Real.sqrt u / (4 * A)) = (1 / 4 : ℝ) * Real.sqrt u := by field_simp
    linarith
  have hexp : u ^ A ≤ (64 * A ^ 2) ^ A * Real.exp ((1 / 4 : ℝ) * Real.sqrt u) := by
    rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 64 * A ^ 2),
      ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hu A)]
  have hcancel : Real.exp (-(1 / 4 : ℝ) * Real.sqrt u) * Real.exp ((1 / 4 : ℝ) * Real.sqrt u) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (-(1 / 4 : ℝ) * Real.sqrt u) * u ^ A
      ≤ Real.exp (-(1 / 4 : ℝ) * Real.sqrt u) *
          ((64 * A ^ 2) ^ A * Real.exp ((1 / 4 : ℝ) * Real.sqrt u)) :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg _)
    _ = (64 * A ^ 2) ^ A *
          (Real.exp (-(1 / 4 : ℝ) * Real.sqrt u) * Real.exp ((1 / 4 : ℝ) * Real.sqrt u)) := by ring
    _ = (64 * A ^ 2) ^ A := by rw [hcancel, mul_one]

/-- Comparison between `hDyad (mLo c X)` and `exp(√(log X))` for sufficiently large `X`. -/
lemma eventually_hDyad_mLo_bounds {c : ℚ} (hc : 0 < c) :
    ∃ X₁ : ℕ, 16 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
      (16 : ℚ) ≤ c * (X : ℚ) ∧
      Real.exp (Real.sqrt (Real.log (X : ℝ)) - 1) ≤ (hDyad (mLo c X) : ℝ) ∧
      (hDyad (mLo c X) : ℝ) ≤ 2 * Real.exp (Real.sqrt (Real.log ((c : ℝ) * (X : ℝ)))) ∧
      (hDyad (mLo c X) : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
  have hcr : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  -- Pick `a := max 1 (Real.log (8 / c))` and `X₁` large enough so `log X ≥ max (4 * a^2 + 1) ...`.
  let a : ℝ := max 1 (Real.log (8 / (c : ℝ)))
  have ha1 : 1 ≤ a := le_max_left _ _
  -- Also ensure `2 * exp(√(log(c * X))) ≤ X^(1/2)`: since `√u ≤ (1/4) u + 1`, we get
  -- `2 * exp(√(log(c * X))) ≤ 2 * exp(1) * (c * X)^(1/4) ≤ X^(1/2)` once `X ≥ (2 * e * (c + 1))^4`.
  let B₁ : ℕ := Nat.ceil (16 / c) + 16
  let B₂ : ℕ := Nat.ceil (Real.exp (4 * a ^ 2 + 1)) + 16
  let B₃ : ℕ := Nat.ceil ((2 * Real.exp 1 * ((c : ℝ) + 1)) ^ 4) + 16
  let X₁ : ℕ := max B₁ (max B₂ B₃)
  refine ⟨X₁, by omega, fun X hX => ?_⟩
  have hX16 : (16 : ℚ) ≤ c * (X : ℚ) := by
    have h1 : (B₁ : ℚ) ≤ (X : ℚ) := by exact_mod_cast (le_max_left B₁ _).trans hX
    have h2 : 16 / c ≤ (B₁ : ℚ) := by
      dsimp [B₁]; push_cast; linarith [Nat.le_ceil (16 / c)]
    have h3 : 16 / c ≤ (X : ℚ) := h2.trans h1
    have h4 : (16 : ℚ) ≤ (X : ℚ) * c := (div_le_iff₀ hc).mp h3
    linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have h16n : 16 ≤ X := by omega
    exact_mod_cast (by omega : 0 < X)
  have hlogX_ge : 4 * a ^ 2 + 1 ≤ Real.log (X : ℝ) := by
    have h1 : (B₂ : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast ((le_max_left B₂ B₃).trans (le_max_right B₁ _)).trans hX
    have h2 : Real.exp (4 * a ^ 2 + 1) ≤ (X : ℝ) := by
      have : Real.exp (4 * a ^ 2 + 1) ≤ (B₂ : ℝ) := by
        dsimp [B₂]; push_cast; linarith [Nat.le_ceil (Real.exp (4 * a ^ 2 + 1))]
      exact this.trans h1
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h3
  -- Bound `2 ^ (mLo c X)` from below by `c * X / 8` and from above by `c * X`.
  have hfloor_ge : (c : ℝ) * (X : ℝ) / 2 ≤ ((Nat.floor (c * (X : ℚ)) - 2 : ℕ) : ℝ) := by
    have h16r : (16 : ℝ) ≤ (c : ℝ) * (X : ℝ) := by exact_mod_cast hX16
    have hfl_ge : (c : ℝ) * (X : ℝ) - 1 < (Nat.floor (c * (X : ℚ)) : ℝ) := by
      have hq := Nat.lt_floor_add_one (c * (X : ℚ))
      have hr : (c : ℝ) * (X : ℝ) < (Nat.floor (c * (X : ℚ)) : ℝ) + 1 := by exact_mod_cast hq
      linarith
    have hfl2 : 2 ≤ Nat.floor (c * (X : ℚ)) := by
      have : (2 : ℚ) ≤ c * (X : ℚ) := by linarith
      exact Nat.le_floor this
    rw [Nat.cast_sub hfl2]
    push_cast
    linarith
  have hfloor_le : ((Nat.floor (c * (X : ℚ)) - 2 : ℕ) : ℝ) ≤ (c : ℝ) * (X : ℝ) := by
    have h1 : ((Nat.floor (c * (X : ℚ)) - 2 : ℕ) : ℝ) ≤ (Nat.floor (c * (X : ℚ)) : ℝ) := by
      exact_mod_cast Nat.sub_le _ 2
    have h2 : (Nat.floor (c * (X : ℚ)) : ℝ) ≤ (c : ℝ) * (X : ℝ) := by
      have hq : (Nat.floor (c * (X : ℚ)) : ℚ) ≤ c * (X : ℚ) :=
        Nat.floor_le (mul_nonneg hc.le (Nat.cast_nonneg X))
      exact_mod_cast hq
    exact h1.trans h2
  have hpow_ge : (c : ℝ) * (X : ℝ) / 8 ≤ (2 : ℝ) ^ (mLo c X) := by
    have hlt : Nat.floor (c * (X : ℚ)) - 2 < 2 ^ (mLo c X + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have hlt_r : ((Nat.floor (c * (X : ℚ)) - 2 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (mLo c X) := by
      have : ((Nat.floor (c * (X : ℚ)) - 2 : ℕ) : ℝ) < (2 : ℝ) ^ (mLo c X + 1) := by
        exact_mod_cast hlt
      rw [pow_succ'] at this
      linarith
    linarith
  have hpow_le : (2 : ℝ) ^ (mLo c X) ≤ (c : ℝ) * (X : ℝ) := by
    have hfl_pos : 0 < Nat.floor (c * (X : ℚ)) - 2 := by
      have : (16 : ℚ) ≤ c * (X : ℚ) := hX16
      have hfl16 : 16 ≤ Nat.floor (c * (X : ℚ)) := Nat.le_floor this
      omega
    have h1 : (2 : ℝ) ^ (mLo c X) ≤ ((Nat.floor (c * (X : ℚ)) - 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hfl_pos.ne'
    exact h1.trans hfloor_le
  -- Lower bound on `hDyad (mLo c X)`: `√(log(2^mLo)) ≥ √(log X) - 1`.
  have hlow : Real.exp (Real.sqrt (Real.log (X : ℝ)) - 1) ≤ (hDyad (mLo c X) : ℝ) := by
    have hlog_ge : Real.log (X : ℝ) - a ≤ Real.log ((2 : ℝ) ^ (mLo c X)) := by
      have h1 : Real.log ((c : ℝ) * (X : ℝ) / 8) ≤ Real.log ((2 : ℝ) ^ (mLo c X)) :=
        Real.log_le_log (by positivity) hpow_ge
      have h2 : Real.log ((c : ℝ) * (X : ℝ) / 8) = Real.log (X : ℝ) - Real.log (8 / (c : ℝ)) := by
        have heq : (c : ℝ) * (X : ℝ) / 8 = (X : ℝ) / (8 / (c : ℝ)) := by field_simp
        rw [heq, Real.log_div hXpos.ne' (by positivity)]
      have h3 : Real.log (8 / (c : ℝ)) ≤ a := le_max_right _ _
      linarith
    have hsqrt_ge : Real.sqrt (Real.log (X : ℝ)) - 1 ≤ Real.sqrt (Real.log ((2 : ℝ) ^ (mLo c X))) := by
      have hsq_ge : (Real.sqrt (Real.log (X : ℝ)) - 1) ^ 2 ≤ Real.log ((2 : ℝ) ^ (mLo c X)) := by
        have hsqrt_2a : 2 * a ≤ Real.sqrt (Real.log (X : ℝ)) := by
          have : (2 * a) ^ 2 ≤ Real.log (X : ℝ) := by nlinarith
          calc 2 * a = Real.sqrt ((2 * a) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ ≤ Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_le_sqrt this
        have hsqX : (Real.sqrt (Real.log (X : ℝ))) ^ 2 = Real.log (X : ℝ) :=
          Real.sq_sqrt (by nlinarith)
        nlinarith
      have hnonneg : 0 ≤ Real.sqrt (Real.log (X : ℝ)) - 1 := by
        have : (1 : ℝ) ≤ Real.log (X : ℝ) := by nlinarith
        have : 1 ≤ Real.sqrt (Real.log (X : ℝ)) := by
          simpa using Real.sqrt_le_sqrt this
        linarith
      calc Real.sqrt (Real.log (X : ℝ)) - 1
          = Real.sqrt ((Real.sqrt (Real.log (X : ℝ)) - 1) ^ 2) := (Real.sqrt_sq hnonneg).symm
        _ ≤ Real.sqrt (Real.log ((2 : ℝ) ^ (mLo c X))) := Real.sqrt_le_sqrt hsq_ge
    exact (Real.exp_le_exp.mpr hsqrt_ge).trans (exp_sqrt_log_le_hDyad (mLo c X))
  -- Upper bound on `hDyad (mLo c X)`.
  have hup1 : (hDyad (mLo c X) : ℝ) ≤ 2 * Real.exp (Real.sqrt (Real.log ((c : ℝ) * (X : ℝ)))) := by
    calc (hDyad (mLo c X) : ℝ)
        ≤ 2 * Real.exp (Real.sqrt (Real.log ((2 : ℝ) ^ (mLo c X)))) := hDyad_le_two_exp (mLo c X)
      _ ≤ 2 * Real.exp (Real.sqrt (Real.log ((c : ℝ) * (X : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) hpow_le)))
            (by norm_num)
  have hup2 : (hDyad (mLo c X) : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    have h16r : (16 : ℝ) ≤ (c : ℝ) * (X : ℝ) := by exact_mod_cast hX16
    have hu_nonneg : 0 ≤ Real.log ((c : ℝ) * (X : ℝ)) := Real.log_nonneg (by linarith)
    have hsqrt_le : Real.sqrt (Real.log ((c : ℝ) * (X : ℝ))) ≤
        (1 / 4 : ℝ) * Real.log ((c : ℝ) * (X : ℝ)) + 1 := by
      have hsq : 0 ≤ ((1 / 2 : ℝ) * Real.sqrt (Real.log ((c : ℝ) * (X : ℝ))) - 1) ^ 2 :=
        sq_nonneg _
      have hsq2 : (Real.sqrt (Real.log ((c : ℝ) * (X : ℝ)))) ^ 2 = Real.log ((c : ℝ) * (X : ℝ)) :=
        Real.sq_sqrt hu_nonneg
      nlinarith
    have hcX_le : (c : ℝ) * (X : ℝ) ≤ ((c : ℝ) + 1) ^ 4 * (X : ℝ) := by
      have h1 : (c : ℝ) ≤ (c : ℝ) + 1 := by linarith
      have h2 : (1 : ℝ) ≤ ((c : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    have hX_ge : (2 * Real.exp 1 * ((c : ℝ) + 1)) ^ 4 ≤ (X : ℝ) := by
      have h1 : (B₃ : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast ((le_max_right B₂ B₃).trans (le_max_right B₁ _)).trans hX
      have h2 : (2 * Real.exp 1 * ((c : ℝ) + 1)) ^ 4 ≤ (B₃ : ℝ) := by
        dsimp [B₃]; push_cast
        linarith [Nat.le_ceil ((2 * Real.exp 1 * ((c : ℝ) + 1)) ^ 4)]
      exact h2.trans h1
    have hquarter : 2 * Real.exp 1 * ((c : ℝ) + 1) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hX_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    calc (hDyad (mLo c X) : ℝ)
        ≤ 2 * Real.exp (Real.sqrt (Real.log ((c : ℝ) * (X : ℝ)))) := hup1
      _ ≤ 2 * Real.exp ((1 / 4 : ℝ) * Real.log ((c : ℝ) * (X : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsqrt_le) (by norm_num)
      _ = 2 * Real.exp 1 * ((c : ℝ) * (X : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [Real.exp_add, Real.rpow_def_of_pos (by positivity)]
          ring_nf
      _ ≤ 2 * Real.exp 1 * (((c : ℝ) + 1) ^ 4 * (X : ℝ)) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hcX_le (by norm_num)) (by positivity)
      _ = (2 * Real.exp 1 * ((c : ℝ) + 1)) * (X : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by positivity) hXpos.le, ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity)]
          norm_num; ring
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hquarter (by positivity)
      _ = (X : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
  exact ⟨hX16, hlow, hup1, hup2⟩

/-- Elementary tail-sum decay for summable real series on `ℕ`. -/
private lemma tendsto_tsum_add_atTop_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun M : ℕ => ∑' X : ℕ, f (X + M)) atTop (𝓝 0) := by
  have heq : (fun M : ℕ => ∑' X : ℕ, f (X + M)) =
      (fun M : ℕ => (∑' n : ℕ, f n) - ∑ n ∈ Finset.range M, f n) := by
    ext M
    have h := hf.sum_add_tsum_nat_add M
    linarith
  rw [heq]
  have hsub := (tendsto_const_nhds (x := ∑' n : ℕ, f n)).sub hf.hasSum.tendsto_sum_nat
  simpa only [sub_self] using hsub

private lemma summable_four_inv_add_sq (M : ℕ) :
    Summable (fun X : ℕ => 4 * (((X + M : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
  (summable_nat_add_iff M).mpr
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).mul_left 4)

/-- For any fixed system, the bad-event probabilities are eventually bounded by `4 / X^2`
and therefore have a finite (and arbitrarily small tail) sum over `X`. -/
lemma exists_tail_threshold {d k : ℕ} (hd : 1 ≤ d)
    {S : Fin k → AffineForm d} (hS : ∀ i, (S i).IsNonconstant)
    {c C : ℚ} (hc : 0 < c) (hC : c < C)
    {g : (Fin d → ℤ) → ℂ} {G : ℝ} (hG : ∀ n, ‖g n‖ ≤ G) (hG1 : 1 ≤ G)
    {ε : ENNReal} (hε : 0 < ε) :
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ (∀ X, X₀ ≤ X → (16 : ℚ) ≤ c * (X : ℚ) ∧
        Real.exp (Real.sqrt (Real.log (X : ℝ)) - 1) ≤ (hDyad (mLo c X) : ℝ)) ∧
      ∑' X : ℕ, rademacherMeasure (constellationBadEvent S c C g (X + X₀)) < ε := by
  obtain ⟨X₁, hX₁_16, hX₁⟩ := eventually_hDyad_mLo_bounds hc
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hc.trans hC
  have hGpos : 0 < G := by linarith
  let K : ℝ := ((C : ℝ) + 2) * (2 * ((k : ℝ) + 1) * (2 : ℝ) ^ k * G) ^ 2
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- Find `X₂ ≥ X₁` so that for all `X ≥ X₂`, the exponent in `rademacherMeasure_constellationBadEvent_le`
  -- is `≤ -2 * Real.log X`.
  let M₁ : ℝ := 2 * K * ((C : ℝ) + 1) * Real.log 2
  have hM₁_pos : 0 < M₁ := by dsimp [M₁]; positivity
  -- Condition A: `√(hDyad (mLo c X)) ≥ 2 * M₁`, guaranteed once `Real.exp((√(log X) - 1)/2) ≥ 2 * M₁`,
  -- i.e. `√(log X) ≥ 2 * log(2 * M₁ + 1) + 1`.
  let uA : ℝ := (2 * Real.log (2 * M₁ + 1) + 1) ^ 2
  let XA : ℕ := Nat.ceil (Real.exp uA) + 16
  -- Condition B: `((mHi C X + 1) * log 2 + 2 * log X) ≤ (1 / K) * X^(3/4)`.
  -- Since `mHi C X ≤ log((C+1)*X) / log 2`, LHS ≤ `(log((C+1)*X) + log 2 + 2 * log X)`
  -- `≤ 3 * log((C+2)*X) + 1 ≤ (3 * 4 / 1) * ((C+2)*X)^(1/4) + 1`, so `X^(1/2) ≥ 16 * K * (C+2) + 16` suffices!
  let XB : ℕ := Nat.ceil ((16 * K * ((C : ℝ) + 2) + 16) ^ 2) + 16
  let X₂ : ℕ := max X₁ (max XA XB)
  have hprob_inv_sq : ∀ X : ℕ, X₂ ≤ X →
      rademacherMeasure (constellationBadEvent S c C g X) ≤
        ENNReal.ofReal (4 * ((X : ℝ) ^ (2 : ℝ))⁻¹) := by
    intro X hX
    have hX_ge1 : X₁ ≤ X := (le_max_left X₁ _).trans hX
    have hX_geA : XA ≤ X := ((le_max_left XA XB).trans (le_max_right X₁ _)).trans hX
    have hX_geB : XB ≤ X := ((le_max_right XA XB).trans (le_max_right X₁ _)).trans hX
    obtain ⟨hX16, hlow, _, hup2⟩ := hX₁ X hX_ge1
    have hX1_le : 1 ≤ X := by omega
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hmeas := rademacherMeasure_constellationBadEvent_le hd hS hc hC hG hG1 hX1_le hX16
    refine hmeas.trans (ENNReal.ofReal_le_ofReal ?_)
    -- Show `card(activeBlocks) * log 2 - (2/K) * (X / √h) ≤ -2 * log X`.
    have hB_le := card_activeBlocks_le hc hC hX1_le
    set h : ℝ := (hDyad (mLo c X) : ℝ)
    have hh_pos : 0 < h := by
      change (0 : ℝ) < (hDyad (mLo c X) : ℝ)
      exact_mod_cast hDyad_pos (mLo c X)
    have hsqrth_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
    -- Bound term 1: `(2 * (C + 1) * X / h) * log 2 ≤ (1 / K) * (X / √h)`.
    have hsqrth_ge : 2 * M₁ ≤ Real.sqrt h := by
      have hX_exp : Real.exp uA ≤ (X : ℝ) := by
        have h1 : Real.exp uA ≤ (XA : ℝ) := by
          dsimp [XA]; push_cast; linarith [Nat.le_ceil (Real.exp uA)]
        exact h1.trans (by exact_mod_cast hX_geA)
      have hlogX : uA ≤ Real.log (X : ℝ) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX_exp
      have hsqrt_logX : 2 * Real.log (2 * M₁ + 1) + 1 ≤ Real.sqrt (Real.log (X : ℝ)) := by
        have hnonneg : 0 ≤ 2 * Real.log (2 * M₁ + 1) + 1 := by
          have : (1 : ℝ) ≤ 2 * M₁ + 1 := by linarith
          have : 0 ≤ Real.log (2 * M₁ + 1) := Real.log_nonneg this
          linarith
        calc 2 * Real.log (2 * M₁ + 1) + 1
            = Real.sqrt uA := (Real.sqrt_sq hnonneg).symm
          _ ≤ Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_le_sqrt hlogX
      have hpow_ge : (2 * M₁) ^ 2 ≤ h := by
        have h1 : (2 * M₁) ^ 2 ≤ (2 * M₁ + 1) ^ 2 := by nlinarith
        have h2 : (2 * M₁ + 1) ^ 2 = Real.exp (2 * Real.log (2 * M₁ + 1)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
          ring_nf
        have h3 : Real.exp (2 * Real.log (2 * M₁ + 1)) ≤ Real.exp (Real.sqrt (Real.log (X : ℝ)) - 1) :=
          Real.exp_le_exp.mpr (by linarith)
        exact h1.trans (h2.trans_le (h3.trans hlow))
      calc 2 * M₁ = Real.sqrt ((2 * M₁) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt h := Real.sqrt_le_sqrt hpow_ge
    have hterm1 : (2 * ((C : ℝ) + 1) * (X : ℝ)) / h * Real.log 2 ≤
        (1 / K) * ((X : ℝ) / Real.sqrt h) := by
      have hMdiv : M₁ / Real.sqrt h ≤ 1 := by
        rw [div_le_one hsqrth_pos]; linarith
      have hh_eq : h = Real.sqrt h * Real.sqrt h := (Real.mul_self_sqrt hh_pos.le).symm
      have hlhs_eq : (2 * ((C : ℝ) + 1) * (X : ℝ)) / h * Real.log 2 =
          (1 / K) * ((X : ℝ) / Real.sqrt h) * (M₁ / Real.sqrt h) := by
        dsimp [M₁]
        conv_lhs => rw [hh_eq]
        field_simp [hKpos.ne', hsqrth_pos.ne']
      rw [hlhs_eq]
      calc (1 / K) * ((X : ℝ) / Real.sqrt h) * (M₁ / Real.sqrt h)
          ≤ (1 / K) * ((X : ℝ) / Real.sqrt h) * 1 :=
            mul_le_mul_of_nonneg_left hMdiv (by positivity)
        _ = (1 / K) * ((X : ℝ) / Real.sqrt h) := mul_one _
    -- Bound term 2: `(mHi C X + 1) * log 2 + 2 * log X ≤ (1 / K) * (X / √h)`.
    have hX_div_sqrth : (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) / Real.sqrt h := by
      have hsqrth_le : Real.sqrt h ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.sqrt_le_sqrt hup2
        have h2 : Real.sqrt ((X : ℝ) ^ (1 / 2 : ℝ)) = (X : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]; norm_num
        rwa [h2] at h1
      rw [le_div_iff₀ hsqrth_pos]
      calc (X : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt h
          ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrth_le (by positivity)
        _ = (X : ℝ) ^ ((3 / 4 : ℝ) + 1 / 4) := (Real.rpow_add hXpos _ _).symm
        _ = (X : ℝ) := by norm_num
    have hmHi_bd : ((mHi C X : ℝ) + 1) * Real.log 2 ≤ Real.log (((C : ℝ) + 1) * (X : ℝ)) + Real.log 2 := by
      have hceil_pos : 0 < Nat.ceil (C * (X : ℚ)) :=
        Nat.ceil_pos.mpr (mul_pos (hc.trans hC) (by exact_mod_cast hX1_le))
      have hpow : (2 : ℝ) ^ (mHi C X) ≤ (Nat.ceil (C * (X : ℚ)) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 hceil_pos.ne'
      have hceil_le : (Nat.ceil (C * (X : ℚ)) : ℝ) ≤ ((C : ℝ) + 1) * (X : ℝ) := by
        have hq : (Nat.ceil (C * (X : ℚ)) : ℚ) < C * (X : ℚ) + 1 :=
          Nat.ceil_lt_add_one (mul_nonneg (hc.trans hC).le (Nat.cast_nonneg X))
        have hr : (Nat.ceil (C * (X : ℚ)) : ℝ) < (C : ℝ) * (X : ℝ) + 1 := by exact_mod_cast hq
        have hX1r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1_le
        nlinarith
      have hlog := Real.log_le_log (by positivity) (hpow.trans hceil_le)
      rw [Real.log_pow] at hlog
      linarith
    have hterm2 : ((mHi C X : ℝ) + 1) * Real.log 2 + 2 * Real.log (X : ℝ) ≤
        (1 / K) * ((X : ℝ) / Real.sqrt h) := by
      have hlog_le_rpow : ∀ y : ℝ, 1 ≤ y → Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
        intro y hy
        have h1 : Real.log (y ^ (1 / 4 : ℝ)) ≤ y ^ (1 / 4 : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) (1 / 4 : ℝ))]
        rw [Real.log_rpow (by linarith)] at h1
        linarith
      have h1 : Real.log (((C : ℝ) + 1) * (X : ℝ)) ≤ 4 * (((C : ℝ) + 1) * (X : ℝ)) ^ (1 / 4 : ℝ) :=
        hlog_le_rpow _ (by
          have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1_le
          nlinarith)
      have h2 : Real.log (X : ℝ) ≤ 4 * (X : ℝ) ^ (1 / 4 : ℝ) :=
        hlog_le_rpow _ (by exact_mod_cast hX1_le)
      have hC_rpow : ((C : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ (C : ℝ) + 2 := by
        have hge1 : (1 : ℝ) ≤ (C : ℝ) + 1 := by linarith
        have := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
        rw [Real.rpow_one] at this
        linarith
      have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hX_quarter_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hX1_le) (by norm_num)
      have hX_half_ge : 16 * K * ((C : ℝ) + 2) + 16 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
        have hsq_le : (16 * K * ((C : ℝ) + 2) + 16) ^ 2 ≤ (X : ℝ) := by
          have h1' : (16 * K * ((C : ℝ) + 2) + 16) ^ 2 ≤ (XB : ℝ) := by
            dsimp [XB]; push_cast
            linarith [Nat.le_ceil ((16 * K * ((C : ℝ) + 2) + 16) ^ 2)]
          exact h1'.trans (by exact_mod_cast hX_geB)
        have := Real.rpow_le_rpow (by positivity) hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
        norm_num at this
        exact this
      have hlhs_le : ((mHi C X : ℝ) + 1) * Real.log 2 + 2 * Real.log (X : ℝ) ≤
          (16 * ((C : ℝ) + 2)) * (X : ℝ) ^ (1 / 4 : ℝ) := by
        have hmul_rpow : (((C : ℝ) + 1) * (X : ℝ)) ^ (1 / 4 : ℝ) =
            ((C : ℝ) + 1) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) :=
          Real.mul_rpow (by positivity) hXpos.le
        rw [hmul_rpow] at h1
        have h1' : Real.log (((C : ℝ) + 1) * (X : ℝ)) ≤ 4 * ((C : ℝ) + 2) * (X : ℝ) ^ (1 / 4 : ℝ) := by
          nlinarith
        nlinarith
      have hmul_K : 16 * ((C : ℝ) + 2) ≤ (1 / K) * (X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hKpos]
        linarith
      calc ((mHi C X : ℝ) + 1) * Real.log 2 + 2 * Real.log (X : ℝ)
          ≤ (16 * ((C : ℝ) + 2)) * (X : ℝ) ^ (1 / 4 : ℝ) := hlhs_le
        _ ≤ ((1 / K) * (X : ℝ) ^ (1 / 2 : ℝ)) * (X : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hmul_K (by positivity)
        _ = (1 / K) * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = (1 / K) * (X : ℝ) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hXpos]; norm_num
        _ ≤ (1 / K) * ((X : ℝ) / Real.sqrt h) :=
            mul_le_mul_of_nonneg_left hX_div_sqrth (by positivity)
    have hexp_le :
        ((activeBlocks c C X).card : ℝ) * Real.log 2 - (2 / K) * ((X : ℝ) / Real.sqrt h) ≤
          -2 * Real.log (X : ℝ) := by
      have hB_mul := mul_le_mul_of_nonneg_right hB_le hlog2_pos.le
      rw [add_mul] at hB_mul
      have hsplit : (2 / K) * ((X : ℝ) / Real.sqrt h) =
          (1 / K) * ((X : ℝ) / Real.sqrt h) + (1 / K) * ((X : ℝ) / Real.sqrt h) := by ring
      linarith
    have hexp_inv : Real.exp (-2 * Real.log (X : ℝ)) = ((X : ℝ) ^ (2 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hXpos.le, Real.rpow_def_of_pos hXpos]
      congr 1; ring
    calc 4 * Real.exp (((activeBlocks c C X).card : ℝ) * Real.log 2 - (2 / K) * ((X : ℝ) / Real.sqrt h))
        ≤ 4 * Real.exp (-2 * Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
      _ = 4 * ((X : ℝ) ^ (2 : ℝ))⁻¹ := by rw [hexp_inv]
  -- Now use summability of `4 / X^2` to pick `X₀ ≥ X₂` with tail sum `< ε`.
  have hdom_sum : Summable (fun X : ℕ => 4 * ((X : ℝ) ^ (2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).mul_left 4
  have htail_zero : Tendsto (fun M : ℕ => ∑' X : ℕ, 4 * (((X + M : ℕ) : ℝ) ^ (2 : ℝ))⁻¹)
      atTop (𝓝 0) :=
    tendsto_tsum_add_atTop_zero hdom_sum
  -- Convert `ε > 0` to a positive real threshold `δ > 0` with `ENNReal.ofReal δ < ε`.
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
    by_cases htop : ε = ⊤
    · subst htop; exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
    · refine ⟨ε.toReal / 2, by
        have := ENNReal.toReal_pos hε.ne' htop
        linarith, ?_⟩
      have hpos := ENNReal.toReal_pos hε.ne' htop
      conv_rhs => rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
  have hev := (tendsto_order.mp htail_zero).2 δ hδ_pos
  rw [eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  let X₀ := max X₂ M₀
  refine ⟨X₀, by omega, fun X hX => ?_, ?_⟩
  · have h1 := hX₁ X ((le_max_left X₁ _).trans ((le_max_left X₂ M₀).trans hX))
    exact ⟨h1.1, h1.2.1⟩
  · have hsum_le : ∑' X : ℕ, rademacherMeasure (constellationBadEvent S c C g (X + X₀)) ≤
        ∑' X : ℕ, ENNReal.ofReal (4 * (((X + X₀ : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) := by
      refine ENNReal.tsum_le_tsum fun X => ?_
      exact hprob_inv_sq (X + X₀) (by omega)
    have hshift_sum : Summable (fun X : ℕ => 4 * (((X + X₀ : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
      summable_four_inv_add_sq X₀
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun X => by positivity) hshift_sum] at hsum_le
    have hlt_δ : ∑' X : ℕ, 4 * (((X + X₀ : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ < δ :=
      hM₀ X₀ (le_max_right X₂ M₀)
    exact lt_of_le_of_lt (hsum_le.trans (ENNReal.ofReal_le_ofReal hlt_δ.le)) hδ_lt

/-! ### Countable family of bounded tuple weights & universal initial coins `η_*` -/

/-- A countable family of uniformly bounded deterministic complex tuple weights for each dimension `d`. -/
def IsBoundedTupleWeightFamily (Gfam : (d : ℕ) → ℕ → (Fin d → ℤ) → ℂ) : Prop :=
  ∀ (d m : ℕ), ∃ B : ℝ, 0 ≤ B ∧ ∀ n : Fin d → ℤ, ‖Gfam d m n‖ ≤ B

/-- Uniform bound `≥ 1` for the `(d, m)`-th tuple weight. -/
noncomputable def tupleWeightBound {Gfam : (d : ℕ) → ℕ → (Fin d → ℤ) → ℂ}
    (hG : IsBoundedTupleWeightFamily Gfam) (d m : ℕ) : ℝ :=
  max 1 (Classical.choose (hG d m))

lemma one_le_tupleWeightBound {Gfam : (d : ℕ) → ℕ → (Fin d → ℤ) → ℂ}
    (hG : IsBoundedTupleWeightFamily Gfam) (d m : ℕ) :
    1 ≤ tupleWeightBound hG d m :=
  le_max_left _ _

lemma norm_le_tupleWeightBound {Gfam : (d : ℕ) → ℕ → (Fin d → ℤ) → ℂ}
    (hG : IsBoundedTupleWeightFamily Gfam) (d m : ℕ) (n : Fin d → ℤ) :
    ‖Gfam d m n‖ ≤ tupleWeightBound hG d m :=
  ((Classical.choose_spec (hG d m)).2 n).trans (le_max_right _ _)

/-- Augment any tuple-weight family by prepending the constant weight `1` at index `0`. -/
def withConstWeight (Gfam : (d : ℕ) → ℕ → (Fin d → ℤ) → ℂ) (d m : ℕ) : (Fin d → ℤ) → ℂ :=
  match m with
  | 0 => fun _ => 1
  | m' + 1 => Gfam d m'

lemma isBoundedTupleWeightFamily_withConst {Gfam : (d : ℕ) → ℕ → (Fin d → ℤ) → ℂ}
    (hG : IsBoundedTupleWeightFamily Gfam) :
    IsBoundedTupleWeightFamily (withConstWeight Gfam) := by
  intro d m
  cases m with
  | zero => exact ⟨1, zero_le_one, fun _ => by simp [withConstWeight]⟩
  | succ m' => exact hG d m'

/-- Index type for all valid affine constellation test configurations `(d, k, S, c, C, wIdx)`. -/
structure ConstellationConfig where
  d : ℕ
  hd : 1 ≤ d
  k : ℕ
  S : Fin k → AffineForm d
  hS : GapTwoFree S
  c : ℚ
  C : ℚ
  hc : 0 < c
  hC : c < C
  wIdx : ℕ

instance instCountableConstellationConfig : Countable ConstellationConfig := by
  let enc : ConstellationConfig →
      Σ d : ℕ, Σ k : ℕ, (Fin k → (Fin d → ℤ) × ℤ) × ℚ × ℚ × ℕ :=
    fun cfg => ⟨cfg.d, cfg.k, (fun i => ((cfg.S i).coeff, (cfg.S i).const), cfg.c, cfg.C, cfg.wIdx)⟩
  have hinj : Function.Injective enc := by
    intro a b hab
    cases a with
    | mk da hda ka Sa hSa ca Ca hca hCa wa =>
      cases b with
      | mk db hdb kb Sb hSb cb Cb hcb hCb wb =>
        dsimp only [enc] at hab
        obtain ⟨rfl, hab'⟩ := Sigma.mk.inj_iff.mp hab
        have h2 := eq_of_heq hab'
        obtain ⟨rfl, hab''⟩ := Sigma.mk.inj_iff.mp h2
        have h3 := eq_of_heq hab''
        simp only [Prod.mk.injEq] at h3
        obtain ⟨hS_eq, hc_eq, hC_eq, hw_eq⟩ := h3
        have hS' : Sa = Sb := by
          ext i r
          · exact congrFun (congrArg Prod.fst (congrFun hS_eq i)) r
          · exact congrArg Prod.snd (congrFun hS_eq i)
        subst hS'; subst hc_eq; subst hC_eq; subst hw_eq
        rfl
  exact hinj.countable

instance instNonemptyConstellationConfig : Nonempty ConstellationConfig :=
  ⟨{ d := 1
     hd := le_rfl
     k := 0
     S := Fin.elim0
     hS := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
     c := 1
     C := 2
     hc := by norm_num
     hC := by norm_num
     wIdx := 0 }⟩

/-- **Existence of a single universal initial coin sequence `η_* : ℕ → Bool`:**
Simultaneously for EVERY gap-2-free affine system `S`, EVERY rational box `0 < c < C`, EVERY
tuple weight in `withConstWeight Gfam`, and EVERY subsequent choice of dyadic block-flip signs
`δ : (m : ℕ) → Fin (numBlocks m) → ℤ` in `{±1}`, the weighted constellation count agrees with
the genuine prime constellation count up to `O(X^d * exp(-(1/4) * √(log X)))`. -/
theorem exists_universal_coins_for_constellations
    {Gfam : (d : ℕ) → ℕ → (Fin d → ℤ) → ℂ} (hG : IsBoundedTupleWeightFamily Gfam) :
    ∃ η : ℕ → Bool,
      ∀ (d : ℕ), 1 ≤ d → ∀ (k : ℕ) (S : Fin k → AffineForm d), GapTwoFree S →
        ∀ (c C : ℚ), 0 < c → c < C → ∀ (m : ℕ),
          ∃ K : ℝ, 0 < K ∧
            ∀ (δ : (m' : ℕ) → Fin (numBlocks m') → ℤ),
              (∀ m' blk, δ m' blk = 1 ∨ δ m' blk = -1) →
              ∀ X : ℕ, 1 ≤ X →
                ‖weightedConstellationSum S c C X (twinFreeWeight (combinedSign δ η))
                    (withConstWeight Gfam d m) -
                  primeConstellationSum S c C X (withConstWeight Gfam d m)‖ ≤
                  K * (X : ℝ) ^ d * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ))) := by
  let Gfam' := withConstWeight Gfam
  have hG' : IsBoundedTupleWeightFamily Gfam' := isBoundedTupleWeightFamily_withConst hG
  obtain ⟨enumCfg, henum_surj⟩ := exists_surjective_nat ConstellationConfig
  -- For each `r : ℕ`, choose `X₀ r` so that the tail bad probability is `< (1/2)^(r+2)`.
  have htail_ex : ∀ r : ℕ,
      let cfg := enumCfg r
      ∃ X₀ : ℕ, 16 ≤ X₀ ∧
        (∀ X, X₀ ≤ X → (16 : ℚ) ≤ cfg.c * (X : ℚ) ∧
          Real.exp (Real.sqrt (Real.log (X : ℝ)) - 1) ≤ (hDyad (mLo cfg.c X) : ℝ)) ∧
        ∑' X : ℕ, rademacherMeasure
          (constellationBadEvent cfg.S cfg.c cfg.C (Gfam' cfg.d cfg.wIdx) (X + X₀)) <
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (r + 2)) := by
    intro r cfg
    exact exists_tail_threshold cfg.hd cfg.hS.1 cfg.hc cfg.hC
      (norm_le_tupleWeightBound hG' cfg.d cfg.wIdx)
      (one_le_tupleWeightBound hG' cfg.d cfg.wIdx)
      (ENNReal.ofReal_pos.mpr (by positivity))
  let X₀ : ℕ → ℕ := fun r => Classical.choose (htail_ex r)
  have hX₀_spec : ∀ r : ℕ,
      let cfg := enumCfg r
      16 ≤ X₀ r ∧
      (∀ X, X₀ r ≤ X → (16 : ℚ) ≤ cfg.c * (X : ℚ) ∧
        Real.exp (Real.sqrt (Real.log (X : ℝ)) - 1) ≤ (hDyad (mLo cfg.c X) : ℝ)) ∧
      ∑' X : ℕ, rademacherMeasure
        (constellationBadEvent cfg.S cfg.c cfg.C (Gfam' cfg.d cfg.wIdx) (X + X₀ r)) <
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (r + 2)) :=
    fun r => Classical.choose_spec (htail_ex r)
  -- Pack all `(r, X)` bad events into a single `ℕ`-indexed sequence via `Nat.pairEquiv`.
  let badPair : ℕ × ℕ → Set (ℕ → Bool) := fun p =>
    let cfg := enumCfg p.1
    constellationBadEvent cfg.S cfg.c cfg.C (Gfam' cfg.d cfg.wIdx) (p.2 + X₀ p.1)
  let badSeq : ℕ → Set (ℕ → Bool) := fun n => badPair (Nat.unpair n)
  have hsum_lt_one : ∑' n : ℕ, rademacherMeasure (badSeq n) < 1 := by
    have hequiv : ∑' n : ℕ, rademacherMeasure (badSeq n) =
        ∑' p : ℕ × ℕ, rademacherMeasure (badPair p) :=
      Equiv.tsum_eq Nat.pairEquiv.symm (fun p => rademacherMeasure (badPair p))
    rw [hequiv, ENNReal.tsum_prod']
    have hle_geom : ∑' r : ℕ, ∑' X : ℕ, rademacherMeasure (badPair (r, X)) ≤
        ∑' r : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (r + 2)) :=
      ENNReal.tsum_le_tsum fun r => (hX₀_spec r).2.2.le
    have hgeom_eq : ∑' r : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (r + 2)) = ENNReal.ofReal (1 / 2) := by
      have hsumR : Summable (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 2)) := by
        have h0 := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
        exact h0.congr fun r => by ring
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumR]
      congr 1
      have h1 : ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 2) = (1 / 4 : ℝ) * ∑' r : ℕ, (1 / 2 : ℝ) ^ r := by
        rw [← tsum_mul_left]
        refine tsum_congr fun r => by ring
      rw [h1, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]
      norm_num
    calc ∑' r : ℕ, ∑' X : ℕ, rademacherMeasure (badPair (r, X))
        ≤ ENNReal.ofReal (1 / 2) := hle_geom.trans_eq hgeom_eq
      _ < ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
      _ = 1 := ENNReal.ofReal_one
  obtain ⟨η, hη_good⟩ := exists_avoiding_countable_bad_sets hsum_lt_one
  refine ⟨η, fun d hd k S hS c C hc hC m => ?_⟩
  let cfg : ConstellationConfig := ⟨d, hd, k, S, hS, c, C, hc, hC, m⟩
  obtain ⟨r, hr⟩ := henum_surj cfg
  let X0 := X₀ r
  have hX0_spec' : 16 ≤ X0 ∧
      (∀ X, X0 ≤ X → (16 : ℚ) ≤ c * (X : ℚ) ∧
        Real.exp (Real.sqrt (Real.log (X : ℝ)) - 1) ≤ (hDyad (mLo c X) : ℝ)) := by
    have h := hX₀_spec r
    rw [hr] at h
    exact ⟨h.1, h.2.1⟩
  let G := tupleWeightBound hG' d m
  have hG1 : 1 ≤ G := one_le_tupleWeightBound hG' d m
  have hGb : ∀ n, ‖Gfam' d m n‖ ≤ G := norm_le_tupleWeightBound hG' d m
  -- Error bound for large `X ≥ X0` using `η ∉ badEvent` + `expectation_discrepancy_le`.
  have hlarge : ∀ (δ : (m' : ℕ) → Fin (numBlocks m') → ℤ),
      (∀ m' blk, δ m' blk = 1 ∨ δ m' blk = -1) →
      ∀ X : ℕ, X0 ≤ X →
        ‖weightedConstellationSum S c C X (twinFreeWeight (combinedSign δ η)) (Gfam' d m) -
          primeConstellationSum S c C X (Gfam' d m)‖ ≤
          (2 * Real.exp (1 / 4 : ℝ) + 3 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k * G * Real.exp 1) *
            (X : ℝ) ^ d * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ))) := by
    intro δ hδ X hX
    have hX16 : (16 : ℚ) ≤ c * (X : ℚ) := (hX0_spec'.2 X hX).1
    have hlow : Real.exp (Real.sqrt (Real.log (X : ℝ)) - 1) ≤ (hDyad (mLo c X) : ℝ) :=
      (hX0_spec'.2 X hX).2
    have hnotbad : η ∉ constellationBadEvent S c C (Gfam' d m) X := by
      have havoid := hη_good (Nat.pair r (X - X0))
      have h1 : badSeq (Nat.pair r (X - X0)) = badPair (r, X - X0) := by
        simp only [badSeq, Nat.unpair_pair]
      rw [h1] at havoid
      have h2 : badPair (r, X - X0) = constellationBadEvent S c C (Gfam' d m) X := by
        dsimp only [badPair]
        rw [hr]
        dsimp only [cfg]
        have hadd : X - X0 + X₀ r = X := Nat.sub_add_cancel hX
        rw [hadd]
      rwa [h2] at havoid
    let β := restrictBlockFlips c C X δ
    let δ' := expandBlockFlips c C X β
    let N := Nat.ceil (C * (X : ℚ)) + 3
    let F := fun σ : Fin N → Bool =>
      weightedConstellationSum S c C X (twinFreeWeight (combinedSign δ' (extendFin σ))) (Gfam' d m)
    let E : ℂ := ⟨avgFin N (fun σ => (F σ).re), avgFin N (fun σ => (F σ).im)⟩
    have hF_eq : weightedConstellationSum S c C X (twinFreeWeight (combinedSign δ η)) (Gfam' d m) =
        F (restrictFin N η) :=
      weightedConstellationSum_eq_restricted hX16 hδ η (Gfam' d m)
    have hnot_re_im : ¬ (mcdThreshold d c X ≤ |(F (restrictFin N η)).re - avgFin N (fun σ => (F σ).re)| ∨
        mcdThreshold d c X ≤ |(F (restrictFin N η)).im - avgFin N (fun σ => (F σ).im)|) := by
      intro h
      apply hnotbad
      exact Set.mem_iUnion.mpr ⟨β, h⟩
    push Not at hnot_re_im
    have hdev : ‖F (restrictFin N η) - E‖ ≤ 2 * mcdThreshold d c X := by
      have htri := Complex.norm_le_abs_re_add_abs_im (F (restrictFin N η) - E)
      have hre : (F (restrictFin N η) - E).re = (F (restrictFin N η)).re - avgFin N (fun σ => (F σ).re) := rfl
      have him : (F (restrictFin N η) - E).im = (F (restrictFin N η)).im - avgFin N (fun σ => (F σ).im) := rfl
      rw [hre, him] at htri
      linarith
    have hexp_disc := expectation_discrepancy_le (C := C) hd hS hX16
      (expandBlockFlips_sign c C X β) hGb (by linarith)
    -- Bound `mcdThreshold d c X ≤ exp(1/4) * X^d * exp(-(1/4) * √(log X))`.
    have hlam_bd : mcdThreshold d c X ≤
        Real.exp (1 / 4 : ℝ) * (X : ℝ) ^ d * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ))) := by
      unfold mcdThreshold
      have hsqrt2 : Real.exp ((1 / 4 : ℝ) * (Real.sqrt (Real.log (X : ℝ)) - 1)) ≤
          Real.sqrt (Real.sqrt (hDyad (mLo c X) : ℝ)) := by
        have h1 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hlow)
        have h2 : Real.sqrt (Real.sqrt (Real.exp (Real.sqrt (Real.log (X : ℝ)) - 1))) =
            Real.exp ((1 / 4 : ℝ) * (Real.sqrt (Real.log (X : ℝ)) - 1)) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Real.exp_nonneg _),
            ← Real.exp_mul]
          congr 1; ring
        rwa [h2] at h1
      have hdiv_le : (X : ℝ) ^ d / Real.sqrt (Real.sqrt (hDyad (mLo c X) : ℝ)) ≤
          (X : ℝ) ^ d / Real.exp ((1 / 4 : ℝ) * (Real.sqrt (Real.log (X : ℝ)) - 1)) :=
        div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hsqrt2
      refine hdiv_le.trans_eq ?_
      rw [div_eq_mul_inv, ← Real.exp_neg]
      have hring : -((1 / 4 : ℝ) * (Real.sqrt (Real.log (X : ℝ)) - 1)) =
          (1 / 4 : ℝ) + -(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ)) := by ring
      rw [hring, Real.exp_add]
      ring
    -- Bound `X^(d-1) ≤ exp(1) * X^d * exp(-(1/4) * √(log X))`.
    have hXdm1_bd : (X : ℝ) ^ (d - 1) ≤
        Real.exp 1 * (X : ℝ) ^ d * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ))) := by
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have hX1r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      have hlog_nonneg : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1r
      have hsqrt_le : (1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) + 1 := by
        have hsq : 0 ≤ (Real.sqrt (Real.log (X : ℝ)) - 1) ^ 2 := sq_nonneg _
        have hsq2 : (Real.sqrt (Real.log (X : ℝ))) ^ 2 = Real.log (X : ℝ) := Real.sq_sqrt hlog_nonneg
        nlinarith
      have hexp_le : Real.exp ((1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ))) ≤ Real.exp 1 * (X : ℝ) := by
        calc Real.exp ((1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ)))
            ≤ Real.exp (Real.log (X : ℝ) + 1) := Real.exp_le_exp.mpr hsqrt_le
          _ = Real.exp (Real.log (X : ℝ)) * Real.exp 1 := Real.exp_add _ _
          _ = Real.exp 1 * (X : ℝ) := by rw [Real.exp_log hXpos]; ring
      have hinv : (1 : ℝ) / (X : ℝ) ≤ Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ))) := by
        rw [div_le_iff₀ hXpos]
        have hcancel : Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ))) *
            Real.exp ((1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ))) = 1 := by
          rw [← Real.exp_add]; simp
        have hmul := mul_le_mul_of_nonneg_left hexp_le (Real.exp_nonneg (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ))))
        linarith
      have hpow : (X : ℝ) ^ (d - 1) = (X : ℝ) ^ d * (1 / (X : ℝ)) := by
        have hd_eq : d = (d - 1) + 1 := by omega
        conv_rhs => rw [hd_eq, pow_succ]
        field_simp [hXpos.ne']
      rw [hpow]
      calc (X : ℝ) ^ d * (1 / (X : ℝ))
          ≤ (X : ℝ) ^ d * (Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ)))) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = Real.exp 1 * (X : ℝ) ^ d * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ))) := by ring
    rw [hF_eq]
    have htri : ‖F (restrictFin N η) - primeConstellationSum S c C X (Gfam' d m)‖ ≤
        ‖F (restrictFin N η) - E‖ + ‖E - primeConstellationSum S c C X (Gfam' d m)‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub (F (restrictFin N η)) E _
    calc ‖F (restrictFin N η) - primeConstellationSum S c C X (Gfam' d m)‖
        ≤ 2 * mcdThreshold d c X + 3 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k * G * (X : ℝ) ^ (d - 1) := by
          linarith
      _ ≤ 2 * (Real.exp (1 / 4 : ℝ) * (X : ℝ) ^ d * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ)))) +
          3 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k * G *
            (Real.exp 1 * (X : ℝ) ^ d * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ)))) :=
          add_le_add (mul_le_mul_of_nonneg_left hlam_bd (by norm_num))
            (mul_le_mul_of_nonneg_left hXdm1_bd (by positivity))
      _ = (2 * Real.exp (1 / 4 : ℝ) + 3 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k * G * Real.exp 1) *
            (X : ℝ) ^ d * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ))) := by ring
  -- Absorb finitely many small `1 ≤ X < X0` into the constant `K`.
  let K_large : ℝ := 2 * Real.exp (1 / 4 : ℝ) + 3 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k * G * Real.exp 1
  let K_small : ℝ := (2 : ℝ) ^ k * G * Real.exp ((1 / 4 : ℝ) * Real.sqrt (Real.log (X0 : ℝ)))
  let K : ℝ := max K_large K_small
  have hK_pos : 0 < K := lt_of_lt_of_le (by dsimp [K_large]; positivity) (le_max_left _ _)
  refine ⟨K, hK_pos, fun δ hδ X hX1 => ?_⟩
  by_cases hX : X0 ≤ X
  · refine (hlarge δ hδ X hX).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left K_large K_small) (by positivity))
      (Real.exp_nonneg _)
  · have hXlt : X ≤ X0 := by omega
    -- Trivial bound for `1 ≤ X ≤ X0`: `‖sum_w - sum_P‖ ≤ 2^k * G * X^d`.
    have htriv : ‖weightedConstellationSum S c C X (twinFreeWeight (combinedSign δ η)) (Gfam' d m) -
        primeConstellationSum S c C X (Gfam' d m)‖ ≤ (2 : ℝ) ^ k * G * (X : ℝ) ^ d := by
      unfold weightedConstellationSum primeConstellationSum
      rw [← Finset.sum_sub_distrib]
      have hε : IsSignFn (combinedSign δ η) := combinedSign_isSignFn hδ η
      have hterm : ∀ n ∈ affineBox S c C X,
          ‖Gfam' d m n * (∏ i : Fin k, (twinFreeWeight (combinedSign δ η) ((S i).eval n).toNat : ℂ)) -
            Gfam' d m n * (∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℂ) else 0))‖ ≤
            (2 : ℝ) ^ k * G := by
        intro n _
        rw [← mul_sub, norm_mul]
        have hcast : (∏ i : Fin k, (twinFreeWeight (combinedSign δ η) ((S i).eval n).toNat : ℂ)) -
            (∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℂ) else 0)) =
            (((∏ i : Fin k, (twinFreeWeight (combinedSign δ η) ((S i).eval n).toNat : ℝ)) -
              (∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℝ) else 0)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_sub, Complex.ofReal_prod, Complex.ofReal_prod]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
        have h1_nonneg : 0 ≤ ∏ i : Fin k, (twinFreeWeight (combinedSign δ η) ((S i).eval n).toNat : ℝ) :=
          Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
        have h1_le : ∏ i : Fin k, (twinFreeWeight (combinedSign δ η) ((S i).eval n).toNat : ℝ) ≤ (2 : ℝ) ^ k :=
          prod_fin_le_two_pow _ (fun i => Nat.cast_nonneg _)
            (fun i => by exact_mod_cast twinFreeWeight_le_two hε _)
        have h2_nonneg : 0 ≤ ∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℝ) else 0) :=
          Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num
        have h2_le : ∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ k :=
          prod_fin_le_two_pow _ (fun i => by split_ifs <;> norm_num)
            (fun i => by split_ifs <;> norm_num)
        have habs : |(∏ i : Fin k, (twinFreeWeight (combinedSign δ η) ((S i).eval n).toNat : ℝ)) -
            (∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℝ) else 0))| ≤ (2 : ℝ) ^ k :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        calc ‖Gfam' d m n‖ * |(∏ i : Fin k, (twinFreeWeight (combinedSign δ η) ((S i).eval n).toNat : ℝ)) -
              (∏ i : Fin k, (if ((S i).eval n).toNat.Prime then (1 : ℝ) else 0))|
            ≤ G * (2 : ℝ) ^ k := mul_le_mul (hGb n) habs (abs_nonneg _) (by linarith)
          _ = (2 : ℝ) ^ k * G := by ring
      have hcard : ((affineBox S c C X).card : ℝ) ≤ (X : ℝ) ^ d := by
        exact_mod_cast card_affineBox_le S c C X
      calc ‖∑ n ∈ affineBox S c C X, _‖
          ≤ ∑ n ∈ affineBox S c C X, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ affineBox S c C X, (2 : ℝ) ^ k * G := Finset.sum_le_sum hterm
        _ = ((affineBox S c C X).card : ℝ) * ((2 : ℝ) ^ k * G) := by simp
        _ ≤ (X : ℝ) ^ d * ((2 : ℝ) ^ k * G) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (2 : ℝ) ^ k * G * (X : ℝ) ^ d := by ring
    have hexp_ge : 1 ≤ Real.exp ((1 / 4 : ℝ) * Real.sqrt (Real.log (X0 : ℝ))) *
        Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ))) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
      have hlog_le : Real.log (X : ℝ) ≤ Real.log (X0 : ℝ) :=
        Real.log_le_log hXpos (by exact_mod_cast hXlt)
      have hsqrt_le : Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt (Real.log (X0 : ℝ)) :=
        Real.sqrt_le_sqrt hlog_le
      linarith
    calc ‖weightedConstellationSum S c C X (twinFreeWeight (combinedSign δ η)) (Gfam' d m) -
            primeConstellationSum S c C X (Gfam' d m)‖
        ≤ (2 : ℝ) ^ k * G * (X : ℝ) ^ d := htriv
      _ = ((2 : ℝ) ^ k * G * (X : ℝ) ^ d) * 1 := (mul_one _).symm
      _ ≤ ((2 : ℝ) ^ k * G * (X : ℝ) ^ d) *
            (Real.exp ((1 / 4 : ℝ) * Real.sqrt (Real.log (X0 : ℝ))) *
              Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ)))) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ = K_small * (X : ℝ) ^ d * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ))) := by
          dsimp [K_small]; ring
      _ ≤ K * (X : ℝ) ^ d * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right K_large K_small) (by positivity))
            (Real.exp_nonneg _)

/-- Deduce the arbitrary log-power bound `O_A(X^d / (log X)^A)` from the super-logarithmic bound
`O(X^d * exp(-(1/4) * √(log X)))`. -/
lemma constellation_error_of_exp_sqrt_log {d : ℕ} {f : ℕ → ℂ} {K : ℝ} (hK : 0 < K)
    (hf : ∀ X : ℕ, 1 ≤ X →
      ‖f X‖ ≤ K * (X : ℝ) ^ d * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ))))
    {A : ℝ} (hA : 0 < A) :
    ∃ K' : ℝ, 0 < K' ∧ ∀ X : ℕ, 2 ≤ X →
      ‖f X‖ ≤ K' * ((X : ℝ) ^ d / (Real.log (X : ℝ)) ^ A) := by
  let K' : ℝ := K * (64 * A ^ 2) ^ A
  have hK' : 0 < K' := by dsimp [K']; positivity
  refine ⟨K', hK', fun X hX2 => ?_⟩
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have h1 := hf X (by omega)
  have h2 := exp_neg_quarter_sqrt_le_div_rpow hA hlog_pos
  calc ‖f X‖
      ≤ K * (X : ℝ) ^ d * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ))) := h1
    _ ≤ K * (X : ℝ) ^ d * (((64 * A ^ 2) ^ A) / (Real.log (X : ℝ)) ^ A) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = K' * ((X : ℝ) ^ d / (Real.log (X : ℝ)) ^ A) := by dsimp [K']; ring

end TwinFreeLFunctions
