import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Twin-Prime Edges and the Twin-Free Weight Function

This file defines large twin-prime starts (`p > 7` with `p` and `p + 2` prime),
proves that all large twin edges `(p, p + 2)` are pairwise vertex-disjoint
because `p ≡ 5 (mod 6)`, and constructs the weight `w : ℕ → ℕ` taking values in
`{0, 1, 2}` on the genuine primes with `w n * w (n + 2) = 0` for every `n : ℕ`.
-/

namespace TwinFreeLFunctions

/-- `p` is a twin-prime start if both `p` and `p + 2` are prime. -/
def IsTwinStart (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime

/-- `p` is a large twin-prime start if `p > 7` and both `p` and `p + 2` are prime. -/
def IsLargeTwinStart (p : ℕ) : Prop :=
  7 < p ∧ p.Prime ∧ (p + 2).Prime

instance decidableIsTwinStart (p : ℕ) : Decidable (IsTwinStart p) :=
  inferInstanceAs (Decidable (p.Prime ∧ (p + 2).Prime))

instance decidableIsLargeTwinStart (p : ℕ) : Decidable (IsLargeTwinStart p) :=
  inferInstanceAs (Decidable (7 < p ∧ p.Prime ∧ (p + 2).Prime))

/-- Every prime greater than `3` is congruent to `1` or `5` modulo `6`. -/
lemma prime_mod_six_eq_one_or_five {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ (2 ∣ p) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h3' : ¬ (3 ∣ p) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  omega

/-- Every large twin-prime start satisfies `p ≡ 5 (mod 6)`. -/
lemma IsLargeTwinStart.mod_six {p : ℕ} (hp : IsLargeTwinStart p) : p % 6 = 5 := by
  rcases hp with ⟨h7, hp, hp2⟩
  rcases prime_mod_six_eq_one_or_five hp (by omega) with h1 | h5
  · exfalso
    have hdiv : 3 ∣ p + 2 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp2).mp hdiv
    omega
  · exact h5

/-- The upper endpoint of a large twin edge satisfies `(p + 2) ≡ 1 (mod 6)`. -/
lemma IsLargeTwinStart.add_two_mod_six {p : ℕ} (hp : IsLargeTwinStart p) :
    (p + 2) % 6 = 1 := by
  have := hp.mod_six
  omega

/-- No large twin start can equal the upper endpoint of another large twin edge. -/
lemma IsLargeTwinStart.ne_add_two {p q : ℕ} (hp : IsLargeTwinStart p) (hq : IsLargeTwinStart q) :
    p ≠ q + 2 := by
  intro h
  have h1 := hp.mod_six
  have h2 := hq.add_two_mod_six
  omega

/-- In particular, `n` and `n - 2` cannot both be large twin starts. -/
lemma not_isLargeTwinStart_and_sub_two {n : ℕ} (h1 : IsLargeTwinStart n)
    (h2 : IsLargeTwinStart (n - 2)) : False := by
  have hge : 2 ≤ n := by have := h1.1; omega
  exact h1.ne_add_two h2 (by omega)

/-- A sign function `ε : ℕ → ℤ` is valid if it takes values in `{1, -1}`. -/
def IsSignFn (ε : ℕ → ℤ) : Prop :=
  ∀ p, ε p = 1 ∨ ε p = -1

/-- Convert a Boolean coin to a sign in `{1, -1}`. -/
def boolToSign (b : Bool) : ℤ :=
  if b then 1 else -1

lemma boolToSign_eq_one_or_neg_one (b : Bool) : boolToSign b = 1 ∨ boolToSign b = -1 := by
  cases b <;> simp [boolToSign]

lemma boolToSign_mul_self (b : Bool) : boolToSign b * boolToSign b = 1 := by
  cases b <;> simp [boolToSign]

/-- The twin-free prime weighting `w(ε, n) ∈ {0, 1, 2}` from TWINS-168:
- `w(5) = 0`, `w(2) = w(3) = w(7) = 1`;
- on each large twin edge `(p, p + 2)` (`p > 7`), `w(p) = 1 + ε(p)` and `w(p + 2) = 1 - ε(p)`;
- on every other prime `p`, `w(p) = 1`;
- off the primes, `w(n) = 0`. -/
def twinFreeWeight (ε : ℕ → ℤ) (n : ℕ) : ℕ :=
  if n = 5 then 0
  else if IsLargeTwinStart n then (1 + ε n).toNat
  else if IsLargeTwinStart (n - 2) then (1 - ε (n - 2)).toNat
  else if n.Prime then 1
  else 0

lemma twinFreeWeight_zero (ε : ℕ → ℤ) : twinFreeWeight ε 0 = 0 := by
  simp [twinFreeWeight, IsLargeTwinStart, Nat.not_prime_zero]

lemma twinFreeWeight_two (ε : ℕ → ℤ) : twinFreeWeight ε 2 = 1 := by
  simp [twinFreeWeight, IsLargeTwinStart, Nat.prime_two]

lemma twinFreeWeight_three (ε : ℕ → ℤ) : twinFreeWeight ε 3 = 1 := by
  simp [twinFreeWeight, IsLargeTwinStart, Nat.prime_three]

lemma twinFreeWeight_five (ε : ℕ → ℤ) : twinFreeWeight ε 5 = 0 := by
  simp [twinFreeWeight]

lemma twinFreeWeight_seven (ε : ℕ → ℤ) : twinFreeWeight ε 7 = 1 := by
  have h7 : Nat.Prime 7 := by decide
  simp [twinFreeWeight, IsLargeTwinStart, h7]

/-- The weighting vanishes off the genuine primes. -/
lemma twinFreeWeight_eq_zero_of_not_prime (ε : ℕ → ℤ) {n : ℕ} (hn : ¬ n.Prime) :
    twinFreeWeight ε n = 0 := by
  unfold twinFreeWeight
  split_ifs with h5 hL hU
  · rfl
  · exact absurd hL.2.1 hn
  · exfalso
    have hge : 2 ≤ n := by have := hU.1; omega
    have hp2 : (n - 2 + 2).Prime := hU.2.2
    rw [Nat.sub_add_cancel hge] at hp2
    exact hn hp2
  · simp

/-- On a large twin start `p`, `w(p) = (1 + ε(p)).toNat`. -/
lemma twinFreeWeight_of_isLargeTwinStart (ε : ℕ → ℤ) {p : ℕ} (hp : IsLargeTwinStart p) :
    twinFreeWeight ε p = (1 + ε p).toNat := by
  unfold twinFreeWeight
  have h5 : p ≠ 5 := by have := hp.1; omega
  simp [h5, hp]

/-- On the upper endpoint `p + 2` of a large twin edge, `w(p + 2) = (1 - ε(p)).toNat`. -/
lemma twinFreeWeight_of_isLargeTwinStart_add_two (ε : ℕ → ℤ) {p : ℕ} (hp : IsLargeTwinStart p) :
    twinFreeWeight ε (p + 2) = (1 - ε p).toNat := by
  unfold twinFreeWeight
  have h5 : p + 2 ≠ 5 := by have := hp.1; omega
  have hnotL : ¬ IsLargeTwinStart (p + 2) := fun h => h.ne_add_two hp rfl
  simp [h5, hnotL, hp]

/-- On any prime `p`, `twinFreeWeight ε p` takes values in `{0, 1, 2}` (in fact for all `n`). -/
lemma twinFreeWeight_le_two {ε : ℕ → ℤ} (hε : IsSignFn ε) (n : ℕ) :
    twinFreeWeight ε n ≤ 2 := by
  unfold twinFreeWeight
  split_ifs with h5 hL hU hp
  · omega
  · rcases hε n with h | h <;> simp [h]
  · rcases hε (n - 2) with h | h <;> simp [h]
  · omega
  · omega

lemma twinFreeWeight_mem_zero_one_two {ε : ℕ → ℤ} (hε : IsSignFn ε) (n : ℕ) :
    twinFreeWeight ε n = 0 ∨ twinFreeWeight ε n = 1 ∨ twinFreeWeight ε n = 2 := by
  have := twinFreeWeight_le_two hε n
  omega

/-- No pair at distance two survives in the support of `twinFreeWeight ε`. -/
theorem twinFreeWeight_no_twins {ε : ℕ → ℤ} (hε : IsSignFn ε) (n : ℕ) :
    twinFreeWeight ε n * twinFreeWeight ε (n + 2) = 0 := by
  by_cases hn : n.Prime
  · by_cases hn2 : (n + 2).Prime
    · by_cases h7 : 7 < n
      · have hL : IsLargeTwinStart n := ⟨h7, hn, hn2⟩
        rw [twinFreeWeight_of_isLargeTwinStart ε hL,
            twinFreeWeight_of_isLargeTwinStart_add_two ε hL]
        rcases hε n with h | h <;> simp [h]
      · -- Check `n ≤ 7` with both `n` and `n + 2` prime: only `n = 3` and `n = 5`.
        have hcases : n = 3 ∨ n = 5 := by
          interval_cases n <;> first
            | exact Or.inl rfl
            | exact Or.inr rfl
            | (exfalso; revert hn; decide)
            | (exfalso; revert hn2; decide)
        rcases hcases with rfl | rfl
        · simp [twinFreeWeight_five]
        · simp [twinFreeWeight_five]
    · rw [twinFreeWeight_eq_zero_of_not_prime ε hn2, mul_zero]
  · rw [twinFreeWeight_eq_zero_of_not_prime ε hn, zero_mul]

/-- Every isolated prime `p > 7` retains weight `1`. -/
lemma twinFreeWeight_isolated (ε : ℕ → ℤ) {p : ℕ} (h7 : 7 < p) (hp : p.Prime)
    (hp2 : ¬ (p + 2).Prime) (hm2 : ¬ (p - 2).Prime) :
    twinFreeWeight ε p = 1 := by
  unfold twinFreeWeight
  have h5 : p ≠ 5 := by omega
  have hnotL : ¬ IsLargeTwinStart p := fun h => hp2 h.2.2
  have hnotU : ¬ IsLargeTwinStart (p - 2) := fun h => hm2 h.2.1
  simp [h5, hnotL, hnotU, hp]

/-- On every large twin edge `(p, p + 2)`, the endpoint weights sum to `2`. -/
lemma twinFreeWeight_large_twin_sum {ε : ℕ → ℤ} (hε : IsSignFn ε) {p : ℕ}
    (hp : IsLargeTwinStart p) :
    twinFreeWeight ε p + twinFreeWeight ε (p + 2) = 2 := by
  rw [twinFreeWeight_of_isLargeTwinStart ε hp,
      twinFreeWeight_of_isLargeTwinStart_add_two ε hp]
  rcases hε p with h | h <;> simp [h]

/-- Bonus observation from TWINS-168: any prime `p > 7` whose successor `p + 2` is composite
and not divisible by `3` has `twinFreeWeight ε p = 1` (since if `p - 2` were prime, then
`(p - 2, p)` would be a large twin edge, forcing `p ≡ 1 (mod 6)` and hence `3 ∣ p + 2`). -/
theorem twinFreeWeight_eq_one_of_not_prime_not_dvd_three (ε : ℕ → ℤ) {p : ℕ}
    (h7 : 7 < p) (hp : p.Prime) (hp2 : ¬ (p + 2).Prime) (h3 : ¬ (3 ∣ p + 2)) :
    twinFreeWeight ε p = 1 := by
  apply twinFreeWeight_isolated ε h7 hp hp2
  intro hm2
  have hpm2_gt7 : 7 < p - 2 := by
    by_contra hle
    have : p = 8 ∨ p = 9 := by omega
    rcases this with rfl | rfl <;> norm_num at hp
  have hU : IsLargeTwinStart (p - 2) := ⟨hpm2_gt7, hm2, by rwa [Nat.sub_add_cancel (by omega)]⟩
  have hmod := hU.mod_six
  exact h3 (by omega)

/-- Exact integer formula for `w(ε, p) - 1` on any prime `p`. -/
lemma twinFreeWeight_sub_one_int {ε : ℕ → ℤ} (hε : IsSignFn ε) {p : ℕ} (hp : p.Prime) :
    (twinFreeWeight ε p : ℤ) - 1 =
      if p = 5 then -1
      else if IsLargeTwinStart p then ε p
      else if IsLargeTwinStart (p - 2) then -ε (p - 2)
      else 0 := by
  unfold twinFreeWeight
  split_ifs with h5 hL hU
  · norm_num
  · rcases hε p with h | h <;> simp [h]
  · rcases hε (p - 2) with h | h <;> simp [h]
  · simp

/-- Complex version of the exact formula for `(w(ε, p) : ℂ) - 1` on primes. -/
lemma twinFreeWeight_sub_one_complex {ε : ℕ → ℤ} (hε : IsSignFn ε) {p : ℕ} (hp : p.Prime) :
    ((twinFreeWeight ε p : ℂ) - 1) =
      if p = 5 then (-1 : ℂ)
      else if IsLargeTwinStart p then (ε p : ℂ)
      else if IsLargeTwinStart (p - 2) then -(ε (p - 2) : ℂ)
      else 0 := by
  have hint := twinFreeWeight_sub_one_int hε hp
  have hcast : (((twinFreeWeight ε p : ℤ) - 1 : ℤ) : ℂ) = (twinFreeWeight ε p : ℂ) - 1 := by
    push_cast; rfl
  rw [← hcast, hint]
  split_ifs <;> push_cast <;> ring

/-- Exact prefix pairing identity: for any `f : ℕ → ℂ` and `N : ℕ`, summing `(w(p) - 1) f(p)`
over primes `p ≤ N` pairs every large twin edge `(p, p + 2)` completely contained in `[0, N]`
into `ε(p) (f(p) - f(p + 2))`, plus the constant `-f(5)` (when `N ≥ 5`) and at most two
cut-edge boundary terms for `p ∈ {N - 1, N}`. -/
theorem sum_twinFreeWeight_sub_one_eq {ε : ℕ → ℤ} (hε : IsSignFn ε) (f : ℕ → ℂ) (N : ℕ) :
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, ((twinFreeWeight ε p : ℂ) - 1) * f p =
      (if 5 ≤ N then -f 5 else 0) +
      (∑ p ∈ (Finset.range (N + 1)).filter IsLargeTwinStart,
        (ε p : ℂ) * (f p - f (p + 2))) +
      (∑ p ∈ ((Finset.range (N + 1)).filter IsLargeTwinStart).filter (fun p => N < p + 2),
        (ε p : ℂ) * f (p + 2)) := by
  -- Expand each prime summand using `twinFreeWeight_sub_one_complex`.
  have hterm :
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, ((twinFreeWeight ε p : ℂ) - 1) * f p =
      (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
          (if p = 5 then -f p else 0)) +
      (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
          (if IsLargeTwinStart p then (ε p : ℂ) * f p else 0)) +
      (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
          (if IsLargeTwinStart (p - 2) then -(ε (p - 2) : ℂ) * f p else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    rw [twinFreeWeight_sub_one_complex hε hprime]
    by_cases h5 : p = 5
    · subst h5
      have hnotL : ¬ IsLargeTwinStart 5 := by simp [IsLargeTwinStart]
      have hnotU : ¬ IsLargeTwinStart 3 := by simp [IsLargeTwinStart]
      simp [hnotL, hnotU]
    · by_cases hL : IsLargeTwinStart p
      · have hnotU : ¬ IsLargeTwinStart (p - 2) := fun hU => not_isLargeTwinStart_and_sub_two hL hU
        simp [h5, hL, hnotU]
      · by_cases hU : IsLargeTwinStart (p - 2)
        · simp [h5, hL, hU]
        · simp [h5, hL, hU]
  rw [hterm]
  -- Simplify the first sum (`p = 5`).
  have h1 :
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (if p = 5 then -f p else 0) =
      if 5 ≤ N then -f 5 else 0 := by
    rw [Finset.sum_ite_eq']
    have h5p : Nat.Prime 5 := by decide
    by_cases hN : 5 ≤ N
    · have : 5 ∈ (Finset.range (N + 1)).filter Nat.Prime := by
        simp [h5p]; omega
      simp [hN, this]
    · have : 5 ∉ (Finset.range (N + 1)).filter Nat.Prime := by
        simp; omega
      simp [hN, this]
  -- Simplify the second sum (large twin starts `p ≤ N`).
  have h2 :
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        (if IsLargeTwinStart p then (ε p : ℂ) * f p else 0) =
      ∑ p ∈ (Finset.range (N + 1)).filter IsLargeTwinStart, (ε p : ℂ) * f p := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨⟨hr, _⟩, hL⟩ => ⟨hr, hL⟩, fun ⟨hr, hL⟩ => ⟨⟨hr, hL.2.1⟩, hL⟩⟩
  -- Reindex the third sum via `q = p - 2` (`p = q + 2` with `q + 2 ≤ N`).
  have h3 :
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        (if IsLargeTwinStart (p - 2) then -(ε (p - 2) : ℂ) * f p else 0) =
      ∑ q ∈ ((Finset.range (N + 1)).filter IsLargeTwinStart).filter (fun q => q + 2 ≤ N),
        -(ε q : ℂ) * f (q + 2) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun p => p - 2) (fun q => q + 2) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      have hge : 2 ≤ p := by have := hp.2.1; omega
      exact ⟨⟨by omega, hp.2⟩, by omega⟩
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
      exact ⟨⟨by omega, hq.1.2.2.2⟩, by simpa using hq.1.2⟩
    · intro p hp
      simp only [Finset.mem_filter] at hp
      have := hp.2.1
      omega
    · intro q _
      omega
    · intro p hp
      simp only [Finset.mem_filter] at hp
      have := hp.2.1
      have hsub : p - 2 + 2 = p := by omega
      rw [hsub]
  rw [h1, h2, h3]
  -- Split the large-twin-start sum `p ≤ N` into `p + 2 ≤ N` and `N < p + 2`.
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    ((Finset.range (N + 1)).filter IsLargeTwinStart)
    (fun p => p + 2 ≤ N)
    (fun p => -(ε p : ℂ) * f (p + 2))).symm
  have hnot_le :
      ((Finset.range (N + 1)).filter IsLargeTwinStart).filter (fun p => ¬ p + 2 ≤ N) =
      ((Finset.range (N + 1)).filter IsLargeTwinStart).filter (fun p => N < p + 2) := by
    ext p; simp [not_le]
  rw [hnot_le] at hsplit
  have hdiff :
      ∑ p ∈ (Finset.range (N + 1)).filter IsLargeTwinStart, (ε p : ℂ) * (f p - f (p + 2)) =
      (∑ p ∈ (Finset.range (N + 1)).filter IsLargeTwinStart, (ε p : ℂ) * f p) +
      (∑ p ∈ (Finset.range (N + 1)).filter IsLargeTwinStart, -(ε p : ℂ) * f (p + 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hdiff, hsplit]
  have hcancel :
      (∑ p ∈ ((Finset.range (N + 1)).filter IsLargeTwinStart).filter (fun p => N < p + 2),
        -(ε p : ℂ) * f (p + 2)) +
      (∑ p ∈ ((Finset.range (N + 1)).filter IsLargeTwinStart).filter (fun p => N < p + 2),
        (ε p : ℂ) * f (p + 2)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ => by ring
  linear_combination -hcancel

/-- There is at most one large twin start `p ≤ N` with `N < p + 2` (in fact at most two integers
`N - 1` and `N`, and they cannot both be `≡ 5 (mod 6)`!). -/
lemma card_cut_large_twin_starts_le_one (N : ℕ) :
    (((Finset.range (N + 1)).filter IsLargeTwinStart).filter (fun p => N < p + 2)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  simp only [Finset.mem_filter, Finset.mem_range] at hp hq
  have hp6 := hp.1.2.mod_six
  have hq6 := hq.1.2.mod_six
  omega

end TwinFreeLFunctions
