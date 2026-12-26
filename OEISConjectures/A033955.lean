import Mathlib

/-!
# OEIS A033955: for `n > 6`, the remainders of `prime(n)` modulo the smaller primes sum to more than `prime(n)`

`a(n) = ∑_{k=1}^{n-1} (prime(n) mod prime(k))`. The entry records the conjecture (A. del Arte, 2026):

> For all `n > 6`, `a(n) > prime(n)`.

**Theorem** (`A033955.a_gt_prime`). Assuming Schoenfeld's explicit prime-gap theorem
(Math. Comp. 30 (1976), Theorem 12), `a(n) > prime(n)` for every `n > 6`.

*Proof.* If `q` is a prime with `p/2 < q < 2p/3` then `p mod q = p - q > p/3`, so three primes in
`(p/2, 2p/3)` already push the sum above `p`. Three such primes exist for `61 < p < 4021520`
(verified computation, `native_decide` on a checker proved sound), for `p ≥ 4021520` by Schoenfeld's
theorem applied three times, and the cases `17 ≤ p ≤ 61` are checked by `decide`.

Trust base: standard axioms, one `native_decide` (`checkAll_4021520`, about two minutes), and the
explicit hypothesis `SchoenfeldGap`.

Source: project notes `sticks_run/a033955/PROOF.md` (12 Dec 2026).
-/


namespace A033955

open Finset

/-- The `n`-th prime, 1-indexed as in the OEIS: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- OEIS A033955. -/
noncomputable def a (n : ℕ) : ℕ := ∑ k ∈ Ico 1 n, prime n % prime k

lemma infPrimes : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime

lemma prime_isPrime (n : ℕ) : (prime n).Prime := Nat.prime_nth_prime (n - 1)

/-- Every prime below `prime n` is `prime k` for some `1 ≤ k < n`. -/
lemma index_of {n q : ℕ} (hq : q.Prime) (hlt : q < prime n) :
    ∃ k ∈ Ico 1 n, prime k = q := by
  refine ⟨Nat.count Nat.Prime q + 1, ?_, ?_⟩
  · have h : Nat.count Nat.Prime q < n - 1 :=
      (Nat.nth_lt_nth infPrimes).1 (by rw [Nat.nth_count hq]; exact hlt)
    simp only [mem_Ico]; omega
  · simp [prime, Nat.nth_count hq]

lemma prime_injOn (n : ℕ) : Set.InjOn prime (Ico 1 n : Set ℕ) := by
  intro k hk k' hk' h
  simp only [coe_Ico, Set.mem_Ico] at hk hk'
  have := Nat.nth_injective infPrimes h
  omega

/-- `a n` dominates the sum of `prime n % q` over any set of primes below `prime n`. -/
lemma sum_le_a {n : ℕ} (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ q < prime n) :
    ∑ q ∈ S, prime n % q ≤ a n := by
  have hsub : S ⊆ (Ico 1 n).image prime := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := index_of (hS q hq).1 (hS q hq).2
    exact mem_image_of_mem _ hk
  calc ∑ q ∈ S, prime n % q ≤ ∑ q ∈ (Ico 1 n).image prime, prime n % q :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = a n := by rw [sum_image (prime_injOn n)]; rfl

/-- The remainder lemma: if `P/2 < q < 2P/3` then `P mod q = P - q > P/3`. -/
lemma three_mul_mod_gt {P q : ℕ} (h1 : P < 2 * q) (h2 : 3 * q < 2 * P) : P < 3 * (P % q) := by
  have hq : q ≤ P := by omega
  have : P % q = P - q := by
    rw [Nat.mod_eq_sub_mod hq, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Three primes in `(P/2, 2P/3)` force the sum of remainders above `P`. -/
lemma lt_sum_of_three {P : ℕ} (S : Finset ℕ) (hc : S.card = 3)
    (hS : ∀ q ∈ S, P < 2 * q ∧ 3 * q < 2 * P) : P < ∑ q ∈ S, P % q := by
  have h : S.card • (P + 1) ≤ ∑ q ∈ S, 3 * (P % q) :=
    card_nsmul_le_sum S _ _ (fun q hq => by have := three_mul_mod_gt (hS q hq).1 (hS q hq).2; omega)
  rw [← mul_sum, hc, smul_eq_mul] at h
  omega

/-- Main reduction: three primes in `(prime n / 2, 2 prime n / 3)` give `a n > prime n`. -/
theorem lt_a_of_three {n : ℕ} (S : Finset ℕ) (hc : S.card = 3)
    (hS : ∀ q ∈ S, q.Prime ∧ prime n < 2 * q ∧ 3 * q < 2 * prime n) : prime n < a n := by
  have h1 := lt_sum_of_three (P := prime n) S hc (fun q hq => ⟨(hS q hq).2.1, (hS q hq).2.2⟩)
  have h2 := sum_le_a (n := n) S (fun q hq => ⟨(hS q hq).1, by have := hS q hq; omega⟩)
  omega

end A033955


namespace A033955

open Finset

/-- Schoenfeld (1976), Theorem 12, restricted to integer `x`. -/
def SchoenfeldGap : Prop :=
  ∀ x : ℕ, 2010760 ≤ x → ∃ q, q.Prime ∧ x < q ∧ 16597 * q < 16598 * x

/-- Under Schoenfeld's theorem, every `P ≥ 4021520` has three primes in `(P/2, 2P/3)`. -/
theorem three_primes_large (hS : SchoenfeldGap) {P : ℕ} (hP : 4021520 ≤ P) :
    ∃ S : Finset ℕ, S.card = 3 ∧ ∀ q ∈ S, q.Prime ∧ P < 2 * q ∧ 3 * q < 2 * P := by
  obtain ⟨q1, hp1, h1, h1'⟩ := hS (P / 2) (by omega)
  obtain ⟨q2, hp2, h2, h2'⟩ := hS q1 (by omega)
  obtain ⟨q3, hp3, h3, h3'⟩ := hS q2 (by omega)
  refine ⟨{q1, q2, q3}, ?_, ?_⟩
  · rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
      card_singleton]
  · have hx : 2 * (P / 2) ≤ P := Nat.mul_div_le P 2
    have hx' : P < 2 * (P / 2) + 2 := by omega
    have c3 : 16597 * 16597 * 16597 * q3 < 16598 * 16598 * 16598 * (P / 2) := by nlinarith
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨hp1, by omega, by omega⟩
    · exact ⟨hp2, by omega, by omega⟩
    · exact ⟨hp3, by omega, by omega⟩

end A033955


namespace A033955

open Finset

/-- Boolean primality test via `Nat.minFac`. -/
def isPr (q : ℕ) : Bool := 2 ≤ q && q.minFac == q

lemma isPr_sound {q : ℕ} (h : isPr q = true) : q.Prime := by
  simp only [isPr, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact Nat.prime_def_minFac.2 ⟨h.1, h.2⟩

/-- `go f q k`: are there at least `k` primes in `[q, q + f)`? (greedy scan) -/
def go : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | 0, _, _ + 1 => false
  | f + 1, q, k + 1 => if isPr q then go f (q + 1) k else go f (q + 1) (k + 1)

lemma go_sound : ∀ (f q k : ℕ), go f q k = true →
    ∃ S : Finset ℕ, S.card = k ∧ ∀ x ∈ S, x.Prime ∧ q ≤ x ∧ x < q + f
  | _, _, 0, _ => ⟨∅, rfl, by simp⟩
  | 0, _, _ + 1, h => by simp [go] at h
  | f + 1, q, k + 1, h => by
    unfold go at h
    split_ifs at h with hp
    · obtain ⟨S, hc, hS⟩ := go_sound f (q + 1) k h
      have hq : q ∉ S := fun hm => by have := (hS q hm).2.1; omega
      refine ⟨insert q S, by rw [card_insert_of_notMem hq, hc], ?_⟩
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ⟨isPr_sound hp, le_refl _, by omega⟩
      · have := hS x hx; exact ⟨this.1, by omega, by omega⟩
    · obtain ⟨S, hc, hS⟩ := go_sound f (q + 1) (k + 1) h
      exact ⟨S, hc, fun x hx => by have := hS x hx; exact ⟨this.1, by omega, by omega⟩⟩

/-- Window for `P`: integers `x` with `P/2 + 1 ≤ x ≤ (2P - 1)/3`. -/
def window (P : ℕ) : Bool := go ((2 * P - 1) / 3 + 1 - (P / 2 + 1)) (P / 2 + 1) 3

lemma window_sound {P : ℕ} (hP : 3 ≤ P) (h : window P = true) :
    ∃ S : Finset ℕ, S.card = 3 ∧ ∀ q ∈ S, q.Prime ∧ P < 2 * q ∧ 3 * q < 2 * P := by
  obtain ⟨S, hc, hS⟩ := go_sound _ _ _ h
  refine ⟨S, hc, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hS q hq
  refine ⟨h1, by omega, ?_⟩
  have : q ≤ (2 * P - 1) / 3 := by omega
  omega

/-- The finite check: every prime `61 < P < N` has three primes in its window. -/
def checkAll (N : ℕ) : Bool :=
  (List.range N).all fun P => !(isPr P) || decide (P ≤ 61) || window P

set_option trustEvalAsAxioms true in
theorem checkAll_4021520 : checkAll 4021520 = true := by native_decide

theorem three_primes_finite {P : ℕ} (hp : P.Prime) (h61 : 61 < P) (hN : P < 4021520) :
    ∃ S : Finset ℕ, S.card = 3 ∧ ∀ q ∈ S, q.Prime ∧ P < 2 * q ∧ 3 * q < 2 * P := by
  have h := checkAll_4021520
  simp only [checkAll, List.all_eq_true, List.mem_range] at h
  have hP := h P hN
  have hpr : isPr P = true := by
    simp only [isPr, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨hp.two_le, (Nat.prime_def_minFac.1 hp).2⟩
  simp only [hpr, Bool.not_true, Bool.false_or] at hP
  rcases Bool.or_eq_true_iff.1 hP with h' | h'
  · simp at h'; omega
  · exact window_sound (by omega) h'

end A033955


namespace A033955

open Finset

lemma prime_seven : prime 7 = 17 := by
  have h : Nat.count Nat.Prime 17 = 6 := by decide
  simp only [prime]
  rw [show (7 - 1 : ℕ) = Nat.count Nat.Prime 17 by rw [h]]
  exact Nat.nth_count (by norm_num)

lemma small_check : ∀ P < 62, 17 ≤ P → P.Prime → P < ∑ q ∈ P.primesBelow, P % q := by
  decide

lemma lt_a_small {n : ℕ} (h17 : 17 ≤ prime n) (h61 : prime n ≤ 61) : prime n < a n := by
  have h1 := small_check (prime n) (by omega) h17 (prime_isPrime n)
  have h2 := sum_le_a (n := n) (prime n).primesBelow (fun q hq => by
    rw [Nat.mem_primesBelow] at hq; exact ⟨hq.2, hq.1⟩)
  omega

/-- **Theorem.** Assuming Schoenfeld's explicit prime-gap theorem (1976, Thm 12),
`a n > prime n` for every `n > 6`. This settles the conjecture in OEIS A033955. -/
theorem a_gt_prime (hS : SchoenfeldGap) {n : ℕ} (hn : 6 < n) : prime n < a n := by
  have h17 : 17 ≤ prime n := by
    rw [← prime_seven]
    exact (Nat.nth_le_nth infPrimes).2 (by omega)
  rcases Nat.lt_or_ge 61 (prime n) with h | h
  · rcases Nat.lt_or_ge (prime n) 4021520 with h' | h'
    · obtain ⟨S, hc, hS'⟩ := three_primes_finite (prime_isPrime n) h h'
      exact lt_a_of_three S hc hS'
    · obtain ⟨S, hc, hS'⟩ := three_primes_large hS h'
      exact lt_a_of_three S hc hS'
  · exact lt_a_small h17 h

end A033955
