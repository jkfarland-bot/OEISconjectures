import OEISConjectures.Primes

/-!
# OEIS A077510: for `k > 5` the next prime after `k` is at most `k + π(k)`

A077510 lists the `k` with `k + π(k)` prime. The entry records the conjecture (Murthy, 2002)

> For `k > 5`, `prime(n) ≤ k < prime(n+1) ≤ k + π(k)`, i.e. the smallest prime greater than `k` is
> at most `k + π(k)`.

**Theorem** (`A077510.next_prime_le`). Assuming Dusart's prime-gap theorem and the Rosser–Schoenfeld
lower bound for `π`, for every `k ≥ 6` there is a prime `q` with `k < q ≤ k + π(k)` (so the least prime
above `k` is at most `k + π(k)`).

*Proof.* For `k ≥ 3.8·10⁶` Dusart gives a prime in `(k, k + k/(25 log² k)]`, and
`k/(25 log² k) < k/log k < π(k)`. For `6 ≤ k < 3.8·10⁶`, put `j = π(k)`; the least prime above `k`
is `p_j` (0-indexed `Nat.nth`), and `p_{j-1} ≤ k`, so it suffices that consecutive primes satisfy
`p_j ≤ p_{j-1} + j`. This is checked on the verified table of primes below `3.81·10⁶`.

Trust base: standard axioms, one `native_decide` (`check_ok`), hypotheses `DusartGap2010` and
`RosserSchoenfeldPi`.

Source: project notes `sticks_run/novel/round2_proofs/THREE_PROOFS_v2.md` (12 Dec 2026).
-/

namespace A077510

open OEIS

/-- P. Dusart, "Estimates of some functions over primes without R.H.", arXiv:1002.0442 (2010),
Prop. 6.8: for `x ≥ 396738` there is a prime in `(x, x(1 + 1/(25 log² x))]`. We use it only for
integers `k ≥ 3.8·10⁶` (the range covered by the printed proof). -/
def DusartGap2010 : Prop :=
  ∀ k : ℕ, 3800000 ≤ k → ∃ q : ℕ, q.Prime ∧ k < q ∧ (q : ℝ) ≤ k * (1 + 1 / (25 * Real.log k ^ 2))

/-- J. B. Rosser and L. Schoenfeld, Illinois J. Math. 6 (1962), Corollary 1, (3.5):
`π(x) > x / log x` for `x ≥ 17`. -/
def RosserSchoenfeldPi : Prop :=
  ∀ k : ℕ, 17 ≤ k → (k : ℝ) / Real.log k < Nat.primeCounting k

/-- The table of primes below `3.81·10⁶`. -/
def arr : Array ℕ := primeArr 3810000

/-- Consecutive primes satisfy `p_j ≤ p_{j-1} + j` (0-indexed) for `3 ≤ j < size`, and the table
reaches past `3.8·10⁶`. -/
def check : Bool :=
  decide (3800000 < arr.getD (arr.size - 1) 0) && decide (4 ≤ arr.size) &&
    (List.range arr.size).all fun j => decide (j < 3) || decide (arr.getD j 0 ≤ arr.getD (j - 1) 0 + j)

set_option trustEvalAsAxioms true in
theorem check_ok : check = true := by native_decide

/-- The table facts, stated for an arbitrary array `A` equal to the table (this keeps the kernel
from evaluating the table while checking the arithmetic below). -/
theorem small_of {A : Array ℕ} (hA : A = arr)
    (hlast : 3800000 < A.getD (A.size - 1) 0) (hsz : 4 ≤ A.size)
    (hc : ∀ j < A.size, j < 3 ∨ A.getD j 0 ≤ A.getD (j - 1) 0 + j)
    {k : ℕ} (h6 : 6 ≤ k) (hk : k < 3800000) :
    ∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ k + Nat.primeCounting k := by
  have hget : ∀ i, i < A.size → A.getD i 0 = Nat.nth Nat.Prime i := by
    intro i hi; rw [hA] at hi ⊢; unfold arr at hi ⊢; exact primeArr_getD hi
  set j := Nat.count Nat.Prime (k + 1) with hj
  have hpc : Nat.primeCounting k = j := rfl
  have hj3 : 3 ≤ j := by
    have : Nat.count Nat.Prime 7 ≤ j := Nat.count_monotone _ (by omega)
    have h7 : Nat.count Nat.Prime 7 = 3 := by decide
    omega
  have hjs : j < A.size := by
    rw [hget _ (by omega)] at hlast
    have : Nat.count Nat.Prime (k + 1) ≤ A.size - 1 :=
      (Nat.count_le_iff_le_nth infPrimes).2 (by omega)
    omega
  rcases hc j hjs with h3 | hle
  · omega
  rw [hget j hjs, hget (j - 1) (by omega)] at hle
  refine ⟨Nat.nth Nat.Prime j, Nat.prime_nth_prime j, ?_, ?_⟩
  · exact Nat.le_nth_count infPrimes (k + 1)
  · have : Nat.nth Nat.Prime (j - 1) < k + 1 := Nat.nth_lt_of_lt_count (by omega)
    rw [hpc]; omega

theorem small {k : ℕ} (h6 : 6 ≤ k) (hk : k < 3800000) :
    ∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ k + Nat.primeCounting k := by
  have h := check_ok
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  obtain ⟨⟨hlast, hsz⟩, hc⟩ := h
  exact small_of (A := arr) rfl hlast hsz hc h6 hk

theorem large (hD : DusartGap2010) (hR : RosserSchoenfeldPi) {k : ℕ} (hk : 3800000 ≤ k) :
    ∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ k + Nat.primeCounting k := by
  obtain ⟨q, hq, hkq, hqk⟩ := hD k hk
  have hπ := hR k (by omega)
  refine ⟨q, hq, hkq, ?_⟩
  have hkR : (3800000 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hL : (21 : ℝ) * 0.6931471803 ≤ Real.log k := log_ge_of_ge (j := 21) (by norm_num; linarith)
  set L := Real.log k
  have hL0 : 0 < L := by linarith
  have h1 : (k : ℝ) * (1 / (25 * L ^ 2)) ≤ k / L := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hL0]
    have : L ≤ 25 * L ^ 2 := by nlinarith
    nlinarith
  have : (q : ℝ) < k + Nat.primeCounting k := by nlinarith
  exact_mod_cast this.le

/-- **A077510 conjecture.** For `k ≥ 6` there is a prime `q` with `k < q ≤ k + π(k)`. -/
theorem next_prime_le (hD : DusartGap2010) (hR : RosserSchoenfeldPi) {k : ℕ} (h6 : 6 ≤ k) :
    ∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ k + Nat.primeCounting k := by
  rcases Nat.lt_or_ge k 3800000 with h | h
  · exact small h6 h
  · exact large hD hR h

end A077510
