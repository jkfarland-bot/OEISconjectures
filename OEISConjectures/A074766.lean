import OEISConjectures.Primes

/-!
# OEIS A074766: `prime(2n) - 2 prime(n) < 2n`

A074766 is `a(n) = prime(2n) - 2 prime(n) - n`. The entry records the conjecture (W. D. Sand, 2002)

> `p(2n) - 2 p(n) < 2n` for all `n`.

**Theorem** (`A074766.lt`). Assuming Dusart's 1999 bounds for the `k`-th prime, the conjecture holds
for every `n ≥ 1`.

*Proof.* For `n ≥ 19509` (so `2n ≥ 39017`), Dusart gives
`p_{2n} - 2 p_n ≤ 2n (log 2 + (log log 2n - log log n) + 0.0516)`, and
`log log 2n - log log n ≤ log 2 / log n < 0.072`, so the bracket is below `0.82 < 1`.
For `1 ≤ n < 19509` a table of the primes below `480000` (computed by `primeArr`, proved correct in
`Primes.lean`) is checked with `native_decide`.

Trust base: standard axioms, one `native_decide` (`check_ok`), hypotheses `Dusart1999Lower`,
`Dusart1999Upper`. The original project proof (`sticks_run/novel/round2_proofs/THREE_PROOFS_v2.md`)
used Dusart 2010; this version uses the 1999 bounds, which need a shorter finite check.
-/

namespace A074766

open OEIS

/-- The table used for the finite check. -/
def arr : Array ℕ := primeArr 480000

/-- Finite check: `p(2n) < 2 p(n) + 2n` for `1 ≤ n < N`, read off the table. -/
def check (N : ℕ) : Bool :=
  decide (2 * N ≤ arr.size) &&
    (List.range N).all fun n => decide (n = 0) ||
      decide (arr.getD (2 * n - 1) 0 < 2 * arr.getD (n - 1) 0 + 2 * n)

set_option trustEvalAsAxioms true in
theorem check_ok : check 19509 = true := by native_decide

theorem small {n : ℕ} (h1 : 1 ≤ n) (h2 : n < 19509) : prime (2 * n) < 2 * prime n + 2 * n := by
  have h := check_ok
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hs, hc⟩ := h
  have := hc n h2
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h0 | h'
  · omega
  · unfold arr at h' hs
    rwa [primeArr_prime (N := 480000) (n := 2 * n) (by omega),
      primeArr_prime (N := 480000) (n := n) (by omega)] at h'

theorem large (hL : Dusart1999Lower) (hU : Dusart1999Upper) {n : ℕ} (hn : 19509 ≤ n) :
    prime (2 * n) < 2 * prime n + 2 * n := by
  have hU' := hU (2 * n) (by omega)
  have hL' := hL n (by omega)
  have hnR : (19509 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set L := Real.log n with hLdef
  have hL97 : (14 : ℝ) * 0.6931471803 ≤ L := log_ge_of_ge (j := 14) (by norm_num; linarith)
  have hLpos : 0 < L := by linarith
  have h2n : Real.log (2 * (n : ℝ)) = Real.log 2 + L := by
    rw [Real.log_mul (by norm_num) hn0.ne']
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  -- `log (log 2 + L) ≤ log L + log 2 / L`
  have hll : Real.log (Real.log 2 + L) ≤ Real.log L + Real.log 2 / L := by
    have := log_le_log_add hLpos (show 0 < Real.log 2 + L by linarith)
    simpa using this
  have hq : Real.log 2 / L ≤ 0.0715 := by
    rw [div_le_iff₀ hLpos]; nlinarith
  push_cast at hU'
  rw [h2n] at hU'
  have key : (prime (2 * n) : ℝ) < 2 * prime n + 2 * n := by
    have h1 : (prime (2 * n) : ℝ) ≤ 2 * n * (Real.log 2 + L + (Real.log L + 0.0715) - 0.9484) := by
      calc (prime (2 * n) : ℝ) ≤ 2 * n * (Real.log 2 + L + Real.log (Real.log 2 + L) - 0.9484) := hU'
        _ ≤ _ := by
          have : Real.log (Real.log 2 + L) ≤ Real.log L + 0.0715 := by linarith
          nlinarith
    nlinarith
  exact_mod_cast key

/-- **A074766 conjecture.** Under Dusart's 1999 bounds, `p(2n) - 2 p(n) < 2n` for all `n ≥ 1`. -/
theorem lt (hL : Dusart1999Lower) (hU : Dusart1999Upper) {n : ℕ} (hn : 1 ≤ n) :
    prime (2 * n) < 2 * prime n + 2 * n := by
  rcases Nat.lt_or_ge n 19509 with h | h
  · exact small hn h
  · exact large hL hU h

end A074766
