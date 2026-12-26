import OEISConjectures.Primes

/-!
# OEIS A269043: some `prime(n+k) + prime(n-k)` repeats, for every `n > 3`

A269043 (M. Lagneau, 2016): `a(n)` is the number of distinct values that occur at least twice among
`v_k(n) = prime(n+k) + prime(n-k)`, `1 ≤ k ≤ n-1`. The entry records the conjecture

> `a(n) > 0` for `n > 3`.

**Theorem** (`A269043.exists_repeat`). Assuming Dusart's 1999 bounds for the `k`-th prime, for every
`n ≥ 4` there are `1 ≤ k < k' ≤ n - 1` with `v_k(n) = v_{k'}(n)`. Hence `a(n) > 0` for `n > 3`.

*Proof.* For `n ≥ 78034` take `K = ⌊n/2⌋`; then `n - k ≥ 39017` for `k ≤ K`, so Dusart's bounds apply
to both indices. With `s = log n` and `ℓ = log log n`, elementary inequalities for `log` give, for
`1 ≤ k ≤ K`,

  `2n(s + ℓ - 1) - n/(s-1) ≤ v_k(n) ≤ 2n(s + ℓ - 0.9484) + (n/2)(1 + 1/s)`.

The interval has length below `0.75 n`, so it holds fewer than `K` even numbers, and the `K` even
values `v_1(n), …, v_K(n)` must repeat (pigeonhole). For `4 ≤ n < 78034` a table of the primes below
`10⁶` (`primeArr`, proved correct) shows a repeat with `k' ≤ 80`, checked by `native_decide`.

Trust base: standard axioms, one `native_decide` (`check_ok`), hypotheses `Dusart1999Lower`,
`Dusart1999Upper`. The project proof (`sticks_run/novel/a269043/PROOF_v3.md`) used Dusart 2010 and
`K = 3n/4`; this version uses the 1999 bounds and `K = n/2`, which shortens the finite check.
-/

namespace A269043

open OEIS Finset

/-- `v_k(n) = prime(n+k) + prime(n-k)`. -/
noncomputable def v (n k : ℕ) : ℕ := prime (n + k) + prime (n - k)

/-! ## The finite range -/

/-- The table of primes below `10⁶` (78498 primes). -/
def arr : Array ℕ := primeArr 1000000

/-- Table value standing for `prime j`. -/
def P (j : ℕ) : ℕ := arr.getD (j - 1) 0

/-- Does `n` have a repeat with `k < k' ≤ min(n-1, 80)`? -/
def hasRep (n : ℕ) : Bool :=
  (List.range 81).any fun k' => (List.range k').any fun k =>
    decide (1 ≤ k) && decide (k' ≤ n - 1) && (P (n + k) + P (n - k) == P (n + k') + P (n - k'))

def check (N : ℕ) : Bool :=
  decide (N + 80 ≤ arr.size) && (List.range N).all fun n => decide (n < 4) || hasRep n

set_option trustEvalAsAxioms true in
theorem check_ok : check 78034 = true := by native_decide

theorem small {n : ℕ} (h4 : 4 ≤ n) (hN : n < 78034) :
    ∃ k k', 1 ≤ k ∧ k < k' ∧ k' ≤ n - 1 ∧ v n k = v n k' := by
  have h := check_ok
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hs, hc⟩ := h
  have := hc n hN
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h0 | hr
  · omega
  simp only [hasRep, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hr
  obtain ⟨k', hk', k, hk, ⟨⟨h1, hk'n⟩, heq⟩⟩ := hr
  refine ⟨k, k', h1, hk, hk'n, ?_⟩
  unfold P arr at heq
  unfold arr at hs
  have e := fun j (hj1 : 1 ≤ j) (hj : j ≤ 78034 + 80) =>
    primeArr_prime (N := 1000000) (n := j) (by omega)
  simp only [v]
  rw [e (n + k) (by omega) (by omega), e (n - k) (by omega) (by omega),
    e (n + k') (by omega) (by omega), e (n - k') (by omega) (by omega)] at heq
  exact heq

/-! ## Large `n`: envelopes from Dusart's bounds -/

section Large

variable {n k : ℕ}

lemma cast_sub' (h : k ≤ n) : ((n - k : ℕ) : ℝ) = n - k := by push_cast [Nat.cast_sub h]; ring

/-- Upper envelope. -/
lemma upper (hU : Dusart1999Upper) (hn : 78034 ≤ n) (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) :
    (v n k : ℝ) ≤ 2 * n * (Real.log n + Real.log (Real.log n) - 0.9484) +
      n / 2 * (1 + 1 / Real.log n) := by
  have hUp := hU (n + k) (by omega)
  have hUm := hU (n - k) (by omega)
  rw [cast_sub' (by omega)] at hUm
  push_cast at hUp
  have hnR : (78034 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2 : 2 * (k : ℝ) ≤ n := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by linarith
  set s := Real.log n with hs
  set ℓ := Real.log s with hl
  have hs0 : (16 : ℝ) * 0.6931471803 ≤ s := log_ge_of_ge (j := 16) (by norm_num; linarith)
  have hspos : 0 < s := by linarith
  set t := (k : ℝ) / n with ht
  have hkt : (k : ℝ) = t * n := by rw [ht]; field_simp
  have ht0 : 0 < t := by positivity
  have ht2 : t ≤ 1 / 2 := by rw [ht, div_le_iff₀ hn0]; linarith
  -- logs of `n ± k`
  have lp : Real.log (n + k) ≤ s + t := by
    have := log_le_log_add hn0 (show (0 : ℝ) < n + k by linarith)
    rw [ht]; convert this using 2; ring
  have lm : Real.log (n - k) ≤ s - t := by
    have := log_le_log_add hn0 (show (0 : ℝ) < n - k by linarith)
    rw [ht]; convert this using 1; ring
  have lpge : s ≤ Real.log (n + k) := Real.log_le_log hn0 (by linarith)
  have lmpos : 0 < Real.log (n - k) := Real.log_pos (by linarith)
  have llp : Real.log (Real.log (n + k)) ≤ ℓ + t / s := by
    have := log_le_log_add hspos (show 0 < Real.log (n + k) by linarith)
    have h2 : (Real.log (n + k) - s) / s ≤ t / s := by gcongr; linarith
    linarith
  have llm : Real.log (Real.log (n - k)) ≤ ℓ - t / s := by
    have := log_le_log_add hspos lmpos
    have h2 : (Real.log (n - k) - s) / s ≤ -t / s := by gcongr; linarith
    have : -t / s = -(t / s) := by ring
    linarith
  set M := s + ℓ - 0.9484 with hM
  set w := t / s with hwd
  have bp : (n + k : ℝ) * (Real.log (n + k) + Real.log (Real.log (n + k)) - 0.9484) ≤
      (n + k) * (M + t + w) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  have bm : (n - k : ℝ) * (Real.log (n - k) + Real.log (Real.log (n - k)) - 0.9484) ≤
      (n - k) * (M - t - w) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
  have hw : w = t * (1 / s) := by simp only [w]; ring
  have hsum : (n + k : ℝ) * (M + t + w) + (n - k) * (M - t - w) = 2 * n * M + 2 * k * (t + w) := by
    ring
  have hfin : 2 * (k : ℝ) * (t + w) ≤ n / 2 * (1 + 1 / s) := by
    rw [hw, hkt]
    have h1s : 0 < 1 / s := by positivity
    have htt : t * t ≤ 1 / 4 := by nlinarith
    have hp : 0 ≤ (n : ℝ) * (1 + 1 / s) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right htt hp]
  simp only [v]; push_cast
  linarith

/-- Lower envelope. -/
lemma lower (hL : Dusart1999Lower) (hn : 78034 ≤ n) (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) :
    2 * n * (Real.log n + Real.log (Real.log n) - 1) - n / (Real.log n - 1) ≤ (v n k : ℝ) := by
  have hLp := hL (n + k) (by omega)
  have hLm := hL (n - k) (by omega)
  rw [cast_sub' (by omega)] at hLm
  push_cast at hLp
  have hnR : (78034 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2 : 2 * (k : ℝ) ≤ n := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by linarith
  set s := Real.log n with hs
  set ℓ := Real.log s with hl
  have hs0 : (16 : ℝ) * 0.6931471803 ≤ s := log_ge_of_ge (j := 16) (by norm_num; linarith)
  have hspos : 0 < s := by linarith
  have hnk : (0 : ℝ) < n - k := by linarith
  -- `(n+k) log(n+k) ≥ (n+k) s + k`
  have lp : (n + k : ℝ) * Real.log (n + k) ≥ (n + k) * s + k := by
    have := log_add_le_log hn0 (show (0 : ℝ) < n + k by linarith)
    have e : ((n : ℝ) + k - n) / (n + k) * (n + k) = k := by field_simp; ring
    nlinarith
  have lm : (n - k : ℝ) * Real.log (n - k) ≥ (n - k) * s - k := by
    have := log_add_le_log hn0 hnk
    have e : ((n : ℝ) - k - n) / (n - k) * (n - k) = -k := by field_simp; ring
    nlinarith
  have lpge : s ≤ Real.log (n + k) := Real.log_le_log hn0 (by linarith)
  have llp : ℓ ≤ Real.log (Real.log (n + k)) := Real.log_le_log hspos lpge
  -- `log (n - k) ≥ s - 1`
  have lm1 : s - 1 ≤ Real.log (n - k) := by
    have := log_add_le_log hn0 hnk
    have : ((n : ℝ) - k - n) / (n - k) ≥ -1 := by
      rw [ge_iff_le, le_div_iff₀ hnk]; linarith
    linarith
  have hs1 : 0 < s - 1 := by linarith
  have llm : ℓ - 1 / (s - 1) ≤ Real.log (Real.log (n - k)) := by
    have h1 := log_add_le_log hspos hs1
    have h2 := Real.log_le_log hs1 lm1
    have : (s - 1 - s) / (s - 1) = -(1 / (s - 1)) := by ring
    linarith
  have bp : (n + k : ℝ) * (Real.log (n + k) + Real.log (Real.log (n + k)) - 1) ≥
      (n + k) * s + k + (n + k) * ℓ - (n + k) := by nlinarith
  have bm : (n - k : ℝ) * (Real.log (n - k) + Real.log (Real.log (n - k)) - 1) ≥
      (n - k) * s - k + (n - k) * (ℓ - 1 / (s - 1)) - (n - k) := by nlinarith
  have hq : (n - k : ℝ) * (1 / (s - 1)) ≤ n / (s - 1) := by
    rw [mul_one_div]; gcongr; linarith
  simp only [v]; push_cast
  linarith

/-- The width of the envelope is below `0.75 n`. -/
lemma width (hn : 78034 ≤ n) :
    (2 * n * (Real.log n + Real.log (Real.log n) - 0.9484) + n / 2 * (1 + 1 / Real.log n)) -
      (2 * n * (Real.log n + Real.log (Real.log n) - 1) - n / (Real.log n - 1)) ≤ 0.75 * n := by
  have hnR : (78034 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set s := Real.log n
  have hs0 : (16 : ℝ) * 0.6931471803 ≤ s := log_ge_of_ge (j := 16) (by norm_num; linarith)
  have hspos : 0 < s := by linarith
  have h1 : 1 / s ≤ 0.0902 := by rw [div_le_iff₀ hspos]; linarith
  have h2 : n / (s - 1) ≤ 0.0992 * n := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h3 : (n : ℝ) / 2 * (1 + 1 / s) ≤ n / 2 * (1 + 0.0902) := by gcongr
  nlinarith

end Large

/-- **Pigeonhole for large `n`.** -/
theorem large (hL : Dusart1999Lower) (hU : Dusart1999Upper) {n : ℕ} (hn : 78034 ≤ n) :
    ∃ k k', 1 ≤ k ∧ k < k' ∧ k' ≤ n - 1 ∧ v n k = v n k' := by
  set K := n / 2 with hK
  set lo := 2 * n * (Real.log n + Real.log (Real.log n) - 1) - n / (Real.log n - 1) with hlo
  set hi := 2 * n * (Real.log n + Real.log (Real.log n) - 0.9484) + n / 2 * (1 + 1 / Real.log n)
    with hhi
  -- `v n k` is even
  have heven : ∀ k, 1 ≤ k → 2 * k ≤ n → Even (v n k) := by
    intro k hk1 hk
    have o1 : Odd (prime (n + k)) := by
      have hp := prime_prime (n + k)
      rcases hp.eq_two_or_odd' with h | h
      · exfalso
        have : prime 2 < prime (n + k) := by
          simp only [prime]; exact prime_strictMono (by omega)
        have h2 : prime 2 = 3 := by
          simp only [prime]
          rw [show (2 - 1 : ℕ) = Nat.count Nat.Prime 3 by decide]
          exact Nat.nth_count (by norm_num)
        omega
      · exact h
    have o2 : Odd (prime (n - k)) := by
      have hp := prime_prime (n - k)
      rcases hp.eq_two_or_odd' with h | h
      · exfalso
        have : prime 2 < prime (n - k) := by
          simp only [prime]; exact prime_strictMono (by omega)
        have h2 : prime 2 = 3 := by
          simp only [prime]
          rw [show (2 - 1 : ℕ) = Nat.count Nat.Prime 3 by decide]
          exact Nat.nth_count (by norm_num)
        omega
      · exact h
    exact o1.add_odd o2
  set A := ⌈lo / 2⌉₊
  set B := ⌊hi / 2⌋₊
  have maps : ∀ k ∈ Icc 1 K, v n k / 2 ∈ Icc A B := by
    intro k hk
    rw [mem_Icc] at hk ⊢
    have hk2 : 2 * k ≤ n := by omega
    obtain ⟨c, hc⟩ := heven k hk.1 hk2
    have hv : ((v n k / 2 : ℕ) : ℝ) = (v n k : ℝ) / 2 := by
      rw [hc, show c + c = 2 * c by ring, Nat.mul_div_cancel_left _ (by norm_num)]; push_cast; ring
    have hl := lower hL hn hk.1 hk2
    have hu := upper hU hn hk.1 hk2
    constructor
    · apply Nat.ceil_le.2; rw [hv]; linarith
    · apply Nat.le_floor; rw [hv]; linarith
  have hcard : (Icc A B).card < (Icc 1 K).card := by
    rw [Nat.card_Icc, Nat.card_Icc]
    have hw := width hn
    have hnR : (78034 : ℝ) ≤ n := by exact_mod_cast hn
    have hB : (B : ℝ) ≤ hi / 2 := Nat.floor_le (by
      have := upper hU hn (k := 1) le_rfl (by omega)
      have : (0 : ℝ) ≤ v n 1 := by positivity
      linarith)
    have hA : lo / 2 ≤ (A : ℝ) := Nat.le_ceil _
    have hKR : ((n : ℝ) - 1) / 2 ≤ K := by
      have : n ≤ 2 * K + 1 := by omega
      have : (n : ℝ) ≤ 2 * K + 1 := by exact_mod_cast this
      linarith
    have : (B : ℝ) + 1 < A + K := by linarith
    have : B + 1 < A + K := by exact_mod_cast this
    omega
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard maps
  rw [mem_Icc] at hx hy
  have ex := heven x hx.1 (by omega)
  have ey := heven y hy.1 (by omega)
  have hv : v n x = v n y := by
    obtain ⟨a, ha⟩ := ex; obtain ⟨b, hb⟩ := ey
    rw [ha, hb] at hf ⊢; omega
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, hx.1, h, by omega, hv⟩
  · exact ⟨y, x, hy.1, h, by omega, hv.symm⟩

/-- **A269043 conjecture.** Under Dusart's 1999 bounds, for every `n ≥ 4` some value
`prime(n+k) + prime(n-k)` (`1 ≤ k ≤ n-1`) occurs twice, so `a(n) > 0`. -/
theorem exists_repeat (hL : Dusart1999Lower) (hU : Dusart1999Upper) {n : ℕ} (hn : 4 ≤ n) :
    ∃ k k', 1 ≤ k ∧ k < k' ∧ k' ≤ n - 1 ∧ v n k = v n k' := by
  rcases Nat.lt_or_ge n 78034 with h | h
  · exact small hn h
  · exact large hL hU h

end A269043
