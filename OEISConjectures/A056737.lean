import Mathlib

/-!
# OEIS A056737 and A382485: average orders `ζ(2) n / log n` and `ζ(3) n / log n`

Let `d(n)` be the largest divisor of `n` with `d(n)² ≤ n`.

* A056737: `a(n)` is the least `m ≥ 0` with `n = k(k + m)` for some `k ≥ 1`; so `a(n) = n/d(n) - d(n)`.
* A382485: `a(n) = ⌈n / d(n)²⌉`.

Both entries record a conjecture of C. Tooth (March 2025): `a(n)` has average order `k n / log n`,
with `k ≈ 1.7` resp. `k ≈ 1.2`. We show `k = ζ(2) = π²/6` resp. `k = ζ(3)`, in the form
`Σ_{n ≤ N} a(n) ~ k N² / (2 log N)`, unconditionally. The analytic input is the prime-sum form of
the prime number theorem `Σ_{p ≤ x} p ~ x² / (2 log x)` (`primeSumPNT`), which we derive from
Mathlib's `π(x) ~ x / log x` by a block-sum squeeze.

*Proof* (project notes `growing_waves/dive/DIVE_NOTES.md`, R3 and R4). Write `n = d e` with
`d = d(n)`. Either `e` is a prime `> d`, or `n ≤ d⁴`. In the second case `a(n) ≤ 2 n^{3/4}`, which
sums to `O(N^{7/4})`. In the first case `n = c p` with `c < p` prime, and `a(n) = p - c` resp.
`⌈p/c⌉`. Summing over `c` gives `Σ_c c^{-β} Σ_{c < p ≤ N/c} p ~ Σ_c c^{-β} (N/c)² / (2 log N)`
(`β = 0, 1`), i.e. `ζ(2 + β) N² / (2 log N)`.
-/

namespace A056737

open Finset

/-! ### The largest divisor below the square root -/

/-- `d(n)`: the largest divisor `k` of `n` with `k² ≤ n` (and `d(0) = 0`). -/
def dlow (n : ℕ) : ℕ := (n.divisors.filter (fun k => k * k ≤ n)).sup id

lemma dlow_spec {n : ℕ} (hn : 1 ≤ n) :
    dlow n ∣ n ∧ dlow n * dlow n ≤ n ∧ ∀ k, k ∣ n → k * k ≤ n → k ≤ dlow n := by
  have hne : (n.divisors.filter (fun k => k * k ≤ n)).Nonempty :=
    ⟨1, mem_filter.2 ⟨Nat.one_mem_divisors.2 (by omega), by omega⟩⟩
  obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [mem_filter, Nat.mem_divisors] at hd
  refine ⟨?_, ?_, ?_⟩
  · rw [dlow, hdeq]; exact hd.1.1
  · rw [dlow, hdeq]; exact hd.2
  · intro k hk hkk
    exact Finset.le_sup (f := id) (mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hk, by omega⟩, hkk⟩)

lemma dlow_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ dlow n :=
  (dlow_spec hn).2.2 1 (one_dvd n) (by omega)

/-- `d(cp) = c` for a prime `p > c`. -/
lemma dlow_mul_prime {c p : ℕ} (hp : p.Prime) (hc : 1 ≤ c) (hcp : c < p) : dlow (c * p) = c := by
  have hn : 1 ≤ c * p := Nat.mul_pos hc hp.pos
  obtain ⟨h1, h2, h3⟩ := dlow_spec hn
  apply le_antisymm
  · -- a divisor `k` of `cp` with `k² ≤ cp` divides `c`
    set k := dlow (c * p)
    by_cases hpk : p ∣ k
    · obtain ⟨j, hj⟩ := hpk
      rw [hj] at h2 ⊢
      have h' : p * (p * (j * j)) ≤ p * c := by nlinarith
      have h'' := Nat.le_of_mul_le_mul_left h' hp.pos
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0]; omega
      · nlinarith
    · have hcop : Nat.Coprime k p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpk)
      exact Nat.le_of_dvd hc (hcop.dvd_of_dvd_mul_right h1)
  · exact h3 c (dvd_mul_right c p) (Nat.mul_le_mul_left c hcp.le)

/-- The dichotomy: `n = d·e` with `e` a prime `> d`, or `n ≤ d⁴`. -/
lemma dichotomy {n : ℕ} (hn : 1 ≤ n) :
    (∃ c p, p.Prime ∧ 1 ≤ c ∧ c < p ∧ n = c * p) ∨ n ≤ dlow n ^ 4 := by
  obtain ⟨h1, h2, h3⟩ := dlow_spec hn
  set d := dlow n with hd
  have hd1 : 1 ≤ d := dlow_pos hn
  obtain ⟨e, he⟩ := h1
  have hde : d ≤ e := by
    by_contra h; push Not at h
    have : d * e < d * d := Nat.mul_lt_mul_of_pos_left h (by omega)
    omega
  by_cases hep : e.Prime
  · rcases Nat.eq_or_lt_of_le hde with h | h
    · right; rw [he, ← h]; nlinarith [Nat.one_le_pow 2 d hd1]
    · left; exact ⟨d, e, hep, hd1, h, he⟩
  · right
    rcases Nat.lt_or_ge e 2 with he2 | he2
    · have : e = 1 := by omega
      rw [he, this, mul_one]
      nlinarith [Nat.one_le_pow 3 d hd1]
    -- `e` composite: `p = minFac e`, `p² ≤ e`
    set q := e.minFac with hq
    have hqp : q.Prime := Nat.minFac_prime (by omega)
    have hq2 : q * q ≤ e := by
      have := Nat.minFac_sq_le_self (by omega) hep
      rwa [sq] at this
    have hqd : q ≤ d := h3 q (he ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd e) d)
      (le_trans hq2 (by rw [he]; exact Nat.le_mul_of_pos_left e (by omega)))
    -- `dq ∣ n` and `dq > d`, so `(dq)² > n`
    have hdq : (d * q) * (d * q) > n := by
      by_contra h; push Not at h
      have := h3 (d * q) (he ▸ Nat.mul_dvd_mul_left d (Nat.minFac_dvd e)) h
      have : d * q > d := by nlinarith [hqp.two_le]
      omega
    -- `e < d q² ≤ d³`
    have he3 : e < d * d * d := by
      have h4 : d * (d * q * q) > d * e := by rw [he] at hdq; nlinarith
      have h5 : d * q * q > e := Nat.lt_of_mul_lt_mul_left h4
      have : d * q * q ≤ d * d * d := by
        have := Nat.mul_le_mul_left d (Nat.mul_le_mul hqd hqd)
        nlinarith
      omega
    rw [he]
    have : d * e ≤ d * (d * d * d) := Nat.mul_le_mul_left d he3.le
    nlinarith

/-- `n` is of "large prime" type: `n = d·e` with `e = n / d(n)` a prime `> d(n)`. -/
def IsA (n : ℕ) : Prop := (n / dlow n).Prime ∧ dlow n < n / dlow n

instance : DecidablePred IsA := fun n => by unfold IsA; infer_instance

lemma isA_mul {c p : ℕ} (hp : p.Prime) (hc : 1 ≤ c) (hcp : c < p) : IsA (c * p) := by
  unfold IsA
  rw [dlow_mul_prime hp hc hcp, Nat.mul_div_cancel_left p (by omega)]
  exact ⟨hp, hcp⟩

lemma le_dlow_pow_of_not_isA {n : ℕ} (hn : 1 ≤ n) (h : ¬ IsA n) : n ≤ dlow n ^ 4 := by
  rcases dichotomy hn with ⟨c, p, hp, hc, hcp, rfl⟩ | h'
  · exact absurd (isA_mul hp hc hcp) h
  · exact h'

/-- For `n ≥ 1`, `n = d(n) · (n / d(n))` and `d(n) ≤ n / d(n)`. -/
lemma dlow_mul_div {n : ℕ} (hn : 1 ≤ n) : dlow n * (n / dlow n) = n ∧ dlow n ≤ n / dlow n := by
  obtain ⟨h1, h2, _⟩ := dlow_spec hn
  have hd := dlow_pos hn
  refine ⟨Nat.mul_div_cancel' h1, ?_⟩
  rw [Nat.le_div_iff_mul_le (by omega)]
  exact h2

/-! ### A056737 -/

/-- The defining condition of A056737: `n = k(k + m)` for some `k ≥ 1`. -/
def P1 (n m : ℕ) : Prop := ∃ k ∈ Icc 1 n, n = k * (k + m)

instance (n : ℕ) : DecidablePred (P1 n) := fun m => by unfold P1; infer_instance

lemma exists_P1 {n : ℕ} (hn : 1 ≤ n) : ∃ m, P1 n m :=
  ⟨n - 1, 1, mem_Icc.2 ⟨le_rfl, hn⟩, by omega⟩

/-- OEIS A056737 (for `n ≥ 1`; `a(0) = 0`). -/
def a1 (n : ℕ) : ℕ := if h : 1 ≤ n then Nat.find (exists_P1 h) else 0

lemma a1_eq {n : ℕ} (hn : 1 ≤ n) : a1 n = n / dlow n - dlow n := by
  obtain ⟨hde, hle⟩ := dlow_mul_div hn
  obtain ⟨_, _, h3⟩ := dlow_spec hn
  set d := dlow n
  set e := n / d
  have hd := dlow_pos hn
  have hdef : a1 n = Nat.find (exists_P1 hn) := by simp [a1, hn]
  rw [hdef]
  apply le_antisymm
  · apply Nat.find_min'
    refine ⟨d, mem_Icc.2 ⟨hd, ?_⟩, ?_⟩
    · nlinarith
    · rw [show d + (e - d) = e by omega]; exact hde.symm
  · obtain ⟨k, hk, hkm⟩ := Nat.find_spec (exists_P1 hn)
    rw [mem_Icc] at hk
    set m := Nat.find (exists_P1 hn)
    have hkd : k ≤ d := h3 k ⟨k + m, hkm⟩ (by rw [hkm]; nlinarith)
    -- `k (k + m) = d e ≥ k e`, so `k + m ≥ e`
    have : k * e ≤ k * (k + m) := by rw [← hkm, ← hde]; exact Nat.mul_le_mul_right e hkd
    have := Nat.le_of_mul_le_mul_left this (by omega)
    omega

lemma a1_isA {n : ℕ} (hn : 1 ≤ n) :
    (a1 n : ℝ) = (n / dlow n : ℕ) - dlow n := by
  rw [a1_eq hn, Nat.cast_sub (dlow_mul_div hn).2]

lemma a1_not_isA {n : ℕ} (hn : 1 ≤ n) (h : ¬ IsA n) : (a1 n : ℝ) ^ 4 ≤ 16 * (n : ℝ) ^ 3 := by
  have h4 := le_dlow_pow_of_not_isA hn h
  obtain ⟨hde, hle⟩ := dlow_mul_div hn
  set d := dlow n
  set e := n / d
  have ha : a1 n ≤ e := by rw [a1_eq hn]; exact Nat.sub_le _ _
  -- `e⁴ d⁴ = n⁴ ≤ n³ d⁴`
  have hd : 1 ≤ d := dlow_pos hn
  have key : e ^ 4 ≤ n ^ 3 := by
    have : e ^ 4 * d ^ 4 ≤ n ^ 3 * d ^ 4 := by
      rw [← mul_pow, mul_comm e d, hde, show n ^ 4 = n ^ 3 * n by ring]
      exact Nat.mul_le_mul_left _ h4
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  have : a1 n ^ 4 ≤ n ^ 3 := le_trans (Nat.pow_le_pow_left ha 4) key
  have : (a1 n : ℝ) ^ 4 ≤ (n : ℝ) ^ 3 := by exact_mod_cast this
  nlinarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) 3]

/-! ### A382485 -/

/-- OEIS A382485: `⌈n / d(n)²⌉`. -/
noncomputable def a2 (n : ℕ) : ℕ := ⌈(n : ℚ) / (dlow n : ℚ) ^ 2⌉₊

lemma a2_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (dlow n : ℝ) ^ 2 ≤ a2 n ∧ (a2 n : ℝ) ≤ (n : ℝ) / (dlow n : ℝ) ^ 2 + 1 := by
  have hd : (0 : ℚ) < dlow n := by exact_mod_cast dlow_pos hn
  have hq : (0 : ℚ) ≤ (n : ℚ) / (dlow n : ℚ) ^ 2 := by positivity
  have h1 := Nat.le_ceil ((n : ℚ) / (dlow n : ℚ) ^ 2)
  have h2 := Nat.ceil_lt_add_one hq
  unfold a2
  constructor
  · have := (Rat.cast_le (K := ℝ)).2 h1
    push_cast at this
    exact this
  · have := (Rat.cast_le (K := ℝ)).2 h2.le
    push_cast at this
    exact this

lemma a2_not_isA {n : ℕ} (hn : 1 ≤ n) (h : ¬ IsA n) : (a2 n : ℝ) ^ 4 ≤ 16 * (n : ℝ) ^ 3 := by
  have h4 := le_dlow_pow_of_not_isA hn h
  have hd1 := dlow_pos hn
  set d := dlow n
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h4R : (n : ℝ) ≤ (d : ℝ) ^ 4 := by exact_mod_cast h4
  obtain ⟨_, hub⟩ := a2_bounds hn
  -- `(n/d²)² ≤ n`, so `a2 ≤ √n + 1 ≤ 2 n`, and `a2⁴ ≤ 16 n²... ≤ 16 n³`
  have hq : ((n : ℝ) / (d : ℝ) ^ 2) ^ 2 ≤ n := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith
  have hq0 : 0 ≤ (n : ℝ) / (d : ℝ) ^ 2 := by positivity
  have hqn : (n : ℝ) / (d : ℝ) ^ 2 ≤ n := by nlinarith
  have ha0 : (0 : ℝ) ≤ a2 n := by positivity
  -- `a2² ≤ (q + 1)² ≤ 4n`
  have ha2 : (a2 n : ℝ) ^ 2 ≤ 4 * n := by nlinarith
  have : (a2 n : ℝ) ^ 4 ≤ 16 * (n : ℝ) ^ 2 := by nlinarith
  nlinarith

/-! ### Reduction to prime sums -/

/-- `S(x) = Σ_{p ≤ x} p`. -/
noncomputable def S (x : ℝ) : ℝ := ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (p : ℝ)

lemma S_nonneg (x : ℝ) : 0 ≤ S x := by unfold S; positivity

lemma S_mono {x y : ℝ} (h : x ≤ y) : S x ≤ S y := by
  unfold S
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_le_floor h)⟩, hp.2⟩
  · intros; positivity

lemma floor_div (N c : ℕ) : ⌊(N : ℝ) / c⌋₊ = N / c := Nat.floor_div_eq_div N c

/-- The hypotheses on a sequence `a`, with weight `w`. -/
structure Hyp (a : ℕ → ℕ) (w : ℕ → ℝ) : Prop where
  w0 : ∀ c, 0 ≤ w c
  w1 : ∀ c, w c ≤ 1
  hA : ∀ n, 1 ≤ n → IsA n →
    w (dlow n) * ((n / dlow n : ℕ) : ℝ) - dlow n ≤ a n ∧
      (a n : ℝ) ≤ w (dlow n) * ((n / dlow n : ℕ) : ℝ) + 1
  hB : ∀ n, 1 ≤ n → ¬ IsA n → (a n : ℝ) ^ 4 ≤ 16 * (n : ℝ) ^ 3

lemma rpow_bound {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 4 ≤ 16 * y ^ 3) :
    x ≤ 2 * y ^ (3 / 4 : ℝ) := by
  by_contra hcon
  push Not at hcon
  have h0 : 0 ≤ 2 * y ^ (3 / 4 : ℝ) := by positivity
  have := pow_lt_pow_left₀ hcon h0 (by norm_num : (4 : ℕ) ≠ 0)
  have e : (2 * y ^ (3 / 4 : ℝ)) ^ 4 = 16 * y ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast (y ^ (3 / 4 : ℝ)), ← Real.rpow_mul hy]
    norm_num
  linarith

/-- The combinatorial upper bound. -/
lemma upper_comb {a : ℕ → ℕ} {w : ℕ → ℝ} (H : Hyp a w) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (a n : ℝ) ≤
      ∑ c ∈ Icc 1 (Nat.sqrt N), w c * S ((N : ℝ) / c) + N + N * (2 * (N : ℝ) ^ (3 / 4 : ℝ)) := by
  rw [← sum_filter_add_sum_filter_not (Icc 1 N) IsA]
  -- the non-`IsA` part
  have hB : ∑ n ∈ (Icc 1 N).filter (fun n => ¬ IsA n), (a n : ℝ) ≤
      N * (2 * (N : ℝ) ^ (3 / 4 : ℝ)) := by
    calc ∑ n ∈ (Icc 1 N).filter (fun n => ¬ IsA n), (a n : ℝ)
        ≤ ∑ n ∈ (Icc 1 N).filter (fun n => ¬ IsA n), 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by
          apply sum_le_sum
          intro n hn
          rw [mem_filter, mem_Icc] at hn
          have h1 := rpow_bound (by positivity) (by positivity) (H.hB n hn.1.1 hn.2)
          have h2 : (n : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn.1.2) (by norm_num)
          linarith
      _ = ((Icc 1 N).filter (fun n => ¬ IsA n)).card * (2 * (N : ℝ) ^ (3 / 4 : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ N * (2 * (N : ℝ) ^ (3 / 4 : ℝ)) := by
          gcongr
          have := card_filter_le (Icc 1 N) (fun n => ¬ IsA n)
          rw [Nat.card_Icc] at this
          exact_mod_cast (by omega : ((Icc 1 N).filter (fun n => ¬ IsA n)).card ≤ N)
  -- the `IsA` part
  have hA1 : ∑ n ∈ (Icc 1 N).filter IsA, (a n : ℝ) ≤
      ∑ n ∈ (Icc 1 N).filter IsA, w (dlow n) * ((n / dlow n : ℕ) : ℝ) + N := by
    calc ∑ n ∈ (Icc 1 N).filter IsA, (a n : ℝ)
        ≤ ∑ n ∈ (Icc 1 N).filter IsA, (w (dlow n) * ((n / dlow n : ℕ) : ℝ) + 1) := by
          apply sum_le_sum
          intro n hn
          rw [mem_filter, mem_Icc] at hn
          exact (H.hA n hn.1.1 hn.2).2
      _ = ∑ n ∈ (Icc 1 N).filter IsA, w (dlow n) * ((n / dlow n : ℕ) : ℝ) +
            ((Icc 1 N).filter IsA).card := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
          gcongr
          have := card_filter_le (Icc 1 N) IsA
          rw [Nat.card_Icc] at this
          exact_mod_cast (by omega : ((Icc 1 N).filter IsA).card ≤ N)
  have hA2 : ∑ n ∈ (Icc 1 N).filter IsA, w (dlow n) * ((n / dlow n : ℕ) : ℝ) ≤
      ∑ c ∈ Icc 1 (Nat.sqrt N), w c * S ((N : ℝ) / c) := by
    rw [← sum_fiberwise_of_maps_to (g := dlow) (t := Icc 1 (Nat.sqrt N))]
    · apply sum_le_sum
      intro c hc
      rw [mem_Icc] at hc
      have e : ∑ n ∈ ((Icc 1 N).filter IsA).filter (fun n => dlow n = c),
          w (dlow n) * ((n / dlow n : ℕ) : ℝ) =
          w c * ∑ n ∈ ((Icc 1 N).filter IsA).filter (fun n => dlow n = c), ((n / c : ℕ) : ℝ) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n hn
        rw [mem_filter] at hn
        rw [hn.2]
      rw [e]
      gcongr
      · exact H.w0 c
      · unfold S
        rw [floor_div]
        rw [← sum_image (f := fun p : ℕ => (p : ℝ)) (g := fun n => n / c)]
        · apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            rw [mem_image] at hp
            obtain ⟨n, hn, rfl⟩ := hp
            rw [mem_filter, mem_filter, mem_Icc] at hn
            obtain ⟨⟨⟨hn1, hnN⟩, hA⟩, hdc⟩ := hn
            rw [mem_filter, mem_Icc]
            unfold IsA at hA
            rw [hdc] at hA
            exact ⟨⟨hA.1.one_lt.le, Nat.div_le_div_right hnN⟩, hA.1⟩
          · intros; positivity
        · intro n hn m hm hnm
          rw [coe_filter, Set.mem_setOf_eq, mem_filter, mem_Icc] at hn hm
          have h1 := (dlow_mul_div hn.1.1.1).1
          have h2 := (dlow_mul_div hm.1.1.1).1
          rw [hn.2] at h1
          rw [hm.2] at h2
          simp only at hnm
          rw [← h1, ← h2, hnm]
    · intro n hn
      rw [mem_filter, mem_Icc] at hn
      rw [mem_Icc]
      obtain ⟨_, h2, _⟩ := dlow_spec hn.1.1
      exact ⟨dlow_pos hn.1.1, Nat.le_sqrt.2 (h2.trans hn.1.2)⟩
  linarith

/-- Primes `p` with `c < p ≤ N/c`. -/
def Q (N c : ℕ) : Finset ℕ := (Icc 1 N).filter (fun p => p.Prime ∧ c < p ∧ p ≤ N / c)

lemma S_le_Q (N c : ℕ) (_hc : 1 ≤ c) : S ((N : ℝ) / c) ≤ S c + ∑ p ∈ Q N c, (p : ℝ) := by
  unfold S
  rw [floor_div, Nat.floor_natCast]
  have hsub : (Icc 1 (N / c)).filter Nat.Prime ⊆ (Icc 1 c).filter Nat.Prime ∪ Q N c := by
    intro p hp
    rw [mem_filter, mem_Icc] at hp
    rw [mem_union, mem_filter, mem_Icc, Q, mem_filter, mem_Icc]
    rcases Nat.lt_or_ge c p with h | h
    · right
      exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.div_le_self N c)⟩, hp.2, h, hp.1.2⟩
    · left; exact ⟨⟨hp.1.1, h⟩, hp.2⟩
  calc ∑ p ∈ (Icc 1 (N / c)).filter Nat.Prime, (p : ℝ)
      ≤ ∑ p ∈ (Icc 1 c).filter Nat.Prime ∪ Q N c, (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by
        rw [← sum_union_inter]
        have : 0 ≤ ∑ p ∈ (Icc 1 c).filter Nat.Prime ∩ Q N c, (p : ℝ) := by positivity
        linarith

/-- The combinatorial lower bound, using only `c ≤ C`. -/
lemma lower_comb {a : ℕ → ℕ} {w : ℕ → ℝ} (H : Hyp a w) (C N : ℕ) :
    ∑ c ∈ Icc 1 C, (w c * (S ((N : ℝ) / c) - S c) - N) ≤ ∑ n ∈ Icc 1 N, (a n : ℝ) := by
  -- step 1: per `c`
  have step1 : ∀ c ∈ Icc 1 C, w c * (S ((N : ℝ) / c) - S c) - N ≤
      ∑ p ∈ Q N c, (w c * p - c) := by
    intro c hc
    rw [mem_Icc] at hc
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have h1 := S_le_Q N c hc.1
    have h2 : ((Q N c).card : ℝ) * c ≤ N := by
      have : (Q N c).card ≤ N / c := by
        calc (Q N c).card ≤ (Icc 1 (N / c)).card := by
              apply card_le_card
              intro p hp
              rw [Q, mem_filter, mem_Icc] at hp
              rw [mem_Icc]; exact ⟨hp.1.1, hp.2.2.2⟩
          _ = N / c := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      have : (Q N c).card * c ≤ N := (Nat.mul_le_mul_right c this).trans (Nat.div_mul_le_self N c)
      exact_mod_cast this
    have hw := H.w0 c
    nlinarith
  -- step 2: the pairs
  set pairs := (Icc 1 C ×ˢ Icc 1 N).filter (fun x : ℕ × ℕ => x.2.Prime ∧ x.1 < x.2 ∧ x.2 ≤ N / x.1)
  have hpairs : ∀ g : ℕ → ℕ → ℝ,
      ∑ c ∈ Icc 1 C, ∑ p ∈ Q N c, g c p = ∑ x ∈ pairs, g x.1 x.2 := by
    intro g
    rw [sum_filter, sum_product]
    apply sum_congr rfl
    intro c _
    rw [Q, sum_filter]
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) pairs := by
    rintro ⟨c, p⟩ hx ⟨c', p'⟩ hy hxy
    rw [coe_filter, Set.mem_setOf_eq, mem_product, mem_Icc, mem_Icc] at hx hy
    simp only at hxy hx hy
    have e1 := dlow_mul_prime hx.2.1 hx.1.1.1 hx.2.2.1
    have e2 := dlow_mul_prime hy.2.1 hy.1.1.1 hy.2.2.1
    rw [hxy] at e1
    have hc : c = c' := e1.symm.trans e2
    subst hc
    have : p = p' := Nat.eq_of_mul_eq_mul_left (by omega) hxy
    rw [this]
  calc ∑ c ∈ Icc 1 C, (w c * (S ((N : ℝ) / c) - S c) - N)
      ≤ ∑ c ∈ Icc 1 C, ∑ p ∈ Q N c, (w c * p - c) := sum_le_sum step1
    _ = ∑ x ∈ pairs, (w x.1 * x.2 - x.1) := hpairs (fun c p => w c * p - c)
    _ ≤ ∑ x ∈ pairs, (a (x.1 * x.2) : ℝ) := by
        apply sum_le_sum
        rintro ⟨c, p⟩ hx
        rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hx
        simp only at hx ⊢
        have hn : 1 ≤ c * p := Nat.mul_pos hx.1.1.1 hx.2.1.pos
        have := (H.hA (c * p) hn (isA_mul hx.2.1 hx.1.1.1 hx.2.2.1)).1
        rw [dlow_mul_prime hx.2.1 hx.1.1.1 hx.2.2.1, Nat.mul_div_cancel_left p (by omega)] at this
        exact this
    _ = ∑ n ∈ pairs.image (fun x : ℕ × ℕ => x.1 * x.2), (a n : ℝ) := by
        rw [sum_image hinj]
    _ ≤ ∑ n ∈ Icc 1 N, (a n : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn
          rw [mem_image] at hn
          obtain ⟨⟨c, p⟩, hx, rfl⟩ := hn
          rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hx
          simp only at hx ⊢
          rw [mem_Icc]
          refine ⟨Nat.mul_pos hx.1.1.1 hx.2.1.pos, ?_⟩
          calc c * p ≤ c * (N / c) := Nat.mul_le_mul_left c hx.2.2.2
            _ ≤ N := Nat.mul_div_le N c
        · intros; positivity

/-! ### Asymptotics -/

open Filter Topology

/-- The prime-sum form of the prime number theorem, `Σ_{p ≤ x} p ~ x² / (2 log x)`.
Proved below (`primeSumPNT`) from Mathlib's prime number theorem `π(x) ~ x / log x`. -/
def PrimeSumPNT : Prop :=
  Tendsto (fun x : ℝ => S x / (x ^ 2 / (2 * Real.log x))) atTop (𝓝 1)

/-! ### The prime-sum PNT from Mathlib's `π(x) ~ x / log x`

Cut `(0, x]` into `K` blocks `(jx/K, (j+1)x/K]`. On each block the primes lie between the block's
endpoints, so `S x` is squeezed between `Σ_j (jx/K) Δπ_j` and `Σ_j ((j+1)x/K) Δπ_j`, where
`Δπ_j = π((j+1)x/K) - π(jx/K)`. After normalizing by `x² / (2 log x)`, Mathlib's PNT sends the two
bounds to `1 - 1/K` and `1 + 1/K`; let `K → ∞`. -/

namespace PNT

/-- `π(⌊t⌋)` as a real number. -/
noncomputable def P (t : ℝ) : ℝ := (Nat.primeCounting ⌊t⌋₊ : ℝ)

/-- `Σ_{a < p ≤ b, p < R prime} f p`. -/
noncomputable def W (f : ℕ → ℝ) (R : ℕ) (a b : ℝ) : ℝ :=
  ∑ p ∈ range R, if p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b then f p else 0

lemma W_add (f : ℕ → ℝ) (R : ℕ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    W f R a c = W f R a b + W f R b c := by
  unfold W; rw [← sum_add_distrib]; refine sum_congr rfl fun p _ => ?_
  rcases le_or_gt (p : ℝ) a with h1 | h1
  · simp [not_lt.2 h1, not_lt.2 (h1.trans hab)]
  rcases le_or_gt (p : ℝ) b with h2 | h2
  · simp [h1, h2, h2.trans hbc, not_lt.2 h2]
  rcases le_or_gt (p : ℝ) c with h3 | h3
  · simp [h1, h2, h3, not_le.2 h2]
  · simp [not_le.2 h3, not_le.2 h2]

lemma W_telescope (f : ℕ → ℝ) (R : ℕ) (t : ℕ → ℝ) (ht : Monotone t) (K : ℕ) :
    W f R (t 0) (t K) = ∑ j ∈ range K, W f R (t j) (t (j + 1)) := by
  induction K with
  | zero =>
    simp only [range_zero, sum_empty, W]
    exact sum_eq_zero fun p _ => ite_eq_right fun h => absurd h.2.2 (not_le.2 h.2.1)
  | succ K ih =>
    rw [sum_range_succ, ← ih, W_add f R (ht (Nat.zero_le K)) (ht (Nat.le_succ K))]

lemma W_bounds (R : ℕ) {a b : ℝ} :
    a * W (fun _ => 1) R a b ≤ W (fun p => (p : ℝ)) R a b ∧
      W (fun p => (p : ℝ)) R a b ≤ b * W (fun _ => 1) R a b := by
  unfold W; rw [mul_sum, mul_sum]
  constructor <;> refine sum_le_sum fun p _ => ?_ <;> split_ifs with h <;> simp <;> linarith [h.2.1, h.2.2]

lemma W_one_zero {R : ℕ} {b : ℝ} (hb : 0 ≤ b) (hR : ⌊b⌋₊ < R) : W (fun _ => 1) R 0 b = P b := by
  unfold W P
  rw [← Nat.primesLE_card_eq_primeCounting, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext p
  simp only [mem_filter, mem_range, Nat.primesLE_eq_filter_range]
  constructor
  · rintro ⟨-, hp, -, hpb⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor hpb), hp⟩
  · rintro ⟨hp1, hp⟩
    have hle : p ≤ ⌊b⌋₊ := Nat.lt_succ_iff.1 hp1
    refine ⟨lt_of_le_of_lt hle hR, hp, by exact_mod_cast hp.pos, ?_⟩
    exact (Nat.le_floor_iff hb).1 hle

lemma S_eq_W {x : ℝ} (hx : 0 ≤ x) : S x = W (fun p => (p : ℝ)) (⌊x⌋₊ + 1) 0 x := by
  unfold S W
  rw [← sum_filter]
  congr 1
  ext p
  simp only [mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨-, hp1⟩, hp⟩
    exact ⟨Nat.lt_succ_of_le hp1, hp, by exact_mod_cast hp.pos, (Nat.le_floor_iff hx).1 hp1⟩
  · rintro ⟨-, hp, -, hpx⟩
    exact ⟨⟨hp.one_lt.le, Nat.le_floor hpx⟩, hp⟩

/-- Block upper and lower bounds for `S x`. -/
lemma S_block {x : ℝ} (hx : 0 ≤ x) {K : ℕ} (hK : 1 ≤ K) :
    (∑ j ∈ range K, ((j : ℝ) / K * x) * (P ((j + 1 : ℕ) / (K : ℝ) * x) - P ((j : ℝ) / K * x)))
        ≤ S x ∧
      S x ≤ ∑ j ∈ range K, (((j + 1 : ℕ) : ℝ) / K * x) *
        (P ((j + 1 : ℕ) / (K : ℝ) * x) - P ((j : ℝ) / K * x)) := by
  set t : ℕ → ℝ := fun j => (j : ℝ) / K * x with htdef
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have ht : Monotone t := by
    intro i j hij; simp only [htdef]
    gcongr
  have ht0 : t 0 = 0 := by simp [htdef]
  have htK : t K = x := by simp only [htdef]; field_simp
  have htx : ∀ j, j ≤ K → t j ≤ x := fun j hj => htK ▸ ht hj
  have htn : ∀ j, 0 ≤ t j := fun j => by simp only [htdef]; positivity
  set R := ⌊x⌋₊ + 1
  have hS : S x = ∑ j ∈ range K, W (fun p => (p : ℝ)) R (t j) (t (j + 1)) := by
    rw [S_eq_W hx, ← ht0, ← W_telescope _ _ t ht K, htK]
  have hR : ∀ j, j ≤ K → ⌊t j⌋₊ < R := fun j hj =>
    Nat.lt_succ_of_le (Nat.floor_le_floor (htx j hj))
  have hcount : ∀ j, j < K → W (fun _ => 1) R (t j) (t (j + 1)) = P (t (j + 1)) - P (t j) := by
    intro j hj
    have := W_add (fun _ => 1) R (htn j) (ht (Nat.le_succ j))
    rw [W_one_zero (htn _) (hR _ hj), W_one_zero (htn _) (hR _ hj.le)] at this
    linarith
  rw [hS]
  constructor
  · refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.1 hj
    have := (W_bounds R (a := t j) (b := t (j + 1))).1
    rw [hcount j hj'] at this
    simpa [htdef] using this
  · refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.1 hj
    have := (W_bounds R (a := t j) (b := t (j + 1))).2
    rw [hcount j hj'] at this
    simpa [htdef] using this

/-- Mathlib's prime number theorem `π(t) ~ t / log t`, rescaled: `π(cx) log x / x → c`. -/
lemma tendsto_Q {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun x : ℝ => P (c * x) * Real.log x / x) atTop (𝓝 c) := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [P]
  have h1 : Tendsto (fun t : ℝ => P t / (t / Real.log t)) atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).1 Nat.isEquivalent_primeCounting
    filter_upwards [eventually_gt_atTop 1] with t ht
    have := Real.log_pos ht
    have : 0 < t := by linarith
    exact (div_pos this (Real.log_pos ht)).ne'
  have h2 : Tendsto (fun x : ℝ => P (c * x) / ((c * x) / Real.log (c * x))) atTop (𝓝 1) :=
    h1.comp (tendsto_id.const_mul_atTop hc)
  have h3 : Tendsto (fun x : ℝ => Real.log x / Real.log (c * x)) atTop (𝓝 1) := by
    have hl : Tendsto (fun x : ℝ => Real.log c / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have : Tendsto (fun x : ℝ => 1 / (1 + Real.log c / Real.log x)) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hl) (by norm_num)
    rw [show (1 : ℝ) / (1 + 0) = 1 by norm_num] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop (1 / c)] with x hx hx'
    have hcx : 1 < c * x := by
      have := (div_lt_iff₀ hc).1 hx'; linarith
    have hlx := Real.log_pos hx
    have hlcx := Real.log_pos hcx
    rw [Real.log_mul hc.ne' (by linarith)] at hlcx ⊢
    have e : 1 + Real.log c / Real.log x = (Real.log c + Real.log x) / Real.log x := by
      rw [add_div, div_self hlx.ne', add_comm]
    rw [e, one_div_div]
  have := (h2.mul h3).const_mul c
  rw [mul_one, mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop (1 / c)] with x hx hx'
  have hcx : 1 < c * x := by
    have := (div_lt_iff₀ hc).1 hx'; linarith
  have h4 := Real.log_pos hcx
  have h5 := Real.log_pos hx
  have : 0 < x := by linarith
  field_simp

lemma sum_range_cast (K : ℕ) : ∑ j ∈ range K, (j : ℝ) = K * (K - 1) / 2 := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The prime-sum form of the prime number theorem, derived from Mathlib's `π(x) ~ x / log x`. -/
theorem tendsto_S : Tendsto (fun x : ℝ => S x / (x ^ 2 / (2 * Real.log x))) atTop (𝓝 1) := by
  set Q : ℝ → ℝ → ℝ := fun c x => P (c * x) * Real.log x / x with hQ
  set L : ℕ → ℝ → ℝ := fun K x =>
    ∑ j ∈ range K, 2 * ((j : ℝ) / K) * (Q (((j + 1 : ℕ) : ℝ) / K) x - Q ((j : ℝ) / K) x)
  set U : ℕ → ℝ → ℝ := fun K x =>
    ∑ j ∈ range K, 2 * (((j + 1 : ℕ) : ℝ) / K) * (Q (((j + 1 : ℕ) : ℝ) / K) x - Q ((j : ℝ) / K) x)
  have key : ∀ K : ℕ, 1 ≤ K → ∀ᶠ x in atTop,
      L K x ≤ S x / (x ^ 2 / (2 * Real.log x)) ∧ S x / (x ^ 2 / (2 * Real.log x)) ≤ U K x := by
    intro K hK
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hx0 : 0 ≤ x := by linarith
    have hxp : 0 < x := by linarith
    have hl := Real.log_pos hx
    have hm : 0 < 2 * Real.log x / x ^ 2 := by positivity
    have hS : S x / (x ^ 2 / (2 * Real.log x)) = S x * (2 * Real.log x / x ^ 2) := by
      field_simp
    obtain ⟨h1, h2⟩ := S_block hx0 hK
    rw [hS]
    constructor
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h1 hm.le)
      simp only [L, hQ, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      field_simp
    · refine le_trans (mul_le_mul_of_nonneg_right h2 hm.le) (le_of_eq ?_)
      simp only [U, hQ, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      field_simp
  have limL : ∀ K : ℕ, 1 ≤ K → Tendsto (L K) atTop (𝓝 (1 - 1 / K)) := by
    intro K hK
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hv : (∑ j ∈ range K, 2 * ((j : ℝ) / K) * (((j + 1 : ℕ) : ℝ) / K - (j : ℝ) / K))
        = 1 - 1 / K := by
      have : ∀ j ∈ range K, 2 * ((j : ℝ) / K) * (((j + 1 : ℕ) : ℝ) / K - (j : ℝ) / K)
          = (2 / (K : ℝ) ^ 2) * j := by
        intro j _; push_cast; field_simp; ring
      rw [sum_congr rfl this, ← mul_sum, sum_range_cast]; field_simp
    rw [← hv]
    exact tendsto_finsetSum _ fun j _ =>
      tendsto_const_nhds.mul ((tendsto_Q (by positivity)).sub (tendsto_Q (by positivity)))
  have limU : ∀ K : ℕ, 1 ≤ K → Tendsto (U K) atTop (𝓝 (1 + 1 / K)) := by
    intro K hK
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hv : (∑ j ∈ range K, 2 * (((j + 1 : ℕ) : ℝ) / K) * (((j + 1 : ℕ) : ℝ) / K - (j : ℝ) / K))
        = 1 + 1 / K := by
      have : ∀ j ∈ range K, 2 * (((j + 1 : ℕ) : ℝ) / K) * (((j + 1 : ℕ) : ℝ) / K - (j : ℝ) / K)
          = (2 / (K : ℝ) ^ 2) * j + 2 / (K : ℝ) ^ 2 := by
        intro j _; push_cast; field_simp; ring
      rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, sum_range_cast, sum_const, card_range,
        nsmul_eq_mul]
      field_simp; ring
    rw [← hv]
    exact tendsto_finsetSum _ fun j _ =>
      tendsto_const_nhds.mul ((tendsto_Q (by positivity)).sub (tendsto_Q (by positivity)))
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (1 / (1 - a)))
    have hK1 : 1 ≤ K := by
      have : (1 : ℝ) < K := lt_of_le_of_lt (le_max_left _ _) hK
      exact_mod_cast this.le
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
    have ha' : a < 1 - 1 / K := by
      have h1 : 1 / (1 - a) < K := lt_of_le_of_lt (le_max_right _ _) hK
      have h2 : 0 < 1 - a := by linarith
      rw [div_lt_iff₀ h2] at h1
      have : 1 / (K : ℝ) < 1 - a := by rw [div_lt_iff₀ hKpos]; linarith
      linarith
    filter_upwards [(tendsto_order.1 (limL K hK1)).1 a ha', key K hK1] with x h1 h2
    exact lt_of_lt_of_le h1 h2.1
  · obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (1 / (b - 1)))
    have hK1 : 1 ≤ K := by
      have : (1 : ℝ) < K := lt_of_le_of_lt (le_max_left _ _) hK
      exact_mod_cast this.le
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
    have hb' : 1 + 1 / K < b := by
      have h1 : 1 / (b - 1) < K := lt_of_le_of_lt (le_max_right _ _) hK
      have h2 : 0 < b - 1 := by linarith
      rw [div_lt_iff₀ h2] at h1
      have : 1 / (K : ℝ) < b - 1 := by rw [div_lt_iff₀ hKpos]; linarith
      linarith
    filter_upwards [(tendsto_order.1 (limU K hK1)).2 b hb', key K hK1] with x h1 h2
    exact lt_of_le_of_lt h2.2 h1

end PNT

/-- **The prime-sum PNT**, derived from Mathlib's prime number theorem (no extra hypothesis). -/
theorem primeSumPNT : PrimeSumPNT := PNT.tendsto_S

/-- The normalization `N² / (2 log N)`. -/
noncomputable def M (N : ℕ) : ℝ := (N : ℝ) ^ 2 / (2 * Real.log N)

lemma M_pos {N : ℕ} (hN : 2 ≤ N) : 0 < M N := by
  have h1 : (1 : ℝ) < N := by exact_mod_cast hN
  have := Real.log_pos h1
  unfold M; positivity

lemma tendsto_log_nat : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_log_div_rpow_nat {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N : ℕ => Real.log N / (N : ℝ) ^ r) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

lemma tendsto_N_div_M : Tendsto (fun N : ℕ => (N : ℝ) / M N) atTop (𝓝 0) := by
  have h := (tendsto_log_div_rpow_nat (r := 1) one_pos).const_mul 2
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have h1 : (1 : ℝ) < N := by exact_mod_cast hN
  have := Real.log_pos h1
  have : (0 : ℝ) < N := by linarith
  rw [Real.rpow_one, M]
  field_simp

lemma tendsto_inv_M : Tendsto (fun N : ℕ => 1 / M N) atTop (𝓝 0) := by
  have h := tendsto_N_div_M.mul tendsto_one_div_atTop_nhds_zero_nat
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have : (0 : ℝ) < N := by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                           linarith
  have := M_pos hN
  field_simp

lemma err_tendsto :
    Tendsto (fun N : ℕ => ((N : ℝ) + N * (2 * (N : ℝ) ^ (3 / 4 : ℝ))) / M N) atTop (𝓝 0) := by
  have h1 := tendsto_log_div_rpow_nat (r := 1) one_pos
  have h2 := tendsto_log_div_rpow_nat (r := 1 / 4) (by norm_num)
  have h := (h1.const_mul 2).add (h2.const_mul 4)
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hL : 0 < Real.log N := Real.log_pos hN1
  have hN0 : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have e1 : (N : ℝ) = ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have e2 : (N : ℝ) ^ (3 / 4 : ℝ) = ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have ht0 : 0 < (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
  rw [Real.rpow_one, M, e2, ← hLdef]
  generalize (N : ℝ) ^ (1 / 4 : ℝ) = t at e1 ht0 ⊢
  rw [e1]
  field_simp
  ring

/-- `log N / log (N/c) → 1`. -/
lemma tendsto_log_ratio {c : ℕ} (hc : 1 ≤ c) :
    Tendsto (fun N : ℕ => Real.log N / (Real.log N - Real.log c)) atTop (𝓝 1) := by
  have hl := tendsto_log_nat
  have h0 : Tendsto (fun N : ℕ => Real.log c / Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have h3 : Tendsto (fun N : ℕ => (1 - Real.log c / Real.log N)⁻¹) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).inv₀ (by norm_num)
    simpa using this
  refine h3.congr' ?_
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  filter_upwards [eventually_gt_atTop c] with N hN
  have hNc : (c : ℝ) < N := by exact_mod_cast hN
  have hlogN : Real.log c < Real.log N := Real.log_lt_log hc0 hNc
  have hL0 : 0 < Real.log N := lt_of_le_of_lt (Real.log_nonneg (by exact_mod_cast hc)) hlogN
  have : Real.log N - Real.log c ≠ 0 := by linarith
  field_simp

lemma tendsto_S_div_M (hP : PrimeSumPNT) {c : ℕ} (hc : 1 ≤ c) :
    Tendsto (fun N : ℕ => S ((N : ℝ) / c) / M N) atTop (𝓝 (1 / (c : ℝ) ^ 2)) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hx : Tendsto (fun N : ℕ => (N : ℝ) / c) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hc0
  have h1 := hP.comp hx
  have h := h1.mul ((tendsto_log_ratio hc).const_mul (1 / (c : ℝ) ^ 2))
  rw [one_mul, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * c)] with N hN
  have hNc : (2 * c : ℝ) < N := by exact_mod_cast hN
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hx1 : (1 : ℝ) < (N : ℝ) / c := by rw [lt_div_iff₀ hc0]; linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hlx : 0 < Real.log ((N : ℝ) / c) := Real.log_pos hx1
  have hN1 : (1 : ℝ) < N := by linarith
  have hlN : 0 < Real.log N := Real.log_pos hN1
  rw [Real.log_div hN0.ne' hc0.ne'] at hlx
  simp only [Function.comp, M]
  rw [Real.log_div hN0.ne' hc0.ne']
  field_simp

lemma sum_Icc_eq_range {f : ℕ → ℝ} (h0 : f 0 = 0) (n : ℕ) :
    ∑ c ∈ Icc 1 n, f c = ∑ c ∈ range (n + 1), f c := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ _ (n + 1)]

section Main

variable {a : ℕ → ℕ} {w : ℕ → ℝ}

lemma summable_w (H : Hyp a w) : Summable (fun c : ℕ => w c / (c : ℝ) ^ 2) :=
  Summable.of_nonneg_of_le (fun c => by have := H.w0 c; positivity)
    (fun c => div_le_div_of_nonneg_right (H.w1 c) (by positivity))
    (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))

lemma lower_lim (hP : PrimeSumPNT) (H : Hyp a w) {y : ℝ}
    (hy : y < ∑' c : ℕ, w c / (c : ℝ) ^ 2) :
    ∀ᶠ N : ℕ in atTop, y < (∑ n ∈ Icc 1 N, (a n : ℝ)) / M N := by
  set Z := ∑' c : ℕ, w c / (c : ℝ) ^ 2
  have hZ := (summable_w H).hasSum.tendsto_sum_nat
  obtain ⟨C, hC⟩ := eventually_atTop.1
    (hZ.eventually (lt_mem_nhds (show (y + Z) / 2 < Z by linarith)))
  have hLC : (y + Z) / 2 < ∑ c ∈ Icc 1 C, w c / (c : ℝ) ^ 2 := by
    rw [sum_Icc_eq_range (f := fun c => w c / (c : ℝ) ^ 2) (by simp)]
    exact hC (C + 1) (by omega)
  have hg : Tendsto (fun N : ℕ => ∑ c ∈ Icc 1 C,
      (w c * (S ((N : ℝ) / c) / M N) - (w c * S c / M N + (N : ℝ) / M N)))
      atTop (𝓝 (∑ c ∈ Icc 1 C, w c / (c : ℝ) ^ 2)) := by
    apply tendsto_finsetSum
    intro c hc
    rw [mem_Icc] at hc
    have h1 := (tendsto_S_div_M hP hc.1).const_mul (w c)
    have h2 := (tendsto_inv_M.const_mul (w c * S c)).add tendsto_N_div_M
    have := h1.sub h2
    simp only [mul_zero, add_zero, sub_zero, mul_one_div] at this
    exact this
  filter_upwards [hg.eventually (lt_mem_nhds (show y < ∑ c ∈ Icc 1 C, w c / (c : ℝ) ^ 2 by
    linarith)), eventually_ge_atTop 2] with N hN hN2
  have hM := M_pos hN2
  have hM' := hM.ne'
  have hlow := lower_comb H C N
  calc y < _ := hN
    _ = (∑ c ∈ Icc 1 C, (w c * (S ((N : ℝ) / c) - S c) - N)) / M N := by
        rw [sum_div]; apply sum_congr rfl; intro c _; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right hlow hM.le

lemma upper_lim (hP : PrimeSumPNT) (H : Hyp a w) {b : ℝ}
    (hb : ∑' c : ℕ, w c / (c : ℝ) ^ 2 < b) :
    ∀ᶠ N : ℕ in atTop, (∑ n ∈ Icc 1 N, (a n : ℝ)) / M N < b := by
  set Z := ∑' c : ℕ, w c / (c : ℝ) ^ 2 with hZdef
  have hZ0 : 0 ≤ Z := tsum_nonneg (fun c => by have := H.w0 c; positivity)
  set ε := b - Z with hε
  have hε0 : 0 < ε := by linarith
  set δ := min 1 (ε / (12 * Z + 12)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (12 * Z + 12) := min_le_right _ _
  obtain ⟨C, hC⟩ := exists_nat_gt (32 / ε)
  have hCpos : (0 : ℝ) < C := lt_trans (by positivity) hC
  have hC1 : 1 ≤ C := by
    have : 0 < C := by exact_mod_cast hCpos
    omega
  have hCε : 8 / ((C : ℝ) + 1) ≤ ε / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := (div_lt_iff₀ hε0).1 hC
    nlinarith
  obtain ⟨X, hX⟩ := eventually_atTop.1
    (hP.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + δ by linarith)))
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [err_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)),
    hsqrt.eventually (eventually_ge_atTop (max X 2)),
    (tendsto_log_ratio hC1).eventually (gt_mem_nhds (show (1 : ℝ) < 1 + δ by linarith)),
    eventually_gt_atTop (max 2 C)] with N hErr hSq hRat hNC
  have hN2 : 2 ≤ N := by omega
  have hNC' : C < N := by omega
  have hM := M_pos hN2
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hlN : 0 < Real.log N := Real.log_pos hN1
  set K := Nat.sqrt N
  -- pointwise bound on `S(N/c)`
  have hpt : ∀ c ∈ Icc 1 K, S ((N : ℝ) / c) ≤
      (1 + δ) * (((N : ℝ) / c) ^ 2 / (2 * Real.log ((N : ℝ) / c))) ∧
      Real.log N / 2 ≤ Real.log ((N : ℝ) / c) := by
    intro c hc
    rw [mem_Icc] at hc
    have hc0 : (0 : ℝ) < c := by exact_mod_cast hc.1
    have hcK : (c : ℝ) ≤ Real.sqrt N :=
      le_trans (by exact_mod_cast hc.2) Real.nat_sqrt_le_real_sqrt
    have hsq0 : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
    have hxs : Real.sqrt N ≤ (N : ℝ) / c := by
      rw [← Real.div_sqrt (x := (N : ℝ))]
      exact div_le_div_of_nonneg_left hN0.le hc0 hcK
    have hxX : X ≤ (N : ℝ) / c := le_trans (le_trans (le_max_left _ _) hSq) hxs
    have hx2 : 2 ≤ (N : ℝ) / c := le_trans (le_trans (le_max_right _ _) hSq) hxs
    have hlx : 0 < Real.log ((N : ℝ) / c) := Real.log_pos (by linarith)
    have hD : 0 < ((N : ℝ) / c) ^ 2 / (2 * Real.log ((N : ℝ) / c)) := by positivity
    refine ⟨?_, ?_⟩
    · have := hX _ hxX
      rw [div_lt_iff₀ hD] at this
      exact this.le
    · rw [← Real.log_sqrt hN0.le]
      exact Real.log_le_log hsq0 hxs
  -- split at `C`
  have hsplit := sum_filter_add_sum_filter_not (Icc 1 K) (fun c => c ≤ C)
    (f := fun c => w c * S ((N : ℝ) / c))
  have hpart1 : ∑ c ∈ (Icc 1 K).filter (fun c => c ≤ C), w c * S ((N : ℝ) / c) ≤
      (1 + δ) ^ 2 * M N * Z := by
    calc ∑ c ∈ (Icc 1 K).filter (fun c => c ≤ C), w c * S ((N : ℝ) / c)
        ≤ ∑ c ∈ (Icc 1 K).filter (fun c => c ≤ C), (1 + δ) ^ 2 * M N * (w c / (c : ℝ) ^ 2) := by
          apply sum_le_sum
          intro c hc
          rw [mem_filter] at hc
          obtain ⟨hS, _⟩ := hpt c hc.1
          rw [mem_Icc] at hc
          have hc0 : (0 : ℝ) < c := by exact_mod_cast hc.1.1
          have hcC : Real.log c ≤ Real.log C :=
            Real.log_le_log hc0 (by exact_mod_cast hc.2)
          have hCN : Real.log C < Real.log N :=
            Real.log_lt_log (by exact_mod_cast hC1) (by exact_mod_cast hNC')
          have hden : 0 < Real.log N - Real.log C := by linarith
          have hlog : Real.log N - Real.log C ≤ Real.log ((N : ℝ) / c) := by
            rw [Real.log_div hN0.ne' hc0.ne']; linarith
          have hD : ((N : ℝ) / c) ^ 2 / (2 * Real.log ((N : ℝ) / c)) ≤
              ((N : ℝ) / c) ^ 2 / (2 * (Real.log N - Real.log C)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          have hR : Real.log N / (Real.log N - Real.log C) ≤ 1 + δ := hRat.le
          have e : ((N : ℝ) / c) ^ 2 / (2 * (Real.log N - Real.log C)) =
              M N / (c : ℝ) ^ 2 * (Real.log N / (Real.log N - Real.log C)) := by
            unfold M; field_simp
          have hw := H.w0 c
          have hMc : 0 ≤ M N / (c : ℝ) ^ 2 := by positivity
          calc w c * S ((N : ℝ) / c)
              ≤ w c * ((1 + δ) * (M N / (c : ℝ) ^ 2 * (1 + δ))) := by
                gcongr
                calc S ((N : ℝ) / c) ≤ _ := hS
                  _ ≤ (1 + δ) * (((N : ℝ) / c) ^ 2 / (2 * (Real.log N - Real.log C))) := by
                      gcongr
                  _ ≤ _ := by rw [e]; gcongr
            _ = _ := by ring
      _ = (1 + δ) ^ 2 * M N * ∑ c ∈ (Icc 1 K).filter (fun c => c ≤ C), w c / (c : ℝ) ^ 2 := by
          rw [mul_sum]
      _ ≤ (1 + δ) ^ 2 * M N * Z := by
          gcongr
          exact (summable_w H).sum_le_tsum _ (fun c _ => by have := H.w0 c; positivity)
  have hpart2 : ∑ c ∈ (Icc 1 K).filter (fun c => ¬ c ≤ C), w c * S ((N : ℝ) / c) ≤
      2 * (1 + δ) * M N * (2 / ((C : ℝ) + 1)) := by
    calc ∑ c ∈ (Icc 1 K).filter (fun c => ¬ c ≤ C), w c * S ((N : ℝ) / c)
        ≤ ∑ c ∈ (Icc 1 K).filter (fun c => ¬ c ≤ C), 2 * (1 + δ) * M N * ((c : ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum
          intro c hc
          rw [mem_filter] at hc
          obtain ⟨hS, hlog⟩ := hpt c hc.1
          rw [mem_Icc] at hc
          have hc0 : (0 : ℝ) < c := by exact_mod_cast hc.1.1
          have hD : ((N : ℝ) / c) ^ 2 / (2 * Real.log ((N : ℝ) / c)) ≤
              ((N : ℝ) / c) ^ 2 / (2 * (Real.log N / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          have e : ((N : ℝ) / c) ^ 2 / (2 * (Real.log N / 2)) = 2 * M N * ((c : ℝ) ^ 2)⁻¹ := by
            unfold M; field_simp
          have hS0 := S_nonneg ((N : ℝ) / c)
          calc w c * S ((N : ℝ) / c) ≤ 1 * S ((N : ℝ) / c) := mul_le_mul_of_nonneg_right (H.w1 c) hS0
            _ ≤ (1 + δ) * (2 * M N * ((c : ℝ) ^ 2)⁻¹) := by
                rw [one_mul, ← e]; calc _ ≤ _ := hS
                  _ ≤ _ := by gcongr
            _ = _ := by ring
      _ = 2 * (1 + δ) * M N * ∑ c ∈ (Icc 1 K).filter (fun c => ¬ c ≤ C), ((c : ℝ) ^ 2)⁻¹ := by
          rw [mul_sum]
      _ ≤ 2 * (1 + δ) * M N * ∑ c ∈ Ioo C (K + 1), ((c : ℝ) ^ 2)⁻¹ := by
          gcongr
          intro c hc
          rw [mem_filter, mem_Icc] at hc
          rw [mem_Ioo]; omega
      _ ≤ 2 * (1 + δ) * M N * (2 / ((C : ℝ) + 1)) := by
          gcongr
          exact sum_Ioo_inv_sq_le C (K + 1)
  have hup := upper_comb H N
  have hmain : (∑ n ∈ Icc 1 N, (a n : ℝ)) / M N ≤
      (1 + δ) ^ 2 * Z + 2 * (1 + δ) * (2 / ((C : ℝ) + 1)) +
        ((N : ℝ) + N * (2 * (N : ℝ) ^ (3 / 4 : ℝ))) / M N := by
    rw [div_le_iff₀ hM]
    have : ((N : ℝ) + N * (2 * (N : ℝ) ^ (3 / 4 : ℝ))) / M N * M N =
        (N : ℝ) + N * (2 * (N : ℝ) ^ (3 / 4 : ℝ)) := div_mul_cancel₀ _ hM.ne'
    nlinarith
  have hb1 : (1 + δ) ^ 2 * Z ≤ Z + ε / 4 := by
    have h3 : 3 * δ * Z ≤ ε / 4 := by
      calc 3 * δ * Z ≤ 3 * (ε / (12 * Z + 12)) * Z := by gcongr
        _ ≤ ε / 4 := by
            rw [show 3 * (ε / (12 * Z + 12)) * Z = ε * (3 * Z) / (12 * Z + 12) by ring,
              div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    nlinarith
  have hb2 : 2 * (1 + δ) * (2 / ((C : ℝ) + 1)) ≤ ε / 4 := by
    calc 2 * (1 + δ) * (2 / ((C : ℝ) + 1)) ≤ 2 * 2 * (2 / ((C : ℝ) + 1)) := by gcongr; linarith
      _ = 8 / ((C : ℝ) + 1) := by ring
      _ ≤ ε / 4 := hCε
  linarith

/-- The generic theorem. -/
theorem tendsto_avg (hP : PrimeSumPNT) (H : Hyp a w) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (a n : ℝ)) / ((N : ℝ) ^ 2 / (2 * Real.log N))) atTop
      (𝓝 (∑' c : ℕ, w c / (c : ℝ) ^ 2)) :=
  tendsto_order.2 ⟨fun _ hy => lower_lim hP H hy, fun _ hb => upper_lim hP H hb⟩

end Main

/-! ### The two conjectures -/

lemma hyp_a1 : Hyp a1 (fun _ => 1) where
  w0 _ := zero_le_one
  w1 _ := le_rfl
  hA n hn _ := by
    rw [a1_isA hn]
    have : (0 : ℝ) ≤ dlow n := by positivity
    constructor <;> linarith
  hB n hn h := a1_not_isA hn h

lemma hyp_a2 : Hyp a2 (fun c => 1 / (c : ℝ)) where
  w0 c := by positivity
  w1 c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · simp [h]
    · exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)
  hA n hn _ := by
    obtain ⟨h1, h2⟩ := a2_bounds hn
    have hde := (dlow_mul_div hn).1
    have hd : (0 : ℝ) < dlow n := by exact_mod_cast dlow_pos hn
    have e : (n : ℝ) / (dlow n : ℝ) ^ 2 = 1 / (dlow n : ℝ) * ((n / dlow n : ℕ) : ℝ) := by
      have : (n : ℝ) = (dlow n : ℝ) * ((n / dlow n : ℕ) : ℝ) := by exact_mod_cast hde.symm
      rw [this]; field_simp
    rw [e] at h1 h2
    constructor <;> linarith
  hB n hn h := a2_not_isA hn h

/-- **A056737** (Tooth's conjecture, with `k = ζ(2)`):
`Σ_{n ≤ N} a(n) ~ (π²/6) · N² / (2 log N)`, i.e. `a(n)` has average order `ζ(2) n / log n`. -/
theorem a056737_average :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (a1 n : ℝ)) / ((N : ℝ) ^ 2 / (2 * Real.log N))) atTop
      (𝓝 (Real.pi ^ 2 / 6)) := by
  have h := tendsto_avg primeSumPNT hyp_a1
  rwa [hasSum_zeta_two.tsum_eq] at h

/-- **A382485** (Tooth's conjecture, with `k = ζ(3)`):
`Σ_{n ≤ N} a(n) ~ ζ(3) · N² / (2 log N)`, with `ζ(3) = Σ 1/c³`. -/
theorem a382485_average :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (a2 n : ℝ)) / ((N : ℝ) ^ 2 / (2 * Real.log N))) atTop
      (𝓝 (∑' c : ℕ, 1 / (c : ℝ) ^ 3)) := by
  have h := tendsto_avg primeSumPNT hyp_a2
  have e : (fun c : ℕ => 1 / (c : ℝ) / (c : ℝ) ^ 2) = fun c : ℕ => 1 / (c : ℝ) ^ 3 := by
    ext c; rw [div_div]; ring
  rwa [e] at h

/-- The constant in `a382485_average` is `ζ(3)`. -/
lemma tsum_eq_zeta_three : ((∑' c : ℕ, 1 / (c : ℝ) ^ 3 : ℝ) : ℂ) = riemannZeta 3 := by
  rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, zeta_nat_eq_tsum_of_gt_one (by norm_num),
    Complex.ofReal_tsum]
  push_cast
  rfl

/-- Data check (via `a1_eq`): `a(1..16)` of A056737. -/
example : (List.range 16).map (fun k => (k + 1) / dlow (k + 1) - dlow (k + 1)) =
    [0, 1, 2, 0, 4, 1, 6, 2, 0, 3, 10, 1, 12, 5, 2, 0] := by decide +kernel

end A056737
