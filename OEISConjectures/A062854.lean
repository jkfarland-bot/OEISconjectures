import OEISConjectures.Primes

/-!
# OEIS A062854: `a(n) > n / log n` for `n > 2`

A062854 is the sequence of first differences of A027424 (the number of distinct products `ab` with
`1 ≤ a, b ≤ n`), i.e. the number of new products in the `n × n` multiplication table. The entry
records the conjecture (T. Ordowski, 2017)

> `a(n) > n / log(n)` for `n > 2`.

**Theorem** (`A062854.a_gt`). Assuming Dusart's lower bound for `π(x)`, the conjecture holds.

*Proof.* (1) For a prime `p` with `√n < p ≤ n` and `j = ⌊n/p⌋`, the product `n · j p` is new: if
`n j p = a b` with `a, b ≤ n - 1`, then `p ∣ a` (say), `a = p a'` with `a' ≤ j`, and `b = jn/a' ≥ n`.
The numbers `j p` are distinct for distinct such `p`. Hence `a(n) ≥ π(n) - π(⌊√n⌋)`.
(2) For `n ≥ 3·10⁶`, Dusart's bound `π(n) ≥ (n/log n)(1 + 1/log n)` and `π(⌊√n⌋) ≤ √n < n/log² n`
(from `log n ≤ 12 n^{1/12}`) give `π(n) - π(⌊√n⌋) > n/log n`.
(3) For `223 ≤ n < 3·10⁶` the inequality `π(n) - π(⌊√n⌋) > n/log n` is checked by a verified loop,
and for `3 ≤ n < 223` the new products are counted directly; `log n` is bounded below by
`(j/32) log 2` where `2^j ≤ n^32`.

Trust base: standard axioms, two `native_decide` checks (`small_ok`, `mid_ok`), hypothesis
`DusartPiLower`. (The project proof used Rosser–Schoenfeld bounds and a shorter check.)

Source: project notes `growing_waves/dive/DIVE_NOTES.md`, result R6 (17 Dec 2026).
-/

namespace A062854

open OEIS Finset

local notation "π" => Nat.primeCounting

/-- The distinct products in the `n × n` multiplication table. -/
def table (n : ℕ) : Finset ℕ := (Icc 1 n ×ˢ Icc 1 n).image (fun q => q.1 * q.2)

/-- A027424. -/
def b (n : ℕ) : ℕ := (table n).card

/-- A062854: first differences of A027424. -/
def a (n : ℕ) : ℕ := b n - b (n - 1)

lemma mem_table {n x : ℕ} : x ∈ table n ↔ ∃ u v, 1 ≤ u ∧ u ≤ n ∧ 1 ≤ v ∧ v ≤ n ∧ u * v = x := by
  simp only [table, mem_image, mem_product, mem_Icc, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨⟨h1, h2⟩, h3, h4⟩, h⟩; exact ⟨u, v, h1, h2, h3, h4, h⟩
  · rintro ⟨u, v, h1, h2, h3, h4, h⟩; exact ⟨u, v, ⟨⟨h1, h2⟩, h3, h4⟩, h⟩

lemma table_mono (n : ℕ) : table (n - 1) ⊆ table n := by
  intro x hx
  obtain ⟨u, v, h1, h2, h3, h4, h⟩ := mem_table.1 hx
  exact mem_table.2 ⟨u, v, h1, by omega, h3, by omega, h⟩

lemma a_eq_card (n : ℕ) : a n = (table n \ table (n - 1)).card := by
  rw [a, b, b, card_sdiff_of_subset (table_mono n)]

/-- Any set of `i ≤ n` with `n i` not in the `(n-1)`-table bounds `a n` from below. -/
lemma card_le_a {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    (hS : ∀ i ∈ S, 1 ≤ i ∧ i ≤ n ∧ n * i ∉ table (n - 1)) : S.card ≤ a n := by
  rw [a_eq_card]
  refine card_le_card_of_injOn (fun i => n * i) (fun i hi => ?_) ?_
  · obtain ⟨h1, h2, h3⟩ := hS i hi
    exact mem_sdiff.2 ⟨mem_table.2 ⟨n, i, hn, le_rfl, h1, h2, rfl⟩, h3⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h

/-! ## Step 1: the large primes give new products -/

/-- For a prime `p` with `p² > n` and `p ≤ n`, the product `n · (n/p) p` is new. -/
lemma new_of_prime {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) (hsq : n < p * p) :
    n * (n / p * p) ∉ table (n - 1) := by
  intro h
  obtain ⟨u, v, h1, h2, h3, h4, huv⟩ := mem_table.1 h
  set j := n / p with hj
  have hp0 := hp.pos
  have hj1 : 1 ≤ j := Nat.div_pos hpn hp0
  have hdvd : p ∣ u * v := ⟨n * j, by rw [huv]; ring⟩
  -- WLOG-free: treat both cases
  have key : ∀ u v : ℕ, 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → u * v = n * (j * p) → p ∣ u →
      False := by
    intro u v h1 h2 h3 h4 huv hpu
    obtain ⟨u', rfl⟩ := hpu
    have hu' : u' ≤ j := by
      rw [hj]; apply (Nat.le_div_iff_mul_le hp0).2
      calc u' * p = p * u' := mul_comm _ _
        _ ≤ n - 1 := h2
        _ ≤ n := Nat.sub_le n 1
    have hu'0 : 1 ≤ u' := by
      rcases Nat.eq_zero_or_pos u' with h | h
      · subst h; simp at h1
      · exact h
    have e : u' * v = n * j := by
      have : p * (u' * v) = p * (n * j) := by rw [← mul_assoc, huv]; try ring
      exact Nat.eq_of_mul_eq_mul_left hp0 this
    have h5 : u' * n ≤ j * n := Nat.mul_le_mul_right n hu'
    have h6 : u' * v < u' * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h7 : n * j = j * n := Nat.mul_comm n j
    linarith
  have huv' : u * v = n * (j * p) := by rw [huv]; try ring
  rcases (Nat.Prime.dvd_mul hp).1 hdvd with hpu | hpv
  · exact key u v h1 h2 h3 h4 huv' hpu
  · exact key v u h3 h4 h1 h2 (by rw [mul_comm]; exact huv') hpv

/-- The primes in `(√n, n]`. -/
def bigPrimes (n : ℕ) : Finset ℕ := (Icc 1 n).filter (fun p => p.Prime ∧ n < p * p)

lemma mem_bigPrimes {n p : ℕ} : p ∈ bigPrimes n ↔ (1 ≤ p ∧ p ≤ n) ∧ p.Prime ∧ n < p * p := by
  unfold bigPrimes; rw [mem_filter, mem_Icc]

lemma card_bigPrimes_le {n : ℕ} (hn : 1 ≤ n) : (bigPrimes n).card ≤ a n := by
  rw [a_eq_card]
  refine card_le_card_of_injOn (fun p => n * (n / p * p)) (fun p hp => ?_) ?_
  · obtain ⟨⟨_, hpn⟩, hpp, hsq⟩ := mem_bigPrimes.1 hp
    refine mem_sdiff.2 ⟨mem_table.2 ⟨n, n / p * p, hn, le_rfl, ?_, Nat.div_mul_le_self n p, rfl⟩,
      new_of_prime hpp hpn hsq⟩
    exact Nat.mul_pos (Nat.div_pos hpn hpp.pos) hpp.pos
  · intro p hp q hq h
    obtain ⟨⟨_, hpn⟩, hpp, hpsq⟩ := mem_bigPrimes.1 (mem_coe.1 hp)
    obtain ⟨⟨_, hqn⟩, hqp, hqsq⟩ := mem_bigPrimes.1 (mem_coe.1 hq)
    have h' : n / p * p = n / q * q := Nat.eq_of_mul_eq_mul_left (by omega) h
    by_contra hne
    -- `p ∣ (n/q) q` and `p ≠ q`, so `p ∣ n/q`, so `n ≥ p q > n`
    have hpd : p ∣ n / q * q := ⟨n / p, by rw [← h']; ring⟩
    have hpq : ¬ p ∣ q := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpp hqp).1 hd)
    have hpd' : p ∣ n / q := (Nat.Prime.dvd_mul hpp).1 hpd |>.resolve_right hpq
    have hle : p ≤ n / q := Nat.le_of_dvd (Nat.div_pos hqn hqp.pos) hpd'
    have : p * q ≤ n := by
      have := Nat.div_mul_le_self n q
      nlinarith
    rcases Nat.lt_or_ge p q with hl | hl
    · nlinarith
    · nlinarith

/-- `|bigPrimes n| = π(n) - π(⌊√n⌋)`. -/
lemma card_bigPrimes (n : ℕ) : (bigPrimes n).card = π n - π (Nat.sqrt n) := by
  have hsplit : (Icc 1 n).filter Nat.Prime =
      bigPrimes n ∪ (Icc 1 (Nat.sqrt n)).filter Nat.Prime := by
    ext p
    rw [mem_union, mem_bigPrimes, mem_filter, mem_Icc, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h : n < p * p
      · left; exact ⟨⟨h1, h2⟩, hp, h⟩
      · right; exact ⟨⟨h1, Nat.le_sqrt.2 (by omega)⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp, -⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2⟩, hp⟩
      · exact ⟨⟨h1, h2.trans (Nat.sqrt_le_self n)⟩, hp⟩
  have hdisj : Disjoint (bigPrimes n) ((Icc 1 (Nat.sqrt n)).filter Nat.Prime) := by
    rw [disjoint_left]
    intro p hp hq
    rw [mem_bigPrimes] at hp
    rw [mem_filter, mem_Icc] at hq
    have := Nat.le_sqrt.1 hq.1.2
    omega
  have hpi : ∀ m, π m = ((Icc 1 m).filter Nat.Prime).card := by
    intro m
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨h1, hp⟩; exact ⟨⟨hp.pos, by omega⟩, hp⟩
    · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, hp⟩
  rw [hpi, hpi, hsplit, card_union_of_disjoint hdisj]
  omega

/-- **Step 1.** `a(n) ≥ π(n) - π(⌊√n⌋)`. -/
theorem pi_sub_le_a {n : ℕ} (hn : 1 ≤ n) : π n - π (Nat.sqrt n) ≤ a n := by
  rw [← card_bigPrimes]; exact card_bigPrimes_le hn

/-! ## Logarithm lower bounds from powers of two -/

/-- If `2^j ≤ n^k` then `log n ≥ (j/k) · 0.6931471803`. -/
lemma log_ge_of_pow {n j k : ℕ} (hk : 0 < k) (h : 2 ^ j ≤ n ^ k) :
    (j : ℝ) * 0.6931471803 ≤ k * Real.log n := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; rw [zero_pow (by omega)] at h; have := Nat.one_le_two_pow (n := j); omega
    · exact h0
  have h' : ((2 : ℝ) ^ j) ≤ (n : ℝ) ^ k := by exact_mod_cast h
  have := Real.log_le_log (by positivity) h'
  rw [Real.log_pow, Real.log_pow] at this
  have := Real.log_two_gt_d9
  nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]

/-- The certified test: with `j = log₂(n^32)`, `c · j · 0.6931471803 > 32 n` implies `c > n / log n`. -/
def logTest (n c : ℕ) : Bool := decide (n * 32 * 10000000000 < c * (n ^ 32).log2 * 6931471803)

lemma of_logTest {n c : ℕ} (hn : 2 ≤ n) (h : logTest n c = true) : (n : ℝ) / Real.log n < c := by
  simp only [logTest, decide_eq_true_eq] at h
  set j := (n ^ 32).log2
  have hpow : 2 ^ j ≤ n ^ 32 := Nat.log2_self_le (by positivity)
  have hl := log_ge_of_pow (by norm_num) hpow
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have h' : (n : ℝ) * 32 * 10000000000 < c * j * 6931471803 := by exact_mod_cast h
  rw [div_lt_iff₀ hL]
  push_cast at hl
  nlinarith

/-! ## Step 3: the finite range -/

/-- Is `x` in the `m × m` table? (decidable search) -/
def inTab (m x : ℕ) : Bool :=
  (List.range (m + 1)).any fun u => decide (1 ≤ u) && decide (u ∣ x) && decide (1 ≤ x / u) &&
    decide (x / u ≤ m)

lemma inTab_of_mem {m x : ℕ} (h : x ∈ table m) : inTab m x = true := by
  obtain ⟨u, v, h1, h2, h3, h4, rfl⟩ := mem_table.1 h
  simp only [inTab, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨u, by omega, ⟨⟨⟨h1, Dvd.intro v rfl⟩, by rw [Nat.mul_div_cancel_left _ (by omega)]; exact h3⟩,
    by rw [Nat.mul_div_cancel_left _ (by omega)]; exact h4⟩⟩

/-- The number of `i ≤ n` with `n i` new (computable lower bound for `a n`). -/
def newCount (n : ℕ) : ℕ := ((List.range (n + 1)).filter fun i => decide (1 ≤ i) && !inTab (n - 1) (n * i)).length

lemma newCount_le_a {n : ℕ} (hn : 1 ≤ n) : newCount n ≤ a n := by
  let S : Finset ℕ := (Icc 1 n).filter fun i => inTab (n - 1) (n * i) = false
  have hS : newCount n = S.card := by
    rw [newCount, ← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    congr 1
    ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', mem_filter, mem_Icc, S]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, by omega⟩, h3⟩
    · rintro ⟨⟨h2, h1⟩, h3⟩; exact ⟨by omega, h2, h3⟩
  rw [hS]
  apply card_le_a hn
  intro i hi
  simp only [mem_filter, mem_Icc, S] at hi
  refine ⟨hi.1.1, hi.1.2, fun hm => ?_⟩
  have := inTab_of_mem hm
  rw [hi.2] at this
  exact Bool.false_ne_true this

/-- Small range: `3 ≤ n < 223`, by counting new products. -/
def smallCheck : Bool :=
  (List.range 223).all fun n => decide (n < 3) || logTest n (newCount n)

set_option trustEvalAsAxioms true in
theorem small_ok : smallCheck = true := by native_decide

/-- Loop over `n` carrying `pn = π n` and `ps = π ⌊√n⌋`, testing `π n - π ⌊√n⌋ > n / log n`. -/
def midLoop : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | f + 1, n, pn, ps =>
    logTest n (pn - ps) &&
      midLoop f (n + 1) (pn + (if isPr (n + 1) then 1 else 0))
        (if (Nat.sqrt n + 1) ^ 2 ≤ n + 1 then ps + (if isPr (Nat.sqrt n + 1) then 1 else 0) else ps)

lemma sqrt_succ (n : ℕ) :
    Nat.sqrt (n + 1) = if (Nat.sqrt n + 1) ^ 2 ≤ n + 1 then Nat.sqrt n + 1 else Nat.sqrt n := by
  have h1 := Nat.sqrt_le' n
  have h2 : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
  split_ifs with h
  · apply le_antisymm
    · apply Nat.le_of_lt_succ; rw [Nat.sqrt_lt']; nlinarith
    · exact Nat.le_sqrt'.2 h
  · apply le_antisymm
    · apply Nat.le_of_lt_succ; rw [Nat.sqrt_lt']; simpa using not_le.1 h
    · exact Nat.le_sqrt'.2 (by omega)

lemma pc_succ' (x : ℕ) : π (x + 1) = π x + if isPr (x + 1) then 1 else 0 := by
  show Nat.count Nat.Prime (x + 1 + 1) = Nat.count Nat.Prime (x + 1) + _
  rw [Nat.count_succ]
  by_cases h : (x + 1).Prime
  · rw [if_pos h, if_pos (isPr_iff.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (isPr_iff.1 h'))]

lemma midLoop_sound : ∀ (f n : ℕ), midLoop f n (π n) (π (Nat.sqrt n)) = true →
    ∀ m, n ≤ m → m < n + f → logTest m (π m - π (Nat.sqrt m)) = true
  | 0, _, _, m, h1, h2 => by omega
  | f + 1, n, h, m, h1, h2 => by
    simp only [midLoop, Bool.and_eq_true] at h
    obtain ⟨h0, hrest⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h0
    · have e1 : π n + (if isPr (n + 1) then 1 else 0) = π (n + 1) := (pc_succ' n).symm
      have e2 : (if (Nat.sqrt n + 1) ^ 2 ≤ n + 1 then
          π (Nat.sqrt n) + (if isPr (Nat.sqrt n + 1) then 1 else 0) else π (Nat.sqrt n)) =
          π (Nat.sqrt (n + 1)) := by
        rw [sqrt_succ]
        by_cases h : (Nat.sqrt n + 1) ^ 2 ≤ n + 1
        · rw [if_pos h, if_pos h]; exact (pc_succ' _).symm
        · rw [if_neg h, if_neg h]
      rw [e1, e2] at hrest
      exact midLoop_sound f (n + 1) hrest m (by omega) (by omega)

/-- Middle range: `223 ≤ n < 3·10⁶`. -/
def midCheck : Bool := midLoop (3000000 - 223) 223 (π 223) (π (Nat.sqrt 223))

set_option trustEvalAsAxioms true in
theorem mid_ok : midCheck = true := by native_decide

/-! ## Step 2: large `n` -/

theorem large (hL : DusartPiLower) {n : ℕ} (hn : 3000000 ≤ n) :
    (n : ℝ) / Real.log n < π n - π (Nat.sqrt n) := by
  have hπ := hL n (by omega)
  have hnR : (3000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set L := Real.log n with hLdef
  have hL0 : 0 < L := Real.log_pos (by linarith)
  -- `π(⌊√n⌋) ≤ √n`
  have hps : (π (Nat.sqrt n) : ℝ) ≤ Real.sqrt n := by
    have h1 : π (Nat.sqrt n) ≤ Nat.sqrt n := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      calc ((range (Nat.sqrt n + 1)).filter Nat.Prime).card
          ≤ ((range (Nat.sqrt n + 1)).erase 0).card := by
            apply card_le_card; intro p hp
            simp only [mem_filter] at hp
            exact mem_erase.2 ⟨hp.2.ne_zero, hp.1⟩
        _ = Nat.sqrt n := by rw [card_erase_of_mem (by simp), card_range]; rfl
    have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
    exact_mod_cast (Nat.cast_le.2 h1).trans h2
  -- `L < n^{1/4}`, so `L² < √n`
  have hLr : L ≤ (n : ℝ) ^ ((1 : ℝ) / 12) / (1 / 12) := Real.log_le_rpow_div hn0.le (by norm_num)
  have h6 : (12 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 6) := by
    have : ((12 : ℝ) ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) = 12 := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [← this]
    apply Real.rpow_lt_rpow (by positivity) _ (by norm_num)
    norm_num; linarith
  have hq : L < (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have e : (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) ^ ((1 : ℝ) / 12) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_add hn0]; norm_num
    rw [e]
    have hp : 0 < (n : ℝ) ^ ((1 : ℝ) / 12) := by positivity
    nlinarith
  have hsq : L ^ 2 < Real.sqrt n := by
    have e : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    rw [← e]
    exact pow_lt_pow_left₀ hq hL0.le (by norm_num)
  -- combine
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hmain : Real.sqrt n < (n : ℝ) / L ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
    nlinarith
  have e : (n : ℝ) / L * (1 + 1 / L) = n / L + n / L ^ 2 := by field_simp; try ring
  linarith

/-- **A062854 conjecture.** Assuming Dusart's lower bound for `π`, `a(n) > n / log n` for `n > 2`. -/
theorem a_gt (hL : DusartPiLower) {n : ℕ} (hn : 3 ≤ n) : (n : ℝ) / Real.log n < a n := by
  rcases Nat.lt_or_ge n 223 with h1 | h1
  · have := List.all_eq_true.1 small_ok n (List.mem_range.2 h1)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · omega
    · exact lt_of_lt_of_le (of_logTest (by omega) h) (by exact_mod_cast newCount_le_a (by omega))
  have hle : ((π n - π (Nat.sqrt n) : ℕ) : ℝ) ≤ a n := by exact_mod_cast pi_sub_le_a (by omega)
  rcases Nat.lt_or_ge n 3000000 with h2 | h2
  · have := midLoop_sound _ _ mid_ok n h1 (by omega)
    exact lt_of_lt_of_le (of_logTest (by omega) this) hle
  · have := large hL h2
    rw [Nat.cast_sub (Nat.monotone_primeCounting (Nat.sqrt_le_self n))] at hle
    linarith

end A062854
