import OEISConjectures.Primes

/-!
# OEIS A127925: Ordowski's characterization of the midpoint-convex primes

A127925 lists the primes `p = prime(j)` with `2p < prime(j-i) + prime(j+i)` for `i = 1, …, j-1`
(McNew's "midpoint convex primes"; the data begin at `3`). T. Ordowski (2026) stated

* (E) these are exactly the `k > 1` with `2π(k) > π(k-m) + π(k+m)` for every `0 < m < k`;
* (C) *Conjecture:* they are exactly the `k > 1` for which `2π(k) = π(k-m) + π(k+m)` has no
  solution `0 < m < k`.

**Theorems** (`ordowski_E`, `ordowski_C`). Assuming Dusart's explicit bounds for `π(x)`, both (E)
and (C) hold for every `k > 1`.

*Proof.* Let `f(m) = π(k+m) + π(k-m) - 2π(k)`. It moves by at most `1` per step. The key analytic
input is `π(2x) < 2π(x)` for `x ≥ 599` (from Dusart's bounds), plus a finite check below `599`, which
gives `f(k-1) = π(2k-1) - 2π(k) ≤ 0` (and `< 0` for primes `k ≥ 3`).

* Composite `k`: `f(1) ≥ 0`, so `k` fails (E); and `f(1) ≥ 0 ≥ f(k-1)` gives a zero, so `k` fails (C).
* Prime `k ≥ 3`: `f(1) = -1`, so `f` has no zero iff `f < 0` throughout: (C) and (E) agree.
* For prime `k = p_j`, an index failure `2p_j ≥ p_{j-i} + p_{j+i}` gives `f(p_j - p_{j-i}) ≥ 0`;
  conversely `f(m) ≥ 0` gives an index failure with `i = j - π(k-m)` (the case `π(k-m) = 0` is
  `m = k - 1`, excluded by `f(k-1) < 0`).

Trust base: standard axioms, one `native_decide` (`small_ok`, the range `k < 599`), hypotheses
`DusartPiLower`, `DusartPiUpper`.

Source: project notes `sticks_run/novel/round2_proofs/THREE_PROOFS_v2.md`, section 1 (12 Dec 2026).
-/

namespace A127925

open OEIS

local notation "π" => Nat.primeCounting

/-- P. Dusart, arXiv:1002.0442 (2010), Theorem 6.9, (6.5), lower half:
`π(x) ≥ (x / log x)(1 + 1/log x)` for `x ≥ 599`. -/
def DusartPiLower : Prop :=
  ∀ x : ℕ, 599 ≤ x → (x : ℝ) / Real.log x * (1 + 1 / Real.log x) ≤ π x

/-- P. Dusart, arXiv:1002.0442 (2010), Theorem 6.9, (6.5), upper half:
`π(x) ≤ (x / log x)(1 + 1.2762/log x)` for `x > 1`. -/
def DusartPiUpper : Prop :=
  ∀ x : ℕ, 2 ≤ x → (π x : ℝ) ≤ x / Real.log x * (1 + 1.2762 / Real.log x)

/-! ## Basic facts about `π` -/

lemma pc_def (x : ℕ) : π x = Nat.count Nat.Prime (x + 1) := rfl

lemma pc_succ (x : ℕ) : π (x + 1) = π x + if (x + 1).Prime then 1 else 0 := by
  rw [pc_def, pc_def, Nat.count_succ]

lemma pc_mono {x y : ℕ} (h : x ≤ y) : π x ≤ π y := Nat.monotone_primeCounting h

lemma pc_nth (i : ℕ) : π (Nat.nth Nat.Prime i) = i + 1 := by
  rw [pc_def, Nat.count_nth_succ_of_infinite infPrimes]

lemma nth_le_of_lt_pc {i x : ℕ} (h : i < π x) : Nat.nth Nat.Prime i ≤ x := by
  have := Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := x + 1) h; omega

/-! ## `π(2x) < 2π(x)` -/

/-- Dusart's bounds give `π(2x) < 2π(x)` for `x ≥ 599`. -/
theorem pi_two_mul_lt (hL : DusartPiLower) (hU : DusartPiUpper) {x : ℕ} (hx : 599 ≤ x) :
    π (2 * x) < 2 * π x := by
  have h1 := hL x hx
  have h2 := hU (2 * x) (by omega)
  have hxR : (599 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have ha : (9 : ℝ) * 0.6931471803 ≤ Real.log x := log_ge_of_ge (j := 9) (by norm_num; linarith)
  set a := Real.log x
  have ha0 : 0 < a := by linarith
  have hl2 := Real.log_two_gt_d9
  have hb : Real.log ((2 * x : ℕ) : ℝ) = Real.log 2 + a := by
    push_cast; rw [Real.log_mul (by norm_num) hx0.ne']
  rw [hb] at h2
  push_cast at h2
  set b := Real.log 2 + a with hbdef
  have hb0 : 0 < b := by linarith
  -- compare the two bounds
  have key : (2 * x : ℝ) / b * (1 + 1.2762 / b) < 2 * ((x : ℝ) / a * (1 + 1 / a)) := by
    have e1 : (2 * x : ℝ) / b * (1 + 1.2762 / b) = 2 * x * (b + 1.2762) / b ^ 2 := by
      field_simp
    have e2 : 2 * ((x : ℝ) / a * (1 + 1 / a)) = 2 * x * (a + 1) / a ^ 2 := by field_simp
    rw [e1, e2, div_lt_div_iff₀ (by positivity) (by positivity)]
    have : (b + 1.2762) * a ^ 2 < (a + 1) * b ^ 2 := by
      rw [hbdef]
      nlinarith [mul_pos (mul_pos ha0 ha0) (show 0 < Real.log 2 - 0.2762 by linarith),
        mul_pos ha0 (show 0 < Real.log 2 by linarith), sq_nonneg (Real.log 2),
        mul_pos (mul_pos ha0 (show 0 < Real.log 2 by linarith)) (show 0 < Real.log 2 by linarith)]
    have h2x : (0 : ℝ) < 2 * x := by linarith
    nlinarith [mul_lt_mul_of_pos_left this h2x]
  have : (π (2 * x) : ℝ) < 2 * π x := by linarith
  exact_mod_cast this

/-! ## The finite range `k < 599` -/

/-- For `2 ≤ k < 599`: `π(2k-1) ≤ 2π(k)`. -/
def smallCheck1 : Bool :=
  (List.range 599).all fun k => decide (k < 2 ∨ π (2 * k - 1) ≤ 2 * π k)

/-- For primes `3 ≤ k < 599`: `π(2k-1) < 2π(k)`. -/
def smallCheck2 : Bool :=
  (List.range 599).all fun k => decide (k < 3 ∨ ¬ k.Prime ∨ π (2 * k - 1) < 2 * π k)

set_option trustEvalAsAxioms true in
theorem small_ok1 : smallCheck1 = true := by native_decide

set_option trustEvalAsAxioms true in
theorem small_ok2 : smallCheck2 = true := by native_decide

theorem pi_le (hL : DusartPiLower) (hU : DusartPiUpper) {k : ℕ} (hk : 2 ≤ k) :
    π (2 * k - 1) ≤ 2 * π k := by
  rcases Nat.lt_or_ge k 599 with h | h
  · have := List.all_eq_true.1 small_ok1 k (List.mem_range.2 h)
    rw [decide_eq_true_eq] at this
    rcases this with h' | h'
    · omega
    · exact h'
  · exact (pc_mono (by omega)).trans (pi_two_mul_lt hL hU h).le

theorem pi_lt_of_prime (hL : DusartPiLower) (hU : DusartPiUpper) {k : ℕ} (hk : 3 ≤ k)
    (hp : k.Prime) : π (2 * k - 1) < 2 * π k := by
  rcases Nat.lt_or_ge k 599 with h | h
  · have := List.all_eq_true.1 small_ok2 k (List.mem_range.2 h)
    rw [decide_eq_true_eq] at this
    rcases this with h' | h' | h'
    · omega
    · exact absurd hp h'
    · exact h'
  · exact lt_of_le_of_lt (pc_mono (by omega)) (pi_two_mul_lt hL hU h)

/-! ## The function `f` and a discrete intermediate value theorem -/

/-- `f(m) = π(k+m) + π(k-m) - 2π(k)`. -/
def f (k m : ℕ) : ℤ := (π (k + m) : ℤ) + π (k - m) - 2 * π k

lemma f_step_le (k m : ℕ) (hm : m + 1 ≤ k) : f k (m + 1) ≤ f k m + 1 := by
  unfold f
  have e1 := pc_succ (k + m)
  have e2 := pc_succ (k - (m + 1))
  rw [show k - (m + 1) + 1 = k - m by omega] at e2
  rw [show k + (m + 1) = k + m + 1 by ring, e1, e2]
  split_ifs <;> push_cast <;> omega

lemma f_step_ge (k m : ℕ) (hm : m + 1 ≤ k) : f k m - 1 ≤ f k (m + 1) := by
  unfold f
  have e1 := pc_succ (k + m)
  have e2 := pc_succ (k - (m + 1))
  rw [show k - (m + 1) + 1 = k - m by omega] at e2
  rw [show k + (m + 1) = k + m + 1 by ring, e1, e2]
  split_ifs <;> push_cast <;> omega

/-- Upward crossing: steps of at most `+1` from `≤ 0` to `≥ 0` hit `0`. -/
lemma ivt_up (g : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) (hs : ∀ m, a ≤ m → m < b → g (m + 1) ≤ g m + 1)
    (ha : g a ≤ 0) (hb : 0 ≤ g b) : ∃ m, a ≤ m ∧ m ≤ b ∧ g m = 0 := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, le_rfl, le_antisymm ha hb⟩
  | succ b hab ih =>
    by_cases hgb : 0 ≤ g b
    · obtain ⟨m, h1, h2, h3⟩ := ih (fun m h1 h2 => hs m h1 (by omega)) hgb
      exact ⟨m, h1, by omega, h3⟩
    · have := hs b hab (by omega)
      exact ⟨b + 1, by omega, le_rfl, by omega⟩

/-- Downward crossing: steps of at least `-1` from `≥ 0` to `≤ 0` hit `0`. -/
lemma ivt_down (g : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) (hs : ∀ m, a ≤ m → m < b → g m - 1 ≤ g (m + 1))
    (ha : 0 ≤ g a) (hb : g b ≤ 0) : ∃ m, a ≤ m ∧ m ≤ b ∧ g m = 0 := by
  obtain ⟨m, h1, h2, h3⟩ := ivt_up (fun m => -g m) hab
    (fun m h1 h2 => by have := hs m h1 h2; show -g (m + 1) ≤ -g m + 1; omega)
    (by show -g a ≤ 0; omega) (by show 0 ≤ -g b; omega)
  exact ⟨m, h1, h2, by change -g m = 0 at h3; omega⟩

/-! ## The three conditions -/

/-- Ordowski's (E) condition: `2π(k) > π(k-m) + π(k+m)` for all `0 < m < k`. -/
def PiCond (k : ℕ) : Prop := ∀ m, 0 < m → m < k → π (k - m) + π (k + m) < 2 * π k

/-- Ordowski's (C) condition: `2π(k) = π(k-m) + π(k+m)` has no solution `0 < m < k`. -/
def NoSol (k : ℕ) : Prop := ∀ m, 0 < m → m < k → π (k - m) + π (k + m) ≠ 2 * π k

/-- Membership in A127925, with 0-indexed primes `p_i = Nat.nth Nat.Prime i` (so the OEIS index
is `j = i + 1`): `k = p_i` with `i ≥ 1` and `2 p_i < p_{i-t} + p_{i+t}` for `1 ≤ t ≤ i`. -/
def InA127925 (k : ℕ) : Prop :=
  ∃ i, 1 ≤ i ∧ k = Nat.nth Nat.Prime i ∧ ∀ t, 1 ≤ t → t ≤ i →
    2 * Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i - t) + Nat.nth Nat.Prime (i + t)

lemma f_nonneg_iff {k m : ℕ} : 0 ≤ f k m ↔ 2 * π k ≤ π (k - m) + π (k + m) := by
  unfold f; omega

/-- Composite `k` (and `k = 2`) fail (E): `f(1) ≥ 0`. -/
lemma not_piCond_of_not_prime {k : ℕ} (hk : 2 ≤ k) (hp : ¬ k.Prime) : ¬ PiCond k := by
  intro h
  have := h 1 one_pos (by omega)
  have e := pc_succ (k - 1)
  rw [show k - 1 + 1 = k by omega, if_neg hp, add_zero] at e
  have := pc_mono (show k ≤ k + 1 by omega)
  omega

lemma not_piCond_two : ¬ PiCond 2 := by
  intro h; have := h 1 one_pos (by norm_num); revert this; decide

/-- `f(1) = -1` at a prime `k ≥ 3`. -/
lemma f_one_of_prime {k : ℕ} (hk : 3 ≤ k) (hp : k.Prime) : f k 1 = -1 := by
  unfold f
  have e := pc_succ (k - 1)
  rw [show k - 1 + 1 = k by omega, if_pos hp] at e
  have e2 := pc_succ k
  have hnp : ¬ (k + 1).Prime := by
    rcases hp.eq_two_or_odd' with h | h
    · omega
    · intro hq
      rcases hq.eq_two_or_odd' with h' | h'
      · omega
      · exact Nat.not_even_iff_odd.2 h' (h.add_one)
  rw [if_neg hnp, add_zero] at e2
  rw [e2]; omega

/-- **Ordowski (C) ⇔ (E).** For every `k > 1`, `NoSol k ↔ PiCond k`. -/
theorem noSol_iff_piCond (hL : DusartPiLower) (hU : DusartPiUpper) {k : ℕ} (hk : 1 < k) :
    NoSol k ↔ PiCond k := by
  constructor
  · intro hN
    by_cases hp : k.Prime
    · rcases Nat.lt_or_ge k 3 with h2 | h3
      · -- `k = 2`: `m = 1` is a solution
        exfalso
        have : k = 2 := by omega
        subst this
        exact hN 1 one_pos (by norm_num) (by decide)
      · -- prime `k ≥ 3`: `f(1) = -1`, so any `f(m) ≥ 0` would produce a zero
        intro m hm hmk
        by_contra hc
        push Not at hc
        have hf1 := f_one_of_prime h3 hp
        obtain ⟨m', h1, h2, h3'⟩ := ivt_up (f k) (show 1 ≤ m by omega)
          (fun m _ h => f_step_le k m (by omega)) (by omega) (f_nonneg_iff.2 hc)
        exact hN m' (by omega) (by omega) (by unfold f at h3'; omega)
    · -- composite `k ≥ 4`: `f(1) ≥ 0 ≥ f(k-1)` gives a solution
      exfalso
      have hk4 : 2 ≤ k := by omega
      have hf1 : 0 ≤ f k 1 := by
        have e := pc_succ (k - 1)
        rw [show k - 1 + 1 = k by omega, if_neg hp, add_zero] at e
        have := pc_mono (show k ≤ k + 1 by omega)
        unfold f; omega
      have hfk : f k (k - 1) ≤ 0 := by
        have := pi_le hL hU hk4
        have e : π (k - (k - 1)) = 0 := by rw [show k - (k - 1) = 1 by omega]; decide
        unfold f; rw [e, show k + (k - 1) = 2 * k - 1 by omega]; omega
      have hk1 : 1 ≤ k - 1 := by
        rcases Nat.lt_or_ge k 4 with h | h
        · interval_cases k <;> simp_all (config := { decide := true })
        · omega
      obtain ⟨m, h1, h2, h3⟩ := ivt_down (f k) hk1 (fun m _ h => f_step_ge k m (by omega)) hf1 hfk
      exact hN m (by omega) (by omega) (by unfold f at h3; omega)
  · intro hP m hm hmk; have := hP m hm hmk; omega

/-- **Ordowski (E).** For every `k > 1`, `k` is in A127925 iff `2π(k) > π(k-m) + π(k+m)` for all
`0 < m < k`. -/
theorem ordowski_E (hL : DusartPiLower) (hU : DusartPiUpper) {k : ℕ} (hk : 1 < k) :
    InA127925 k ↔ PiCond k := by
  constructor
  · rintro ⟨i, hi, rfl, hidx⟩
    intro m hm hmk
    by_contra hc
    push Not at hc
    have hpk : π (Nat.nth Nat.Prime i) = i + 1 := pc_nth i
    have hkp : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
    have hk3 : 3 ≤ Nat.nth Nat.Prime i := by
      have : Nat.nth Nat.Prime 1 ≤ Nat.nth Nat.Prime i := (Nat.nth_le_nth infPrimes).2 hi
      have h1 : Nat.nth Nat.Prime 1 = 3 := by
        rw [show (1 : ℕ) = Nat.count Nat.Prime 3 by decide]; exact Nat.nth_count (by norm_num)
      omega
    obtain ⟨a, ha⟩ : ∃ a, π (Nat.nth Nat.Prime i - m) = a := ⟨_, rfl⟩
    have ha_le : a ≤ i := by
      have e := pc_succ (Nat.nth Nat.Prime i - 1)
      rw [show Nat.nth Nat.Prime i - 1 + 1 = Nat.nth Nat.Prime i by omega, if_pos hkp] at e
      have := pc_mono (show Nat.nth Nat.Prime i - m ≤ Nat.nth Nat.Prime i - 1 by omega)
      omega
    rw [ha, hpk] at hc
    -- `π(k+m) ≥ 2(i+1) - a`
    have hplus : i + (i + 1 - a) < π (Nat.nth Nat.Prime i + m) := by omega
    have hnplus := nth_le_of_lt_pc hplus
    rcases Nat.eq_zero_or_pos a with ha0 | ha0
    · -- `k - m ≤ 1`, so `m = k - 1`, excluded
      have hsm : Nat.nth Nat.Prime i - m < 2 := by
        by_contra h; push Not at h
        have := pc_mono h
        have h2 : π 2 = 1 := by decide
        omega
      have hm' : m = Nat.nth Nat.Prime i - 1 := by omega
      have := pi_lt_of_prime hL hU hk3 hkp
      have hup : π (Nat.nth Nat.Prime i + m) ≤ π (2 * Nat.nth Nat.Prime i - 1) :=
        pc_mono (by omega)
      omega
    · have ht1 : 1 ≤ i + 1 - a := by omega
      have hti : i + 1 - a ≤ i := by omega
      have hminus : Nat.nth Nat.Prime (i - (i + 1 - a)) ≤ Nat.nth Nat.Prime i - m :=
        nth_le_of_lt_pc (by rw [ha]; omega)
      have := hidx (i + 1 - a) ht1 hti
      omega
  · intro hP
    by_cases hp : k.Prime
    · obtain ⟨i, rfl⟩ : ∃ i, k = Nat.nth Nat.Prime i :=
        ⟨Nat.count Nat.Prime k, (Nat.nth_count hp).symm⟩
      have hi : 1 ≤ i := by
        by_contra h0; push Not at h0
        have : i = 0 := by omega
        subst this
        rw [Nat.nth_prime_zero_eq_two] at hP
        exact not_piCond_two hP
      refine ⟨i, hi, rfl, fun t ht1 hti => ?_⟩
      by_contra hc
      push Not at hc
      set k := Nat.nth Nat.Prime i
      have hmono := prime_strictMono
      set m := k - Nat.nth Nat.Prime (i - t) with hm
      have hlt : Nat.nth Nat.Prime (i - t) < k := hmono (by omega)
      have h2 : 2 ≤ Nat.nth Nat.Prime (i - t) := (Nat.prime_nth_prime _).two_le
      have := hP m (by omega) (by omega)
      rw [show k - m = Nat.nth Nat.Prime (i - t) by omega, pc_nth, show π k = i + 1 from pc_nth i]
        at this
      have hup : π (Nat.nth Nat.Prime (i + t)) ≤ π (k + m) := pc_mono (by omega)
      rw [pc_nth] at hup
      omega
    · exact absurd hP (not_piCond_of_not_prime (by omega) hp)

/-- **Ordowski's conjecture (C).** For every `k > 1`, `k` is in A127925 iff the equation
`2π(k) = π(k-m) + π(k+m)` has no solution `0 < m < k`. -/
theorem ordowski_C (hL : DusartPiLower) (hU : DusartPiUpper) {k : ℕ} (hk : 1 < k) :
    InA127925 k ↔ NoSol k := by
  rw [ordowski_E hL hU hk, noSol_iff_piCond hL hU hk]

end A127925
