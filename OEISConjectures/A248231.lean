import Mathlib

/-!
# OEIS A248231: `a(n) = ⌊√(n²/2 - 1) + 1/2⌋`

A248231: `a(n)` is the least `k` such that `ζ(5) - Σ_{h=1..k} 1/h⁵ < 1/n⁴`. The entry records the
conjecture (R. Oudra, 2023)

> `a(n) = ⌊√(n²/2 - 1) + 1/2⌋` for `n > 1`.

Here `ζ(5)` is written as the series `zeta5 = Σ_{h ≥ 1} 1/h⁵`.

**Theorem** (`A248231.a_eq`). For `n ≥ 2`, `(a n : ℤ) = ⌊√(n²/2 - 1) + 1/2⌋`.

*Proof* (project notes `growing_waves/dive/DIVE_NOTES.md`, R20, here without any numerical check).
Let `T(k) = Σ_{h > k} 1/h⁵` and `u = k + 1/2`. With `G_a(x) = 1/(4x⁴) - a/x⁶` one has the one-step
inequalities `G_a(h - 1/2) - G_a(h + 1/2) ≥ 1/h⁵` for `a = 1/6`, `h ≥ 3` (and for `a = 0`, `h ≥ 1`),
and `≤ 1/h⁵` for `a = 1/4`, `h ≥ 2`. Each is a polynomial inequality whose numerator, after the
substitution `h = t + h₀`, has only positive coefficients. Telescoping gives
`G_{1/4}(u) ≤ T(k) ≤ G_{1/6}(u)` (for `k ≥ 1` resp. `k ≥ 2`). Put `δ = u² - n²/2`, so
`4δ = (2k+1)² - 2n²`. Since an odd square is `1 mod 8`, `4δ ∉ {-2, -3, -4}`, so either `4δ ≥ -1` or
`4δ ≤ -5`. In the first case `T(k) ≤ G_{1/6}(u) < 1/(2u² + 1/2)² ≤ 1/n⁴`; in the second
`T(k) ≥ G_{1/4}(u) ≥ 1/(2u² + 5/2)² ≥ 1/n⁴` (again positive-coefficient polynomial inequalities;
`k = 0, 1` are done by hand). So `a(n)` is the least `k` with `(2k+1)² ≥ 2n² - 1`, which is the
floor on the right.
-/

namespace A248231

open Finset

/-- `ζ(5)`, as the series `Σ_{h ≥ 1} 1/h⁵`. -/
noncomputable def zeta5 : ℝ := ∑' h : ℕ, 1 / ((h : ℝ) + 1) ^ 5

/-- The partial sum `Σ_{h=1..k} 1/h⁵`. -/
noncomputable def S (k : ℕ) : ℝ := ∑ h ∈ Icc 1 k, 1 / (h : ℝ) ^ 5

/-- The tail `Σ_{h > k} 1/h⁵`. -/
noncomputable def T (k : ℕ) : ℝ := ∑' i : ℕ, 1 / ((i : ℝ) + k + 1) ^ 5

lemma summable_shift (k : ℕ) : Summable (fun i : ℕ => 1 / ((i : ℝ) + k + 1) ^ 5) := by
  have h := (summable_nat_add_iff (k + 1)).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 5))
  refine h.congr (fun i => ?_)
  push_cast; ring

lemma S_eq_range (k : ℕ) : S k = ∑ i ∈ range k, 1 / ((i : ℝ) + 1) ^ 5 := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [sum_range_succ, ← ih, S, S, sum_Icc_succ_top (by omega)]
    push_cast; ring

lemma tail_eq (k : ℕ) : zeta5 - S k = T k := by
  have hs : Summable (fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 5) := by
    simpa using summable_shift 0
  have := Summable.sum_add_tsum_nat_add k hs
  rw [zeta5, ← this, S_eq_range, T]
  have e : ∀ i : ℕ, 1 / (((i + k : ℕ) : ℝ) + 1) ^ 5 = 1 / ((i : ℝ) + k + 1) ^ 5 := by
    intro i; push_cast; ring
  simp only [e]
  ring

lemma T_nonneg_terms (k i : ℕ) : 0 ≤ 1 / ((i : ℝ) + k + 1) ^ 5 := by positivity

/-- The defining condition of A248231 at `k`. -/
def P (n k : ℕ) : Prop := zeta5 - S k < 1 / (n : ℝ) ^ 4

/-- `G_a(x) = 1/(4x⁴) - a/x⁶`. -/
noncomputable def G (a x : ℝ) : ℝ := 1 / (4 * x ^ 4) - a / x ^ 6

/-! ### One-step inequalities (positive-coefficient polynomials) -/

lemma step_zero (t : ℕ) :
    1 / ((t : ℝ) + 1) ^ 5 ≤ G 0 ((t : ℝ) + 1 / 2) - G 0 ((t : ℝ) + 3 / 2) := by
  rw [← sub_nonneg]
  have e : G 0 ((t : ℝ) + 1 / 2) - G 0 ((t : ℝ) + 3 / 2) - 1 / ((t : ℝ) + 1) ^ 5 =
      (320*(t:ℝ)^6 + 1920*(t:ℝ)^5 + 4704*(t:ℝ)^4 + 6016*(t:ℝ)^3 + 4240*(t:ℝ)^2 + 1568*(t:ℝ) + 239) /
      (((t:ℝ) + 1)^5*(2*(t:ℝ) + 1)^4*(2*(t:ℝ) + 3)^4) := by
    unfold G; field_simp; ring
  rw [e]; positivity

lemma step_up (t : ℕ) :
    1 / ((t : ℝ) + 3) ^ 5 ≤ G (1 / 6) ((t : ℝ) + 5 / 2) - G (1 / 6) ((t : ℝ) + 7 / 2) := by
  rw [← sub_nonneg]
  have e : G (1 / 6) ((t : ℝ) + 5 / 2) - G (1 / 6) ((t : ℝ) + 7 / 2) - 1 / ((t : ℝ) + 3) ^ 5 =
      (3072*(t:ℝ)^10 + 92160*(t:ℝ)^9 + 1221632*(t:ℝ)^8 + 9412608*(t:ℝ)^7 + 46580928*(t:ℝ)^6 +
        154113408*(t:ℝ)^5 + 342998640*(t:ℝ)^4 + 501408576*(t:ℝ)^3 + 451078056*(t:ℝ)^2 +
        215193456*(t:ℝ) + 35914101) /
      (3*((t:ℝ) + 3)^5*(2*(t:ℝ) + 5)^6*(2*(t:ℝ) + 7)^6) := by
    unfold G; field_simp; ring
  rw [e]; positivity

lemma step_low (t : ℕ) :
    G (1 / 4) ((t : ℝ) + 3 / 2) - G (1 / 4) ((t : ℝ) + 5 / 2) ≤ 1 / ((t : ℝ) + 2) ^ 5 := by
  rw [← sub_nonneg]
  have e : 1 / ((t : ℝ) + 2) ^ 5 - (G (1 / 4) ((t : ℝ) + 3 / 2) - G (1 / 4) ((t : ℝ) + 5 / 2)) =
      (1024*(t:ℝ)^10 + 20480*(t:ℝ)^9 + 193536*(t:ℝ)^8 + 1130496*(t:ℝ)^7 + 4471872*(t:ℝ)^6 +
        12374784*(t:ℝ)^5 + 24027120*(t:ℝ)^4 + 32092032*(t:ℝ)^3 + 28086888*(t:ℝ)^2 +
        14503328*(t:ℝ) + 3350177) /
      (((t:ℝ) + 2)^5*(2*(t:ℝ) + 3)^6*(2*(t:ℝ) + 5)^6) := by
    unfold G; field_simp; ring
  rw [e]; positivity

/-! ### Telescoping -/

/-- Upper telescoping: partial sums of the tail are below `G_a(u) - G_a(u + N)`. -/
lemma partial_up (a : ℝ) (k h0 : ℕ) (hk : h0 ≤ k + 1)
    (hstep : ∀ t : ℕ, 1 / ((t : ℝ) + h0) ^ 5 ≤ G a ((t : ℝ) + h0 - 1 / 2) - G a ((t : ℝ) + h0 + 1 / 2))
    (N : ℕ) :
    ∑ i ∈ range N, 1 / ((i : ℝ) + k + 1) ^ 5 ≤ G a ((k : ℝ) + 1 / 2) - G a ((k : ℝ) + N + 1 / 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have := hstep (N + k + 1 - h0)
    have e : ((N + k + 1 - h0 : ℕ) : ℝ) + h0 = (N : ℝ) + k + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, show (N : ℝ) + k + 1 - 1 / 2 = (k : ℝ) + N + 1 / 2 by ring,
      show (N : ℝ) + k + 1 + 1 / 2 = (k : ℝ) + (N + 1 : ℕ) + 1 / 2 by push_cast; ring] at this
    have e2 : (N : ℝ) + k + 1 = (N : ℝ) + k + 1 := rfl
    linarith

/-- Lower telescoping. -/
lemma partial_low (a : ℝ) (k h0 : ℕ) (hk : h0 ≤ k + 1)
    (hstep : ∀ t : ℕ, G a ((t : ℝ) + h0 - 1 / 2) - G a ((t : ℝ) + h0 + 1 / 2) ≤ 1 / ((t : ℝ) + h0) ^ 5)
    (N : ℕ) :
    G a ((k : ℝ) + 1 / 2) - G a ((k : ℝ) + N + 1 / 2) ≤ ∑ i ∈ range N, 1 / ((i : ℝ) + k + 1) ^ 5 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have := hstep (N + k + 1 - h0)
    have e : ((N + k + 1 - h0 : ℕ) : ℝ) + h0 = (N : ℝ) + k + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, show (N : ℝ) + k + 1 - 1 / 2 = (k : ℝ) + N + 1 / 2 by ring,
      show (N : ℝ) + k + 1 + 1 / 2 = (k : ℝ) + (N + 1 : ℕ) + 1 / 2 by push_cast; ring] at this
    linarith

lemma T_le_zero (k : ℕ) : T k ≤ G 0 ((k : ℝ) + 1 / 2) := by
  apply Real.tsum_le_of_sum_range_le (T_nonneg_terms k)
  intro N
  have := partial_up 0 k 1 (by omega) (fun t => by
    have := step_zero t
    rw [show (t : ℝ) + ((1 : ℕ) : ℝ) - 1 / 2 = t + 1 / 2 by push_cast; ring,
      show (t : ℝ) + ((1 : ℕ) : ℝ) + 1 / 2 = t + 3 / 2 by push_cast; ring]
    push_cast; exact this) N
  have hG : 0 ≤ G 0 ((k : ℝ) + N + 1 / 2) := by unfold G; simp; positivity
  linarith

lemma T_le_up {k : ℕ} (hk : 2 ≤ k) : T k ≤ G (1 / 6) ((k : ℝ) + 1 / 2) := by
  apply Real.tsum_le_of_sum_range_le (T_nonneg_terms k)
  intro N
  have := partial_up (1 / 6) k 3 (by omega) (fun t => by
    have := step_up t
    rw [show (t : ℝ) + ((3 : ℕ) : ℝ) - 1 / 2 = t + 5 / 2 by push_cast; ring,
      show (t : ℝ) + ((3 : ℕ) : ℝ) + 1 / 2 = t + 7 / 2 by push_cast; ring]
    push_cast; exact this) N
  have hG : 0 ≤ G (1 / 6) ((k : ℝ) + N + 1 / 2) := by
    unfold G
    set x : ℝ := (k : ℝ) + N + 1 / 2
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have hx : 1 ≤ x := by simp only [x]; linarith
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num) hx 4, pow_le_pow_left₀ (by norm_num) hx 6,
      show x ^ 6 = x ^ 4 * x ^ 2 by ring, mul_le_mul_of_nonneg_left
        (show 1 ≤ x ^ 2 by nlinarith) (show 0 ≤ x ^ 4 by positivity)]
  linarith

lemma T_ge_low {k : ℕ} (hk : 1 ≤ k) : G (1 / 4) ((k : ℝ) + 1 / 2) ≤ T k := by
  have hpart : ∀ N : ℕ, G (1 / 4) ((k : ℝ) + 1 / 2) - 1 / ((N : ℝ) + 1) ≤ T k := by
    intro N
    have h1 := partial_low (1 / 4) k 2 (by omega) (fun t => by
      have := step_low t
      rw [show (t : ℝ) + ((2 : ℕ) : ℝ) - 1 / 2 = t + 3 / 2 by push_cast; ring,
        show (t : ℝ) + ((2 : ℕ) : ℝ) + 1 / 2 = t + 5 / 2 by push_cast; ring]
      push_cast; exact this) N
    have h2 : ∑ i ∈ range N, 1 / ((i : ℝ) + k + 1) ^ 5 ≤ T k :=
      (summable_shift k).sum_le_tsum (range N) (fun i _ => T_nonneg_terms k i)
    have h3 : G (1 / 4) ((k : ℝ) + N + 1 / 2) ≤ 1 / ((N : ℝ) + 1) := by
      unfold G
      set x : ℝ := (k : ℝ) + N + 1 / 2
      have hx : (N : ℝ) + 1 ≤ x := by
        simp only [x]; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have hN0 : (0 : ℝ) ≤ N := by positivity
      have hx1 : 1 ≤ x := by linarith
      have : 1 / (4 * x ^ 4) ≤ 1 / ((N : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [pow_le_pow_left₀ (by norm_num) hx1 3, show x ^ 4 = x * x ^ 3 by ring]
      have : 0 ≤ (1 / 4 : ℝ) / x ^ 6 := by positivity
      linarith
    linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 hcon)
  have := hpart N
  linarith

/-! ### The final comparisons -/

lemma fin_up (s : ℕ) :
    G (1 / 6) ((s : ℝ) + 5 / 2) < 1 / (2 * ((s : ℝ) + 5 / 2) ^ 2 + 1 / 2) ^ 2 := by
  rw [← sub_pos]
  have e : 1 / (2 * ((s : ℝ) + 5 / 2) ^ 2 + 1 / 2) ^ 2 - G (1 / 6) ((s : ℝ) + 5 / 2) =
      (128*(s:ℝ)^4 + 1280*(s:ℝ)^3 + 5008*(s:ℝ)^2 + 9040*(s:ℝ) + 6332) /
      (12*(2*(s:ℝ) + 5)^6*(2*(s:ℝ)^2 + 10*(s:ℝ) + 13)^2) := by
    unfold G; field_simp; ring
  rw [e]; positivity

lemma fin_low (s : ℕ) :
    1 / (2 * ((s : ℝ) + 3 / 2) ^ 2 + 5 / 2) ^ 2 ≤ G (1 / 4) ((s : ℝ) + 3 / 2) := by
  rw [← sub_nonneg]
  have e : G (1 / 4) ((s : ℝ) + 3 / 2) - 1 / (2 * ((s : ℝ) + 3 / 2) ^ 2 + 5 / 2) ^ 2 =
      (384*(s:ℝ)^4 + 2304*(s:ℝ)^3 + 4944*(s:ℝ)^2 + 4464*(s:ℝ) + 1004) /
      (4*(2*(s:ℝ) + 3)^6*(2*(s:ℝ)^2 + 6*(s:ℝ) + 7)^2) := by
    unfold G; field_simp; ring
  rw [e]; positivity

lemma zeta5_ge_one : 1 ≤ zeta5 := by
  have := (summable_shift 0).sum_le_tsum (range 1) (fun i _ => T_nonneg_terms 0 i)
  simp only [sum_range_one] at this
  have e : zeta5 = T 0 := by rw [← tail_eq 0]; simp [S]
  rw [e, T]
  simpa using this

lemma sq_mod_eight (m : ℕ) : m ^ 2 % 8 = 0 ∨ m ^ 2 % 8 = 1 ∨ m ^ 2 % 8 = 4 := by
  have h := Nat.mod_lt m (show 8 > 0 by norm_num)
  rw [Nat.pow_mod]
  interval_cases m % 8 <;> simp

lemma odd_sq_mod_eight (k : ℕ) : (2 * k + 1) ^ 2 % 8 = 1 := by
  have h := Nat.mod_lt k (show 4 > 0 by norm_num)
  have e : (2 * k + 1) % 8 = (2 * (k % 4) + 1) % 8 := by omega
  rw [Nat.pow_mod, e]
  interval_cases k % 4 <;> simp

/-- The criterion: for `n ≥ 2`, the condition holds at `k` iff `(2k+1)² ≥ 2n² - 1`. -/
lemma P_iff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : P n k ↔ 2 * n ^ 2 ≤ (2 * k + 1) ^ 2 + 1 := by
  unfold P
  rw [tail_eq]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  constructor
  · intro hT
    by_contra hcon
    push Not at hcon
    -- then `(2k+1)² ≤ 2n² - 5`
    have h5 : (2 * k + 1) ^ 2 + 5 ≤ 2 * n ^ 2 := by
      have := odd_sq_mod_eight k
      rcases sq_mod_eight n with h | h | h <;> omega
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have e : T 0 = zeta5 := by rw [← tail_eq 0]; simp [S]
      rw [e] at hT
      have : 1 / (n : ℝ) ^ 4 ≤ 1 := by
        rw [div_le_one hn4]; nlinarith [pow_le_pow_left₀ (by norm_num) hnR 4]
      linarith [zeta5_ge_one]
    · obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
      have hlow := T_ge_low (k := s + 1) (by omega)
      have hfin := fin_low s
      have e : ((s + 1 : ℕ) : ℝ) + 1 / 2 = (s : ℝ) + 3 / 2 := by push_cast; ring
      rw [e] at hlow
      have hn2 : 2 * ((s : ℝ) + 3 / 2) ^ 2 + 5 / 2 ≤ (n : ℝ) ^ 2 := by
        have : ((2 * (s + 1) + 1) ^ 2 + 5 : ℕ) ≤ 2 * n ^ 2 := h5
        have : ((2 * ((s : ℝ) + 1) + 1) ^ 2 + 5) ≤ 2 * (n : ℝ) ^ 2 := by exact_mod_cast this
        nlinarith
      have : 1 / (n : ℝ) ^ 4 ≤ 1 / (2 * ((s : ℝ) + 3 / 2) ^ 2 + 5 / 2) ^ 2 := by
        apply one_div_le_one_div_of_le (by positivity)
        rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (by positivity) hn2 2
      linarith
  · intro h
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k
      · nlinarith
      · -- `k = 1`, `n = 2`
        have hn2 : n = 2 := by nlinarith
        subst hn2
        have := T_le_zero 1
        unfold G at this
        norm_num at this ⊢
        linarith
    · obtain ⟨s, rfl⟩ : ∃ s, k = s + 2 := ⟨k - 2, by omega⟩
      have hup := T_le_up (k := s + 2) (by omega)
      have hfin := fin_up s
      have e : ((s + 2 : ℕ) : ℝ) + 1 / 2 = (s : ℝ) + 5 / 2 := by push_cast; ring
      rw [e] at hup
      have hn2 : (n : ℝ) ^ 2 ≤ 2 * ((s : ℝ) + 5 / 2) ^ 2 + 1 / 2 := by
        have : 2 * (n : ℝ) ^ 2 ≤ (2 * ((s : ℝ) + 2) + 1) ^ 2 + 1 := by exact_mod_cast h
        nlinarith
      have : 1 / (2 * ((s : ℝ) + 5 / 2) ^ 2 + 1 / 2) ^ 2 ≤ 1 / (n : ℝ) ^ 4 := by
        apply one_div_le_one_div_of_le hn4
        rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (by positivity) hn2 2
      linarith

lemma exists_P {n : ℕ} (hn : 2 ≤ n) : ∃ k, P n k :=
  ⟨n ^ 2, (P_iff hn _).2 (by nlinarith)⟩

open Classical in
/-- OEIS A248231 (for `n ≥ 2`; other values set to `1`, the entry's `a(1)`). -/
noncomputable def a (n : ℕ) : ℕ := if h : 2 ≤ n then Nat.find (exists_P h) else 1

/-- Oudra's conjecture for A248231. -/
theorem a_eq {n : ℕ} (hn : 2 ≤ n) :
    (a n : ℤ) = ⌊Real.sqrt ((n : ℝ) ^ 2 / 2 - 1) + 1 / 2⌋ := by
  classical
  have hdef : a n = Nat.find (exists_P hn) := by simp [a, hn]
  set K := a n with hK
  have hspec := Nat.find_spec (exists_P hn)
  rw [← hdef, P_iff hn] at hspec
  have hK1 : 1 ≤ K := by
    by_contra h0
    have : K = 0 := by omega
    rw [this] at hspec
    nlinarith
  have hmin := Nat.find_min (exists_P hn) (show K - 1 < Nat.find (exists_P hn) by omega)
  rw [P_iff hn] at hmin
  have e : 2 * (K - 1) + 1 = 2 * K - 1 := by omega
  rw [e] at hmin
  -- `(2K-1)² ≤ 2n² - 5`
  have h5 : (2 * K - 1) ^ 2 + 5 ≤ 2 * n ^ 2 := by
    have := odd_sq_mod_eight (K - 1)
    rw [e] at this
    rcases sq_mod_eight n with h | h | h <;> omega
  have h5R : ((2 * (K : ℝ) - 1) ^ 2 + 5) ≤ 2 * (n : ℝ) ^ 2 := by
    have : (((2 * K - 1) ^ 2 + 5 : ℕ) : ℝ) ≤ ((2 * n ^ 2 : ℕ) : ℝ) := by exact_mod_cast h5
    push_cast [Nat.cast_sub (show 1 ≤ 2 * K by omega)] at this
    exact this
  have hupR : 2 * (n : ℝ) ^ 2 ≤ (2 * (K : ℝ) + 1) ^ 2 + 1 := by exact_mod_cast hspec
  symm
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · have : (K : ℝ) - 1 / 2 ≤ Real.sqrt ((n : ℝ) ^ 2 / 2 - 1) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    linarith
  · have hpos : (0 : ℝ) < (K : ℝ) + 1 / 2 := by positivity
    have : Real.sqrt ((n : ℝ) ^ 2 / 2 - 1) < (K : ℝ) + 1 / 2 := by
      rw [Real.sqrt_lt' hpos]
      nlinarith
    linarith

end A248231
