import Mathlib

/-!
# OEIS A248183: `a(n) = ⌊√(n²/2 + 1) - 1/2⌋`

A248183: `a(n)` is the least `k ≥ 1` such that `1/4 - Σ_{h=1..k} 1/(h(h+1)(h+2)) < 1/n²`.
The entry records the conjecture (R. Oudra, 2023)

> `a(n) = ⌊√(n²/2 + 1) - 1/2⌋` for `n > 1`.

**Theorem** (`A248183.a_eq`). For `n ≥ 2`, `(a n : ℤ) = ⌊√(n²/2 + 1) - 1/2⌋`.

*Proof* (project notes `growing_waves/dive/DIVE_NOTES.md`, R17). The sum telescopes:
`1/4 - S(k) = 1/(2(k+1)(k+2))`. So the condition at `k` is `n² < 2(k+1)(k+2)`, i.e.
`2n² + 1 < (2k+3)²`. The floor on the right is the `K` with `(2K+1)² ≤ 2n² + 4 < (2K+3)²`.
The two descriptions differ only if `(2k+3)² ∈ {2n²+2, 2n²+3, 2n²+4}`. An odd square is `1 mod 8`
and `2n² + 3` is `3` or `5 mod 8`, so this never happens.
-/

namespace A248183

open Finset

/-- The partial sum `Σ_{h=1..k} 1/(h(h+1)(h+2))`. -/
def S (k : ℕ) : ℚ := ∑ h ∈ Icc 1 k, 1 / ((h : ℚ) * (h + 1) * (h + 2))

/-- The defining condition of A248183 at `k`. -/
def P (n k : ℕ) : Prop := 1 ≤ k ∧ (1 : ℚ) / 4 - S k < 1 / (n : ℚ) ^ 2

instance (n : ℕ) : DecidablePred (P n) := fun k => by unfold P; infer_instance

lemma tail (k : ℕ) : (1 : ℚ) / 4 - S k = 1 / (2 * ((k : ℚ) + 1) * (k + 2)) := by
  induction k with
  | zero => simp [S]; norm_num
  | succ k ih =>
    have : S (k + 1) = S k + 1 / (((k + 1 : ℕ) : ℚ) * ((k + 1 : ℕ) + 1) * ((k + 1 : ℕ) + 2)) := by
      unfold S; rw [Finset.sum_Icc_succ_top (by omega)]
    rw [this, sub_add_eq_sub_sub, ih]
    push_cast
    field_simp
    ring

/-- The condition in integer form. -/
lemma P_iff {n k : ℕ} (hn : 1 ≤ n) : P n k ↔ 1 ≤ k ∧ 2 * n ^ 2 + 1 < (2 * k + 3) ^ 2 := by
  unfold P
  rw [tail]
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hk : (0 : ℚ) < 2 * ((k : ℚ) + 1) * (k + 2) := by positivity
  rw [div_lt_div_iff₀ hk (by positivity), one_mul, one_mul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : (n : ℚ) ^ 2 < 2 * (k + 1) * (k + 2) := h2
    have : n ^ 2 < 2 * (k + 1) * (k + 2) := by exact_mod_cast this
    nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : n ^ 2 < 2 * (k + 1) * (k + 2) := by nlinarith
    exact_mod_cast this

lemma exists_P {n : ℕ} (hn : 1 ≤ n) : ∃ k, P n k := by
  refine ⟨n ^ 2 + 1, (P_iff hn).2 ⟨by omega, ?_⟩⟩
  nlinarith

/-- OEIS A248183 (for `n ≥ 1`; the value at `n = 0` is set to `0`). -/
noncomputable def a (n : ℕ) : ℕ := if h : 1 ≤ n then Nat.find (exists_P h) else 0

lemma sq_mod_eight (m : ℕ) : m ^ 2 % 8 = 0 ∨ m ^ 2 % 8 = 1 ∨ m ^ 2 % 8 = 4 := by
  have h := Nat.mod_lt m (show 8 > 0 by norm_num)
  rw [Nat.pow_mod]
  interval_cases m % 8 <;> simp

lemma odd_sq_mod_eight (k : ℕ) : (2 * k + 3) ^ 2 % 8 = 1 := by
  have h := Nat.mod_lt k (show 4 > 0 by norm_num)
  have e : (2 * k + 3) % 8 = (2 * (k % 4) + 3) % 8 := by omega
  rw [Nat.pow_mod, e]
  interval_cases k % 4 <;> simp

/-- Oudra's conjecture for A248183. -/
theorem a_eq {n : ℕ} (hn : 2 ≤ n) :
    (a n : ℤ) = ⌊Real.sqrt ((n : ℝ) ^ 2 / 2 + 1) - 1 / 2⌋ := by
  have h1 : 1 ≤ n := by omega
  have hdef : a n = Nat.find (exists_P h1) := by simp [a, h1]
  set K := a n with hK
  have hspec := Nat.find_spec (exists_P h1)
  rw [← hdef, P_iff h1] at hspec
  obtain ⟨hK1, hup⟩ := hspec
  -- lower: `(2K+1)² ≤ 2n² + 4`
  have hlow : (2 * K + 1) ^ 2 ≤ 2 * n ^ 2 + 4 := by
    rcases Nat.eq_or_lt_of_le hK1 with h | h
    · rw [← h]; nlinarith
    · have hmin := Nat.find_min (exists_P h1) (show K - 1 < Nat.find (exists_P h1) by omega)
      rw [P_iff h1] at hmin
      have : ¬ (2 * n ^ 2 + 1 < (2 * (K - 1) + 3) ^ 2) := fun h' => hmin ⟨by omega, h'⟩
      have e : 2 * (K - 1) + 3 = 2 * K + 1 := by omega
      rw [e] at this
      omega
  -- upper: `2n² + 4 < (2K+3)²`
  have hup' : 2 * n ^ 2 + 4 < (2 * K + 3) ^ 2 := by
    have := odd_sq_mod_eight K
    rcases sq_mod_eight n with h | h | h <;> omega
  have hlowR : ((2 * K + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 + 4 := by exact_mod_cast hlow
  have hupR : 2 * (n : ℝ) ^ 2 + 4 < ((2 * K + 3 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hup'
  push_cast at hlowR hupR
  symm; rw [Int.floor_eq_iff]
  push_cast
  constructor
  · have : (K : ℝ) + 1 / 2 ≤ Real.sqrt ((n : ℝ) ^ 2 / 2 + 1) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    linarith
  · have : Real.sqrt ((n : ℝ) ^ 2 / 2 + 1) < (K : ℝ) + 3 / 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith
    linarith

end A248183
