import Mathlib

/-!
# OEIS A248186: `a(n) = ⌊r n + r²/n - 1⌋` with `r = 3^(-1/3)`

A248186: `a(n)` is the least `k ≥ 1` such that
`1/18 - Σ_{h=1..k} 1/(h(h+1)(h+2)(h+3)) < 1/n³`. The entry records the conjecture (R. Oudra, 2023)

> `a(n) = ⌊r n + r²/n - 1⌋` with `r = 3^(-1/3)`, for `n > 2`.

**Theorem** (`A248186.a_eq`). For `n ≥ 3`, `(a n : ℤ) = ⌊r n + r²/n - 1⌋`.

*Proof* (project notes `growing_waves/dive/DIVE_NOTES.md`, R18). The sum telescopes:
`1/18 - T(k) = 1/(3(k+1)(k+2)(k+3))`, so the condition at `k` is `n³ < 3 g(k+2)` with
`g(t) = t³ - t`. Put `x = r n` (so `x³ = n³/3`) and `t₀ = x + 1/(3x) = r n + r²/n`. Then exactly
`g(t₀) = x³ + 1/(27 x³) = n³/3 + 1/(9 n³)`. Let `K = a(n)` and `m = K + 2`. Since `3 g(m)` is an
integer `> n³`, `g(m) ≥ n³/3 + 1/3 > g(t₀)`, so `t₀ < m` (`g` is increasing on `[1, ∞)`). By
minimality `g(m - 1) ≤ n³/3 < g(t₀)` (or `K = 1` and `t₀ > 2` directly), so `m - 1 ≤ t₀`. Hence
`K ≤ t₀ - 1 < K + 1`. (This argument does not need the irrationality of `r`.)
-/

namespace A248186

open Finset

/-- The partial sum `Σ_{h=1..k} 1/(h(h+1)(h+2)(h+3))`. -/
def T (k : ℕ) : ℚ := ∑ h ∈ Icc 1 k, 1 / ((h : ℚ) * (h + 1) * (h + 2) * (h + 3))

/-- The defining condition of A248186 at `k`. -/
def P (n k : ℕ) : Prop := 1 ≤ k ∧ (1 : ℚ) / 18 - T k < 1 / (n : ℚ) ^ 3

instance (n : ℕ) : DecidablePred (P n) := fun k => by unfold P; infer_instance

lemma tail (k : ℕ) : (1 : ℚ) / 18 - T k = 1 / (3 * ((k : ℚ) + 1) * (k + 2) * (k + 3)) := by
  induction k with
  | zero => simp [T]; norm_num
  | succ k ih =>
    have : T (k + 1) = T k + 1 / (((k + 1 : ℕ) : ℚ) * ((k + 1 : ℕ) + 1) * ((k + 1 : ℕ) + 2) *
        ((k + 1 : ℕ) + 3)) := by
      unfold T; rw [Finset.sum_Icc_succ_top (by omega)]
    rw [this, sub_add_eq_sub_sub, ih]
    push_cast
    field_simp
    ring

/-- The condition in integer form. -/
lemma P_iff {n k : ℕ} (hn : 1 ≤ n) : P n k ↔ 1 ≤ k ∧ n ^ 3 < 3 * (k + 1) * (k + 2) * (k + 3) := by
  unfold P
  rw [tail]
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hk : (0 : ℚ) < 3 * ((k : ℚ) + 1) * (k + 2) * (k + 3) := by positivity
  rw [div_lt_div_iff₀ hk (by positivity), one_mul, one_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by exact_mod_cast h2⟩

lemma exists_P {n : ℕ} (hn : 1 ≤ n) : ∃ k, P n k := by
  refine ⟨n ^ 3, (P_iff hn).2 ⟨Nat.one_le_pow _ _ hn, ?_⟩⟩
  have : n ^ 3 + 1 ≤ (n ^ 3 + 1) * (3 * (n ^ 3 + 2) * (n ^ 3 + 3)) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  calc n ^ 3 < n ^ 3 + 1 := by omega
    _ ≤ _ := this
    _ = 3 * (n ^ 3 + 1) * (n ^ 3 + 2) * (n ^ 3 + 3) := by ring

/-- OEIS A248186 (for `n ≥ 1`; the value at `n = 0` is set to `0`). -/
noncomputable def a (n : ℕ) : ℕ := if h : 1 ≤ n then Nat.find (exists_P h) else 0

/-- `g(t) = t³ - t` is strictly increasing on `[1, ∞)`. -/
lemma g_lt {s t : ℝ} (hs : 1 ≤ s) (hst : s < t) : s ^ 3 - s < t ^ 3 - t := by
  nlinarith [mul_pos (sub_pos.2 hst) (show (0 : ℝ) < s ^ 2 + s * t + t ^ 2 - 1 by nlinarith)]

/-- The constant `r = 3^(-1/3)`. -/
noncomputable def r : ℝ := (3 : ℝ) ^ (-(1 / 3 : ℝ))

/-- Oudra's conjecture for A248186. -/
theorem a_eq {n : ℕ} (hn : 3 ≤ n) : (a n : ℤ) = ⌊r * n + r ^ 2 / n - 1⌋ := by
  have h1 : 1 ≤ n := by omega
  have hdef : a n = Nat.find (exists_P h1) := by simp [a, h1]
  set K := a n with hK
  have hspec := Nat.find_spec (exists_P h1)
  rw [← hdef, P_iff h1] at hspec
  obtain ⟨hK1, hup⟩ := hspec
  -- the cube root `c = 3^(1/3)`, with `r = 1/c`
  set c : ℝ := (3 : ℝ) ^ (1 / 3 : ℝ) with hc
  have hc0 : 0 < c := by positivity
  have hc3 : c ^ 3 = 3 := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hrc : r = c⁻¹ := by rw [r, Real.rpow_neg (by norm_num)]
  have hc15 : c < 3 / 2 := by nlinarith [sq_nonneg (c - 3 / 2), sq_nonneg c]
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set x : ℝ := n / c with hx
  have hx0 : 0 < x := by positivity
  have hx3 : x ^ 3 = (n : ℝ) ^ 3 / 3 := by rw [hx, div_pow, hc3]
  have hx2 : 2 < x := by rw [hx, lt_div_iff₀ hc0]; linarith
  -- `t₀ = x + 1/(3x)`
  have ht0 : r * n + r ^ 2 / n = x + 1 / (3 * x) := by
    rw [hrc, hx]
    field_simp
    first | linear_combination hc3 | linear_combination -hc3
  set t0 := x + 1 / (3 * x) with ht0def
  have ht0x : x < t0 := by rw [ht0def]; have : 0 < 1 / (3 * x) := by positivity
                           linarith
  -- the exact identity `g(t₀) = n³/3 + 1/(9 n³)`
  have hg : t0 ^ 3 - t0 = (n : ℝ) ^ 3 / 3 + 1 / (9 * (n : ℝ) ^ 3) := by
    have e1 : t0 ^ 3 - t0 = x ^ 3 + 1 / (27 * x ^ 3) := by
      rw [ht0def]; field_simp; ring
    rw [e1, hx3]; field_simp; ring
  have hsmall : 1 / (9 * (n : ℝ) ^ 3) < 1 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num) hnR 3]
  -- upper bound `t₀ < K + 2`
  have hupR : ((n : ℝ) ^ 3 + 1) / 3 ≤ ((K : ℝ) + 2) ^ 3 - (K + 2) := by
    have : n ^ 3 + 1 ≤ 3 * (K + 1) * (K + 2) * (K + 3) := hup
    have : (n : ℝ) ^ 3 + 1 ≤ 3 * ((K : ℝ) + 1) * (K + 2) * (K + 3) := by exact_mod_cast this
    nlinarith
  have hlt : t0 < (K : ℝ) + 2 := by
    by_contra hcon
    push Not at hcon
    rcases eq_or_lt_of_le hcon with h | h
    · rw [← h] at hg; linarith
    · have := g_lt (show (1 : ℝ) ≤ K + 2 by linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]) h
      linarith
  -- lower bound `K + 1 ≤ t₀`
  have hge : (K : ℝ) + 1 ≤ t0 := by
    rcases Nat.eq_or_lt_of_le hK1 with h | h
    · rw [← h]; push_cast; linarith
    · have hmin := Nat.find_min (exists_P h1) (show K - 1 < Nat.find (exists_P h1) by omega)
      rw [P_iff h1] at hmin
      have hle : 3 * (K - 1 + 1) * (K - 1 + 2) * (K - 1 + 3) ≤ n ^ 3 := by
        by_contra h'; exact hmin ⟨by omega, by omega⟩
      have e : K - 1 + 1 = K := by omega
      rw [e, show K - 1 + 2 = K + 1 by omega, show K - 1 + 3 = K + 2 by omega] at hle
      have hleR : 3 * (K : ℝ) * (K + 1) * (K + 2) ≤ (n : ℝ) ^ 3 := by exact_mod_cast hle
      by_contra hcon
      push Not at hcon
      have := g_lt (by linarith) hcon
      have : 1 / (9 * (n : ℝ) ^ 3) > 0 := by positivity
      nlinarith
  rw [ht0]
  symm
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

end A248186
