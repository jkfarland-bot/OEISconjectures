import Mathlib

/-!
# OEIS A288966: the HyperbolaTiles iteration count is `n + lpf(n) - n/lpf(n) - 1`

A288966: `a(n)` is the number of iterations the "HyperbolaTiles" algorithm (Java program in the
entry) takes to factorize `n`. The entry records the conjecture (R. Oudra, 2024)

> `a(n) = n + A020639(n) - A032742(n) - 1` for `n > 1`,

where `A020639(n) = lpf(n)` is the least prime factor (`Nat.minFac n`) and `A032742(n) = n / lpf(n)`.

Below, `loop` is a line-by-line transcription of the Java loop, with an explicit fuel bound, and
`tiles n` runs it from the Java start state `i = x = y = p = 0`, `q = n`.

**Theorem** (`A288966.tiles_eq`). For `n ≥ 2`, `tiles n = some (n + n.minFac - n / n.minFac - 1)`.

*Proof* (project notes `growing_waves/dive/DIVE_NOTES.md`, R16). After the first iteration the
state is `p = 1`, `q = n - 1`, and from then on `x = n - pq - p` and `y = n - (p+1)q`. So each
iteration lowers `q` when `(p+1) q > n`, raises `p` when `(p+1) q < n`, and stops when
`(p+1) q = n`. The walk keeps `(p+1)(q+1) > n`, and `p` only passes `p + 1` when `(p+1) q < n <
(p+1)(q+1)`, so no `d ∈ [2, p+1]` divides `n`. Hence it stops exactly at `p + 1 = lpf(n)`,
`q = n / lpf(n)`, after `1 + (lpf(n) - 1) + (n - 1 - n/lpf(n))` iterations.
-/

namespace A288966

/-- One run of the Java `do ... while (q > 0)` loop, with fuel. State: counter `i`, then
`x, y, p, q`. Returns `some i` at the `break` (the printed count), `none` if the loop exits
through `q ≤ 0` or the fuel runs out. -/
def loop (n : ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → Option ℕ
  | 0, _, _, _, _, _ => none
  | fuel + 1, i, x, y, p, q =>
    if y < 0 then
      -- `x = y + q; q--;` then `y = x + p - q;`
      if 0 < q - 1 then loop n fuel (i + 1) (y + q) (y + q + p - (q - 1)) p (q - 1) else none
    else if 0 < y then
      -- `p++; x = y - p;` then `y = x + p - q;`
      if 0 < q then loop n fuel (i + 1) (y - (p + 1)) (y - (p + 1) + (p + 1) - q) (p + 1) q
      else none
    else
      -- `p++; x = 0; if (p != 1 || q == 1) break; q--;` then `y = x + p - q;`
      if p + 1 ≠ 1 ∨ q = 1 then some (i + 1)
      else if 0 < q - 1 then loop n fuel (i + 1) 0 (0 + (p + 1) - (q - 1)) (p + 1) (q - 1)
      else none
  termination_by fuel => fuel
  decreasing_by all_goals omega
  -- (`x` is never read before it is overwritten, but it is kept to mirror the program.)

/-- The HyperbolaTiles iteration count, run from the Java start state. -/
def tiles (n : ℕ) : Option ℕ := loop n (2 * n + 2) 0 0 0 0 n

/-- The data of the entry, `a(1..44)`. -/
example : (List.range 44).map (fun k => (tiles (k + 1)).getD 0) =
    [1, 2, 4, 3, 8, 4, 12, 5, 8, 6, 20, 7, 24, 8, 12, 9, 32, 10, 36, 11, 16, 12, 44, 13, 24, 14,
     20, 15, 56, 16, 60, 17, 24, 18, 32, 19, 72, 20, 28, 21, 80, 22, 84, 23] := by
  decide +kernel

/-- The main walk lemma, after the first iteration. -/
lemma walk (n : ℕ) (hn : 2 ≤ n) :
    ∀ (fuel i p q : ℕ) (x y : ℤ), 1 ≤ p → 1 ≤ q → n < (p + 1) * (q + 1) →
      (∀ d, 2 ≤ d → d ≤ p → ¬ d ∣ n) → p + 1 ≤ n.minFac →
      x = n - p * q - p → y = n - (p + 1) * q →
      (n.minFac - 1 - p) + (q - n / n.minFac) < fuel →
      loop n fuel i x y p q = some (i + (n.minFac - 1 - p) + (q - n / n.minFac) + 1) := by
  intro fuel
  induction fuel with
  | zero => intro i p q x y _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro i p q x y hp hq hI hD hP hx hy hf
    set P0 := n.minFac with hP0
    set m := n / P0 with hm
    have hP0pos : 0 < P0 := Nat.minFac_pos n
    have hnm : P0 * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hP0le : P0 ≤ n := Nat.minFac_le (by omega)
    -- `q ≥ m`
    have hqm : m ≤ q := by
      by_contra h
      push Not at h
      have : (p + 1) * (q + 1) ≤ P0 * m := Nat.mul_le_mul hP (by omega)
      omega
    rw [loop]
    rcases lt_trichotomy y 0 with hy0 | hy0 | hy0
    · -- `(p+1) q > n`: lower `q`
      rw [if_pos hy0]
      have hgt : n < (p + 1) * q := by
        have : (n : ℤ) < (p + 1) * q := by linarith
        exact_mod_cast this
      have hq2 : 2 ≤ q := by
        by_contra h
        have : q = 1 := by omega
        subst this
        omega
      have hqm' : m < q := by
        by_contra h
        push Not at h
        have : (p + 1) * q ≤ P0 * m := Nat.mul_le_mul hP h
        omega
      rw [if_pos (by push_cast; omega)]
      have := ih (i + 1) p (q - 1) (y + q) (y + q + p - (q - 1)) hp (by omega)
        (by rw [Nat.sub_add_cancel (by omega)]; exact hgt) hD hP
        (by rw [hy]; push_cast [show 1 ≤ q by omega]; ring)
        (by push_cast [show 1 ≤ q by omega]; rw [hy]; ring) (by omega)
      have e : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by push_cast [show 1 ≤ q by omega]; ring
      rw [e] at this
      rw [this]
      congr 1
      omega
    · -- `(p+1) q = n`: stop
      subst hy0
      rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
      have heq : n = (p + 1) * q := by
        have : (n : ℤ) = (p + 1) * q := by linarith
        exact_mod_cast this
      rw [if_pos (Or.inl (by omega))]
      have hdvd : p + 1 ∣ n := ⟨q, heq⟩
      have hle : P0 ≤ p + 1 := Nat.minFac_le_of_dvd (by omega) hdvd
      have hPeq : P0 = p + 1 := le_antisymm hle hP
      have hqeq : q = m := by
        rw [hm, hPeq, heq, Nat.mul_div_cancel_left _ (by omega)]
      rw [hPeq, ← hqeq]
      congr 1
      omega
    · -- `(p+1) q < n`: raise `p`
      rw [if_neg (not_lt.2 hy0.le), if_pos hy0, if_pos (by exact_mod_cast hq)]
      have hlt : (p + 1) * q < n := by
        have : ((p + 1) * q : ℤ) < n := by linarith
        exact_mod_cast this
      have hnd : ¬ (p + 1) ∣ n := by
        rintro ⟨k, hk⟩
        have h1 : q < k := by
          by_contra h; push Not at h
          have := Nat.mul_le_mul_left (p + 1) h
          omega
        have h2 : k < q + 1 := by
          by_contra h; push Not at h
          have := Nat.mul_le_mul_left (p + 1) h
          omega
        omega
      have hD' : ∀ d, 2 ≤ d → d ≤ p + 1 → ¬ d ∣ n := by
        intro d hd1 hd2
        rcases Nat.lt_or_ge d (p + 1) with h | h
        · exact hD d hd1 (by omega)
        · rw [show d = p + 1 by omega]; exact hnd
      have hP' : p + 1 + 1 ≤ P0 := by
        by_contra h
        push Not at h
        have h2 : 2 ≤ P0 := (Nat.minFac_prime (by omega)).two_le
        exact hD' P0 h2 (by omega) (Nat.minFac_dvd n)
      have := ih (i + 1) (p + 1) q (y - (p + 1)) (y - (p + 1) + (p + 1) - q) (by omega) hq
        (by nlinarith) hD' hP' (by rw [hy]; push_cast; ring) (by rw [hy]; push_cast; ring)
        (by omega)
      push_cast at this
      rw [this]
      congr 1
      omega

/-- Oudra's conjecture for A288966: the program stops after `n + lpf(n) - n/lpf(n) - 1`
iterations. -/
theorem tiles_eq {n : ℕ} (hn : 2 ≤ n) : tiles n = some (n + n.minFac - n / n.minFac - 1) := by
  have hP0 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hP0le : n.minFac ≤ n := Nat.minFac_le (by omega)
  have hm : n / n.minFac ≤ n - 1 := by
    have := Nat.div_le_div_left (a := n) hP0 (show 0 < 2 by norm_num)
    have : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
    omega
  unfold tiles
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by ring, loop]
  rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
  have c1 : ¬ ((0 : ℤ) + 1 ≠ 1 ∨ (n : ℤ) = 1) := by omega
  have c2 : (0 : ℤ) < (n : ℤ) - 1 := by omega
  rw [if_neg c1, if_pos c2]
  have := walk n hn (2 * n + 1) (0 + 1) 1 (n - 1) 0 (0 + (0 + 1) - ((n : ℤ) - 1)) le_rfl
    (by omega) (by rw [Nat.sub_add_cancel (by omega)]; omega)
    (fun d h1 h2 => by omega) hP0 (by push_cast [show 1 ≤ n by omega]; ring)
    (by push_cast [show 1 ≤ n by omega]; ring) (by have h1 := hP0le; have h2 := hm; generalize n / n.minFac = m at *; generalize n.minFac = P at *; omega)
  have e : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by push_cast [show 1 ≤ n by omega]; ring
  rw [e] at this
  push_cast at this ⊢
  rw [this]
  congr 1
  omega

end A288966
