import Mathlib

/-!
# OEIS A274010: the Stechkin function equals `τ(n) + τ(n-1) - 2`

A274010 (Boris Stechkin function): `a(n)` is the number of `m` with `2 ≤ m ≤ n` such that
`⌊n(m-1)/m⌋` is divisible by `m - 1`. The entry records the conjecture (R. Oudra, 2020)

> `a(n) = τ(n) + τ(n-1) - 2` for `n ≥ 2`,

where `τ` is the number of divisors. (R. Israel added a proof to the entry on 20 Dec 2026; the proof
below was found independently on 18 Dec 2026, project notes `growing_waves/dive/DIVE_NOTES.md`, R15.)

**Theorem** (`A274010.a_eq`). For `n ≥ 2`, `a n + 2 = τ(n) + τ(n - 1)`.

*Proof.* Write `n = q m + r` with `0 ≤ r < m`. Then `⌊n(m-1)/m⌋ = q(m-1)` if `r = 0` and
`q(m-1) + (r-1)` if `r ≥ 1`. Since `0 ≤ r - 1 < m - 1`, it is divisible by `m - 1` exactly when
`r ∈ {0, 1}`, i.e. when `m ∣ n` or `m ∣ n - 1`. For `m ≥ 2` these are exclusive. Counting the
divisors `≥ 2` of `n` and of `n - 1` gives `(τ(n) - 1) + (τ(n-1) - 1)`.
-/

namespace A274010

open Finset

/-- OEIS A274010. -/
def a (n : ℕ) : ℕ := ((Icc 2 n).filter (fun m => (m - 1) ∣ n * (m - 1) / m)).card

/-- The key criterion: for `m ≥ 2`, `m - 1 ∣ ⌊n(m-1)/m⌋` iff `n mod m ∈ {0, 1}`. -/
lemma key {n m : ℕ} (hm : 2 ≤ m) : (m - 1) ∣ n * (m - 1) / m ↔ n % m = 0 ∨ n % m = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  simp only [Nat.add_sub_cancel]
  have hn := Nat.div_add_mod n (k + 1)
  have hr := Nat.mod_lt n (show 0 < k + 1 by omega)
  set q := n / (k + 1)
  set r := n % (k + 1)
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · -- `r = 0`
    have : n * k / (k + 1) = q * k := by
      have e : n * k = (k + 1) * (q * k) := by rw [← hn, h0]; ring
      rw [e, Nat.mul_div_cancel_left _ (by omega)]
    rw [this]
    simp [h0]
  · -- `r = s + 1`
    obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have hsk : s < k := by omega
    have e : n * k = (k + 1) * (q * k + s) + (k - s) := by
      zify [hsk.le]
      have : (n : ℤ) = (k + 1) * q + (s + 1) := by
        have := hn; rw [hs] at this; exact_mod_cast this.symm
      rw [this]; ring
    have hdiv : n * k / (k + 1) = q * k + s := by
      rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    rw [hdiv, Nat.dvd_add_right (Dvd.intro_left q rfl)]
    constructor
    · intro hd
      have : s = 0 := Nat.eq_zero_of_dvd_of_lt hd hsk
      right; omega
    · rintro (h | h)
      · omega
      · have : s = 0 := by omega
        rw [this]; exact dvd_zero k

/-- The counted set is the union of the divisors `≥ 2` of `n` and of `n - 1`. -/
lemma filter_eq {n : ℕ} (hn : 2 ≤ n) :
    (Icc 2 n).filter (fun m => (m - 1) ∣ n * (m - 1) / m) =
      (n.divisors.erase 1) ∪ ((n - 1).divisors.erase 1) := by
  ext m
  simp only [mem_filter, mem_Icc, mem_union, mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h2, hmn⟩, hd⟩
    rcases (key h2).1 hd with h | h
    · left; exact ⟨by omega, Nat.dvd_of_mod_eq_zero h, by omega⟩
    · right
      refine ⟨by omega, ?_, by omega⟩
      have : (n - 1) % m = 0 := by
        have := Nat.div_add_mod n m
        rw [h] at this
        rw [← this, Nat.add_sub_cancel, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
  · rintro (⟨h1, hd, -⟩ | ⟨h1, hd, -⟩)
    · have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hd (by omega)
      refine ⟨⟨by omega, Nat.le_of_dvd (by omega) hd⟩, (key (by omega)).2 (Or.inl ?_)⟩
      exact Nat.mod_eq_zero_of_dvd hd
    · have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hd (by omega)
      have hle : m ≤ n - 1 := Nat.le_of_dvd (by omega) hd
      refine ⟨⟨by omega, by omega⟩, (key (by omega)).2 (Or.inr ?_)⟩
      obtain ⟨c, hc⟩ := hd
      have : n = m * c + 1 := by omega
      rw [this, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)]

/-- **A274010 conjecture.** For `n ≥ 2`, `a(n) = τ(n) + τ(n-1) - 2`. -/
theorem a_eq {n : ℕ} (hn : 2 ≤ n) :
    a n + 2 = n.divisors.card + (n - 1).divisors.card := by
  rw [a, filter_eq hn, card_union_of_disjoint]
  · rw [card_erase_of_mem (by simp; omega), card_erase_of_mem (by simp; omega)]
    have h1 : 1 ≤ n.divisors.card := card_pos.2 ⟨1, by simp; omega⟩
    have h2 : 1 ≤ (n - 1).divisors.card := card_pos.2 ⟨1, by simp; omega⟩
    omega
  · rw [disjoint_left]
    intro m hm hm'
    simp only [mem_erase, Nat.mem_divisors] at hm hm'
    have h := (Nat.dvd_sub hm.2.1 hm'.2.1)
    rw [show n - (n - 1) = 1 by omega] at h
    exact hm.1 (Nat.eq_one_of_dvd_one h)

/-- The formula in the OEIS form, with natural subtraction. -/
theorem a_eq' {n : ℕ} (hn : 2 ≤ n) :
    a n = n.divisors.card + (n - 1).divisors.card - 2 := by
  have := a_eq hn; omega

/-- Sanity check against the OEIS data: `a(2), …, a(12) = 1, 2, 3, 3, 4, 4, 4, 5, 5, 4, 6`. -/
example : (List.range 11).map (fun i => a (i + 2)) = [1, 2, 3, 3, 4, 4, 4, 5, 5, 4, 6] := by
  decide

end A274010
