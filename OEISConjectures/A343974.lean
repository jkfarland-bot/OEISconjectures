import Mathlib

/-!
# OEIS A343974: one inclusion of the conjectured description

A343974 lists the even numbers `k` such that the sets of primes occurring in the Goldbach
representations of `k` and of `k + 2` (as sums of two odd primes) do not intersect.
The entry (G. Kalogeropoulos, 2021) records the unsigned conjecture that `a(n) ≡ 2 (mod 6)` with
`a(n) - 3` not prime, and H. Pfoertner (2021) added the conjectured formula

> `a(n) = 6·A046953(n) + 2`,

where A046953 lists the `m` with `6m - 1` composite. Together they say that A343974 is exactly
the set of `k ≡ 2 (mod 6)`, `k ≥ 8`, with `k - 3` not prime.

**Theorem** (`mem_of_mod_six`). Every `k` with `k ≡ 2 (mod 6)` and `k - 3` not prime is in
A343974. This is one of the two inclusions of the conjectured description. (For `k = 2` both sets are empty, a degenerate case; the
next candidates `8, 14, …, 32` all have `k - 3` prime, so the description starts at `38`.) (The other inclusion, that
every term is `≡ 2 (mod 6)` with `k - 3` composite, is not proved.)

*Proof (mod-3 rigidity).* A common prime `s` would make `s`, `k - s` and `k + 2 - s` all prime.
For `k ≡ 2 (mod 6)` these three numbers are `s`, `2 - s`, `1 - s` modulo `3`, so one of them is
divisible by `3`, hence equals `3`. `s = 3` or `k - s = 3` makes `k - 3` prime, and `k + 2 - s = 3`
makes `s = k - 1 ≡ 1 (mod 6)` and `k - s = 1`, not prime.

Source: Process v19 pilot (26 Dec 2026), Theorem B; also in `GoldbachObservations/Lattice.lean`.
-/

namespace A343974

open Finset

/-- The primes occurring in the Goldbach representations of `k` as a sum of two odd primes. -/
def goldbachSet (k : ℕ) : Finset ℕ :=
  (range k).filter (fun s => s.Prime ∧ Odd s ∧ (k - s).Prime ∧ Odd (k - s))

/-- Membership in A343974. -/
def InA343974 (k : ℕ) : Prop := Even k ∧ Disjoint (goldbachSet k) (goldbachSet (k + 2))

lemma eq_three_of_mod {n : ℕ} (hn : n.Prime) (h : n % 3 = 0) : n = 3 :=
  ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hn).mp (Nat.dvd_of_mod_eq_zero h)).symm

/-- **Mod-3 rigidity.** If `k ≡ 2 (mod 6)` and `s`, `k - s`, `k + 2 - s` are all prime (`s < k`),
then `s = 3` or `s = k - 3`. -/
theorem rigidity {k s : ℕ} (hk : k % 6 = 2) (hs : s.Prime) (hsk : s < k) (hu : (k - s).Prime)
    (hw : (k + 2 - s).Prime) : s = 3 ∨ s = k - 3 := by
  have hu2 := hu.two_le
  have : s % 3 = 0 ∨ (k - s) % 3 = 0 ∨ (k + 2 - s) % 3 = 0 := by omega
  rcases this with h | h | h
  · exact Or.inl (eq_three_of_mod hs h)
  · have := eq_three_of_mod hu h; omega
  · have := eq_three_of_mod hw h; omega

/-- **One inclusion of the A343974 conjecture.** If `k ≡ 2 (mod 6)` and `k - 3` is not
prime, then `k` is in A343974. -/
theorem mem_of_mod_six {k : ℕ} (hk : k % 6 = 2) (h3 : ¬ (k - 3).Prime) :
    InA343974 k := by
  refine ⟨⟨k / 2, by omega⟩, ?_⟩
  rw [disjoint_left]
  intro s hs hs'
  simp only [goldbachSet, mem_filter, mem_range] at hs hs'
  obtain ⟨hsk, hsp, -, hup, -⟩ := hs
  obtain ⟨-, -, -, hwp, -⟩ := hs'
  rcases rigidity hk hsp hsk hup hwp with h | h
  · subst h; exact h3 hup
  · rw [h] at hsp; exact h3 hsp

/-- Sanity check: `80` (the example in the entry) and `38` (the first term) are in A343974. -/
example : InA343974 38 := mem_of_mod_six (by norm_num) (by norm_num)

example : InA343974 80 := mem_of_mod_six (by norm_num) (by norm_num)

end A343974
