import Mathlib

/-!
# OEIS A394399: twin-prime averages `k` with `gcd(k, σ(k)) = 3` are twice squares

A394399 lists the numbers `k` in A014574 (averages of twin prime pairs, so `k - 1` and `k + 1` are
both prime) with `gcd(k, σ(k)) = 3`. The entry records the conjecture (2026):

> All terms are of the form `2 m²`.

**Theorem** (`A394399.twice_square`). The conjecture holds.

*Proof.* `k` is even (otherwise `k ± 1` are two even primes). Since `gcd(k, σ(k)) = 3` is odd,
`σ(k)` is odd, so `k = m²` or `k = 2 m²` (classical; proved below from multiplicativity of `σ`).
If `k = m²` then `k - 1 = (m - 1)(m + 1)` is prime only for `m = 2`, and `gcd(4, σ(4)) = gcd(4, 7) = 1`.

The classical lemma (`odd_sigma`): if `σ(n)` is odd then `n = m²` or `n = 2 m²`. Write `n = 2ᵃ u`
with `u` odd. Then `σ(u)` is odd, and for odd `u` this forces `u` to be a square: for an odd prime
power `σ(pᵉ) = 1 + p + ⋯ + pᵉ ≡ e + 1 (mod 2)`, and `σ` is multiplicative.

Source: project notes `growing_waves/dive/DIVE_NOTES.md`, result R2 (17 Dec 2026).
-/

namespace A394399

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- `∑_{i ≤ e} pⁱ` has the parity of `e + 1` when `p` is odd. -/
lemma geom_sum_mod_two {p : ℕ} (hp : Odd p) (e : ℕ) :
    (∑ i ∈ range (e + 1), p ^ i) % 2 = (e + 1) % 2 := by
  rw [Finset.sum_nat_mod]
  have : ∀ i ∈ range (e + 1), p ^ i % 2 = 1 := fun i _ => by
    simp [Nat.pow_mod, Nat.odd_iff.mp hp]
  rw [Finset.sum_congr rfl this]
  simp

/-- For odd `u`, if `σ(u)` is odd then `u` is a perfect square. -/
lemma isSquare_of_odd {u : ℕ} : Odd u → Odd (σ 1 u) → IsSquare u := by
  induction u using Nat.recOnPrimeCoprime with
  | zero => intro h; exact absurd h (by decide)
  | prime_pow p e hp =>
    intro hu hs
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact ⟨1, by simp⟩
    · have hpo : Odd p := by
        rcases hp.eq_two_or_odd' with rfl | h
        · exfalso
          have : Even (2 ^ e) := (Nat.even_pow' (by omega)).2 even_two
          exact (Nat.not_even_iff_odd.2 hu) this
        · exact h
      rw [sigma_one_apply_prime_pow hp] at hs
      have h1 := geom_sum_mod_two hpo e
      rw [Nat.odd_iff.mp hs] at h1
      have he2 : e % 2 = 0 := by omega
      exact ⟨p ^ (e / 2), by rw [← pow_add]; congr 1; omega⟩
  | coprime a b ha hb hab iha ihb =>
    intro hu hs
    rw [isMultiplicative_sigma.map_mul_of_coprime hab] at hs
    have hao : Odd a := (Nat.odd_mul.mp hu).1
    have hbo : Odd b := (Nat.odd_mul.mp hu).2
    obtain ⟨r, hr⟩ := iha hao (Nat.odd_mul.mp hs).1
    obtain ⟨s, hs'⟩ := ihb hbo (Nat.odd_mul.mp hs).2
    exact ⟨r * s, by rw [hr, hs']; ring⟩

/-- `σ(2ᵃ)` is odd. -/
lemma odd_sigma_two_pow (a : ℕ) : Odd (σ 1 (2 ^ a)) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ]
    exact ih.add_even ((Nat.even_pow' (by omega)).2 even_two)

/-- **Classical lemma.** If `σ(n)` is odd (and `n ≠ 0`) then `n = m²` or `n = 2 m²`. -/
theorem odd_sigma {n : ℕ} (hn : n ≠ 0) (hs : Odd (σ 1 n)) :
    ∃ m, n = m ^ 2 ∨ n = 2 * m ^ 2 := by
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hcop : Nat.Coprime (2 ^ a) u := Nat.Coprime.pow_left a ((Nat.coprime_two_left).mpr hu)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop] at hs
  obtain ⟨s, hs'⟩ := isSquare_of_odd hu (Nat.odd_mul.mp hs).2
  rcases Nat.even_or_odd a with ⟨c, hc⟩ | ⟨c, hc⟩
  · refine ⟨2 ^ c * s, Or.inl ?_⟩
    rw [hc, hs']; ring
  · refine ⟨2 ^ c * s, Or.inr ?_⟩
    rw [hc, hs']; ring

/-- **A394399 conjecture.** If `k - 1` and `k + 1` are prime and `gcd(k, σ(k)) = 3`, then
`k = 2 m²` for some `m`. -/
theorem twice_square {k : ℕ} (h1 : (k - 1).Prime) (h2 : (k + 1).Prime)
    (hg : Nat.gcd k (σ 1 k) = 3) : ∃ m, k = 2 * m ^ 2 := by
  have hk3 : 3 ≤ k := by have := h1.two_le; omega
  -- `k` is even
  have hke : Even k := by
    rcases Nat.even_or_odd k with h | h
    · exact h
    · exfalso
      have he : Even (k - 1) := by
        rcases h with ⟨c, hc⟩; exact ⟨c, by omega⟩
      have := h1.eq_two_or_odd'
      rcases this with h' | h'
      · -- `k = 3`, then `k + 1 = 4` is not prime
        have : k + 1 = 4 := by omega
        rw [this] at h2; exact absurd h2 (by decide)
      · exact (Nat.not_even_iff_odd.2 h') he
  -- `σ(k)` is odd
  have hso : Odd (σ 1 k) := by
    rcases Nat.even_or_odd (σ 1 k) with h | h
    · exfalso
      have : 2 ∣ Nat.gcd k (σ 1 k) := Nat.dvd_gcd (even_iff_two_dvd.mp hke) (even_iff_two_dvd.mp h)
      rw [hg] at this; omega
    · exact h
  obtain ⟨m, hm | hm⟩ := odd_sigma (by omega) hso
  · exfalso
    -- `k = m²`; then `k - 1 = (m - 1)(m + 1)` forces `m = 2`
    have hm2 : 2 ≤ m := by
      by_contra h; push Not at h; interval_cases m <;> omega
    have hfac : k - 1 = (m - 1) * (m + 1) := by
      rw [hm]
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring_nf; omega
    have hdvd : (m - 1) ∣ k - 1 := ⟨m + 1, hfac⟩
    rcases (Nat.dvd_prime h1).mp hdvd with h | h
    · have : m = 2 := by omega
      subst this
      have : k = 4 := by rw [hm]; norm_num
      subst this
      rw [show σ 1 4 = 7 by decide] at hg
      norm_num at hg
    · have : m + 1 = 1 := by
        have hpos : 0 < m - 1 := by omega
        have h' := hfac; rw [← h] at h'
        have : (m - 1) * 1 = (m - 1) * (m + 1) := by rw [mul_one]; exact h'
        exact (Nat.eq_of_mul_eq_mul_left hpos this).symm
      omega
  · exact ⟨m, hm⟩

end A394399
