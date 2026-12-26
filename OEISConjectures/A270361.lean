import Mathlib

/-!
# OEIS A270361: at most one odd prime `q < p` with `p q - 1` a square

A270361 lists the odd primes `p` for which there is an odd prime `q < p` with `p q - 1` a square.
The entry records the conjecture (2016):

> For any odd prime `p` there is at most one odd prime `q`, with `q < p`, for which `p q - 1` is a square.

**Theorem** (`A270361.unique_q`). The conjecture holds.

*Proof.* Write `p q = x² + 1`. Since `p q` is odd, `x` is even. Since `x² < p q < p²`, `x < p`.
If `p q₁ = x₁² + 1` and `p q₂ = x₂² + 1`, then `p ∣ (x₁ - x₂)(x₁ + x₂)`. The first factor has absolute
value `< p`, and the second is even, positive and `< 2p`, so it cannot equal the odd prime `p`.
Hence `x₁ = x₂` and `q₁ = q₂`.

Source: project notes `growing_waves/dive/DIVE_NOTES.md`, result R1 (17 Dec 2026).
-/

namespace A270361

/-- A square root of `p q - 1` is even when `p q` is odd. -/
lemma even_of_odd {p q x : ℕ} (hp : Odd p) (hq : Odd q) (h : p * q = x ^ 2 + 1) : Even x := by
  rcases Nat.even_or_odd x with hx | hx
  · exact hx
  · exfalso
    have h1 : Odd (p * q) := hp.mul hq
    have h2 : Even (x ^ 2 + 1) := by
      have : Odd (x ^ 2) := hx.pow
      exact this.add_one
    rw [h] at h1
    exact (Nat.not_even_iff_odd.mpr h1) h2

/-- A square root of `p q - 1` with `q < p` is below `p`. -/
lemma lt_of_sq {p q x : ℕ} (hq : q < p) (h : p * q = x ^ 2 + 1) : x < p := by
  by_contra hx
  push Not at hx
  have h1 : p * p ≤ x * x := Nat.mul_le_mul hx hx
  have h2 : p * q < p * p := by
    have : 0 < p := by omega
    exact Nat.mul_lt_mul_of_pos_left hq this
  nlinarith

/-- **A270361 conjecture.** For an odd prime `p`, two odd primes `q₁, q₂ < p` with `p qᵢ - 1`
a square are equal. (Primality of `q₁, q₂` is not even needed: oddness suffices.) -/
theorem unique_q {p q₁ q₂ x₁ x₂ : ℕ} (hp : p.Prime) (hp2 : Odd p) (hq₁ : Odd q₁) (hq₂ : Odd q₂)
    (hlt₁ : q₁ < p) (hlt₂ : q₂ < p) (h₁ : p * q₁ = x₁ ^ 2 + 1) (h₂ : p * q₂ = x₂ ^ 2 + 1) :
    q₁ = q₂ := by
  have e₁ := even_of_odd hp2 hq₁ h₁
  have e₂ := even_of_odd hp2 hq₂ h₂
  have l₁ := lt_of_sq hlt₁ h₁
  have l₂ := lt_of_sq hlt₂ h₂
  -- `p ∣ (x₁ - x₂) (x₁ + x₂)` in `ℤ`
  have hdvd : (p : ℤ) ∣ ((x₁ : ℤ) - x₂) * ((x₁ : ℤ) + x₂) := by
    refine ⟨(q₁ : ℤ) - q₂, ?_⟩
    have h₁' : (p : ℤ) * q₁ = (x₁ : ℤ) ^ 2 + 1 := by exact_mod_cast h₁
    have h₂' : (p : ℤ) * q₂ = (x₂ : ℤ) ^ 2 + 1 := by exact_mod_cast h₂
    linear_combination h₂' - h₁'
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hx : x₁ = x₂ := by
    rcases hpZ.dvd_or_dvd hdvd with h | h
    · -- `|x₁ - x₂| < p`
      obtain ⟨c, hc⟩ := h
      have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
      have hl1 : (x₁ : ℤ) < p := by exact_mod_cast l₁
      have hl2 : (x₂ : ℤ) < p := by exact_mod_cast l₂
      have hc0 : c = 0 := by
        rcases lt_trichotomy c 0 with hc' | hc' | hc'
        · have : (p : ℤ) * c ≤ -p := by nlinarith
          have : (0 : ℤ) ≤ x₁ := by positivity
          linarith
        · exact hc'
        · have : (p : ℤ) ≤ p * c := by nlinarith
          have : (0 : ℤ) ≤ x₂ := by positivity
          linarith
      subst hc0
      have : (x₁ : ℤ) = x₂ := by linarith
      exact_mod_cast this
    · -- `x₁ + x₂` is even and `< 2p`; it is `0` or `p`, and `p` is odd
      obtain ⟨c, hc⟩ := h
      have hs : x₁ + x₂ = p * c.toNat := by
        have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
        have hc0 : 0 ≤ c := by
          by_contra hneg
          push Not at hneg
          have : (p : ℤ) * c < 0 := by nlinarith
          have : (0 : ℤ) ≤ (x₁ : ℤ) + x₂ := by positivity
          linarith
        have : ((x₁ + x₂ : ℕ) : ℤ) = ((p * c.toNat : ℕ) : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg hc0]; linarith
        exact_mod_cast this
      have hlt : x₁ + x₂ < 2 * p := by omega
      have hct : c.toNat < 2 := by
        by_contra hge
        push Not at hge
        have : p * 2 ≤ p * c.toNat := Nat.mul_le_mul_left p hge
        omega
      interval_cases hcv : c.toNat
      · -- both zero: then `p q₁ = 1`, impossible
        have : x₁ = 0 := by omega
        subst this
        have := hp.two_le
        have : 2 ≤ p * q₁ := by
          have : 1 ≤ q₁ := by rcases hq₁ with ⟨k, rfl⟩; omega
          nlinarith
        omega
      · -- `x₁ + x₂ = p` with both even: contradiction with `p` odd
        exfalso
        have : Even (x₁ + x₂) := e₁.add e₂
        rw [hs, mul_one] at this
        exact (Nat.not_even_iff_odd.mpr hp2) this
  subst hx
  have hp0 : 0 < p := hp.pos
  have : p * q₁ = p * q₂ := by rw [h₁, h₂]
  exact Nat.eq_of_mul_eq_mul_left hp0 this

end A270361
