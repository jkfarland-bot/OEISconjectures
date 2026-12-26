import Mathlib

/-!
# OEIS A208895: Neri's formula via the Jordan totient

A208895: `a(n)` is the number of solutions of `x² + y² + z² + t² ≡ 1 (mod n)`. The entry records the
conjecture (G. Neri, 2018)

> `a(n) = n · Σ_{d ∣ 2n} d² μ(2n/d) / 3`, i.e. `a(n) = n J₂(2n) / 3` with `J₂` the Jordan totient.

The entry also records a proved formula (L. Tóth, *Counting solutions of quadratic congruences in
several variables revisited*, J. Integer Seq. 17 (2014); in the multiplicative form given by
A. Eldar and P. Bala): `a(n) = n³ ∏_{p ∣ n, p odd} (1 - 1/p²)`.

Following the conventions of this repository, Tóth's theorem is stated as a named hypothesis
`TothFormula` and not proved here.

**Theorem** (`A208895.neri`). Under `TothFormula`, for `n ≥ 1`,
`a(n) = n · Σ_{d ∣ 2n} d² μ(2n/d) / 3`.

*Proof* (project notes `growing_waves/dive/DIVE_NOTES.md`, R13). `J₂ = pow 2 * μ` is multiplicative
with `J₂(p^k) = p^{2k} - p^{2k-2}`, so `J₂(m) = m² ∏_{p ∣ m} (1 - 1/p²)` (`J_eq_G`). Then
`J₂(2n) = 4n² · (3/4) · ∏_{p ∣ n, p odd} (1 - 1/p²)`, and `n J₂(2n)/3` is Tóth's formula.
-/

namespace A208895

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- OEIS A208895: the number of `(x, y, z, t) ∈ (ℤ/n)⁴` with `x² + y² + z² + t² = 1`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {v : Fin 4 → ZMod n // ∑ i, v i ^ 2 = 1}

/-- Tóth's theorem (2014), as recorded in the entry: `a(n) = n³ ∏_{p ∣ n, p odd} (1 - 1/p²)`.
A published result, used as a hypothesis. -/
def TothFormula : Prop :=
  ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (n : ℚ) ^ 3 * ∏ p ∈ n.primeFactors.erase 2, (1 - 1 / (p : ℚ) ^ 2)

/-- The Jordan totient `J₂ = pow 2 * μ`, with values in `ℚ`. -/
noncomputable def J : ArithmeticFunction ℚ :=
  (↑(pow 2) : ArithmeticFunction ℚ) * (↑(μ : ArithmeticFunction ℤ) : ArithmeticFunction ℚ)

lemma J_apply (m : ℕ) : J m = ∑ d ∈ m.divisors, (d : ℚ) ^ 2 * (μ (m / d) : ℚ) := by
  rw [J, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => (↑(pow 2) : ArithmeticFunction ℚ) x *
      (↑(μ : ArithmeticFunction ℤ) : ArithmeticFunction ℚ) y)]
  apply sum_congr rfl
  intro d _
  simp [pow_apply, natCoe_apply, intCoe_apply]

lemma J_mult : J.IsMultiplicative :=
  isMultiplicative_pow.natCast.mul isMultiplicative_moebius.intCast

/-- `G(m) = m² ∏_{p ∣ m} (1 - 1/p²)`. -/
noncomputable def G : ArithmeticFunction ℚ :=
  ⟨fun m => (m : ℚ) ^ 2 * ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℚ) ^ 2), by simp⟩

lemma G_apply (m : ℕ) : G m = (m : ℚ) ^ 2 * ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℚ) ^ 2) := rfl

lemma G_mult : G.IsMultiplicative := by
  refine ⟨by simp [G_apply], ?_⟩
  intro m n hmn
  rw [G_apply, G_apply, G_apply, hmn.primeFactors_mul,
    prod_union hmn.disjoint_primeFactors]
  push_cast
  ring

lemma J_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    J (p ^ (j + 1)) = (p : ℚ) ^ (2 * j + 2) - (p : ℚ) ^ (2 * j) := by
  rw [J_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ, sum_range_succ]
  have hp0 : 0 < p := hp.pos
  have hrest : ∑ i ∈ range j, ((p ^ i : ℕ) : ℚ) ^ 2 * (μ (p ^ (j + 1) / p ^ i) : ℚ) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    rw [Nat.pow_div (by omega) hp0, moebius_apply_prime_pow hp (by omega),
      if_neg (by omega)]
    simp
  rw [hrest, Nat.pow_div (by omega) hp0, Nat.pow_div (by omega) hp0,
    show j + 1 - j = 1 by omega, Nat.sub_self, pow_zero, pow_one, moebius_apply_one,
    moebius_apply_prime hp]
  push_cast
  ring

lemma G_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    G (p ^ (j + 1)) = (p : ℚ) ^ (2 * j + 2) - (p : ℚ) ^ (2 * j) := by
  rw [G_apply, Nat.primeFactors_prime_pow (by omega) hp, prod_singleton]
  have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  push_cast
  field_simp
  ring

/-- `J₂(m) = m² ∏_{p ∣ m} (1 - 1/p²)`. -/
theorem J_eq_G : J = G := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers J J_mult G G_mult]
  intro p i hp
  rcases i with _ | j
  · rw [pow_zero, J_mult.map_one, G_mult.map_one]
  · rw [J_prime_pow hp, G_prime_pow hp]

/-- The arithmetic identity behind the conjecture:
`n · Σ_{d ∣ 2n} d² μ(2n/d) / 3 = n³ ∏_{p ∣ n, p odd} (1 - 1/p²)`. -/
theorem neri_identity {n : ℕ} (hn : 1 ≤ n) :
    (n : ℚ) * (∑ d ∈ (2 * n).divisors, (d : ℚ) ^ 2 * (μ (2 * n / d) : ℚ)) / 3 =
      (n : ℚ) ^ 3 * ∏ p ∈ n.primeFactors.erase 2, (1 - 1 / (p : ℚ) ^ 2) := by
  rw [← J_apply, J_eq_G, G_apply, Nat.primeFactors_mul (by norm_num) (by omega),
    Nat.prime_two.primeFactors, ← Finset.insert_eq,
    ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self 2 _), Finset.erase_insert_eq_erase]
  push_cast
  ring

/-- **Neri's conjecture for A208895**, from Tóth's theorem. -/
theorem neri (hT : TothFormula) {n : ℕ} (hn : 1 ≤ n) :
    (a n : ℚ) = (n : ℚ) * (∑ d ∈ (2 * n).divisors, (d : ℚ) ^ 2 * (μ (2 * n / d) : ℚ)) / 3 := by
  rw [hT n hn, neri_identity hn]

end A208895
