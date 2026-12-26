import Mathlib

/-!
# OEIS A257007 and A257008: Zagier-reduced forms of discriminant `n² ∓ 4`

A binary quadratic form `A x² + B x y + C y²` is *Zagier-reduced* if `A > 0`, `C > 0` and `B > A + C`.

* A257007: `a(n)` is the number of Zagier-reduced forms of discriminant `n² - 4`. Conjecture
  (R. Oudra, 1 Dec 2026): `a(n) = (1/2) Σ_{k=1..n-1} τ(k(n-k) - 1)`.
* A257008: `a(n)` is the number of Zagier-reduced forms of discriminant `n² + 4`. Conjecture
  (R. Oudra, 3 Dec 2026): `a(n) = (1/2) Σ_{k=0..n} τ(k(n-k) + 1)`.

**Theorems** (`A257007.a257007`, `A257007.a257008`). For `n ≥ 1`,
`2 · #forms(n² - 4) = Σ_{k=1..n-1} τ(k(n-k) - 1)` and `2 · #forms(n² + 4) = Σ_{k=0..n} τ(k(n-k) + 1)`.

*Proof* (project notes `growing_waves/dive/DIVE_NOTES.md`, R14). Write `D = n² - 4s` with `s = ±1`.
The substitution `(A, B, C) ↦ (a, b, c, d) = ((n + 2A - B)/2, B - A - C, A, (n + B - 2A)/2)` is a
bijection from Zagier-reduced forms of discriminant `D` onto integer matrices `[[a, b], [c, d]]`
with `a, d ≥ 0`, `b, c ≥ 1`, trace `a + d = n`, determinant `ad - bc = s`, and `c + d > a + b`.
The inverse is `(a, b, c, d) ↦ (c, d + 2c - a, c + d - a - b)`. The involution
`(a, b, c, d) ↦ (d, c, b, a)` keeps trace and determinant and swaps `c + d > a + b` with
`c + d < a + b`; equality `c + d = a + b` would give `(a - c)(a + b) = s`, which has no solution with
`b, c ≥ 1`, `n ≥ 1`. So the reduced forms are half of all such matrices, and for each `a` there are
`τ(a(n - a) - s)` pairs `(b, c)` with `bc = a(n-a) - s`.

Forms are taken with natural-number coefficients: `A, C > 0` and `B > A + C` force `B > 0` too, so
nothing is lost. `forms` is written as a filter of a finite box, and `mem_forms` shows that the box
is no restriction.
-/

namespace A257007

open Finset

/-- Zagier-reduced forms `(A, B, C)` of discriminant `n² - 4s`. -/
def forms (n : ℕ) (s : ℤ) : Finset (ℕ × ℕ × ℕ) :=
  (range (n ^ 2 + 5) ×ˢ range (n ^ 2 + 5) ×ˢ range (n ^ 2 + 5)).filter (fun t =>
    0 < t.1 ∧ 0 < t.2.2 ∧ t.1 + t.2.2 < t.2.1 ∧
      (t.2.1 : ℤ) ^ 2 - 4 * t.1 * t.2.2 = (n : ℤ) ^ 2 - 4 * s)

lemma mem_forms {n : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1) {A B C : ℕ} :
    (A, B, C) ∈ forms n s ↔
      0 < A ∧ 0 < C ∧ A + C < B ∧ (B : ℤ) ^ 2 - 4 * A * C = (n : ℤ) ^ 2 - 4 * s := by
  simp only [forms, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hA, hC, hB, hD⟩
    refine ⟨?_, hA, hC, hB, hD⟩
    have hB' : (A : ℤ) + C < B := by exact_mod_cast hB
    have h1 : (B : ℤ) - A - C ≥ 1 := by linarith
    have h2 : ((B : ℤ) - A - C) * (B + A + C) = (n : ℤ) ^ 2 - 4 * s - ((A : ℤ) - C) ^ 2 := by
      linear_combination hD
    have h3 : (n : ℤ) ^ 2 - 4 * s - ((A : ℤ) - C) ^ 2 ≤ (n : ℤ) ^ 2 + 4 := by
      rcases hs with rfl | rfl <;> nlinarith [sq_nonneg ((A : ℤ) - C)]
    have h4 : (0 : ℤ) ≤ B + A + C := by positivity
    have key : (A : ℤ) + B + C ≤ (n : ℤ) ^ 2 + 4 := by
      nlinarith [mul_le_mul_of_nonneg_right h1 h4]
    have : A + B + C ≤ n ^ 2 + 4 := by exact_mod_cast key
    omega

/-- Matrices `[[a, b], [c, d]]` (stored as `(a, b, c, d)`) with `a, d ≥ 0`, `b, c ≥ 1`,
trace `n` and determinant `s`. -/
def mats (n : ℕ) (s : ℤ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (n ^ 2 + 2) ×ˢ range (n ^ 2 + 2) ×ˢ range (n + 1)).filter (fun t =>
    0 < t.2.1 ∧ 0 < t.2.2.1 ∧ t.1 + t.2.2.2 = n ∧
      (t.1 : ℤ) * t.2.2.2 - t.2.1 * t.2.2.1 = s)

lemma mem_mats {n : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1) {a b c d : ℕ} :
    (a, b, c, d) ∈ mats n s ↔
      0 < b ∧ 0 < c ∧ a + d = n ∧ (a : ℤ) * d - b * c = s := by
  simp only [mats, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hb, hc, hn, hdet⟩
    have had : a * d ≤ n ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have hadR : (a : ℤ) * d ≤ (n : ℤ) ^ 2 := by exact_mod_cast had
    have hbc : (b : ℤ) * c ≤ (n : ℤ) ^ 2 + 1 := by rcases hs with rfl | rfl <;> linarith
    have hbR : (1 : ℤ) ≤ b := by exact_mod_cast hb
    have hcR : (1 : ℤ) ≤ c := by exact_mod_cast hc
    have h1 : (b : ℤ) ≤ n ^ 2 + 1 := by nlinarith
    have h2 : (c : ℤ) ≤ n ^ 2 + 1 := by nlinarith
    have h1' : b ≤ n ^ 2 + 1 := by exact_mod_cast h1
    have h2' : c ≤ n ^ 2 + 1 := by exact_mod_cast h2
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, hb, hc, hn, hdet⟩

/-- The matrices with `c + d > a + b`. -/
def red (n : ℕ) (s : ℤ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (mats n s).filter (fun t => t.1 + t.2.1 < t.2.2.1 + t.2.2.2)

/-- Arithmetic facts about a reduced form, in `ℕ`. -/
lemma form_facts {n : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1) {A B C : ℕ}
    (hA : 0 < A) (_hC : 0 < C) (hB : A + C < B) (hD : (B : ℤ) ^ 2 - 4 * A * C = (n : ℤ) ^ 2 - 4 * s) :
    (n + B) % 2 = 0 ∧ B ≤ n + 2 * A ∧ 2 * A ≤ n + B := by
  refine ⟨?_, ?_⟩
  · by_contra hodd
    obtain ⟨k, hk⟩ : ∃ k, n + B = 2 * k + 1 := ⟨(n + B) / 2, by omega⟩
    have hkR : (n : ℤ) + B = 2 * k + 1 := by exact_mod_cast hk
    have ho : Odd (((B : ℤ) - n) * (B + n)) :=
      Int.odd_mul.2 ⟨⟨k - n, by linarith⟩, ⟨k, by linarith⟩⟩
    have he : Even (((B : ℤ) - n) * (B + n)) := ⟨2 * (A * C - s), by linear_combination hD⟩
    exact (Int.not_even_iff_odd.2 ho) he
  · have hB' : (A : ℤ) + C < B := by exact_mod_cast hB
    have hAR : (1 : ℤ) ≤ A := by exact_mod_cast hA
    have hXY : ((n : ℤ) + 2 * A - B) * (n + B - 2 * A) = 4 * s + 4 * A * (B - A - C) := by
      linear_combination (-1 : ℤ) * hD
    have hb1 : (1 : ℤ) ≤ B - A - C := by linarith
    have hpos : 0 ≤ 4 * s + 4 * (A : ℤ) * (B - A - C) := by
      rcases hs with rfl | rfl <;> nlinarith
    have hsum : 0 ≤ ((n : ℤ) + 2 * A - B) + (n + B - 2 * A) := by
      have : (0 : ℤ) ≤ n := by positivity
      linarith
    have hX : 0 ≤ (n : ℤ) + 2 * A - B := by
      by_contra h
      push Not at h
      have : 0 < (n : ℤ) + B - 2 * A := by linarith
      nlinarith
    have hY : 0 ≤ (n : ℤ) + B - 2 * A := by
      by_contra h
      push Not at h
      have : 0 < (n : ℤ) + 2 * A - B := by linarith
      nlinarith
    constructor
    · have : (B : ℤ) ≤ n + 2 * A := by linarith
      exact_mod_cast this
    · have : (2 * A : ℤ) ≤ n + B := by linarith
      exact_mod_cast this

/-- The forward map, forms to matrices. -/
def fwd (n : ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ((n + 2 * t.1 - t.2.1) / 2, t.2.1 - t.1 - t.2.2, t.1, (n + t.2.1 - 2 * t.1) / 2)

/-- The backward map, matrices to forms. -/
def bwd (t : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (t.2.2.1, t.2.2.2 + 2 * t.2.2.1 - t.1, t.2.2.1 + t.2.2.2 - t.1 - t.2.1)

lemma card_forms_eq_red {n : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (forms n s).card = (red n s).card := by
  apply Finset.card_nbij' (fwd n) bwd
  · rintro ⟨A, B, C⟩ ht
    rw [Finset.mem_coe, mem_forms hs] at ht
    obtain ⟨hA, hC, hB, hD⟩ := ht
    obtain ⟨hpar, hX, hY⟩ := form_facts hs hA hC hB hD
    rw [Finset.mem_coe, red, mem_filter]
    simp only [fwd]
    refine ⟨(mem_mats hs).2 ⟨by omega, hA, by omega, ?_⟩, by omega⟩
    have ha2n : 2 * ((n + 2 * A - B) / 2) + B = n + 2 * A := by omega
    have hd2n : 2 * ((n + B - 2 * A) / 2) + 2 * A = n + B := by omega
    have hbn : B - A - C + A + C = B := by omega
    generalize (n + 2 * A - B) / 2 = a at ha2n ⊢
    generalize (n + B - 2 * A) / 2 = d at hd2n ⊢
    generalize B - A - C = b at hbn ⊢
    have ha2 : (2 * a + B : ℤ) = n + 2 * A := by exact_mod_cast ha2n
    have hd2 : (2 * d + 2 * A : ℤ) = n + B := by exact_mod_cast hd2n
    have hb : (b + A + C : ℤ) = B := by exact_mod_cast hbn
    have h4 : 4 * ((a : ℤ) * d - b * A) = 4 * s := by
      linear_combination (2 * (d : ℤ)) * ha2 + ((n : ℤ) + 2 * A - B) * hd2 - 4 * (A : ℤ) * hb - hD
    linarith
  · rintro ⟨a, b, c, d⟩ ht
    rw [Finset.mem_coe, red, mem_filter, mem_mats hs] at ht
    obtain ⟨⟨hb, hc, hn, hdet⟩, hlt⟩ := ht
    simp only at hlt
    rw [Finset.mem_coe]
    simp only [bwd]
    rw [mem_forms hs]
    refine ⟨hc, by omega, by omega, ?_⟩
    have hB : ((d + 2 * c - a : ℕ) : ℤ) = d + 2 * c - a := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hC : ((c + d - a - b : ℕ) : ℤ) = c + d - a - b := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hnR : (a : ℤ) + d = n := by exact_mod_cast hn
    rw [hB, hC, ← hnR]
    linear_combination (-4 : ℤ) * hdet
  · rintro ⟨A, B, C⟩ ht
    rw [Finset.mem_coe, mem_forms hs] at ht
    obtain ⟨hA, hC, hB, hD⟩ := ht
    obtain ⟨hpar, hX, hY⟩ := form_facts hs hA hC hB hD
    simp only [fwd, bwd]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> omega
  · rintro ⟨a, b, c, d⟩ ht
    rw [Finset.mem_coe, red, mem_filter, mem_mats hs] at ht
    obtain ⟨⟨hb, hc, hn, hdet⟩, hlt⟩ := ht
    simp only at hlt
    simp only [fwd, bwd]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> omega

/-- No matrix of the family has `c + d = a + b`. -/
lemma no_balanced {n : ℕ} (hn : 1 ≤ n) {s : ℤ} (hs : s = 1 ∨ s = -1) {a b c d : ℕ}
    (h : (a, b, c, d) ∈ mats n s) : a + b ≠ c + d := by
  rw [mem_mats hs] at h
  obtain ⟨hb, hc, hn', hdet⟩ := h
  intro heq
  have hd : (d : ℤ) = a + b - c := by
    have : (a : ℤ) + b = c + d := by exact_mod_cast heq
    linarith
  rw [hd] at hdet
  have key : ((a : ℤ) - c) * (a + b) = s := by linear_combination hdet
  rcases hs with rfl | rfl
  · rcases Int.eq_one_or_neg_one_of_mul_eq_one' key with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' key with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

lemma card_mats_eq_two_red {n : ℕ} (hn : 1 ≤ n) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (mats n s).card = 2 * (red n s).card := by
  rw [← Finset.card_filter_add_card_filter_not
    (fun t : ℕ × ℕ × ℕ × ℕ => t.1 + t.2.1 < t.2.2.1 + t.2.2.2)]
  rw [two_mul]
  congr 1
  symm
  apply Finset.card_nbij' (fun t => (t.2.2.2, t.2.2.1, t.2.1, t.1))
    (fun t => (t.2.2.2, t.2.2.1, t.2.1, t.1))
  · rintro ⟨a, b, c, d⟩ ht
    rw [Finset.mem_coe, red, mem_filter, mem_mats hs] at ht
    obtain ⟨⟨hb, hc, hn', hdet⟩, hlt⟩ := ht
    simp only at hlt
    rw [Finset.mem_coe, mem_filter]
    refine ⟨(mem_mats hs).2 ⟨hc, hb, by dsimp only; omega, by dsimp only; linear_combination hdet⟩, ?_⟩
    simp only
    omega
  · rintro ⟨a, b, c, d⟩ ht
    rw [Finset.mem_coe, mem_filter] at ht
    obtain ⟨hm, hlt⟩ := ht
    have hne := no_balanced hn hs hm
    rw [mem_mats hs] at hm
    obtain ⟨hb, hc, hn', hdet⟩ := hm
    simp only at hlt
    rw [Finset.mem_coe, red, mem_filter]
    refine ⟨(mem_mats hs).2 ⟨hc, hb, by dsimp only; omega, by dsimp only; linear_combination hdet⟩, ?_⟩
    simp only
    omega
  · rintro ⟨a, b, c, d⟩ _; rfl
  · rintro ⟨a, b, c, d⟩ _; rfl

/-- The number of `(b, c)`, `b, c ≥ 1`, with `bc = a(n-a) - s`. -/
def N (n : ℕ) (s : ℤ) (a : ℕ) : ℕ := ((a : ℤ) * ((n : ℤ) - a) - s).toNat

lemma card_mats {n : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (mats n s).card = ∑ a ∈ range (n + 1), (N n s a).divisors.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t => t.1) (t := range (n + 1))]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [mem_range] at ha
    have hcm := congrArg Finset.card (Nat.map_div_right_divisors (n := N n s a))
    rw [card_map] at hcm
    rw [hcm]
    have hna : ((n - a : ℕ) : ℤ) = (n : ℤ) - a := by rw [Nat.cast_sub (by omega)]
    symm
    apply Finset.card_nbij' (fun x : ℕ × ℕ => (a, x.1, x.2, n - a)) (fun t => (t.2.1, t.2.2.1))
    · rintro ⟨b, c⟩ hx
      rw [Finset.mem_coe, Nat.mem_divisorsAntidiagonal] at hx
      obtain ⟨hbc, hN⟩ := hx
      have hz : 0 < (a : ℤ) * ((n : ℤ) - a) - s := by
        by_contra h
        push Not at h
        exact hN (Int.toNat_eq_zero.2 h)
      have hNz : ((N n s a : ℕ) : ℤ) = (a : ℤ) * ((n : ℤ) - a) - s := Int.toNat_of_nonneg hz.le
      rw [Finset.mem_coe, mem_filter, mem_mats hs]
      refine ⟨⟨?_, ?_, by omega, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos b with h | h
        · simp only at hbc; rw [h, zero_mul] at hbc; exact absurd hbc.symm hN
        · exact h
      · rcases Nat.eq_zero_or_pos c with h | h
        · simp only at hbc; rw [h, mul_zero] at hbc; exact absurd hbc.symm hN
        · exact h
      · rw [hna]
        have : ((b * c : ℕ) : ℤ) = (N n s a : ℤ) := by simp only at hbc; rw [hbc]
        push_cast at this
        linarith
    · rintro ⟨a', b, c, d⟩ ht
      rw [Finset.mem_coe, mem_filter, mem_mats hs] at ht
      obtain ⟨⟨hb, hc, hn, hdet⟩, rfl⟩ := ht
      rw [Finset.mem_coe, Nat.mem_divisorsAntidiagonal]
      have hdR : (d : ℤ) = (n : ℤ) - a' := by
        have : (a' : ℤ) + d = n := by exact_mod_cast hn
        linarith
      have hz : (a' : ℤ) * ((n : ℤ) - a') - s = ((b * c : ℕ) : ℤ) := by
        push_cast; rw [← hdR]; linarith
      have hN : N n s a' = b * c := by
        unfold N; rw [hz, Int.toNat_natCast]
      refine ⟨hN.symm, ?_⟩
      rw [hN]; exact Nat.mul_ne_zero (by omega) (by omega)
    · rintro ⟨b, c⟩ _; rfl
    · rintro ⟨a', b, c, d⟩ ht
      rw [Finset.mem_coe, mem_filter, mem_mats hs] at ht
      obtain ⟨⟨hb, hc, hn, hdet⟩, rfl⟩ := ht
      simp only [Prod.mk.injEq, true_and]
      omega
  · rintro ⟨a, b, c, d⟩ h
    rw [Finset.mem_coe, mem_mats hs] at h
    simp only [Finset.mem_coe, mem_range]
    omega

/-- The count of all matrices, halved, is the number of reduced forms. -/
theorem two_mul_card_forms {n : ℕ} (hn : 1 ≤ n) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    2 * (forms n s).card = ∑ k ∈ range (n + 1), (N n s k).divisors.card := by
  rw [card_forms_eq_red hs, ← card_mats_eq_two_red hn hs, card_mats hs]

/-- **A257007** (Oudra's conjecture): for `n ≥ 1`, twice the number of Zagier-reduced forms of
discriminant `n² - 4` is `Σ_{k=1..n-1} τ(k(n-k) - 1)`. -/
theorem a257007 {n : ℕ} (hn : 1 ≤ n) :
    2 * (forms n 1).card = ∑ k ∈ Icc 1 (n - 1), (k * (n - k) - 1).divisors.card := by
  rw [two_mul_card_forms hn (Or.inl rfl)]
  have hN : ∀ k ∈ range (n + 1), N n 1 k = k * (n - k) - 1 := by
    intro k hk
    rw [mem_range] at hk
    unfold N
    rw [show (k : ℤ) * ((n : ℤ) - k) - 1 = ((k * (n - k) : ℕ) : ℤ) - 1 by
      push_cast [show k ≤ n by omega]; ring]
    rcases Nat.eq_zero_or_pos (k * (n - k)) with h | h
    · rw [h]; simp
    · rw [show ((k * (n - k) : ℕ) : ℤ) - 1 = ((k * (n - k) - 1 : ℕ) : ℤ) by
        rw [Nat.cast_sub h]; push_cast; ring]
      exact Int.toNat_natCast _
  rw [Finset.sum_congr rfl (fun k hk => by rw [hN k hk])]
  symm
  apply Finset.sum_subset
  · intro k hk; rw [mem_Icc] at hk; rw [mem_range]; omega
  · intro k hk hk'
    rw [mem_range] at hk
    rw [mem_Icc] at hk'
    have : k * (n - k) = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, zero_mul]
      · rw [show n - k = 0 by omega, mul_zero]
    rw [this]; simp

/-- **A257008** (Oudra's conjecture): for `n ≥ 1`, twice the number of Zagier-reduced forms of
discriminant `n² + 4` is `Σ_{k=0..n} τ(k(n-k) + 1)`. -/
theorem a257008 {n : ℕ} (hn : 1 ≤ n) :
    2 * (forms n (-1)).card = ∑ k ∈ range (n + 1), (k * (n - k) + 1).divisors.card := by
  rw [two_mul_card_forms hn (Or.inr rfl)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  unfold N
  rw [show (k : ℤ) * ((n : ℤ) - k) - -1 = ((k * (n - k) + 1 : ℕ) : ℤ) by
    push_cast [show k ≤ n by omega]; ring, Int.toNat_natCast]

/-- The discriminant really is `n² - 4` resp. `n² + 4`. -/
example {n A B C : ℕ} : (A, B, C) ∈ forms n 1 ↔
    0 < A ∧ 0 < C ∧ A + C < B ∧ (B : ℤ) ^ 2 - 4 * A * C = (n : ℤ) ^ 2 - 4 := by
  rw [mem_forms (Or.inl rfl)]; norm_num

example {n A B C : ℕ} : (A, B, C) ∈ forms n (-1) ↔
    0 < A ∧ 0 < C ∧ A + C < B ∧ (B : ℤ) ^ 2 - 4 * A * C = (n : ℤ) ^ 2 + 4 := by
  rw [mem_forms (Or.inr rfl)]; norm_num

end A257007
