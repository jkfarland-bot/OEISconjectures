import Mathlib

/-!
# Pol's 2-dense sublist conjectures (A379288, A237271, A243982, A239657, A239663)

Call a divisor `p` of `n` a **head** if it is greater than twice every smaller divisor of `n`
(equivalently, greater than twice the adjacent previous divisor; `p = 1` is always a head).
The heads are exactly the smallest elements of the *2-dense sublists* of the divisors of `n`
(the maximal runs of consecutive divisors in which each divisor is at most twice the previous one).

A379288 (O. E. Pol) is the triangle whose row `n` lists the odd divisors `e` of `n` such that no
divisor `j` of `n` has `j < e < 2j` (so `e` is not one of the "e" divisors of A005279).

**Key lemma** (`heads_eq_row`). The heads of `n` are exactly the entries of row `n` of A379288.

*Proof.* An even head `p` is impossible, because `p/2` divides `n` and `2 (p/2) = p`. An odd divisor
`p` fails to be a head iff some divisor `d < p` has `2d ≥ p`, and `2d = p` is impossible for odd `p`,
so iff some divisor `d` has `d < p < 2d`.

Consequences formalized here (each listed as a conjecture in the OEIS on 18 Dec 2026):

* A379288 Conjecture 3 (row `n` = divisors greater than twice the previous divisor): `heads_eq_row`.
  Conjecture 2 (row `n` = smallest elements of the 2-dense sublists) is the same statement.
* A379288 Conjecture 4 (A005279 = numbers whose number of odd divisors A001227 exceeds the number of
  2-dense sublists): `conj4`.
* A239657 conjecture (A001227(n) minus the number of 2-dense sublists = A239657(n)): `a239657`.
  The entry states it with the number of partitions of `n` into consecutive parts, which equals
  A001227(n) by Sylvester's classical theorem (not formalized here).
* `a243982`: `τ(n)` minus the number of heads is the number of divisors `r` with `r ≤ 2·`previous.
  This identity is elementary. The A243982 conjecture itself is about `τ(n) - A237271(n)`, so it
  also needs H. Hoft's proof of A379288 Conjecture 1 (row lengths = A237271, the number of parts of
  the symmetric representation of `σ(n)`). With Hoft's theorem one also gets A237271 Conjectures 2
  and 3 and A239663 Conjectures 3 and 4. Hoft's theorem itself is not formalized here.

Source: project notes `growing_waves/dive/DIVE_NOTES.md`, result R19 (18 Dec 2026).
-/

namespace A379288

open Finset

/-- The heads of `n`: divisors greater than twice every smaller divisor. -/
def heads (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun p => ∀ d ∈ n.divisors, d < p → 2 * d < p)

/-- `e` is an "e" divisor in the sense of A005279: some divisor `j` has `j < e < 2j`. -/
def IsE (n e : ℕ) : Prop := ∃ j ∈ n.divisors, j < e ∧ e < 2 * j

instance (n e : ℕ) : Decidable (IsE n e) := by unfold IsE; infer_instance

/-- The odd divisors of `n` (their number is A001227(n)). -/
def oddDivisors (n : ℕ) : Finset ℕ := n.divisors.filter Odd

/-- Row `n` of A379288. -/
def row (n : ℕ) : Finset ℕ := (oddDivisors n).filter (fun e => ¬ IsE n e)

lemma mem_heads {n p : ℕ} :
    p ∈ heads n ↔ p ∈ n.divisors ∧ ∀ d ∈ n.divisors, d < p → 2 * d < p := by
  unfold heads; exact mem_filter

lemma mem_oddDivisors {n p : ℕ} : p ∈ oddDivisors n ↔ p ∈ n.divisors ∧ Odd p := by
  unfold oddDivisors; exact mem_filter

lemma mem_row {n p : ℕ} : p ∈ row n ↔ (p ∈ n.divisors ∧ Odd p) ∧ ¬ IsE n p := by
  unfold row; rw [mem_filter, mem_oddDivisors]

/-- **Key lemma.** The heads of `n` are exactly row `n` of A379288. -/
theorem heads_eq_row (n : ℕ) : heads n = row n := by
  ext p
  rw [mem_heads, mem_row]
  unfold IsE
  constructor
  · rintro ⟨hpn, hh⟩
    obtain ⟨hp, hn⟩ := Nat.mem_divisors.1 hpn
    have hp0 : 0 < p := Nat.pos_of_dvd_of_pos hp (Nat.pos_of_ne_zero hn)
    refine ⟨⟨hpn, ?_⟩, ?_⟩
    · rcases Nat.even_or_odd p with ⟨c, hc⟩ | h
      · exfalso
        have hcd : c ∣ n := Nat.dvd_trans ⟨2, by omega⟩ hp
        have := hh c (by simp [Nat.mem_divisors, hcd, hn]) (by omega)
        omega
      · exact h
    · rintro ⟨j, hj, hjp, hpj⟩
      have := hh j hj hjp
      omega
  · rintro ⟨⟨hpn, hodd⟩, hne⟩
    refine ⟨hpn, fun d hd hdp => ?_⟩
    by_contra hcon
    push Not at hcon
    rcases Nat.lt_or_ge p (2 * d) with h | h
    · exact hne ⟨d, hd, hdp, h⟩
    · have : p = 2 * d := by omega
      rw [this] at hodd
      exact (Nat.not_even_iff_odd.2 hodd) (even_two_mul d)

/-- The odd divisors split into heads and "e" divisors. -/
theorem card_oddDivisors (n : ℕ) :
    (oddDivisors n).card = (heads n).card + ((oddDivisors n).filter (IsE n)).card := by
  rw [heads_eq_row, row, add_comm]
  exact (card_filter_add_card_filter_not (s := oddDivisors n) (p := IsE n)).symm

/-- **A239657 conjecture.** The number of odd divisors `m` of `n` having a divisor `d` with
`d < m < 2d` equals A001227(n) minus the number of 2-dense sublists (= heads). -/
theorem a239657 (n : ℕ) :
    ((oddDivisors n).filter (IsE n)).card = (oddDivisors n).card - (heads n).card := by
  have := card_oddDivisors n; omega

/-- Halving lemma: if `n` has divisors `d < e < 2d`, then some odd divisor of `n` is an "e" divisor. -/
lemma exists_odd_e {n : ℕ} (hn : n ≠ 0) :
    ∀ e d, d ∣ n → e ∣ n → d < e → e < 2 * d → ∃ e' ∈ oddDivisors n, IsE n e' := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro d hd he hde hed
    rcases Nat.even_or_odd e with ⟨b, hb⟩ | hodd
    · rcases Nat.even_or_odd d with ⟨a, ha⟩ | hdodd
      · -- halve both
        have hbn : b ∣ n := Nat.dvd_trans ⟨2, by omega⟩ he
        have han : a ∣ n := Nat.dvd_trans ⟨2, by omega⟩ hd
        exact ih b (by omega) a han hbn (by omega) (by omega)
      · -- `d` odd: `e/2 < d < e`
        refine ⟨d, ?_, b, ?_, ?_, ?_⟩
        · simp [oddDivisors, Nat.mem_divisors, hd, hn, hdodd]
        · have : b ∣ n := Nat.dvd_trans ⟨2, by omega⟩ he
          simp [Nat.mem_divisors, this, hn]
        · omega
        · omega
    · exact ⟨e, by simp [oddDivisors, Nat.mem_divisors, he, hn, hodd],
        d, by simp [Nat.mem_divisors, hd, hn], hde, hed⟩

/-- **A379288 Conjecture 4.** `n` has divisors `d < e < 2d` (i.e. `n` is in A005279) iff the number of
odd divisors of `n` exceeds the number of 2-dense sublists (= heads). -/
theorem conj4 {n : ℕ} (hn : n ≠ 0) :
    (∃ d ∈ n.divisors, ∃ e ∈ n.divisors, d < e ∧ e < 2 * d) ↔
      (heads n).card < (oddDivisors n).card := by
  rw [card_oddDivisors]
  constructor
  · rintro ⟨d, hd, e, he, hde, hed⟩
    rw [Nat.mem_divisors] at hd he
    obtain ⟨e', he', hE⟩ := exists_odd_e hn e d hd.1 he.1 hde hed
    have : 0 < ((oddDivisors n).filter (IsE n)).card := card_pos.2 ⟨e', mem_filter.2 ⟨he', hE⟩⟩
    omega
  · intro h
    have : 0 < ((oddDivisors n).filter (IsE n)).card := by omega
    obtain ⟨e, he⟩ := card_pos.1 this
    rw [mem_filter] at he
    obtain ⟨j, hj, hje, hej⟩ := he.2
    exact ⟨j, hj, e, (mem_filter.1 he.1).1, hje, hej⟩

/-- **A243982 identity** (complement form; the A243982 conjecture itself also needs Hoft's theorem). `τ(n)` minus the number of heads is the number of divisors
`r` that are at most twice some smaller divisor (i.e. not greater than twice the previous divisor). -/
theorem a243982 (n : ℕ) :
    n.divisors.card - (heads n).card =
      (n.divisors.filter (fun r => ∃ d ∈ n.divisors, d < r ∧ r ≤ 2 * d)).card := by
  have h := card_filter_add_card_filter_not (s := n.divisors)
    (p := fun p => ∀ d ∈ n.divisors, d < p → 2 * d < p)
  have e : n.divisors.filter (fun r => ∃ d ∈ n.divisors, d < r ∧ r ≤ 2 * d) =
      n.divisors.filter (fun p => ¬ ∀ d ∈ n.divisors, d < p → 2 * d < p) := by
    apply filter_congr
    intro r _
    push Not
    constructor <;> rintro ⟨d, hd, h1, h2⟩ <;> exact ⟨d, hd, h1, by omega⟩
  rw [e, heads]
  omega

/-- Sanity check: row 15 of A379288 is `{1, 3, 5, 15}` minus the "e" divisor `5` (`3 < 5 < 6`). -/
example : row 15 = {1, 3, 15} := by decide

example : heads 24 = {1} := by decide

end A379288
