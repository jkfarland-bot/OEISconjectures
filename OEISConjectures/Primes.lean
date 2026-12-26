import Mathlib

/-!
# Shared prime infrastructure: a verified table of primes and explicit estimates

* `OEIS.prime n` is the `n`-th prime, 1-indexed as in the OEIS (`prime 1 = 2`).
* `OEIS.isPr` is a Boolean primality test through `Nat.minFac`, proved correct.
* `OEIS.primeArr N` is the array of all primes below `N`, in order, computed by a simple loop.
  `primeArr_get` proves that its `i`-th entry is the `i`-th prime (0-indexed), so computations on the
  array (run with `native_decide`) say something about `Nat.nth Nat.Prime`.
-/

namespace OEIS

/-- The `n`-th prime, 1-indexed as in the OEIS: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

lemma infPrimes : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime

lemma prime_prime (n : ℕ) : (prime n).Prime := Nat.prime_nth_prime (n - 1)

lemma prime_strictMono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono infPrimes

/-- Boolean primality test via `Nat.minFac`. -/
def isPr (q : ℕ) : Bool := 2 ≤ q && q.minFac == q

lemma isPr_iff {q : ℕ} : isPr q = true ↔ q.Prime := by
  simp only [isPr, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact Nat.prime_def_minFac.symm

/-- Loop building the array of primes in `[m, m + f)` appended to `acc`. -/
def primeArrAux : ℕ → ℕ → Array ℕ → Array ℕ
  | 0, _, acc => acc
  | f + 1, m, acc => primeArrAux f (m + 1) (if isPr m then acc.push m else acc)

/-- The array of all primes below `N`, in increasing order. -/
def primeArr (N : ℕ) : Array ℕ := primeArrAux N 0 #[]

/-- The loop invariant: `acc` lists the primes below `m`, in order. -/
def Inv (m : ℕ) (acc : Array ℕ) : Prop :=
  acc.size = Nat.count Nat.Prime m ∧ ∀ i (h : i < acc.size), acc[i] = Nat.nth Nat.Prime i

lemma inv_step {m : ℕ} {acc : Array ℕ} (h : Inv m acc) :
    Inv (m + 1) (if isPr m then acc.push m else acc) := by
  obtain ⟨hs, hg⟩ := h
  by_cases hp : m.Prime
  · have hb : isPr m = true := isPr_iff.2 hp
    simp only [hb, ↓reduceIte]
    refine ⟨by simp [Array.size_push, hs, Nat.count_succ, hp], fun i hi => ?_⟩
    rw [Array.size_push] at hi
    rcases Nat.lt_or_ge i acc.size with h' | h'
    · rw [Array.getElem_push_lt h']; exact hg i h'
    · have : i = acc.size := by omega
      subst this
      rw [Array.getElem_push_eq, hs, Nat.nth_count hp]
  · have hb : isPr m = false := by
      rcases h : isPr m with _ | _
      · rfl
      · exact absurd (isPr_iff.1 h) hp
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by simp [hs, Nat.count_succ, hp], hg⟩

lemma inv_aux : ∀ (f m : ℕ) (acc : Array ℕ), Inv m acc → Inv (m + f) (primeArrAux f m acc)
  | 0, m, acc, h => by simpa [primeArrAux] using h
  | f + 1, m, acc, h => by
    have := inv_aux f (m + 1) _ (inv_step h)
    simpa [primeArrAux, Nat.add_assoc, Nat.add_comm 1 f] using this

lemma inv_primeArr (N : ℕ) : Inv N (primeArr N) := by
  have := inv_aux N 0 #[] ⟨by simp, fun i h => by simp at h⟩
  simpa [primeArr] using this

/-- The `i`-th entry of `primeArr N` is the `i`-th prime (0-indexed). -/
lemma primeArr_getD {N i : ℕ} (h : i < (primeArr N).size) :
    (primeArr N).getD i 0 = Nat.nth Nat.Prime i := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]
  exact (inv_primeArr N).2 i h

/-- In 1-indexed form: entry `n - 1` is `prime n`. -/
lemma primeArr_prime {N n : ℕ} (h : n - 1 < (primeArr N).size) :
    (primeArr N).getD (n - 1) 0 = prime n := primeArr_getD h

lemma primeArr_size (N : ℕ) : (primeArr N).size = Nat.count Nat.Prime N := (inv_primeArr N).1

/-! ## Published explicit estimates, as named hypotheses

These are theorems from the literature that Mathlib does not have. They are never assumed as axioms:
each theorem that uses one takes it as an explicit argument. -/

/-- P. Dusart, "The `k`th prime is greater than `k(ln k + ln ln k - 1)` for `k ≥ 2`",
Math. Comp. 68 (1999), 411–415: lower bound. -/
def Dusart1999Lower : Prop :=
  ∀ k : ℕ, 2 ≤ k → (k : ℝ) * (Real.log k + Real.log (Real.log k) - 1) ≤ prime k

/-- P. Dusart, Math. Comp. 68 (1999), 411–415: `p_k ≤ k(ln k + ln ln k - 0.9484)` for `k ≥ 39017`. -/
def Dusart1999Upper : Prop :=
  ∀ k : ℕ, 39017 ≤ k → (prime k : ℝ) ≤ k * (Real.log k + Real.log (Real.log k) - 0.9484)

/-- P. Dusart, arXiv:1002.0442 (2010), Theorem 6.9, (6.5), lower half:
`π(x) ≥ (x / log x)(1 + 1/log x)` for `x ≥ 599`. -/
def DusartPiLower : Prop :=
  ∀ x : ℕ, 599 ≤ x → (x : ℝ) / Real.log x * (1 + 1 / Real.log x) ≤ Nat.primeCounting x

/-- P. Dusart, arXiv:1002.0442 (2010), Theorem 6.9, (6.5), upper half:
`π(x) ≤ (x / log x)(1 + 1.2762/log x)` for `x > 1`. -/
def DusartPiUpper : Prop :=
  ∀ x : ℕ, 2 ≤ x → (Nat.primeCounting x : ℝ) ≤ x / Real.log x * (1 + 1.2762 / Real.log x)

/-! ## Elementary logarithm facts -/

/-- `log y ≤ log x + (y - x)/x` for `0 < x`, `0 < y`. -/
lemma log_le_log_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log y ≤ Real.log x + (y - x) / x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have : y / x - 1 = (y - x) / x := by field_simp
  linarith

/-- `log x + (y - x)/y ≤ log y` for `0 < x`, `0 < y`. -/
lemma log_add_le_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log x + (y - x) / y ≤ Real.log y := by
  have h := log_le_log_add hy hx
  have : (x - y) / y = -((y - x) / y) := by ring
  linarith

/-- `log n ≥ 14 log 2 > 9.7` for `n ≥ 2 ^ 14`. -/
lemma log_ge_of_ge {n : ℝ} {j : ℕ} (hn : (2 : ℝ) ^ j ≤ n) : (j : ℝ) * 0.6931471803 ≤ Real.log n := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have := Real.log_le_log h2 hn
  rw [Real.log_pow] at this
  have := Real.log_two_gt_d9
  nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]

end OEIS
