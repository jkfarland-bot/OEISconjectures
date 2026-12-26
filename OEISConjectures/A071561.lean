import Mathlib

/-!
# OEIS A071561: the conjectured limit `4/3` is false; `a(n)/n → 1`

A071561 lists the numbers `k ≥ 1` with no *middle divisor*, i.e. no divisor `d` with
`√(k/2) ≤ d < √(2k)`. The entry records the conjecture

> `lim a(n)/n = 4/3`.

(A. Eldar noted in 2024 that the numbers suggest a smaller limit.) We show that the limit is `1`.

**Theorem** (`A071561.tendsto_a_div`). If the multiplication table has density zero (Erdős 1955,
with the exact order found by Ford, Annals 2008), then `a(n)/n → 1`. In particular the limit is not
`4/3` (`A071561.limit_ne`).

The multiplication-table statement is a published theorem, passed as the named hypothesis
`ErdosMultTable`: `#{ab : a, b ≤ N} / N² → 0`.

*Proof* (project notes `growing_waves/dive/DIVE_NOTES.md`, R8). If `k ≤ x` has a middle divisor `d`
and `e = k/d`, then `d² < 2k ≤ 2x` and `e² = k²/d² ≤ 2k ≤ 2x`, so `k` is in the multiplication table
of size `M = ⌊√(2x)⌋`, which has `o(M²) = o(x)` entries. So the numbers with a middle divisor have
density zero, the sequence has counting function `x - o(x)`, and its `n`-th term is `n + o(n)`.
-/

namespace A071561

open Finset Filter Topology

/-- `k` has a middle divisor: some `d ∣ k` with `k/2 ≤ d² < 2k` (written without division). -/
def HasMiddle (k : ℕ) : Prop := ∃ d ∈ k.divisors, k ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * k

instance : DecidablePred HasMiddle := fun k => by unfold HasMiddle; infer_instance

/-- Membership in A071561. -/
def P (k : ℕ) : Prop := 1 ≤ k ∧ ¬ HasMiddle k

instance : DecidablePred P := fun k => by unfold P; infer_instance

/-- An odd prime has no middle divisor. -/
lemma P_prime {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) : P p := by
  refine ⟨hp.one_lt.le, ?_⟩
  rintro ⟨d, hd, h1, h2⟩
  rw [Nat.mem_divisors] at hd
  rcases (Nat.dvd_prime hp).1 hd.1 with rfl | rfl
  · omega
  · nlinarith

lemma P_infinite : (setOf P).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (B + 3)
  have := hB (P_prime hp2 (by omega))
  omega

/-- OEIS A071561 (offset 1): the `n`-th number with no middle divisor. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

example : (List.range 12).filter (fun k => decide (P k)) = [3, 5, 7, 10, 11] := by decide

/-- The multiplication table of size `N`. -/
def table (N : ℕ) : Finset ℕ := (Icc 1 N ×ˢ Icc 1 N).image (fun q => q.1 * q.2)

/-- Erdős (1955): the multiplication table has density zero. A published theorem (sharp order:
Ford 2008), used as a hypothesis. -/
def ErdosMultTable : Prop :=
  Tendsto (fun N : ℕ => ((table N).card : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 0)

/-- Numbers below `m` with a middle divisor lie in the table of size `⌊√(2m)⌋`. -/
lemma not_P_subset (m : ℕ) :
    (range m).filter (fun k => ¬ P k) ⊆ insert 0 (table (Nat.sqrt (2 * m))) := by
  intro k hk
  rw [mem_filter, mem_range] at hk
  obtain ⟨hkm, hk⟩ := hk
  rw [mem_insert]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · exact Or.inl h0
  right
  have hmid : HasMiddle k := by
    by_contra h
    exact hk ⟨hpos, h⟩
  obtain ⟨d, hd, h1, h2⟩ := hmid
  rw [Nat.mem_divisors] at hd
  obtain ⟨⟨e, rfl⟩, _⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_mul_pos_right hpos
  have he0 : 0 < e := Nat.pos_of_mul_pos_left hpos
  -- `d² < 2de` and `de ≤ 2d²` give `d, e ≤ √(2m)`
  have hdle : d * d ≤ 2 * m := by nlinarith
  have hele : e * e ≤ 2 * m := by
    have : d * (e * e) ≤ d * (2 * (d * e)) := by nlinarith
    have := Nat.le_of_mul_le_mul_left this hd0
    nlinarith
  rw [table, mem_image]
  refine ⟨(d, e), ?_, rfl⟩
  rw [mem_product, mem_Icc, mem_Icc]
  exact ⟨⟨hd0, Nat.le_sqrt.2 hdle⟩, ⟨he0, Nat.le_sqrt.2 hele⟩⟩

lemma tendsto_sqrt_two_mul : Tendsto (fun m : ℕ => Nat.sqrt (2 * m)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  exact ⟨b * b, fun m hm => Nat.le_sqrt.2 (by omega)⟩

/-- The sequence has density one. -/
theorem density_one (hE : ErdosMultTable) :
    Tendsto (fun m : ℕ => (Nat.count P m : ℝ) / m) atTop (𝓝 1) := by
  -- the error term `e m = (T(√(2m)) + 1)/m`
  set T : ℕ → ℝ := fun m => ((table (Nat.sqrt (2 * m))).card : ℝ)
  have hT : Tendsto (fun m : ℕ => T m / ((Nat.sqrt (2 * m) : ℕ) : ℝ) ^ 2) atTop (𝓝 0) :=
    hE.comp tendsto_sqrt_two_mul
  have herr : Tendsto (fun m : ℕ => (T m + 1) / m) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => 2 * (T m / ((Nat.sqrt (2 * m) : ℕ) : ℝ) ^ 2) + 1 / (m : ℝ))
        atTop (𝓝 0) := by
      have := (hT.const_mul 2).add tendsto_one_div_atTop_nhds_zero_nat
      simpa using this
    apply squeeze_zero' (Eventually.of_forall fun m => by positivity) _ h1
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hM : 1 ≤ Nat.sqrt (2 * m) := Nat.le_sqrt.2 (by omega)
    have hM2 : ((Nat.sqrt (2 * m) : ℕ) : ℝ) ^ 2 ≤ 2 * m := by
      have := Nat.sqrt_le' (2 * m)
      exact_mod_cast this
    have hMpos : (0 : ℝ) < ((Nat.sqrt (2 * m) : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (Nat.sqrt (2 * m) : ℕ) := by exact_mod_cast hM
      positivity
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hT0 : 0 ≤ T m := by positivity
    rw [add_div]
    gcongr
    rw [div_le_iff₀ hmpos]
    calc T m = 2 * (T m / ((Nat.sqrt (2 * m) : ℕ) : ℝ) ^ 2) *
          (((Nat.sqrt (2 * m) : ℕ) : ℝ) ^ 2 / 2) := by field_simp
      _ ≤ 2 * (T m / ((Nat.sqrt (2 * m) : ℕ) : ℝ) ^ 2) * m := by
          gcongr; linarith
  -- `1 - e m ≤ count/m ≤ 1`
  have hlow : Tendsto (fun m : ℕ => 1 - (T m + 1) / m) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub herr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hsplit := Finset.card_filter_add_card_filter_not (s := range m) P
    rw [card_range] at hsplit
    have hle := card_le_card (not_P_subset m)
    have hle' := (card_insert_le 0 (table (Nat.sqrt (2 * m)))).trans' hle
    rw [Nat.count_eq_card_filter_range]
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hmpos, one_mul]
    have : (m : ℝ) ≤ ((range m).filter P).card + (T m + 1) := by
      have : (m : ℝ) = ((range m).filter P).card + ((range m).filter (fun k => ¬ P k)).card := by
        exact_mod_cast hsplit.symm
      rw [this]
      have : (((range m).filter (fun k => ¬ P k)).card : ℝ) ≤ T m + 1 := by
        simp only [T]; exact_mod_cast hle'
      linarith
    linarith
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_le_one hmpos]
    exact_mod_cast Nat.count_le P

/-- **A071561**: `a(n)/n → 1`. -/
theorem tendsto_a_div (hE : ErdosMultTable) :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 1) := by
  set b : ℕ → ℕ := Nat.nth P with hb
  have hbmono : StrictMono b := Nat.nth_strictMono P_infinite
  have hbtop : Tendsto (fun i => b i + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun c => ⟨c, fun i hi => by have := hbmono.id_le i; simp only [id] at this; omega⟩
  have hcount : ∀ i, Nat.count P (b i + 1) = i + 1 := by
    intro i
    rw [Nat.count_succ, Nat.count_nth_of_infinite P_infinite, if_pos (Nat.nth_mem_of_infinite
      P_infinite i)]
  -- `(i+1)/(b i + 1) → 1`
  have h1 : Tendsto (fun i : ℕ => ((i : ℝ) + 1) / ((b i : ℝ) + 1)) atTop (𝓝 1) := by
    have := (density_one hE).comp hbtop
    refine this.congr (fun i => ?_)
    simp only [Function.comp, hcount i]
    push_cast; ring
  -- invert: `(b i + 1)/(i+1) → 1`
  have h2 : Tendsto (fun i : ℕ => ((b i : ℝ) + 1) / ((i : ℝ) + 1)) atTop (𝓝 1) := by
    have := h1.inv₀ (by norm_num)
    simpa [inv_div] using this
  have h3 : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h4 : Tendsto (fun i : ℕ => (b i : ℝ) / ((i : ℝ) + 1)) atTop (𝓝 1) := by
    have := h2.sub h3
    simp only [sub_zero] at this
    refine this.congr (fun i => ?_)
    rw [← sub_div]; ring
  rw [← tendsto_add_atTop_iff_nat 1]
  refine h4.congr (fun i => ?_)
  simp only [a, hb, Nat.add_sub_cancel]
  push_cast; ring

/-- The conjectured limit `4/3` is wrong. -/
theorem limit_ne (hE : ErdosMultTable) :
    ¬ Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (4 / 3)) := by
  intro h
  have := tendsto_nhds_unique h (tendsto_a_div hE)
  norm_num at this

end A071561
