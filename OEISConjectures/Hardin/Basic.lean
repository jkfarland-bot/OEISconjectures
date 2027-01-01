import Mathlib

/-!
# Graph-colouring arrays (R. H. Hardin's OEIS families): the transfer-matrix certificate

R. H. Hardin contributed many OEIS entries of the form

> number of `n X k` `0..(m-1)` arrays where `0..(m-1)` label nodes of a graph `G` and every array
> movement to a horizontal or vertical neighbor moves along an edge of this graph,

each with an "Empirical" linear recurrence in `n`. This file proves the general step that turns a
finite computation into a proof of such a recurrence for every `n`.

* `Good adj A`: the array `A : Fin n → Fin k → Fin m` (`n` rows of length `k`) has every horizontal
  and every vertical neighbour pair adjacent.
* `count k adj n = Nat.card {A // Good adj A}`: the OEIS quantity.
* `hvec adj n r`: the number of good `(n+1)`-row arrays whose first row is `r`. It satisfies
  `hvec (n+1) = step (hvec n)` for the linear map `step` (by definition), and
  `count (n+1) = ∑ r, hvec n r` (`count_succ_eq_sum`).
* `recurrence_of_residual`: if the vector residual `hvec (t+D) - ∑ q_j • hvec (t+D-1-j)` vanishes at
  one `t₁`, it vanishes for all `t ≥ t₁` (it is carried along by `step`), so
  `count n = ∑_{j<D} q_j * count (n-1-j)` for all `n ≥ t₁ + D + 1`.

The vanishing at `t₁` is a finite computation, done per entry by `native_decide` on `hvecM`, a
memoised copy of `hvec` proved equal to it (`hvecM_eq`).
-/

namespace Hardin

open Finset

variable {m k : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj]

/-- A row of length `k` has adjacent neighbours. -/
def RowOK (r : Fin k → Fin m) : Prop :=
  ∀ j : Fin k, ∀ h : j.val + 1 < k, adj (r j) (r ⟨j.val + 1, h⟩)

/-- Two rows placed one above the other have adjacent vertical neighbours. -/
def Compat (r s : Fin k → Fin m) : Prop := ∀ j, adj (r j) (s j)

instance (r : Fin k → Fin m) : Decidable (RowOK adj r) := by unfold RowOK; infer_instance
instance (r s : Fin k → Fin m) : Decidable (Compat adj r s) := by unfold Compat; infer_instance

/-- Every horizontal and every vertical move in the array is along an edge. -/
def Good {n : ℕ} (A : Fin n → Fin k → Fin m) : Prop :=
  (∀ i j (hj : j.val + 1 < k), adj (A i j) (A i ⟨j.val + 1, hj⟩)) ∧
    ∀ (i : Fin n) (hi : i.val + 1 < n) j, adj (A i j) (A ⟨i.val + 1, hi⟩ j)

instance {n : ℕ} (A : Fin n → Fin k → Fin m) : Decidable (Good adj A) := by
  unfold Good; infer_instance

variable (k) in
/-- The number of good `n X k` arrays. -/
noncomputable def count (n : ℕ) : ℕ := Nat.card {A : Fin n → Fin k → Fin m // Good adj A}

omit [DecidableRel adj] in
lemma good_iff {n : ℕ} (A : Fin n → Fin k → Fin m) :
    Good adj A ↔ (∀ i, RowOK adj (A i)) ∧
      ∀ (i : Fin n) (hi : i.val + 1 < n), Compat adj (A i) (A ⟨i.val + 1, hi⟩) := by
  simp only [Good, RowOK, Compat]

omit [DecidableRel adj] in
lemma cons_mk_succ {X : Type*} {n : ℕ} (r : X) (B : Fin (n + 1) → X) (i : ℕ) (h : i + 1 < n + 2) :
    (Fin.cons r B : Fin (n + 2) → X) ⟨i + 1, h⟩ = B ⟨i, by omega⟩ := by
  have e : (⟨i + 1, h⟩ : Fin (n + 2)) = Fin.succ ⟨i, by omega⟩ := rfl
  rw [e, Fin.cons_succ]

omit [DecidableRel adj] in
lemma cons_mk_zero {X : Type*} {n : ℕ} (r : X) (B : Fin (n + 1) → X) (h : 0 < n + 2) :
    (Fin.cons r B : Fin (n + 2) → X) ⟨0, h⟩ = r := rfl

omit [DecidableRel adj] in
lemma good_cons {n : ℕ} (r : Fin k → Fin m) (B : Fin (n + 1) → Fin k → Fin m) :
    Good adj (Fin.cons r B : Fin (n + 2) → Fin k → Fin m) ↔
      RowOK adj r ∧ Compat adj r (B 0) ∧ Good adj B := by
  rw [good_iff, good_iff]
  constructor
  · rintro ⟨hrow, hc⟩
    refine ⟨by simpa using hrow 0, ?_, fun i => by simpa using hrow i.succ, ?_⟩
    · have := hc ⟨0, by omega⟩ (by simp)
      rw [cons_mk_zero, cons_mk_succ] at this
      exact this
    · intro i hi
      have := hc ⟨i.val + 1, by omega⟩ (by simp; omega)
      rw [cons_mk_succ, cons_mk_succ] at this
      exact this
  · rintro ⟨h0, hc0, hrow, hc⟩
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using h0
      · simpa using hrow i
    · rintro ⟨i, hi⟩ hi'
      cases i with
      | zero =>
        rw [cons_mk_zero, cons_mk_succ]
        exact hc0
      | succ i =>
        rw [cons_mk_succ, cons_mk_succ]
        exact hc ⟨i, by simp at hi'; omega⟩ (by simp at hi' ⊢; omega)

omit [DecidableRel adj] in
lemma good_one (A : Fin 1 → Fin k → Fin m) : Good adj A ↔ RowOK adj (A 0) := by
  rw [good_iff]
  constructor
  · rintro ⟨h, -⟩; exact h 0
  · intro h
    refine ⟨fun i => by rwa [Subsingleton.elim i 0], fun i hi => absurd hi (by omega)⟩

/-! ### The vector of first-row counts -/

variable (k) in
/-- The transfer step on vectors indexed by rows. -/
def step (v : (Fin k → Fin m) → ℤ) : (Fin k → Fin m) → ℤ := fun r =>
  if RowOK adj r then ∑ s, if Compat adj r s then v s else 0 else 0

variable (k) in
/-- `hvec n r` = number of good `(n+1)`-row arrays with first row `r` (see `card_first`). -/
def hvec : ℕ → (Fin k → Fin m) → ℤ
  | 0 => fun r => if RowOK adj r then 1 else 0
  | n + 1 => step k adj (hvec n)

lemma card_first (n : ℕ) (r : Fin k → Fin m) :
    ((univ.filter (fun A : Fin (n + 1) → Fin k → Fin m => Good adj A ∧ A 0 = r)).card : ℤ) =
      hvec k adj n r := by
  induction n generalizing r with
  | zero =>
    simp only [hvec]
    split_ifs with h
    · have : univ.filter (fun A : Fin 1 → Fin k → Fin m => Good adj A ∧ A 0 = r) =
          {fun _ => r} := by
        ext A
        simp only [mem_filter, mem_univ, true_and, mem_singleton, good_one]
        constructor
        · rintro ⟨-, h2⟩; funext i; rw [Subsingleton.elim i 0, h2]
        · rintro rfl; exact ⟨h, rfl⟩
      rw [this]; simp
    · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      rintro A - ⟨hA, rfl⟩
      exact h ((good_one adj A).1 hA)
  | succ n ih =>
    have hbij : (univ.filter (fun A : Fin (n + 2) → Fin k → Fin m => Good adj A ∧ A 0 = r)).card =
        (univ.filter (fun B : Fin (n + 1) → Fin k → Fin m =>
          RowOK adj r ∧ Compat adj r (B 0) ∧ Good adj B)).card := by
      refine card_nbij' (fun A => Fin.tail A) (fun B => Fin.cons r B) ?_ ?_ ?_ ?_
      · intro A hA
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA ⊢
        obtain ⟨hA, rfl⟩ := hA
        rw [← Fin.cons_self_tail A, good_cons] at hA
        exact hA
      · intro B hB
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hB ⊢
        exact ⟨(good_cons adj r B).2 hB, rfl⟩
      · intro A hA
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA
        obtain ⟨-, rfl⟩ := hA
        exact Fin.cons_self_tail A
      · intro B _
        exact Fin.tail_cons _ _
    rw [hbij]
    simp only [hvec, step]
    split_ifs with hr
    · simp only [hr, true_and]
      rw [card_eq_sum_card_fiberwise (f := fun B : Fin (n + 1) → Fin k → Fin m => B 0)
        (t := univ) (fun _ _ => mem_univ _)]
      push_cast
      refine sum_congr rfl fun s _ => ?_
      rw [filter_filter]
      split_ifs with hc
      · rw [← ih s]
        congr 2
        ext B
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h2, h3⟩
        · rintro ⟨h2, rfl⟩; exact ⟨⟨hc, h2⟩, rfl⟩
      · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
        rintro B - ⟨⟨h1, -⟩, rfl⟩
        exact hc h1
    · simp [hr]

lemma count_succ_eq_sum (n : ℕ) : (count k adj (n + 1) : ℤ) = ∑ r, hvec k adj n r := by
  classical
  rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := fun A : Fin (n + 1) → Fin k → Fin m => A 0) (t := univ)
    (fun _ _ => mem_univ _)]
  push_cast
  refine sum_congr rfl fun r _ => ?_
  rw [← card_first, filter_filter]

/-! ### Linearity and the residual -/

variable (k) in
/-- `step` as a linear map. -/
def stepL : ((Fin k → Fin m) → ℤ) →ₗ[ℤ] ((Fin k → Fin m) → ℤ) where
  toFun := step k adj
  map_add' v w := by
    funext r
    simp only [step, Pi.add_apply]
    split_ifs
    · rw [← sum_add_distrib]; refine sum_congr rfl fun s _ => ?_; split_ifs <;> simp
    · simp
  map_smul' c v := by
    funext r
    simp only [step, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [mul_sum]; refine sum_congr rfl fun s _ => ?_; split_ifs <;> simp
    · simp

variable (k) in
/-- The vector residual of the recurrence `x(t+D) = ∑_{j<D} q j * x(t+D-1-j)`. -/
def residual (q : ℕ → ℤ) (D t : ℕ) : (Fin k → Fin m) → ℤ :=
  hvec k adj (t + D) - ∑ j ∈ range D, q j • hvec k adj (t + D - 1 - j)

lemma residual_succ (q : ℕ → ℤ) (D t : ℕ) :
    residual k adj q D (t + 1) = stepL k adj (residual k adj q D t) := by
  simp only [residual, map_sub, map_sum, map_smul]
  congr 1
  · rw [show t + 1 + D = (t + D) + 1 by omega]; rfl
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show t + 1 + D - 1 - j = (t + D - 1 - j) + 1 by omega]
    rfl

lemma residual_eq_zero {q : ℕ → ℤ} {D t₁ : ℕ} (h : residual k adj q D t₁ = 0) :
    ∀ t, t₁ ≤ t → residual k adj q D t = 0 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => rw [residual_succ, ih, map_zero]

/-- **The certificate.** A vanishing vector residual at `t₁` proves the recurrence for every
`n ≥ t₁ + D + 1`. -/
theorem recurrence_of_residual {q : ℕ → ℤ} {D t₁ : ℕ} (h : residual k adj q D t₁ = 0) :
    ∀ n, t₁ + D + 1 ≤ n →
      (count k adj n : ℤ) = ∑ j ∈ range D, q j * count k adj (n - 1 - j) := by
  intro n hn
  obtain ⟨t, rfl⟩ : ∃ t, n = t + D + 1 := ⟨n - D - 1, by omega⟩
  have hz := congrArg (fun v => ∑ r, v r) (residual_eq_zero adj h t (by omega))
  simp only [residual, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib,
    Pi.zero_apply, sum_const_zero] at hz
  rw [sum_comm] at hz
  simp_rw [← mul_sum] at hz
  rw [count_succ_eq_sum]
  rw [sub_eq_zero] at hz
  rw [hz]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show t + D + 1 - 1 - j = (t + D - 1 - j) + 1 by omega, count_succ_eq_sum]

/-! ### A memoised copy for computation -/

variable (k) in
/-- Tabulate a vector as an array (so that iterating `step` does not recompute). -/
def tab (v : (Fin k → Fin m) → ℤ) : Array ℤ :=
  Array.ofFn (fun i : Fin (m ^ k) => v (finFunctionFinEquiv.symm i))

/-- Read a tabulated vector. -/
def look (a : Array ℤ) (r : Fin k → Fin m) : ℤ := a.getD (finFunctionFinEquiv r) 0

lemma look_tab (v : (Fin k → Fin m) → ℤ) : look (tab k v) = v := by
  funext r
  have h := (finFunctionFinEquiv r).isLt
  simp only [look, tab, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, h, dite_true,
    Option.getD_some, Fin.eta, Equiv.symm_apply_apply]

variable (k) in
/-- `hvec` as a sequence of arrays. -/
def hvecA : ℕ → Array ℤ
  | 0 => tab k (hvec k adj 0)
  | n + 1 => tab k (step k adj (look (hvecA n)))

variable (k) in
/-- `hvec`, memoised. -/
def hvecM (n : ℕ) : (Fin k → Fin m) → ℤ := look (hvecA k adj n)

lemma hvecM_eq (n : ℕ) : hvecM k adj n = hvec k adj n := by
  induction n with
  | zero => simp [hvecM, hvecA, look_tab]
  | succ n ih => simp only [hvecM, hvecA, look_tab] at ih ⊢; rw [ih]; rfl

variable (k) in
/-- `residual`, computed from `hvecM`. -/
def residualM (q : ℕ → ℤ) (D t : ℕ) : (Fin k → Fin m) → ℤ :=
  let hs := (List.range (D + 1)).map fun i => hvecM k adj (t + i)
  fun r => (hs.getD D 0) r - ∑ j ∈ range D, q j * (hs.getD (D - 1 - j) 0) r

lemma residualM_eq (q : ℕ → ℤ) (D t : ℕ) : residualM k adj q D t = residual k adj q D t := by
  funext r
  simp only [residualM, residual, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  · rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, hvecM_eq]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, hvecM_eq,
      show t + (D - 1 - j) = t + D - 1 - j by omega]

end Hardin
