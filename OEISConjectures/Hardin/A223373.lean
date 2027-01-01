import OEISConjectures.Hardin.Basic

/-!
# OEIS A223373: 3 X 3 square grid graph coloring a rectangular array

A223373: 3 X 3 square grid graph coloring a rectangular array: number of n X 2 0..8 arrays where 0..8 label nodes of the square grid graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The entry records the conjecture (R. H. Hardin)

> Empirical: a(n) = 7*a(n-1) - 4*a(n-2).

**Theorem** (`A223373.a_rec`). For `n ≥ 3`, `a n = 7 * a (n - 1) - 4 * a (n - 2)`.

*Proof.* `Hardin.recurrence_of_residual`: the vector of first-row counts is carried by a linear
step, so a recurrence that holds for the whole vector at one index holds at every later index.
The vector residual at index 0 is zero over all 81 rows of length 2, checked by one
`native_decide` on the memoised computation `Hardin.residualM` (proved equal to the residual).
Trust base: standard axioms and that one `native_decide` (`cert_ok`).
-/

namespace A223373

open Hardin

/-- The 3 X 3 square grid graph with nodes labelled `i * 3 + j` (row `i`, column `j`):
two nodes are adjacent when they differ by one step in a row or in a column. The count does not
depend on the labelling. -/
def adj (x y : Fin 9) : Prop :=
  (x.val / 3 = y.val / 3 ∧ (x.val % 3 + 1 = y.val % 3 ∨ y.val % 3 + 1 = x.val % 3)) ∨
    (x.val % 3 = y.val % 3 ∧ (x.val / 3 + 1 = y.val / 3 ∨ y.val / 3 + 1 = x.val / 3))

instance : DecidableRel adj := fun x y => by unfold adj; infer_instance

/-- `a n`: the number of `n X 2` arrays of labels `0..8` whose horizontal and vertical
neighbours are adjacent in the graph. -/
noncomputable def a (n : ℕ) : ℕ := Hardin.count 2 adj n

/-- The conjectured coefficients, `a n = ∑_j q j * a (n - 1 - j)`. -/
def q (j : ℕ) : ℤ := [7, -4].getD j 0

set_option trustEvalAsAxioms true in
theorem cert_ok : decide (∀ r, residualM 2 adj q 2 0 r = 0) = true := by native_decide

theorem cert : residual 2 adj q 2 0 = 0 := by
  rw [← residualM_eq]
  funext r
  exact of_decide_eq_true cert_ok r

theorem a_rec (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℤ) = 7 * a (n - 1) - 4 * a (n - 2) := by
  have h := recurrence_of_residual adj cert n (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_sub] at h
  norm_num [q] at h
  simp only [a]
  linear_combination h

set_option trustEvalAsAxioms true in
/-- The first six terms, as listed in the OEIS entry (A223373), computed from the same vectors. -/
theorem values_ok :
    ((List.range 6).map fun i => ∑ r, hvecM 2 adj i r) = [24, 144, 912, 5808, 37008, 235824] := by native_decide

/-- The definition reproduces the entry's first six terms: a sanity check that `a` is the entry's
sequence. -/
theorem a_values : ((List.range 6).map fun i => (a (i + 1) : ℤ)) = [24, 144, 912, 5808, 37008, 235824] := by
  have e : (fun i => (a (i + 1) : ℤ)) = fun i => ∑ r, hvecM 2 adj i r := by
    funext i
    simp only [a, count_succ_eq_sum, hvecM_eq]
  rw [e]
  exact values_ok

end A223373
