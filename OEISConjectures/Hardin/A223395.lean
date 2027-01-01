import OEISConjectures.Hardin.Basic

/-!
# OEIS A223395: 4 X 4 square grid graph coloring a rectangular array

A223395: 4 X 4 square grid graph coloring a rectangular array: number of n X 1 0..15 arrays where 0..15 label nodes of the square grid graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The entry records the conjecture (R. H. Hardin)

> Empirical: a(n) = 3*a(n-1) + 2*a(n-2) - 4*a(n-3).

**Theorem** (`A223395.a_rec`). For `n ≥ 4`, `a n = 3 * a (n - 1) + 2 * a (n - 2) - 4 * a (n - 3)`.

*Proof.* `Hardin.recurrence_of_residual`: the vector of first-row counts is carried by a linear
step, so a recurrence that holds for the whole vector at one index holds at every later index.
The vector residual at index 0 is zero over all 16 rows of length 1, checked by one
`native_decide` on the memoised computation `Hardin.residualM` (proved equal to the residual).
Trust base: standard axioms and that one `native_decide` (`cert_ok`).
-/

namespace A223395

open Hardin

/-- The 4 X 4 square grid graph with nodes labelled `i * 4 + j` (row `i`, column `j`):
two nodes are adjacent when they differ by one step in a row or in a column. The count does not
depend on the labelling. -/
def adj (x y : Fin 16) : Prop :=
  (x.val / 4 = y.val / 4 ∧ (x.val % 4 + 1 = y.val % 4 ∨ y.val % 4 + 1 = x.val % 4)) ∨
    (x.val % 4 = y.val % 4 ∧ (x.val / 4 + 1 = y.val / 4 ∨ y.val / 4 + 1 = x.val / 4))

instance : DecidableRel adj := fun x y => by unfold adj; infer_instance

/-- `a n`: the number of `n X 1` arrays of labels `0..15` whose horizontal and vertical
neighbours are adjacent in the graph. -/
noncomputable def a (n : ℕ) : ℕ := Hardin.count 1 adj n

/-- The conjectured coefficients, `a n = ∑_j q j * a (n - 1 - j)`. -/
def q (j : ℕ) : ℤ := [3, 2, -4].getD j 0

set_option trustEvalAsAxioms true in
theorem cert_ok : decide (∀ r, residualM 1 adj q 3 0 r = 0) = true := by native_decide

theorem cert : residual 1 adj q 3 0 = 0 := by
  rw [← residualM_eq]
  funext r
  exact of_decide_eq_true cert_ok r

theorem a_rec (n : ℕ) (hn : 4 ≤ n) :
    (a n : ℤ) = 3 * a (n - 1) + 2 * a (n - 2) - 4 * a (n - 3) := by
  have h := recurrence_of_residual adj cert n (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_sub] at h
  norm_num [q] at h
  simp only [a]
  linear_combination h

set_option trustEvalAsAxioms true in
/-- The first six terms, as listed in the OEIS entry (A223395), computed from the same vectors. -/
theorem values_ok :
    ((List.range 6).map fun i => ∑ r, hvecM 1 adj i r) = [16, 48, 152, 488, 1576, 5096] := by native_decide

/-- The definition reproduces the entry's first six terms: a sanity check that `a` is the entry's
sequence. -/
theorem a_values : ((List.range 6).map fun i => (a (i + 1) : ℤ)) = [16, 48, 152, 488, 1576, 5096] := by
  have e : (fun i => (a (i + 1) : ℤ)) = fun i => ∑ r, hvecM 1 adj i r := by
    funext i
    simp only [a, count_succ_eq_sum, hvecM_eq]
  rw [e]
  exact values_ok

end A223395
