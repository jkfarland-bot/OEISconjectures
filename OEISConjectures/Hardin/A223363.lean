import OEISConjectures.Hardin.Basic

/-!
# OEIS A223363: 6 X 6 X 6 triangular graph coloring a rectangular array

A223363: 6 X 6 X 6 triangular graph coloring a rectangular array: number of n X 1 0..20 arrays where 0..20 label nodes of the fully triangulated graph and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The entry records the conjecture (R. H. Hardin)

> Empirical: a(n) = 6*a(n-1) - 4*a(n-2) - 8*a(n-3).

**Theorem** (`A223363.a_rec`). For `n ≥ 4`, `a n = 6 * a (n - 1) - 4 * a (n - 2) - 8 * a (n - 3)`.

*Proof.* `Hardin.recurrence_of_residual`: the vector of first-row counts is carried by a linear
step, so a recurrence that holds for the whole vector at one index holds at every later index.
The vector residual at index 0 is zero over all 21 rows of length 1, checked by one
`native_decide` on the memoised computation `Hardin.residualM` (proved equal to the residual).
Trust base: standard axioms and that one `native_decide` (`cert_ok`).
-/

namespace A223363

open Hardin

/-- The entry names the fully triangulated 6 X 6 X 6 triangular graph without listing labels. We label its points `(i, j)`, `0 ≤ j ≤ i`, row by row; edges join `(i, j)` to `(i, j+1)`, `(i+1, j)` and `(i+1, j+1)`. The count does not depend on the labelling. -/
def edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (2, 4), (2, 5), (3, 4), (3, 6), (3, 7), (4, 5), (4, 7), (4, 8), (5, 8), (5, 9), (6, 7), (6, 10), (6, 11), (7, 8), (7, 11), (7, 12), (8, 9), (8, 12), (8, 13), (9, 13), (9, 14), (10, 11), (10, 15), (10, 16), (11, 12), (11, 16), (11, 17), (12, 13), (12, 17), (12, 18), (13, 14), (13, 18), (13, 19), (14, 19), (14, 20), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20)]

/-- Adjacency in the graph (edges are undirected). -/
def adj (x y : Fin 21) : Prop := (x.val, y.val) ∈ edges ∨ (y.val, x.val) ∈ edges

instance : DecidableRel adj := fun x y => by unfold adj; infer_instance

/-- `a n`: the number of `n X 1` arrays of labels `0..20` whose horizontal and vertical
neighbours are adjacent in the graph. -/
noncomputable def a (n : ℕ) : ℕ := Hardin.count 1 adj n

/-- The conjectured coefficients, `a n = ∑_j q j * a (n - 1 - j)`. -/
def q (j : ℕ) : ℤ := [6, -4, -8].getD j 0

set_option trustEvalAsAxioms true in
theorem cert_ok : decide (∀ r, residualM 1 adj q 3 0 r = 0) = true := by native_decide

theorem cert : residual 1 adj q 3 0 = 0 := by
  rw [← residualM_eq]
  funext r
  exact of_decide_eq_true cert_ok r

theorem a_rec (n : ℕ) (hn : 4 ≤ n) :
    (a n : ℤ) = 6 * a (n - 1) - 4 * a (n - 2) - 8 * a (n - 3) := by
  have h := recurrence_of_residual adj cert n (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_sub] at h
  norm_num [q] at h
  simp only [a]
  linear_combination h

set_option trustEvalAsAxioms true in
/-- The first six terms, as listed in the OEIS entry (A223363), computed from the same vectors. -/
theorem values_ok :
    ((List.range 6).map fun i => ∑ r, hvecM 1 adj i r) = [21, 90, 420, 1992, 9552, 45984] := by native_decide

/-- The definition reproduces the entry's first six terms: a sanity check that `a` is the entry's
sequence. -/
theorem a_values : ((List.range 6).map fun i => (a (i + 1) : ℤ)) = [21, 90, 420, 1992, 9552, 45984] := by
  have e : (fun i => (a (i + 1) : ℤ)) = fun i => ∑ r, hvecM 1 adj i r := by
    funext i
    simp only [a, count_succ_eq_sum, hvecM_eq]
  rw [e]
  exact values_ok

end A223363
