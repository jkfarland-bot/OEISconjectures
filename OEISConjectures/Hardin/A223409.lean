import OEISConjectures.Hardin.Basic

/-!
# OEIS A223409: 4 X 4 X 4 triangular graph without horizontal edges coloring a rectangular array

A223409: 4 X 4 X 4 triangular graph without horizontal edges coloring a rectangular array: number of n X 2 0..9 arrays where 0..9 label nodes of a graph with edges 0,1 0,2 1,3 1,4 2,4 2,5 3,6 3,7 4,7 4,8 5,8 5,9 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The entry records the conjecture (R. H. Hardin)

> Empirical: a(n) = 9*a(n-1) - 17*a(n-2) - 10*a(n-3) + 26*a(n-4) + 10*a(n-5).

**Theorem** (`A223409.a_rec`). For `n ≥ 6`, `a n = 9 * a (n - 1) - 17 * a (n - 2) - 10 * a (n - 3) + 26 * a (n - 4) + 10 * a (n - 5)`.

*Proof.* `Hardin.recurrence_of_residual`: the vector of first-row counts is carried by a linear
step, so a recurrence that holds for the whole vector at one index holds at every later index.
The vector residual at index 0 is zero over all 100 rows of length 2, checked by one
`native_decide` on the memoised computation `Hardin.residualM` (proved equal to the residual).
Trust base: standard axioms and that one `native_decide` (`cert_ok`).
-/

namespace A223409

open Hardin

/-- The edges are exactly those listed in the entry's name. -/
def edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 3), (1, 4), (2, 4), (2, 5), (3, 6), (3, 7), (4, 7), (4, 8), (5, 8), (5, 9)]

/-- Adjacency in the graph (edges are undirected). -/
def adj (x y : Fin 10) : Prop := (x.val, y.val) ∈ edges ∨ (y.val, x.val) ∈ edges

instance : DecidableRel adj := fun x y => by unfold adj; infer_instance

/-- `a n`: the number of `n X 2` arrays of labels `0..9` whose horizontal and vertical
neighbours are adjacent in the graph. -/
noncomputable def a (n : ℕ) : ℕ := Hardin.count 2 adj n

/-- The conjectured coefficients, `a n = ∑_j q j * a (n - 1 - j)`. -/
def q (j : ℕ) : ℤ := [9, -17, -10, 26, 10].getD j 0

set_option trustEvalAsAxioms true in
theorem cert_ok : decide (∀ r, residualM 2 adj q 5 0 r = 0) = true := by native_decide

theorem cert : residual 2 adj q 5 0 = 0 := by
  rw [← residualM_eq]
  funext r
  exact of_decide_eq_true cert_ok r

theorem a_rec (n : ℕ) (hn : 6 ≤ n) :
    (a n : ℤ) = 9 * a (n - 1) - 17 * a (n - 2) - 10 * a (n - 3) + 26 * a (n - 4) + 10 * a (n - 5) := by
  have h := recurrence_of_residual adj cert n (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_sub] at h
  norm_num [q] at h
  simp only [a]
  linear_combination h

set_option trustEvalAsAxioms true in
/-- The first six terms, as listed in the OEIS entry (A223409), computed from the same vectors. -/
theorem values_ok :
    ((List.range 6).map fun i => ∑ r, hvecM 2 adj i r) = [24, 132, 780, 4664, 28060, 169124] := by native_decide

/-- The definition reproduces the entry's first six terms: a sanity check that `a` is the entry's
sequence. -/
theorem a_values : ((List.range 6).map fun i => (a (i + 1) : ℤ)) = [24, 132, 780, 4664, 28060, 169124] := by
  have e : (fun i => (a (i + 1) : ℤ)) = fun i => ∑ r, hvecM 2 adj i r := by
    funext i
    simp only [a, count_succ_eq_sum, hvecM_eq]
  rw [e]
  exact values_ok

end A223409
