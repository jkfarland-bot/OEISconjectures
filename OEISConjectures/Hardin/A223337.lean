import OEISConjectures.Hardin.Basic

/-!
# OEIS A223337: 5 X 5 X 5 triangular graph coloring a rectangular array

A223337: 5 X 5 X 5 triangular graph coloring a rectangular array: number of n X 1 0..14 arrays where 0..14 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 3,6 3,7 4,7 6,7 4,8 5,8 7,8 5,9 8,9 6,10 6,11 7,11 10,11 7,12 8,12 11,12 11,12 8,13 9,13 12,13 9,14 13,14 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The entry records the conjecture (R. H. Hardin)

> Empirical: a(n) = 4*a(n-1) + 4*a(n-2) - 8*a(n-3).

**Theorem** (`A223337.a_rec`). For `n ≥ 4`, `a n = 4 * a (n - 1) + 4 * a (n - 2) - 8 * a (n - 3)`.

*Proof.* `Hardin.recurrence_of_residual`: the vector of first-row counts is carried by a linear
step, so a recurrence that holds for the whole vector at one index holds at every later index.
The vector residual at index 0 is zero over all 15 rows of length 1, checked by one
`native_decide` on the memoised computation `Hardin.residualM` (proved equal to the residual).
Trust base: standard axioms and that one `native_decide` (`cert_ok`).
-/

namespace A223337

open Hardin

/-- The edges are exactly those listed in the entry's name. -/
def edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (2, 4), (2, 5), (3, 4), (3, 6), (3, 7), (4, 5), (4, 7), (4, 8), (5, 8), (5, 9), (6, 7), (6, 10), (6, 11), (7, 8), (7, 11), (7, 12), (8, 9), (8, 12), (8, 13), (9, 13), (9, 14), (10, 11), (11, 12), (12, 13), (13, 14)]

/-- Adjacency in the graph (edges are undirected). -/
def adj (x y : Fin 15) : Prop := (x.val, y.val) ∈ edges ∨ (y.val, x.val) ∈ edges

instance : DecidableRel adj := fun x y => by unfold adj; infer_instance

/-- `a n`: the number of `n X 1` arrays of labels `0..14` whose horizontal and vertical
neighbours are adjacent in the graph. -/
noncomputable def a (n : ℕ) : ℕ := Hardin.count 1 adj n

/-- The conjectured coefficients, `a n = ∑_j q j * a (n - 1 - j)`. -/
def q (j : ℕ) : ℤ := [4, 4, -8].getD j 0

set_option trustEvalAsAxioms true in
theorem cert_ok : decide (∀ r, residualM 1 adj q 3 0 r = 0) = true := by native_decide

theorem cert : residual 1 adj q 3 0 = 0 := by
  rw [← residualM_eq]
  funext r
  exact of_decide_eq_true cert_ok r

theorem a_rec (n : ℕ) (hn : 4 ≤ n) :
    (a n : ℤ) = 4 * a (n - 1) + 4 * a (n - 2) - 8 * a (n - 3) := by
  have h := recurrence_of_residual adj cert n (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_sub] at h
  norm_num [q] at h
  simp only [a]
  linear_combination h

set_option trustEvalAsAxioms true in
/-- The first six terms, as listed in the OEIS entry (A223337), computed from the same vectors. -/
theorem values_ok :
    ((List.range 6).map fun i => ∑ r, hvecM 1 adj i r) = [15, 60, 264, 1176, 5280, 23712] := by native_decide

/-- The definition reproduces the entry's first six terms: a sanity check that `a` is the entry's
sequence. -/
theorem a_values : ((List.range 6).map fun i => (a (i + 1) : ℤ)) = [15, 60, 264, 1176, 5280, 23712] := by
  have e : (fun i => (a (i + 1) : ℤ)) = fun i => ∑ r, hvecM 1 adj i r := by
    funext i
    simp only [a, count_succ_eq_sum, hvecM_eq]
  rw [e]
  exact values_ok

end A223337
