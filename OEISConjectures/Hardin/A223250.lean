import OEISConjectures.Hardin.Basic

/-!
# OEIS A223250: Two-loop graph coloring a rectangular array

A223250: Two-loop graph coloring a rectangular array: number of n X 3 0..4 arrays where 0..4 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The entry records the conjecture (R. H. Hardin)

> Empirical: a(n) = 2*a(n-1) +75*a(n-2) -126*a(n-3) -70*a(n-4) +48*a(n-5).

**Theorem** (`A223250.a_rec`). For `n ≥ 6`, `a n = 2 * a (n - 1) + 75 * a (n - 2) - 126 * a (n - 3) - 70 * a (n - 4) + 48 * a (n - 5)`.

*Proof.* `Hardin.recurrence_of_residual`: the vector of first-row counts is carried by a linear
step, so a recurrence that holds for the whole vector at one index holds at every later index.
The vector residual at index 0 is zero over all 125 rows of length 3, checked by one
`native_decide` on the memoised computation `Hardin.residualM` (proved equal to the residual).
Trust base: standard axioms and that one `native_decide` (`cert_ok`).
-/

namespace A223250

open Hardin

/-- The edges are exactly those listed in the entry's name. -/
def edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 4)]

/-- Adjacency in the graph (edges are undirected). -/
def adj (x y : Fin 5) : Prop := (x.val, y.val) ∈ edges ∨ (y.val, x.val) ∈ edges

instance : DecidableRel adj := fun x y => by unfold adj; infer_instance

/-- `a n`: the number of `n X 3` arrays of labels `0..4` whose horizontal and vertical
neighbours are adjacent in the graph. -/
noncomputable def a (n : ℕ) : ℕ := Hardin.count 3 adj n

/-- The conjectured coefficients, `a n = ∑_j q j * a (n - 1 - j)`. -/
def q (j : ℕ) : ℤ := [2, 75, -126, -70, 48].getD j 0

set_option trustEvalAsAxioms true in
theorem cert_ok : decide (∀ r, residualM 3 adj q 5 0 r = 0) = true := by native_decide

theorem cert : residual 3 adj q 5 0 = 0 := by
  rw [← residualM_eq]
  funext r
  exact of_decide_eq_true cert_ok r

theorem a_rec (n : ℕ) (hn : 6 ≤ n) :
    (a n : ℤ) = 2 * a (n - 1) + 75 * a (n - 2) - 126 * a (n - 3) - 70 * a (n - 4) + 48 * a (n - 5) := by
  have h := recurrence_of_residual adj cert n (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_sub] at h
  norm_num [q] at h
  simp only [a]
  linear_combination h

set_option trustEvalAsAxioms true in
/-- The first six terms, as listed in the OEIS entry (A223250), computed from the same vectors. -/
theorem values_ok :
    ((List.range 6).map fun i => ∑ r, hvecM 3 adj i r) = [32, 236, 2172, 17828, 166892, 1382228] := by native_decide

/-- The definition reproduces the entry's first six terms: a sanity check that `a` is the entry's
sequence. -/
theorem a_values : ((List.range 6).map fun i => (a (i + 1) : ℤ)) = [32, 236, 2172, 17828, 166892, 1382228] := by
  have e : (fun i => (a (i + 1) : ℤ)) = fun i => ∑ r, hvecM 3 adj i r := by
    funext i
    simp only [a, count_succ_eq_sum, hvecM_eq]
  rw [e]
  exact values_ok

end A223250
