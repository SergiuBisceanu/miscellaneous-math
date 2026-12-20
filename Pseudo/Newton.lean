import Pseudo.Base

/-!
For the odd problem we interpolate a polynomial in the *square* of the
variable. At the node (j+1)² the prescribed value is log((j+1)!)/(j+1).
The conversion back to x is exactly the basis used in the paper.
-/
noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Pseudo

open Polynomial

def node (j : ℕ) : ℝ := ((j : ℝ) + 1)^2
def value (j : ℕ) : ℝ := log ((j+1).factorial : ℝ) / ((j : ℝ) + 1)
def newton (c : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range n, C (c j) * Lagrange.nodal (Finset.range j) node

def partialSum (c : ℕ → ℝ) (n : ℕ) (x : ℝ) := ∑ j ∈ Finset.range n, c j * basis j x

lemma newton_eval (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    x * eval (x^2) (newton c n) = partialSum c n x := by
  simp only [newton, eval_finset_sum, eval_mul, eval_C, Lagrange.eval_nodal,
    Finset.mul_sum, partialSum, basis, node]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma newton_degree (c : ℕ → ℝ) (n : ℕ) : (newton c n).degree < (n : WithBot ℕ) := by
  induction n with
  | zero => simp [newton]
  | succ n ih =>
    rw [show newton c (n+1) = newton c n + C (c n) * Lagrange.nodal (Finset.range n) node by
      simp only [newton, Finset.sum_range_succ]]
    have hlt : (n : WithBot ℕ) < ((n+1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.lt_succ_self n
    refine degree_add_le _ _ |>.trans_lt (max_lt (ih.trans hlt) ?_)
    apply lt_of_le_of_lt (degree_mul_le _ _)
    rw [Lagrange.degree_nodal, Finset.card_range]
    exact (add_le_add_right (degree_C_le (a:=c n)) _).trans_lt (by simpa using hlt)

lemma vanishing {n j : ℕ} (hj : n ≤ j) : basis j n = 0 := by
  cases n with
  | zero => simp [basis]
  | succ n =>
    unfold basis
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.mpr hj) ?_)
    simp

lemma partial_stable (c : ℕ → ℝ) (n N : ℕ) (hN : n ≤ N) :
    partialSum c N n = partialSum c n n := by
  symm
  apply Finset.sum_subset (Finset.range_mono hN)
  intro j _ hj
  rw [vanishing (le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))), mul_zero]

lemma nodes_strict : StrictMono node := by
  intro i j hij
  have hh : (i : ℝ) < j := by exact_mod_cast hij
  unfold node
  gcongr

/-- Equality with the interpolation operator, including the empty polynomial. -/
theorem eq_interpolant (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, partialSum c n n = log (n.factorial : ℝ)) (n : ℕ) :
    newton c n = Lagrange.interpolate (Finset.range n) node value := by
  apply Lagrange.eq_interpolate_of_eval_eq _ nodes_strict.injective.injOn
    (by simpa using newton_degree c n)
  intro i hi
  have h := (newton_eval c n (i+1 : ℕ)).trans
    ((partial_stable c (i+1) n (Finset.mem_range.mp hi)).trans (hc (i+1)))
  simp only [Nat.cast_add, Nat.cast_one] at h
  rw [value, node, eq_div_iff (by positivity)]
  simpa only [mul_comm] using h

lemma partial_neg (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    partialSum c n (-x) = -partialSum c n x := by
  simp [← newton_eval]

end Pseudo
