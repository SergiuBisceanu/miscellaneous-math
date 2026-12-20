import Pseudo.Results

/-! The two small Newton polynomials at the start of the paper. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Pseudo

lemma first_terms : c 0 = 0 ∧ c 1 = log 2 / 6 ∧ c 2 = -(log (8 / 3)) / 120 := by
  have h8 : log (8 / 3) = 3 * log 2 - log 3 := by
    rw [log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2^3 by norm_num,
      Real.log_pow]
    norm_num
  rw [h8]
  norm_num [c, ulgenes, Finset.sum_range_succ, Nat.factorial]
  ring_nf
  simp

def P (n : ℕ) (x : ℝ) : ℝ := x * (Q n).eval (x^2)

theorem second_interpolant (x : ℝ) :
    P 2 x = log 2 / 6 * (x * (x^2 - 1)) := by
  rw [P, Q, newton_eval]
  norm_num [partialSum, basis, Finset.sum_range_succ, first_terms.1, first_terms.2.1]

theorem second_bends_up {x : ℝ} (hx : 0 < x) :
    deriv (deriv (P 2)) x = x * log 2 ∧ 0 < deriv (deriv (P 2)) x := by
  have hp : P 2 = fun y => log 2 / 6 * (y*(y^2-1)) := funext second_interpolant
  have h₁ : deriv (P 2) = fun y => log 2 / 6 * (3*y^2-1) := by
    funext y
    rw [hp]
    apply HasDerivAt.deriv
    convert (((hasDerivAt_id' y).mul (((hasDerivAt_id' y).pow 2).sub_const 1)).const_mul
      (log 2 / 6)) using 1
    norm_num
    ring
  have h₂ : deriv (deriv (P 2)) x = x * log 2 := by
    rw [h₁]
    apply HasDerivAt.deriv
    convert (((((hasDerivAt_id' x).pow 2).const_mul 3).sub_const 1).const_mul
      (log 2 / 6)) using 1
    norm_num
    ring
  exact ⟨h₂, h₂.symm ▸ mul_pos hx (Real.log_pos (by norm_num : (1 : ℝ) < 2))⟩

theorem third_interpolant (x : ℝ) :
    P 3 x = P 2 x - log (8/3) / 120 * (x * (x^2-1) * (x^2-4)) := by
  simp only [P, Q, newton_eval, partialSum]
  rw [Finset.sum_range_succ, first_terms.2.2]
  norm_num [basis, Finset.prod_range_succ]
  ring

theorem third_second_derivative (x : ℝ) :
    deriv (deriv (P 3)) x = x * log 2 - log (8/3) / 120 * (20 * x^3 - 30*x) := by
  have hp : P 3 = fun y => log 2 / 6 * (y*(y^2-1)) -
        log (8/3) / 120 * (y^5-5*y^3+4*y) := by
    funext y
    rw [third_interpolant, second_interpolant]
    ring
  have h₁ : deriv (P 3) = fun y => log 2 / 6 * (3*y^2-1) -
      log (8/3) / 120 * (5*y^4-15*y^2+4) := by
    funext y
    rw [hp]
    apply HasDerivAt.deriv
    convert (((hasDerivAt_id' y).mul (((hasDerivAt_id' y).pow 2).sub_const 1)).const_mul
      (log 2 / 6)).sub (((((hasDerivAt_id' y).pow 5).sub
        (((hasDerivAt_id' y).pow 3).const_mul 5)).add
        ((hasDerivAt_id' y).const_mul 4)).const_mul (log (8/3) / 120)) using 1
    norm_num
    ring
  rw [h₁]
  apply HasDerivAt.deriv
  convert (((((hasDerivAt_id' x).pow 2).const_mul 3).sub_const 1).const_mul
    (log 2 / 6)).sub ((((((hasDerivAt_id' x).pow 4).const_mul 5).sub
      (((hasDerivAt_id' x).pow 2).const_mul 15)).add_const 4).const_mul
        (log (8/3) / 120)) using 1
  norm_num
  ring

theorem third_bends_down : deriv (deriv (P 3)) 3 < 0 := by
  rw [third_second_derivative]
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 8/3)
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end Pseudo
