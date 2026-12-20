import Pseudo.Curvature
import Pseudo.Interpolate
import Pseudo.Newton

/-! The moment criterion and the interpolation polynomials for arbitrary data. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Pseudo

open Polynomial

def ordinates (u : ℕ → ℝ) (i : ℕ) : ℝ := u (i+1) / ((i : ℝ)+1)
def oddPolynomial (u : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  x * (Lagrange.interpolate (Finset.range n) node (ordinates u)).eval (x^2)
def limitFn (u : ℕ → ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := H w x + u 1 * x

def Moments (u : ℕ → ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, u (n+2) - u (n+1) - (u (n+1) - u n) =
    ∫ r in Ioo (0 : ℝ) 1, w r * r^n

variable {w : ℝ → ℝ} {u : ℕ → ℝ}

theorem Shape.family_eval (s : Shape w) (a : Admissible w) (h0 : u 0 = 0)
    (hu : Moments u w) {n : ℕ} (hn : 0 < n) :
    newton (coeff w) n + C (u 1) = Lagrange.interpolate (Finset.range n) node (ordinates u) := by
  apply Lagrange.eq_interpolate_of_eval_eq _ nodes_strict.injective.injOn
  · rw [Finset.card_range]
    apply (degree_add_le _ _).trans_lt
    exact max_lt (newton_degree _ _) ((degree_C_le).trans_lt (by exact_mod_cast hn))
  intro i hi
  have he : partialSum (coeff w) n (i+1 : ℕ) = H w (i+1 : ℕ) := by
    refine HasSum.unique ?_ (s.newton_sum (i+1 : ℕ))
    apply hasSum_sum_of_ne_finset_zero
    intro m hm
    have him : i + 1 ≤ m := (Finset.mem_range.mp hi).trans_le
      (le_of_not_gt (mt Finset.mem_range.mpr hm))
    rw [vanishing him, mul_zero]
  have hr := s.interpolates a u h0 hu (i+1)
  rw [← he, ← newton_eval, Nat.cast_succ] at hr
  rw [eval_add, eval_C, ordinates, node, eq_div_iff (by positivity)]
  linear_combination hr

theorem Shape.family_converges (s : Shape w) (a : Admissible w) (h0 : u 0 = 0)
    (hu : Moments u w) (x : ℝ) :
    Tendsto (fun n => oddPolynomial u n x) atTop (𝓝 (limitFn u w x)) := by
  refine ((s.newton_sum x).tendsto_sum_nat.add_const (u 1 * x)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [oddPolynomial, ← s.family_eval a h0 hu hn, eval_add, eval_C, mul_add, newton_eval]
  simp only [partialSum, mul_comm x (u 1)]

theorem Shape.family_second (s : Shape w) (u : ℕ → ℝ) :
    deriv (deriv (limitFn u w)) = deriv (deriv (H w)) := by
  have he : deriv (limitFn u w) = fun x => H₁ w x + u 1 := by
    funext x
    exact ((s.deriv_H x).add ((hasDerivAt_id' x).const_mul (u 1)) |>.deriv.trans
      (by simp))
  rw [he, s.second]
  exact funext fun x => ((s.deriv_H₁ x).add_const (u 1)).deriv

/-- All conclusions of the criterion, stated for a sequence and its interpolants. -/
def Conclusion (u : ℕ → ℝ) (w : ℝ → ℝ) : Prop :=
  (∀ x, Tendsto (fun n => oddPolynomial u n x) atTop (𝓝 (limitFn u w x))) ∧
  (∀ n : ℕ, limitFn u w n = u n) ∧
  (∀ x : ℝ, x ≠ 0 → 0 < x * deriv (deriv (limitFn u w)) x ∧
    x * deriv (deriv (limitFn u w)) x < 2) ∧
  Tendsto (fun x => x * deriv (deriv (limitFn u w)) x) (cocompact ℝ) (𝓝 1)

theorem Shape.criterion (s : Shape w) (a : Admissible w) (h0 : u 0 = 0)
    (hu : Moments u w) : Conclusion u w := by
  refine ⟨s.family_converges a h0 hu, s.interpolates a u h0 hu, ?_, ?_⟩
  · intro x hx
    rw [s.family_second u]
    exact s.curvature hx
  · simp_rw [s.family_second u]
    exact s.curvature_limit

end Pseudo
