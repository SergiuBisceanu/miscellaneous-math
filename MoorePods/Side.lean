import MoorePods.Angles
import MoorePods.Lift
import MoorePods.Trim
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The two sides of a pair of arms

From a point x off the arms, follow the angle between the two moving
points as they leave the junction together. It starts at zero and cannot
end at zero. Its final sign is locally constant in x. On the boundary
the angle never meets the branch cut, so its sign is read off at the tips.
-/

open Set

namespace MoorePods

private theorem sign_constant {X : Type} [TopologicalSpace X] {a : X → ℝ}
    (ha : Continuous a) (hn : ∀ x, a x ≠ 0) : IsLocallyConstant (fun x => 0 < a x) := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun x => ?_
  rcases (hn x).lt_or_gt with h | h
  · exact ⟨{y | a y < 0}, isOpen_lt ha continuous_const, h,
      fun y hy => propext (iff_of_false (not_lt.mpr (le_of_lt hy)) h.not_gt)⟩
  · exact ⟨{y | 0 < a y}, isOpen_lt continuous_const ha, h,
      fun y hy => propext (iff_of_true hy h)⟩

private theorem arg_sign {y : ℂ} (h : y ∈ Complex.slitPlane) :
    (0 < y.arg) = (0 < y.im) := by
  apply propext
  constructor
  · intro hp
    refine (Complex.arg_nonneg_iff.mp hp.le).lt_of_ne fun e => hp.ne' ?_
    have hr := (Complex.mem_slitPlane_iff.mp h).resolve_right (not_not.mpr e.symm)
    exact Complex.arg_eq_zero_iff.mpr ⟨hr.le, e.symm⟩
  · intro hi
    exact (Complex.arg_nonneg_iff.mpr hi.le).lt_of_ne
      fun e => hi.ne' (Complex.arg_eq_zero_iff.mp e.symm).2

/-- A locally constant test on any continuously parametrized set of probes
in the disk missing the pod, with explicit values on the circle. -/
theorem Pod.side {m : ℕ} (T : Pod m) {z : ℂ} {r : ℝ} (hs : T.Spans z r)
    {X : Type} [TopologicalSpace X] (q : X → ℂ) (hq : Continuous q)
    (inside : ∀ x, dist (q x) z ≤ r) (off : ∀ x, q x ∉ T.carrier)
    {i j : Fin m} (hij : i ≠ j) :
    ∃ b : X → Prop, IsLocallyConstant b ∧ ∀ x, dist (q x) z = r →
      b x = (0 < ((T.arm i 1 - q x) / (T.arm j 1 - q x)).im) := by
  let v (k) (p : unitInterval × X) := T.arm k p.1 - q p.2
  have mem (k) (t : unitInterval) : T.arm k t ∈ T.carrier :=
    mem_iUnion.mpr ⟨k, t, t.property, rfl⟩
  have ne (k) (t : unitInterval) (x) : T.arm k t ≠ q x :=
    fun e => off x (e ▸ mem k t)
  have vn (k p) : v k p ≠ 0 := sub_ne_zero.mpr (ne k p.1 p.2)
  have vc (k) : Continuous (v k) :=
    ((T.cont k).restrict.comp continuous_fst).sub (hq.comp continuous_snd)
  let f (p : unitInterval × X) := v i p / v j p
  have one (x) : f (0, x) = 1 := by
    have e : v i (0, x) = v j (0, x) := by simp [v, T.start]
    exact (congrArg (· / v j (0, x)) e).trans (div_self (vn j _))
  obtain ⟨a, ha, he, principal⟩ := lift_angle f ((vc i).div (vc j) (vn j))
    (fun p => div_ne_zero (vn i p) (vn j p)) one
  have nonzero (x) : a x ≠ 0 := by
    intro h
    have eq := he x
    rw [h, Circle.exp_zero] at eq
    have e := Circle.arg_exp (Complex.neg_pi_lt_arg (f (1, x))) (Complex.arg_le_pi _)
    rw [← eq, OneMemClass.coe_one, Complex.arg_one] at e
    exact arg_ne_zero (hs i).1 (hs j).1 (inside x) (T.tips_ne hij)
      (ne i 1 x) (ne j 1 x) e.symm
  refine ⟨_, sign_constant ha nonzero, fun x hx => ?_⟩
  have slit (t : unitInterval) : f (t, x) ∈ Complex.slitPlane :=
    slit_of_boundary (T.subset_closedBall hs (mem i t)) (T.subset_closedBall hs (mem j t))
      hx (ne i t x) (ne j t x)
  rw [principal x slit]
  exact arg_sign (slit 1)

end MoorePods
