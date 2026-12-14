import StableBall.Cycles
import StableBall.Polar

/-! The radial change of variables as a Lipschitz perturbation of the identity. -/
noncomputable section
namespace StableBall
open MeasureTheory Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- B(x) is the traceless matrix [Ds(x)], with B(0) = 0. The chord estimate
comes from projecting y to the orthogonal complement of the complex line of x. -/
structure Twist (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  B : E → E →L[ℝ] E
  unit : ∀ x, ‖B x‖ ≤ 1
  chord : ∀ x y, ‖B x - B y‖ * ‖y‖ ≤ 2 * ‖x - y‖
  radial : ∀ x (r : ℝ), 0 < r → B (r • x) = B x

namespace Twist
variable (T : Twist E)

def move (x : E) := (7/50:ℝ) • (T.B x) x
def q (x : E) := x + T.move x

theorem contraction (x y : E) : ‖T.move x - T.move y‖ ≤ (21/50:ℝ) * ‖x - y‖ := by
  have hd : T.B x x - T.B y y = T.B x (x-y) + (T.B x - T.B y) y := by
    rw [map_sub, ContinuousLinearMap.sub_apply]; abel
  have hx := ((T.B x).le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_right
    (T.unit x) (norm_nonneg (x-y)))
  have hy := ((T.B x - T.B y).le_opNorm y).trans (T.chord x y)
  unfold move
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<7/50), hd]
  linarith only [hx, hy, norm_add_le (T.B x (x-y)) ((T.B x - T.B y) y)]

theorem continuous_q : Continuous T.q := by
  have h : LipschitzWith (1:NNReal) T.move := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, NNReal.coe_one, one_mul]
    linarith [T.contraction x y, norm_nonneg (x-y)]
  exact continuous_id.add h.continuous

theorem injective : Function.Injective T.q := by
  intro x y he
  have hh : T.move x - T.move y = -(x-y) := by
    unfold q at he
    rw [neg_sub]
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [add_comm]
    exact he
  have h := T.contraction x y
  rw [hh, norm_neg] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-y)] : ‖x-y‖ = 0))

theorem radial_q (x : E) {r : ℝ} (hr : 0 < r) : T.q (r • x) = r • T.q x := by
  unfold q move
  rw [T.radial x r hr, map_smul, smul_add, smul_comm r (7/50:ℝ)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : ℝ} {C : LoopData E}

def cost (C : LoopData E) (A : ℝ) (u : sphere (0:E) 1) :=
  C.norm (T.q u.val) / Real.sqrt A

omit [MeasurableSpace E] [BorelSpace E] in
theorem cost_cont (hspan : C.Spans) : Continuous (T.cost C A) :=
  ((C.continuous_norm hspan).comp (T.continuous_q.comp continuous_subtype_val)).div_const _

def chart {K : ℝ} (ha : 0 < A) (hspan : C.Spans) (hk : 0 < K)
    (bounds : ∀ γ, ‖C.loopClass γ‖ ≤ K * C.length γ)
    (J : sphere (0:E) 1 → ℝ) (D : E → E →L[ℝ] E)
    (deriv : ∀ z ≠ 0, HasFDerivAt T.q (D z) z)
    (jac : ∀ (u : sphere (0:E) 1) (r : ℝ), 0 < r → |(D (r • u.val)).det| = J u) :
    Chart A C.norm (T.cost C A) J where
  q := T.q
  D := D
  area := ha
  finite := by
    have h : {z | C.norm z ≤ 1} ⊆ closedBall (0:E) K := by
      intro z hz
      rw [mem_closedBall, dist_zero_right]
      exact (C.ambient_norm_le hspan hk bounds z).trans (mul_le_of_le_one_right hk.le hz)
    exact ne_top_of_le_ne_top (measure_closedBall_lt_top.ne) (measure_mono h)
  meas := (measurableSet_singleton (0:E)).compl.inter
    (measurableSet_lt ((C.continuous_norm hspan).comp T.continuous_q).measurable
      measurable_const)
  deriv := deriv
  inj := T.injective.injOn
  pos := by
    intro u
    have h0 : T.q 0 = 0 := by simp [q, move]
    have hn : T.q u.val ≠ 0 := by
      intro hq
      exact ne_of_mem_sphere u.2 one_ne_zero (T.injective (hq.trans h0.symm))
    have h := (norm_pos_iff.mpr hn).trans_le (C.ambient_norm_le hspan hk bounds _)
    exact div_pos (pos_of_mul_pos_right h hk.le) (Real.sqrt_pos.mpr ha)
  cost := by
    intro u r hr
    rw [T.radial_q _ hr, C.norm_smul hspan, abs_of_pos hr, cost,
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr ha).ne']
  jac := jac

end Twist
end StableBall
