import StableBall.Sharp
import StableBall.Quadrature
import StableBall.Twist
import StableBall.Determinant

/-! The strict inequality for the stable cost defined by real cycles. -/
noncomputable section
namespace StableBall
open MeasureTheory Metric

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A b c : ℝ} {C : LoopData E} {T : Twist E}

/-- What is needed from the surface, in addition to the angular calculations.
The constant K bounds the periods of each loop in terms of its length. -/
structure Realization (C : LoopData E) (A : ℝ) (T : Twist E)
    (S : Surface (directions E) μ (T.cost C A) b c) where
  area : 0 < A
  spans : C.Spans
  K : ℝ
  pos : 0 < K
  period : ∀ γ, ‖C.loopClass γ‖ ≤ K * C.length γ
  D : E → E →L[ℝ] E
  deriv : ∀ z ≠ 0, HasFDerivAt T.q (D z) z
  blocks : ∀ (u : sphere (0:E) 1) (r : ℝ), 0 < r →
    BlockData (D (r • u.val)) b c (S.frame.y u ^ 2) (S.frame.v u)
  contJ : Continuous S.frame.J
  height : Continuous S.frame.y
  fibers : ∀ u, ∀ ψ ∈ S.forms.exactForms, Fibers C (T.q u.val)
    (Real.sqrt A * ∫ x, ‖S.forms.moved u x + ψ x‖ * S.ρ x ∂μ)

variable (S : Surface (directions E) μ (T.cost C A) b c)

omit [Nontrivial E] [IsProbabilityMeasure μ] in
/-- Recover coarea by taking the infimum over cycles, then the limit over periods. -/
theorem Realization.cost_le (R : Realization C A T S) :
    ∀ u, ∀ ψ ∈ S.forms.exactForms,
      T.cost C A u ≤ ∫ x, ‖S.forms.moved u x + ψ x‖ * S.ρ x ∂μ := by
  intro u ψ he
  have h := (R.fibers u ψ he).le (C.continuous_norm R.spans)
  exact (div_le_iff₀ (Real.sqrt_pos.mpr R.area)).mpr (by rwa [mul_comm])

/-- The derivative in a rotated frame supplies the radial change of variables. -/
def Realization.chart (R : Realization C A T S) :
    Chart A C.norm (T.cost C A) S.frame.J := by
  have det (u : sphere (0:E) 1) (r : ℝ) (hr : 0 < r) :
      |(R.D (r • u.val)).det| = S.frame.J u := by
    obtain ⟨hl,hu⟩ := S.frame.hy u
    exact (R.blocks u r hr).abs_det S.frame.left S.frame.right S.frame.triangle
      ⟨sq_nonneg _,pow_le_one₀ hl hu⟩ (S.frame.hv u)
  exact T.chart R.area R.spans R.pos R.period S.frame.J R.D R.deriv det

def remainder : ℝ :=
  0.00015 * tilt b c + 0.00029 * (1-anisotropy b c) +
    4 * (∫ u, loss μ (S.forms.kernel S.frame.j S.frame.h) S.ρ
       (T.cost C A) S.frame.j S.frame.h u ∂directions E) +
    3/2 * (∫ x, (S.forms.meanCost (directions E) S.frame.j S.frame.h x - 4/3*S.ρ x)^2 ∂μ)

/-- Inequality (6), including the coarea and square-completion errors. -/
theorem stable_ball_remainder (dim : Module.finrank ℝ E = 4) (R : Realization C A T S) :
    Real.pi^2/2 * (4/3 + remainder S) ≤ A^2 * (volume {z | C.norm z ≤ 1}).toReal := by
  letI := directions_prob dim
  let Z := Realization.chart S R
  have H := S.split.hodge (Realization.cost_le S R)
  have cy := R.height
  have cj : Continuous S.frame.j := by
    unfold Frame.j jacAxialJ jacRadius
    fun_prop
  have ch : Continuous S.frame.h := by
    unfold Frame.h jacAxialH jacRadius
    fun_prop
  have A₀ : Angular (directions E) (T.cost C A) S.frame.J S.frame.j S.frame.h :=
    angular_of_continuous Z.pos (fun u => jacAxialJ_pos _) (fun u => jacAxialH_pos _)
      S.frame.ratio (T.cost_cont R.spans) R.contJ cj ch
  have cmp := quantitative_comparison A₀ (H.toSurface S.regular A₀.jpos A₀.hpos)
    S.frame.normalization (S.frame.integrated_gain jacobian_moments_verified)
    (integrated_phase H S.regular S.pole S.base S.phase)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (polar dim Z)
  unfold remainder
  simpa only [add_assoc] using cmp

/-- The area-normalized volume of the stable ball of the loop system exceeds
2π²/3 given the geometric inputs. There are no numerical bounds to supply. -/
theorem stable_ball_lower (dim : Module.finrank ℝ E = 4) (R : Realization C A T S) :
    2 * Real.pi ^ 2 / 3 < A^2 * (volume {z | C.norm z ≤ 1}).toReal := by
  exact sharp_bound dim S (Realization.chart S R) (T.cost_cont R.spans) R.contJ R.height
    (Realization.cost_le S R) jacobian_moments_verified

/-- Equivalently, compare directly to product Lebesgue measure of the model. -/
theorem stable_ball_gt_model (dim : Module.finrank ℝ E = 4) (R : Realization C A T S) :
    (volume modelBall).toReal < A^2 * (volume {z | C.norm z ≤ 1}).toReal := by
  rw [modelBall_volume]
  exact stable_ball_lower S dim R

end StableBall
