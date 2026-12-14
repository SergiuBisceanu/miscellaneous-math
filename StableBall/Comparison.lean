import StableBall.Scalar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-! The volume comparison with the two error terms from the surface integral retained. -/
open MeasureTheory
noncomputable section
namespace StableBall

def weight (j h : ℝ) := j / h^5

def gain (J j h : ℝ) := (J-j)/(5*h^4) - 0.09*(J-j)^2 / (h^4*j)

theorem weighted_support {J j h d : ℝ} (hj : 0 < j) (hh : 0 < h) (hd : 0 < d)
    (hJ : 5*j ≤ 6*J) :
    5 * (weight j h * h) + 5 * gain J j h ≤ J/d^4 + 4*(weight j h * d) := by
  have hr : -(1/6) ≤ (J-j)/j := (le_div_iff₀ hj).mpr (by linarith)
  have s := mul_le_mul_of_nonneg_left (support _ _ hr (div_pos hd hh)) (show 0 ≤ j/h^4 by positivity)
  unfold gain weight
  convert s using 1 <;> field_simp <;> ring

variable {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    {ν : Measure U} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

structure Angular (ν : Measure U) (d J j h : U → ℝ) : Prop where
  dpos : ∀ u, 0 < d u
  jpos : ∀ u, 0 < j u
  hpos : ∀ u, 0 < h u
  ratio : ∀ u, 5 * j u ≤ 6 * J u
  polar_int : Integrable (fun u => J u / d u^4) ν
  model_int : Integrable (fun u => weight (j u) (h u) * h u) ν
  gain_int : Integrable (fun u => gain (J u) (j u) (h u)) ν
  length_int : Integrable (fun u => weight (j u) (h u) * d u) ν

variable {d J j h : U → ℝ}

omit [IsProbabilityMeasure ν] in
theorem angular_comparison (H : Angular ν d J j h) :
    5 * (∫ u, weight (j u) (h u) * h u ∂ν) + 5 * (∫ u, gain (J u) (j u) (h u) ∂ν) ≤
    (∫ u, J u / d u^4 ∂ν) + 4 * (∫ u, weight (j u) (h u) * d u ∂ν) := by
  have e := integral_mono ((H.model_int.const_mul 5).add (H.gain_int.const_mul 5))
    (H.polar_int.add (H.length_int.const_mul 4))
    (fun u => weighted_support (H.jpos u) (H.hpos u) (H.dpos u) (H.ratio u))
  simp only [Pi.add_apply] at e
  rw [integral_add (H.model_int.const_mul 5) (H.gain_int.const_mul 5),
      integral_add H.polar_int (H.length_int.const_mul 4)] at e
  simpa only [integral_const_mul] using e

/-- K is the weighted length of the corrected form and F is its direction average. -/
structure SurfaceData (ν : Measure U) (μ : Measure X) (d j h : U → ℝ)
    (ρ F : X → ℝ) (K : U → X → ℝ) : Prop where
  area : (∫ x, (ρ x)^2 ∂μ) = 1
  cost : ∀ u, weight (j u) (h u) * d u ≤ ∫ x, K u x * ρ x ∂μ
  mean : ∀ x, (∫ u, K u x ∂ν) = F x
  joint : Integrable (Function.uncurry (fun u x => K u x * ρ x)) (ν.prod μ)
  dens_int : Integrable (fun x => (ρ x)^2) μ
  mean_int : Integrable (fun x => (F x)^2) μ

variable {ρ F : X → ℝ} {K : U → X → ℝ}

def loss (μ : Measure X) (K : U → X → ℝ) (ρ : X → ℝ) (d j h : U → ℝ) (u : U) :=
  (∫ x, K u x * ρ x ∂μ) - weight (j u) (h u) * d u

theorem surface_identity (S : SurfaceData ν μ d j h ρ F K)
    (hc : Integrable (fun u => weight (j u) (h u) * d u) ν) :
    4 * (∫ u, weight (j u) (h u) * d u ∂ν) +
      4 * (∫ u, loss μ K ρ d j h u ∂ν) +
      3/2 * (∫ x, (F x - 4/3 * ρ x)^2 ∂μ) =
      3/2 * (∫ x, (F x)^2 ∂μ) + 8/3 := by
  have e : (fun x => ∫ u, K u x * ρ x ∂ν) = fun x => F x * ρ x := by
    funext x
    rw [integral_mul_const, S.mean]
  have hi : Integrable (fun x => F x * ρ x) μ := by
    rw [← e]
    exact S.joint.integral_prod_right
  have sq : (fun x => (F x - 4/3 * ρ x)^2) =
      fun x => (F x)^2 + (16/9) * (ρ x)^2 - (8/3) * (F x * ρ x) := by
    funext x
    ring
  unfold loss
  have hl : Integrable (fun u => ∫ x, K u x * ρ x ∂μ) ν := S.joint.integral_prod_left
  have ha : Integrable (fun x => (F x)^2 + (16/9) * (ρ x)^2) μ :=
    S.mean_int.add (S.dens_int.const_mul (16/9))
  rw [integral_sub hl hc, integral_integral_swap S.joint, e,
    sq, integral_sub ha (hi.const_mul (8/3)),
    integral_add S.mean_int (S.dens_int.const_mul (16/9)), integral_const_mul,
    integral_const_mul, S.area]
  ring

/-- The gap controls both the slack in coarea and the Cauchy–Schwarz defect. -/
theorem quantitative_comparison (H : Angular ν d J j h) (S : SurfaceData ν μ d j h ρ F K)
    {p m : ℝ} (model : (∫ u, weight (j u) (h u) * h u ∂ν) = 4/3)
    (jac : 0.00285*p + 0.0127*(1-m) ≤ ∫ u, gain (J u) (j u) (h u) ∂ν)
    (phase : (∫ x, (F x)^2 ∂μ) ≤ (4/3)^2 + 0.0094*p + 4.30*(7/50)^2*(1-m)/2) :
    4/3 + 0.00015*p + 0.00029*(1-m) +
      4 * (∫ u, loss μ K ρ d j h u ∂ν) +
      3/2 * (∫ x, (F x - 4/3 * ρ x)^2 ∂μ) ≤ ∫ u, J u / d u^4 ∂ν := by
  linarith only [angular_comparison H, surface_identity S H.length_int, model, jac, phase]

theorem volume_gap (H : Angular ν d J j h) (S : SurfaceData ν μ d j h ρ F K)
    {p m : ℝ} (model : (∫ u, weight (j u) (h u) * h u ∂ν) = 4/3)
    (jac : 0.00285*p + 0.0127*(1-m) ≤ ∫ u, gain (J u) (j u) (h u) ∂ν)
    (phase : (∫ x, (F x)^2 ∂μ) ≤ (4/3)^2 + 0.0094*p + 4.30*(7/50)^2*(1-m)/2) :
    4/3 + 0.00015*p + 0.00029*(1-m) ≤ ∫ u, J u / d u^4 ∂ν := by
  have hl : 0 ≤ ∫ u, loss μ K ρ d j h u ∂ν :=
    integral_nonneg (fun u => sub_nonneg.mpr (S.cost u))
  have hs : 0 ≤ ∫ x, (F x - 4/3 * ρ x)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  linarith only [quantitative_comparison H S model jac phase, hl, hs]

end StableBall
