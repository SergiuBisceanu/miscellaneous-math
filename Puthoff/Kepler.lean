import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
## The Coulomb virial obstruction

The probability space describes an observation at a random phase.
We integrate both radial densities, prove the fourth moment inequality
under two virial identities, and deduce both identities for stationary
Kepler motion in a real inner product space. The final estimate measures
the correlation needed from an additional force.

In atomic units write U = 1/r, Z = ‖p‖², A = 2U − Z and D = ⟪x,p⟫.
Energy can vary across the ensemble and need not be negative.
-/

open MeasureTheory Set Real
noncomputable section
namespace Puthoff.Kepler

/-- Hydrogen 1s radial law in atomic units. -/
def oneS : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity
    (fun r : ℝ => ENNReal.ofReal (4 * r ^ 2 * exp (-(2 * r))))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : Ω → ℝ}

/-- Hydrogen 1s momentum magnitude distribution, in atomic units. -/
def oneSMomentum : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity
    (fun p : ℝ => ENNReal.ofReal ((32 / π) * p ^ 2 / (1 + p ^ 2)^4))

private def primitive (x : ℝ) : ℝ :=
  5 * arctan x / 16 - (33*x^5 + 40*x^3 + 15*x) / (48*(1+x^2)^3)

private theorem deriv_primitive (x : ℝ) :
    HasDerivAt primitive (x^6 / (1 + x^2)^4) x := by
  have hx := hasDerivAt_id' x
  have hn := (((hx.fun_pow 5).const_mul 33).add
    ((hx.fun_pow 3).const_mul 40)).add (hx.const_mul 15)
  have hd := (((hx.fun_pow 2).const_add 1).fun_pow 3).const_mul 48
  have h := (((hasDerivAt_arctan x).const_mul 5).div_const 16).sub
    (hn.div hd (by positivity))
  convert h using 1
  norm_num
  field_simp
  ring

open Filter Topology in
private theorem limit_primitive : Tendsto primitive atTop (𝓝 (5*π/32)) := by
  let g (u : ℝ) := (33*u + 40*u^3 + 15*u^5) / (48*(1+u^2)^3)
  have hg : ContinuousAt g 0 := by
    unfold g
    fun_prop (disch := positivity)
  have hm : Tendsto (fun x : ℝ => g x⁻¹) atTop (𝓝 0) := by
    simpa [g, Function.comp_def] using hg.tendsto.comp tendsto_inv_atTop_zero
  have hlim := tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop
  have h := ((hlim.const_mul 5).div_const 16).sub hm
  rw [show 5 * (π/2) / 16 - 0 = 5 * π / 32 by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [primitive, g]
  congr 1
  field_simp
  ring

theorem oneSMomentum_fourth {p : Ω → ℝ} (hp : Measurable p) (law : μ.map p = oneSMomentum) :
    (∫ ω, (p ω)^4 ∂μ) = 5 := by
  have hi : (∫ x : ℝ in Ioi 0, x^6 / (1 + x^2)^4) = 5 * π / 32 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => deriv_primitive x)
      (fun x _ => by positivity) limit_primitive]
    simp [primitive]
  rw [← integral_map hp.aemeasurable (f := fun x => x^4) (by fun_prop), law,
    oneSMomentum, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x : ℝ in Ioi 0, (32 / π) * (x^6 / (1+x^2)^4) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      ring
    _ = 5 := by
      rw [integral_const_mul, hi]
      field_simp

theorem oneS_integral (hr : Measurable r) (law : μ.map r = oneS)
    {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ ω, g (r ω) ∂μ) = ∫ s : ℝ in Ioi 0, (4 * s ^ 2 * exp (-(2 * s))) * g s := by
  rw [← integral_map hr.aemeasurable hg.aestronglyMeasurable, law, oneS,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem oneS_inverse (hr : Measurable r) (law : μ.map r = oneS) :
    (∫ ω, (r ω)⁻¹ ∂μ) = 1 := by
  have H := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 2)
    (by norm_num) (by norm_num)
  have hG : Real.Gamma 2 = 1 := by simp
  norm_num [hG] at H
  rw [oneS_integral hr law (g := fun r => r⁻¹) (by fun_prop)]
  calc
    _ = ∫ x : ℝ in Ioi 0, 4 * (x * exp (-(2 * x))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx' : 0 < x := hx
      field_simp
    _ = 1 := by rw [integral_const_mul, H]; norm_num

theorem oneS_inverse_sq (hr : Measurable r) (law : μ.map r = oneS) :
    (∫ ω, ((r ω)⁻¹) ^ 2 ∂μ) = 2 := by
  rw [oneS_integral hr law (g := fun r => (r⁻¹)^2) (by fun_prop)]
  calc
    _ = ∫ x : ℝ in Ioi 0, 4 * exp (-2 * x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx' : 0 < x := hx
      dsimp only
      rw [neg_mul]
      field_simp
    _ = 2 := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
      norm_num

/-- Squared distance to the cap A ≤ 2/r where A denotes minus twice the
instantaneous classical energy. -/
def penalty (t : ℝ) : ℝ → ℝ :=
  (Ioi (2 / t)).indicator fun x => (t - 2 * x⁻¹)^2

/-- Shifting the integration variable by 2/t cancels the inverse powers of r. -/
theorem oneS_penalty [IsProbabilityMeasure μ] (hr : Measurable r)
    (law : μ.map r = oneS) {t : ℝ} (ht : 0 < t) :
    (∫ ω, penalty t (r ω) ∂μ) = t^2 * exp (-(4/t)) := by
  have hn := oneS_integral hr law (g := fun _ => 1) measurable_const
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    mul_one] at hn
  rw [oneS_integral hr law (g := penalty t)
    (Measurable.indicator (by fun_prop) measurableSet_Ioi)]
  rw [← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self _ (2/t)]
  calc
    _ = ∫ x : ℝ, (t^2 * exp (-(4/t))) * (Ioi 0).indicator
        (fun s : ℝ => 4 * s ^ 2 * exp (-(2 * s))) x := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : 0 < x
      · have hx' : 0 < x + 2/t := by positivity
        have hx'' : x + 2/t ∈ Ioi (2/t) := by simp [hx]
        rw [indicator_of_mem (show x ∈ Ioi 0 from hx),
          indicator_of_mem (show x + 2 / t ∈ Ioi 0 from hx')]
        dsimp only [penalty]
        rw [indicator_of_mem hx'']
        rw [show -(2*(x+2/t)) = -(4/t) + -(2*x) by ring, exp_add]
        field_simp
        ring
      · have hx' : x + 2/t ∉ Ioi (2/t) := by simp [hx]
        rw [indicator_of_notMem (show x ∉ Ioi 0 from hx), mul_zero]
        by_cases hx'' : x + 2/t ∈ Ioi 0
        · rw [indicator_of_mem hx'']
          dsimp only [penalty]
          rw [indicator_of_notMem hx', mul_zero]
        · rw [indicator_of_notMem hx'']
    _ = t^2 * exp (-(4/t)) := by
      rw [integral_const_mul, integral_indicator measurableSet_Ioi, ← hn, mul_one]

/-- The probability distribution need not be a discrete sum over orbits.
Here Z is squared momentum, and A = 2/r − Z. For an ellipse, A is the
reciprocal semimajor axis. The first balance is the ordinary virial identity
and the second is its A-weighted version. -/
structure Balances (μ : Measure Ω) (r Z A : Ω → ℝ) : Prop where
  hr : Measurable r
  law : μ.map r = oneS
  hA : Measurable A
  hZ : Integrable (fun ω => (Z ω)^2) μ
  positive : ∀ᵐ ω ∂μ, 0 ≤ Z ω
  energy : ∀ᵐ ω ∂μ, Z ω = 2 * (r ω)⁻¹ - A ω
  virial : (∫ ω, A ω ∂μ) = ∫ ω, (r ω)⁻¹ ∂μ
  weighted : (∫ ω, A ω * (r ω)⁻¹ ∂μ) = ∫ ω, (A ω)^2 ∂μ

variable {Z A : Ω → ℝ}

theorem Balances.sq_int (h : Balances μ r Z A) :
    Integrable (fun ω => ((r ω)⁻¹)^2) μ := by
  by_contra hn
  have H := oneS_inverse_sq h.hr h.law
  rw [integral_undef hn] at H
  norm_num at H

theorem Balances.A_sq_int (h : Balances μ r Z A) :
    Integrable (fun ω => (A ω)^2) μ := by
  refine ((h.sq_int.const_mul 8).add (h.hZ.const_mul 2)).mono'
    (h.hA.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [h.energy] with ω hw
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (A ω)), hw]
  nlinarith [sq_nonneg (4 * (r ω)⁻¹ - A ω)]

theorem Balances.A_int (h : Balances μ r Z A) : Integrable A μ := by
  by_contra hn
  have H := h.virial
  rw [integral_undef hn, oneS_inverse h.hr h.law] at H
  norm_num at H

theorem Balances.weight_int (h : Balances μ r Z A) :
    Integrable (fun ω => A ω * (r ω)⁻¹) μ := by
  refine (h.A_sq_int.add h.sq_int).mono'
    (h.hA.mul h.hr.inv).aestronglyMeasurable ?_
  filter_upwards with ω
  simp only [Pi.add_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (A ω + (r ω)⁻¹)],
    by nlinarith [sq_nonneg (A ω - (r ω)⁻¹)]⟩

/-- The exact fourth moment identity from virial balance. -/
theorem Balances.fourth (h : Balances μ r Z A) :
    (∫ ω, (Z ω)^2 ∂μ) = 8 - 3 * ∫ ω, (A ω)^2 ∂μ := by
  calc
    _ = ∫ ω, (4 * ((r ω)⁻¹)^2 - 4 * (A ω * (r ω)⁻¹)) + (A ω)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [h.energy] with ω hw
      rw [hw]
      ring
    _ = _ := by
      have hi : Integrable (fun ω => 4 * ((r ω)⁻¹)^2 - 4 * (A ω * (r ω)⁻¹)) μ :=
        (h.sq_int.const_mul 4).sub (h.weight_int.const_mul 4)
      rw [integral_add hi h.A_sq_int,
        integral_sub (h.sq_int.const_mul 4) (h.weight_int.const_mul 4),
        integral_const_mul, integral_const_mul, oneS_inverse_sq h.hr h.law, h.weighted]
      ring

section
variable [IsProbabilityMeasure μ]

/-- Every sample has A at most 2/r. The penalty therefore lower bounds its
squared distance from t, without taking any time averages. -/
theorem penalty_le {t s a : ℝ} (ht : 0 < t) (ha : a ≤ 2 * s⁻¹) :
    penalty t s ≤ (a - t)^2 := by
  by_cases hs : s ∈ Ioi (2/t)
  · rw [penalty, indicator_of_mem hs]
    have hs' : 2 / t < s := hs
    have hs0 : 0 < s := lt_trans (by positivity) hs'
    have hlt : 2 * s⁻¹ < t := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hs0, mul_comm]
      exact (div_lt_iff₀ ht).mp hs'
    nlinarith
  · rw [penalty, indicator_of_notMem hs]
    exact sq_nonneg _

/-- An adjustable lower bound on the fourth-moment deficit. -/
theorem Balances.gap (h : Balances μ r Z A) {t : ℝ} (ht : 0 < t) :
    3 * (t^2 * exp (-(4/t)) - (t-1)^2) ≤ 5 - ∫ ω, (Z ω)^2 ∂μ := by
  have ht2 : Integrable (fun ω => 2*t*A ω) μ := h.A_int.const_mul _
  have hs : Integrable (fun ω => (A ω)^2 - 2*t*A ω) μ :=
    h.A_sq_int.sub ht2
  have hp : Integrable (fun ω => penalty t (r ω)) μ := by
    by_contra hn
    have he := oneS_penalty h.hr h.law ht
    rw [integral_undef hn] at he
    exact (by positivity : 0 < t ^ 2 * exp (-(4 / t))).ne he
  have hle : (∫ ω, penalty t (r ω) ∂μ) ≤
      ∫ ω, ((A ω)^2 - 2*t*A ω) + t^2 ∂μ := by
    apply integral_mono_ae hp (hs.add (integrable_const _))
    filter_upwards [h.positive, h.energy] with ω hw he
    have hcap : A ω ≤ 2 * (r ω)⁻¹ := by linarith
    calc
      _ ≤ (A ω - t)^2 := penalty_le ht hcap
      _ = _ := by simp only [Pi.add_apply]; ring
  rw [oneS_penalty h.hr h.law ht, integral_add hs (integrable_const (t^2)),
    integral_sub h.A_sq_int ht2, integral_const_mul, h.virial,
    oneS_inverse h.hr h.law, integral_const] at hle
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hle
  rw [h.fourth]
  linarith

/-- The fourth momentum moment is strictly below the hydrogenic value 5. -/
theorem Balances.obstruction (h : Balances μ r Z A) :
    (∫ ω, (Z ω)^2 ∂μ) ≤ 5 - 3 * exp (-4) ∧ (∫ ω, (Z ω)^2 ∂μ) < 5 := by
  have h1 := h.gap (t := 1) zero_lt_one
  norm_num at h1
  constructor <;> linarith [Real.exp_pos (-4)]

/-- Averaging momentum before taking the fourth power cannot cure the gap.
Here ν is any probability law of sampling offsets, and τ is a measurable
family of measure-preserving changes of phase. -/
theorem Balances.averaged (h : Balances μ r Z A)
    {B E : Type*} [MeasurableSpace B] {ν : Measure B} [IsProbabilityMeasure ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : Ω → E} (hp : StronglyMeasurable p) (hz : ∀ ω, Z ω = ‖p ω‖^2)
    {τ : Ω × B → Ω} (hτ : Measurable τ)
    (hs : ∀ b, MeasurePreserving (fun ω => τ (ω,  b)) μ μ) :
    (∫ ω, ‖∫ b, p (τ (ω, b)) ∂ν‖^4 ∂μ) ≤ 5 - 3 * exp (-4) := by
  let f : Ω → ℝ := fun ω => ‖p ω‖^4
  have hf : Integrable f μ := by
    simpa only [f, hz, ← pow_mul, Nat.reduceMul] using h.hZ
  have hf' : Measurable f := hp.norm.measurable.pow_const 4
  have he (b : B) : (∫ ω, f (τ (ω, b)) ∂μ) = ∫ ω, f ω ∂μ := by
    rw [← integral_map (hs b).measurable.aemeasurable hf'.aestronglyMeasurable, (hs b).map_eq]
  have hi : Integrable (f ∘ τ) (μ.prod ν) := by
    apply (integrable_prod_iff' (hf'.comp hτ).aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun b => (hs b).integrable_comp_of_integrable hf, ?_⟩
    have hn (ω : Ω) : ‖f ω‖ = f ω := norm_of_nonneg (by dsimp [f]; positivity)
    simp only [Function.comp_apply, hn, he]
    exact integrable_const _
  have hp' : Integrable (p ∘ τ) (μ.prod ν) := by
    apply ((integrable_const (1 : ℝ)).add hi).mono' (hp.comp_measurable hτ).aestronglyMeasurable
    filter_upwards with ω
    simp only [Pi.add_apply, Function.comp_apply, f]
    nlinarith [sq_nonneg (‖p (τ ω)‖^2 - 1), sq_nonneg (‖p (τ ω)‖ - 1)]
  have hle : (fun ω => ‖∫ b, p (τ (ω, b)) ∂ν‖^4) ≤ᵐ[μ]
      (fun ω => ∫ b, f (τ (ω, b)) ∂ν) := by
    filter_upwards [hp'.prod_right_ae, hi.prod_right_ae] with ω hω hω4
    calc
      _ ≤ (∫ b, ‖p (τ (ω, b))‖ ∂ν)^4 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_integral_le_integral_norm _) 4
      _ ≤ _ := (convexOn_pow (𝕜 := ℝ) 4).map_integral_le
        (by fun_prop) isClosed_Ici (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        hω.norm hω4
  have hm : Integrable (fun ω => ∫ b, f (τ (ω, b)) ∂ν) μ := hi.integral_prod_left
  have hL : Integrable (fun ω => ‖∫ b, p (τ (ω, b)) ∂ν‖^4) μ := by
    have ha := ((hp.comp_measurable hτ).integral_prod_right' (ν := ν)).norm.measurable.pow_const 4
    apply hm.mono' ha.aestronglyMeasurable
    filter_upwards [hle] with ω hω
    simp only [Function.comp_apply]
    rwa [norm_of_nonneg (show 0 ≤ ‖∫ b, p (τ (ω, b)) ∂ν‖^4 by positivity)]
  apply (integral_mono_ae hL hm hle).trans
  rw [integral_integral_swap (f := fun ω b => f (τ (ω, b))) hi]
  simp only [he, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  simpa only [hz, ← pow_mul, Nat.reduceMul] using h.obstruction.1

/-- No coupling of the two 1s marginals obeys both weak virial identities.
The energy variable A is defined from the observations and the two
identities are the only dynamical hypotheses. -/
theorem incompatible {p : Ω → ℝ} (hr : Measurable r) (hp : Measurable p)
    (radial : μ.map r = oneS) (momentum : μ.map p = oneSMomentum)
    (energy : ∀ᵐ ω ∂μ, A ω = 2 * (r ω)⁻¹ - (p ω)^2)
    (hA : Measurable A)
    (virial : (∫ ω, A ω ∂μ) = ∫ ω, (r ω)⁻¹ ∂μ)
    (weighted : (∫ ω, A ω * (r ω)⁻¹ ∂μ) = ∫ ω, (A ω)^2 ∂μ) : False := by
  have he : (∫ ω, ((p ω)^2)^2 ∂μ) = 5 := by
    simpa only [← pow_mul, Nat.reduceMul] using oneSMomentum_fourth hp momentum
  have H : Balances μ r (fun ω => (p ω)^2) A := by
    refine ⟨hr, radial, hA, ?_, Filter.Eventually.of_forall fun _ => sq_nonneg _, ?_,
      virial, weighted⟩
    · by_contra hn
      rw [integral_undef hn] at he
      norm_num at he
    · filter_upwards [energy] with ω hw
      linarith
  exact H.obstruction.2.ne he

end

open Filter Topology

/-- A common probability law at each time. The flow group law is unnecessary. -/
structure Stationary (μ : Measure Ω) where
  phase : Ω × ℝ → Ω
  joint : Measurable phase
  preserves : ∀ t, MeasurePreserving (fun ω => phase (ω, t)) μ μ

namespace Stationary

variable (S : Stationary μ)

/-- A derivative need only be known along almost every sample path. -/
def Evolves (F G : Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => F (S.phase (ω, s))) (G (S.phase (ω, t))) t

theorem expectation (t : ℝ) {F : Ω → ℝ} (hm : Measurable F) :
    (∫ ω, F (S.phase (ω, t)) ∂μ) = ∫ ω, F ω ∂μ := by
  rw [← integral_map (S.preserves t).measurable.aemeasurable hm.aestronglyMeasurable,
    (S.preserves t).map_eq]

variable [IsProbabilityMeasure μ]

private theorem mean_derivative_aux {F G : Ω → ℝ}
    (mF : Measurable F) (mG : Measurable G) (iF : Integrable F μ) (iG : Integrable G μ)
    (hd : S.Evolves F G) :
    (∫ ω, G ω ∂μ) = 0 := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  haveI : IsFiniteMeasure ν := by unfold ν; infer_instance
  have it : Integrable (G ∘ S.phase) (μ.prod ν) := by
    apply (integrable_prod_iff' (mG.comp S.joint).aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun t => (S.preserves t).integrable_comp_of_integrable iG, ?_⟩
    simp only [Function.comp_apply, S.expectation _ mG.norm]
    exact integrable_const _
  have fubini : (∫ ω, ∫ t, G (S.phase (ω, t)) ∂ν ∂μ) = ∫ ω, G ω ∂μ := by
    rw [integral_integral_swap (f := fun ω t => G (S.phase (ω, t))) it]
    simp only [S.expectation _ mG, ν, setIntegral_const, Real.volume_real_Ioc]
    norm_num
  have ft : (∫ ω, ∫ t, G (S.phase (ω, t)) ∂ν ∂μ) =
      ∫ ω, F (S.phase (ω, 1)) - F (S.phase (ω, 0)) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hd, it.prod_right_ae] with ω hw hi
    change (∫ t in Ioc (0 : ℝ) 1, G (S.phase (ω, t))) = _
    rw [← intervalIntegral.integral_of_le zero_le_one]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => F (S.phase (ω, t)))
    · rw [uIcc_of_le zero_le_one]
      exact hw
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
  have itt (t : ℝ) : Integrable (fun ω => F (S.phase (ω, t))) μ :=
    (S.preserves t).integrable_comp_of_integrable iF
  rw [← fubini, ft, integral_sub (itt 1) (itt 0), S.expectation _ mF,
    S.expectation _ mF, sub_self]

/-- Stationarity forces the mean time derivative to vanish even when the
observable itself is not integrable. Use sin(c F), divide by c, then send c
to zero by dominated convergence. -/
theorem mean_derivative {F G : Ω → ℝ}
    (mF : Measurable F) (mG : Measurable G) (iG : Integrable G μ)
    (hd : S.Evolves F G) :
    (∫ ω, G ω ∂μ) = 0 := by
  let V (c : ℝ) (ω : Ω) := cos (c * F ω) * G ω
  have vM (c : ℝ) : Measurable (V c) := by unfold V; fun_prop
  have vB (c : ℝ) (ω : Ω) : ‖V c ω‖ ≤ ‖G ω‖ := by
    unfold V
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have he (c : ℝ) (hc : 0 < c) : (∫ ω, V c ω ∂μ) = 0 := by
    have vi : Integrable (V c) μ :=
      iG.norm.mono' (vM c).aestronglyMeasurable (Eventually.of_forall (vB c))
    have sm : Measurable (fun ω => sin (c * F ω)) := by fun_prop
    have si : Integrable (fun ω => sin (c * F ω)) μ :=
      (integrable_const (1 : ℝ)).mono' sm.aestronglyMeasurable
        (Eventually.of_forall fun _ => Real.abs_sin_le_one _)
    have hd' : S.Evolves (fun ω => sin (c * F ω)) (fun ω => c * V c ω) := by
      filter_upwards [hd] with ω hw
      intro t ht
      convert ((hw t ht).const_mul c).sin using 1
      unfold V
      ring
    have h := S.mean_derivative_aux sm (measurable_const.mul (vM c)) si (vi.const_mul c) hd'
    rw [integral_const_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hc.ne'
  have lim : Tendsto (fun c => ∫ ω, V c ω ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (∫ ω, G ω ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ω => ‖G ω‖)
      (Eventually.of_forall fun c => (vM c).aestronglyMeasurable)
      (Eventually.of_forall fun c => Eventually.of_forall (vB c)) iG.norm
    filter_upwards with ω
    have H : ContinuousAt (fun c : ℝ => V c ω) 0 := by unfold V; fun_prop
    simpa [V] using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) H.tendsto
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (he c hc).symm

end Stationary

section Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The singularity r=0 is excluded along the sampled arc. -/
def KeplerMotion (S : Stationary μ) (x p : Ω → E) : Prop :=
  ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ) 1,
    x (S.phase (ω, t)) ≠ 0 ∧
    HasDerivAt (fun s => x (S.phase (ω, s))) (p (S.phase (ω, t))) t ∧
    HasDerivAt (fun s => p (S.phase (ω, s)))
      ((-(‖x (S.phase (ω, t))‖^3)⁻¹) • x (S.phase (ω, t))) t

theorem virial_deriv {x p : ℝ → E} {t : ℝ}
    (hne : x t ≠ 0) (hx : HasDerivAt x (p t) t)
    (hp : HasDerivAt p ((-(‖x t‖^3)⁻¹) • x t) t) :
    HasDerivAt (fun s => inner ℝ (x s) (p s)) (‖p t‖^2 - ‖x t‖⁻¹) t := by
  convert hx.inner ℝ hp using 1
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hn := norm_ne_zero_iff.mpr hne
  field_simp
  ring

theorem energy_deriv {x p : ℝ → E} {t : ℝ}
    (hne : x t ≠ 0) (hx : HasDerivAt x (p t) t)
    (hp : HasDerivAt p ((-(‖x t‖^3)⁻¹) • x t) t) :
    HasDerivAt (fun s => 2 * ‖x s‖⁻¹ - ‖p s‖^2) 0 t := by
  have hn := norm_ne_zero_iff.mpr hne
  have hr := hx.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hr
  convert ((hr.fun_inv hn).const_mul 2).sub hp.norm_sq using 1
  rw [real_inner_smul_right, real_inner_comm (p t) (x t)]
  field_simp
  ring

variable [IsProbabilityMeasure μ] {S : Stationary μ} {x p : Ω → E}

/-- From actual vector-valued Kepler trajectories to the two scalar balances.
No integrability of the dilatation observable or its product with the energy
is assumed. -/
theorem KeplerMotion.balances (motion : KeplerMotion S x p)
    (mx : StronglyMeasurable x) (mp : StronglyMeasurable p)
    (radial : μ.map (fun ω => ‖x ω‖) = oneS)
    (i4 : Integrable (fun ω => ‖p ω‖^4) μ) :
    Balances μ (fun ω => ‖x ω‖) (fun ω => ‖p ω‖^2)
      (fun ω => 2 * ‖x ω‖⁻¹ - ‖p ω‖^2) := by
  let U := fun ω => ‖x ω‖⁻¹
  let Z := fun ω => ‖p ω‖^2
  let A := fun ω => 2 * U ω - Z ω
  let D := fun ω => inner ℝ (x ω) (p ω)
  have mU : Measurable U := mx.norm.measurable.inv
  have mZ : Measurable Z := mp.norm.measurable.pow_const 2
  have mA : Measurable A := (measurable_const.mul mU).sub mZ
  have mD : Measurable D :=
    ((continuous_inner (𝕜 := ℝ)).comp_stronglyMeasurable (mx.prodMk mp)).measurable
  have hU : MemLp U 2 μ := by
    refine (memLp_two_iff_integrable_sq mU.aestronglyMeasurable).mpr ?_
    by_contra hn
    have hu := oneS_inverse_sq mx.norm.measurable radial
    rw [integral_undef hn] at hu
    norm_num at hu
  have hZ : MemLp Z 2 μ := by
    apply (memLp_two_iff_integrable_sq mZ.aestronglyMeasurable).mpr
    simpa only [Z, ← pow_mul, Nat.reduceMul] using i4
  have hA : MemLp A 2 μ := (hU.const_mul 2).sub hZ
  have iU : Integrable U μ := hU.integrable (by norm_num)
  have iA : Integrable A μ := hA.integrable (by norm_num)
  have iAU : Integrable (fun ω => A ω * U ω) μ := hA.integrable_mul hU
  have hd : S.Evolves D (fun ω => U ω - A ω) := by
    filter_upwards [motion] with ω hw
    intro t ht
    obtain ⟨hne, hx, hp⟩ := hw t ht
    convert virial_deriv (x := fun s => x (S.phase (ω, s)))
      (p := fun s => p (S.phase (ω, s))) hne hx hp using 1
    unfold A Z U
    ring
  have hd' : S.Evolves (fun ω => A ω * D ω)
      (fun ω => A ω * U ω - (A ω)^2) := by
    filter_upwards [motion, hd] with ω hw hω
    intro t ht
    obtain ⟨hne, hx, hp⟩ := hw t ht
    have hder := energy_deriv (x := fun s => x (S.phase (ω, s)))
      (p := fun s => p (S.phase (ω, s))) hne hx hp
    change HasDerivAt (fun s => A (S.phase (ω, s))) 0 t at hder
    convert hder.mul (hω t ht) using 1
    ring
  have h0 := S.mean_derivative mD (mU.sub mA) (iU.sub iA) hd
  have h1 := S.mean_derivative (mA.mul mD) ((mA.mul mU).sub (mA.pow_const 2))
    (iAU.sub hA.integrable_sq) hd'
  rw [integral_sub iU iA] at h0
  rw [integral_sub iAU hA.integrable_sq] at h1
  refine ⟨mx.norm.measurable, radial, mA, hZ.integrable_sq, ?_, ?_,
    (sub_eq_zero.mp h0).symm, sub_eq_zero.mp h1⟩
  · exact Eventually.of_forall fun _ => sq_nonneg _
  · filter_upwards with ω
    ring

/-- A stationary collision-free Kepler process cannot have the two radial
hydrogenic laws. No eccentricity distribution or orbital basis is fixed. -/
theorem KeplerMotion.incompatible (motion : KeplerMotion S x p)
    (mx : StronglyMeasurable x) (mp : StronglyMeasurable p)
    (radial : μ.map (fun ω => ‖x ω‖) = oneS)
    (momentum : μ.map (fun ω => ‖p ω‖) = oneSMomentum) : False := by
  have he := oneSMomentum_fourth mp.norm.measurable momentum
  have i4 : Integrable (fun ω => ‖p ω‖^4) μ := by
    by_contra hn
    rw [integral_undef hn] at he
    norm_num at he
  have hc := (motion.balances mx mp radial i4).obstruction.2
  simp only [← pow_mul, Nat.reduceMul] at hc
  exact hc.ne he

/-- A regular perturbation of the Coulomb force. No white-noise calculus
is involved. Any driving variables may be included in the sample space. -/
def DrivenMotion (S : Stationary μ) (x p f : Ω → E) : Prop :=
  ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ) 1,
    x (S.phase (ω, t)) ≠ 0 ∧
    HasDerivAt (fun s => x (S.phase (ω, s))) (p (S.phase (ω, t))) t ∧
    HasDerivAt (fun s => p (S.phase (ω, s)))
      ((-(‖x (S.phase (ω, t))‖^3)⁻¹) • x (S.phase (ω, t)) + f (S.phase (ω, t))) t

/-- Pair the extra force against the momentum derivative of (A−3λ/2) D. -/
def forcing (c : ℝ) (x p f : E) : ℝ :=
  (2 * ‖x‖⁻¹ - ‖p‖^2 - 3*c/2) * inner ℝ x f - 2 * inner ℝ x p * inner ℝ p f

theorem driven_deriv {x p : ℝ → E} {t : ℝ} {f : E} (c : ℝ)
    (hne : x t ≠ 0) (hx : HasDerivAt x (p t) t)
    (hp : HasDerivAt p ((-(‖x t‖^3)⁻¹) • x t + f) t) :
    HasDerivAt (fun s => 4 * (2 * ‖x s‖⁻¹ - ‖p s‖^2 - 3*c/2) * inner ℝ (x s) (p s))
      (4 * (‖x t‖⁻¹)^2 - ‖p t‖^4 - 6*c*‖x t‖⁻¹ + 3*c^2
       - 3 * (2 * ‖x t‖⁻¹ - ‖p t‖^2 - c)^2 + 4 * forcing c (x t) (p t) f) t := by
  have hn := norm_ne_zero_iff.mpr hne
  have hr := hx.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hr
  have he : HasDerivAt (fun s => 2 * ‖x s‖⁻¹ - ‖p s‖^2) (-2 * inner ℝ (p t) f) t := by
    convert ((hr.fun_inv hn).const_mul 2).sub hp.norm_sq using 1
    rw [inner_add_right, real_inner_smul_right, real_inner_comm (p t) (x t)]
    field_simp
    ring
  have hd : HasDerivAt (fun s => inner ℝ (x s) (p s))
      (‖p t‖^2 - ‖x t‖⁻¹ + inner ℝ (x t) f) t := by
    convert hx.inner ℝ hp using 1
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    field_simp
    ring
  convert ((he.sub_const (3*c/2)).const_mul 4).mul hd using 1
  unfold forcing
  ring

/-- A necessary force correlation for a stationary differentiable model.
The estimate also applies when only the spatial law is prescribed. -/
theorem DrivenMotion.gap {f : Ω → E} {c : ℝ} (motion : DrivenMotion S x p f)
    (mx : StronglyMeasurable x) (mp : StronglyMeasurable p) (mf : StronglyMeasurable f)
    (radial : μ.map (fun ω => ‖x ω‖) = oneS)
    (i4 : Integrable (fun ω => ‖p ω‖^4) μ) (hc : 0 < c)
    (ip : Integrable (fun ω => forcing c (x ω) (p ω) (f ω)) μ) :
    3 * (c^2 * exp (-(4/c)) - (c-1)^2) ≤
      5 - (∫ ω, ‖p ω‖^4 ∂μ) + 4 * ∫ ω, forcing c (x ω) (p ω) (f ω) ∂μ := by
  let U := fun ω => ‖x ω‖⁻¹
  let Z := fun ω => ‖p ω‖^2
  let A := fun ω => 2 * U ω - Z ω
  let D := fun ω => inner ℝ (x ω) (p ω)
  let C := fun ω => forcing c (x ω) (p ω) (f ω)
  have mU : Measurable U := mx.norm.measurable.inv
  have mZ : Measurable Z := mp.norm.measurable.pow_const 2
  have mA : Measurable A := (measurable_const.mul mU).sub mZ
  have mD : Measurable D :=
    ((continuous_inner (𝕜 := ℝ)).comp_stronglyMeasurable (mx.prodMk mp)).measurable
  have mC : Measurable C := by
    have mxf := ((continuous_inner (𝕜 := ℝ)).comp_stronglyMeasurable (mx.prodMk mf)).measurable
    have mpf := ((continuous_inner (𝕜 := ℝ)).comp_stronglyMeasurable (mp.prodMk mf)).measurable
    exact ((mA.sub measurable_const).mul mxf).sub ((measurable_const.mul mD).mul mpf)
  have iU : (∫ ω, U ω ∂μ) = 1 := oneS_inverse mx.norm.measurable radial
  have iU2 : (∫ ω, (U ω)^2 ∂μ) = 2 := oneS_inverse_sq mx.norm.measurable radial
  have hU : MemLp U 2 μ := by
    refine (memLp_two_iff_integrable_sq mU.aestronglyMeasurable).mpr ?_
    by_contra hn
    rw [integral_undef hn] at iU2
    norm_num at iU2
  have hZ : MemLp Z 2 μ := by
    apply (memLp_two_iff_integrable_sq mZ.aestronglyMeasurable).mpr
    simpa only [Z, ← pow_mul, Nat.reduceMul] using i4
  have hA : MemLp A 2 μ := (hU.const_mul 2).sub hZ
  have hAc : MemLp (fun ω => A ω - c) 2 μ := hA.sub (memLp_const c)
  have hg1 : Integrable (fun ω => 4 * (U ω)^2 - ‖p ω‖^4) μ := (hU.integrable_sq.const_mul 4).sub i4
  have hUc := (hU.integrable (by norm_num)).const_mul (6*c)
  have hg2 : Integrable (fun ω => 4 * (U ω)^2 - ‖p ω‖^4 - 6*c*U ω) μ := hg1.sub hUc
  have hg3 : Integrable (fun ω => 4 * (U ω)^2 - ‖p ω‖^4 - 6*c*U ω + 3*c^2) μ :=
    hg2.add (integrable_const _)
  have hk := hAc.integrable_sq.const_mul 3
  have hg4 : Integrable
      (fun ω => 4 * (U ω)^2 - ‖p ω‖^4 - 6*c*U ω + 3*c^2 - 3 * (A ω - c)^2) μ := hg3.sub hk
  let G := fun ω => 4 * (U ω)^2 - ‖p ω‖^4 - 6*c*U ω + 3*c^2 - 3 * (A ω - c)^2 + 4 * C ω
  let W := fun ω => 4 * (A ω - 3*c/2) * D ω
  have mW : Measurable W := (measurable_const.mul (mA.sub measurable_const)).mul mD
  have mG : Measurable G := by
    have mP := mp.norm.measurable
    unfold G
    fun_prop
  have iG : Integrable G μ := hg4.add (ip.const_mul 4)
  have hd : S.Evolves W G := by
    filter_upwards [motion] with ω hw
    intro t ht
    obtain ⟨hne, hx, hp⟩ := hw t ht
    exact driven_deriv (x := fun s => x (S.phase (ω, s)))
      (p := fun s => p (S.phase (ω, s))) c hne hx hp
  have h0 := S.mean_derivative mW mG iG hd
  have iC : Integrable C μ := ip
  unfold G at h0
  rw [integral_add hg4 (iC.const_mul 4), integral_sub hg3 hk, integral_add hg2 (integrable_const _),
    integral_sub hg1 hUc, integral_sub (hU.integrable_sq.const_mul 4) i4, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, iU2, iU] at h0
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h0
  have hpen := oneS_penalty mx.norm.measurable radial hc
  have iPen : Integrable (fun ω => penalty c ‖x ω‖) μ := by
    by_contra hn
    rw [integral_undef hn] at hpen
    exact (by positivity : 0 < c ^ 2 * exp (-(4 / c))).ne hpen
  have bound : c^2 * exp (-(4/c)) ≤ ∫ ω, (A ω - c)^2 ∂μ := by
    rw [← hpen]
    refine integral_mono_ae iPen hAc.integrable_sq ?_
    filter_upwards with ω
    exact penalty_le hc (sub_le_self _ (sq_nonneg _))
  unfold C at h0
  rw [integral_const_mul] at h0
  linarith only [h0, bound]

/-- The measured marginals force a strictly positive correlation at c = 1. -/
theorem DrivenMotion.required_forcing {f : Ω → E} {c : ℝ}
    (motion : DrivenMotion S x p f) (mx : StronglyMeasurable x)
    (mp : StronglyMeasurable p) (mf : StronglyMeasurable f)
    (radial : μ.map (fun ω => ‖x ω‖) = oneS) (momentum : μ.map (fun ω => ‖p ω‖) = oneSMomentum)
    (hc : 0 < c) (ip : Integrable (fun ω => forcing c (x ω) (p ω) (f ω)) μ) :
    3 * (c^2 * exp (-(4/c)) - (c-1)^2) ≤
      4 * ∫ ω, forcing c (x ω) (p ω) (f ω) ∂μ := by
  have he := oneSMomentum_fourth mp.norm.measurable momentum
  have i4 : Integrable (fun ω => ‖p ω‖^4) μ := by
    by_contra hn
    rw [integral_undef hn] at he
    norm_num at he
  have hg := motion.gap mx mp mf radial i4 hc ip
  rw [he, sub_self, zero_add] at hg
  exact hg

end Dynamics

end Puthoff.Kepler
