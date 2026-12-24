import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
## The two exterior currents

The differential of a scalar is evaluated on one fixed vector at a time.
Tracing over any finite family of vectors proves the identities before a
choice of orthonormal frame. In an orthonormal frame the trace is divergence.

In the electrostatic part u is half the logarithm of K and p is the base point.
The surface slots use smooth exterior extensions, so normal derivatives are
exterior traces. We prove the local conservation laws with Fréchet derivatives
and integrate the boundary comparison. The divergence theorem, elliptic
comparison and existence arguments are in the paper.
-/

namespace Puthoff

open Real Filter MeasureTheory Topology
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Evaluate the differential of a function on a fixed vector. -/
def slot (f : E → ℝ) (v p : E) : ℝ := fderiv ℝ f p v

/-- Sufficient local regularity for tracing the Hessian along the given slots. -/
structure TwiceAt (e : ι → E) (f : E → ℝ) (p : E) : Prop where
  first : DifferentiableAt ℝ f p
  second : ∀ i, DifferentiableAt ℝ (slot f (e i)) p

/-- The order of the arguments is vector, then base point. -/
def fluxDiv (e : ι → E) (ω : E → E → ℝ) (p : E) : ℝ :=
  ∑ i, slot (ω (e i)) (e i) p

def sqDifferential (e : ι → E) (f : E → ℝ) (p : E) : ℝ :=
  ∑ i, slot f (e i) p ^ 2

def scaleFlux (x t : E → ℝ) (v p : E) : ℝ :=
  cos (x p) ^ 2 * slot t v p

def angleFlux (x t : E → ℝ) (v p : E) : ℝ :=
  exp (-t p) * (slot x v p + sin (x p) * cos (x p) * slot t v p)

variable {e : ι → E} {x t : E → ℝ} {p : E}

omit [Fintype ι] in
/-- The mixed terms cancel in each individual slot. -/
theorem angle_slot (hx : TwiceAt e x p) (ht : TwiceAt e t p) (i : ι) :
    cos (x p) * slot (angleFlux x t (e i)) (e i) p =
      exp (-t p) *
        (cos (x p) * (slot (slot x (e i)) (e i) p -
          sin (x p) * cos (x p) * slot t (e i) p ^ 2) +
         sin (x p) * slot (scaleFlux x t (e i)) (e i) p) := by
  have X := hx.first.hasFDerivAt
  have T := ht.first.hasFDerivAt
  have dX := (hx.second i).hasFDerivAt
  have dT := (ht.second i).hasFDerivAt
  have hj := T.neg.exp.mul (dX.add ((X.sin.mul X.cos).mul dT))
  have hk := (X.cos.pow 2).mul dT
  change HasFDerivAt (angleFlux x t (e i)) _ p at hj
  change HasFDerivAt (scaleFlux x t (e i)) _ p at hk
  unfold slot
  rw [hj.fderiv, hk.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.add_apply,
    Pi.neg_apply, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, slot]
  unfold slot
  linear_combination cos (x p) * exp (-t p) * fderiv ℝ t p (e i) *
    fderiv ℝ x p (e i) * Real.sin_sq_add_cos_sq (x p)

/-- The two differential equations imply conservation of the angular current. -/
theorem angle_conservation (hx : TwiceAt e x p) (ht : TwiceAt e t p)
    (hc : cos (x p) ≠ 0)
    (hangle : fluxDiv e (slot x) p = sin (x p) * cos (x p) * sqDifferential e t p)
    (hscale : fluxDiv e (scaleFlux x t) p = 0) :
    fluxDiv e (angleFlux x t) p = 0 := by
  apply (mul_right_inj' hc).mp
  rw [mul_zero]
  unfold fluxDiv sqDifferential at *
  rw [Finset.mul_sum]
  simp_rw [angle_slot hx ht]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hscale, hangle]
  ring

/-- The signed electric differential, with the dielectric factor included. -/
def electricFlux (u φ : E → ℝ) (v p : E) : ℝ :=
  exp (2 * u p) * slot φ v p

/-- The same angular current in the original potentials, multiplied by γ. -/
def sourceFlux (β : ℝ) (u φ : E → ℝ) (v p : E) : ℝ :=
  2 * (β - φ p) * slot u v p - slot φ v p - (β - φ p)^2 * electricFlux u φ v p

variable {u φ : E → ℝ}

omit [Fintype ι] in
/-- The divergence identity before using either field equation. -/
theorem source_slot (hu : TwiceAt e u p) (hφ : TwiceAt e φ p) (β : ℝ) (i : ι) :
    slot (sourceFlux β u φ (e i)) (e i) p =
      2 * (β - φ p) * (slot (slot u (e i)) (e i) p +
        exp (2 * u p) * slot φ (e i) p ^ 2) -
      ((β - φ p)^2 + exp (-(2 * u p))) * slot (electricFlux u φ (e i)) (e i) p := by
  have U := hu.first.hasFDerivAt
  have P := hφ.first.hasFDerivAt
  have dU := (hu.second i).hasFDerivAt
  have dP := (hφ.second i).hasFDerivAt
  have ψ := P.const_sub β
  have he := (U.const_mul 2).exp.mul dP
  change HasFDerivAt (electricFlux u φ (e i)) _ p at he
  have hj := (((ψ.const_mul 2).mul dU).sub dP).sub ((ψ.pow 2).mul he)
  change HasFDerivAt (sourceFlux β u φ (e i)) _ p at hj
  unfold slot
  rw [hj.fderiv, he.fderiv, exp_neg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, electricFlux]
  unfold slot
  have h := Real.exp_ne_zero (2 * u p)
  field_simp
  ring

/-- Direct conservation in terms of gravitational and electric potentials. -/
theorem source_conservation (hu : TwiceAt e u p) (hφ : TwiceAt e φ p)
    (huΔ : fluxDiv e (slot u) p + exp (2 * u p) * sqDifferential e φ p = 0)
    (hGauss : fluxDiv e (electricFlux u φ) p = 0) (β : ℝ) :
    fluxDiv e (sourceFlux β u φ) p = 0 := by
  unfold fluxDiv sqDifferential at *
  simp_rw [source_slot hu hφ]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, huΔ, hGauss]
  ring

omit [Fintype ι] in
/-- The first coefficient in the outward flux along a ray. -/
theorem source_limit (β a b : ℝ) (ray v : ℝ → E)
    (hu : Tendsto (u ∘ ray) atTop (𝓝 0)) (hφ : Tendsto (φ ∘ ray) atTop (𝓝 0))
    (hdu : Tendsto (fun r => r ^ 2 * slot u (v r) (ray r)) atTop (𝓝 (-a)))
    (hdφ : Tendsto (fun r => r ^ 2 * slot φ (v r) (ray r)) atTop (𝓝 (-b))) :
    Tendsto (fun r => r ^ 2 * sourceFlux β u φ (v r) (ray r)) atTop
      (𝓝 ((1 + β ^ 2) * b - 2 * β * a)) := by
  have hψ := hφ.const_sub β
  have h := (((hψ.const_mul 2).mul hdu).sub hdφ).sub
    ((hψ.pow 2).mul (((hu.const_mul 2).rexp).mul hdφ))
  simp only [sub_zero, mul_zero, Real.exp_zero, one_mul] at h
  convert h using 1
  · ext r
    simp only [sourceFlux, electricFlux, Function.comp_apply]
    ring
  · congr 1
    ring

omit [Fintype ι] in
/-- A comparison of normal derivatives transfers directly to the current. -/
theorem angle_boundary (v : E) (B : ℝ) (hx : x p = 0) (ht : 0 ≤ t p)
    (hlo : 0 ≤ slot x v p) (hhi : slot x v p ≤ B) :
    0 ≤ angleFlux x t v p ∧ angleFlux x t v p ≤ B := by
  simp only [angleFlux, hx, sin_zero, zero_mul, add_zero]
  exact ⟨mul_nonneg (exp_pos _).le hlo, (mul_le_of_le_one_left hlo
    (exp_le_one_iff.mpr (neg_nonpos.mpr ht))).trans hhi⟩

/-- Along an outward normal, compare x with θ times the complementary
capacitary potential. Only right derivatives of the traces are used. -/
theorem normal_derivatives {X W : ℝ → ℝ} {a b θ : ℝ}
    (hX : HasDerivWithinAt X a (Set.Ioi 0) 0)
    (hW : HasDerivWithinAt W b (Set.Ioi 0) 0)
    (h₀ : X 0 = 0) (h₁ : W 0 = 0)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ X r ∧ X r ≤ θ * W r) :
    0 ≤ a ∧ a ≤ θ * b := by
  have he : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
    ext r
    exact ⟨fun h => h.1, fun h => ⟨h, ne_of_gt h⟩⟩
  have hx := hasDerivWithinAt_iff_tendsto_slope.mp hX
  have hw := hasDerivWithinAt_iff_tendsto_slope.mp hW
  rw [he] at hx hw
  constructor
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds hx
    filter_upwards [h, self_mem_nhdsWithin] with r hr hp
    rw [slope_def_field, h₀, sub_zero, sub_zero]
    exact div_nonneg hr.1 (le_of_lt hp)
  · apply le_of_tendsto_of_tendsto hx (hw.const_mul θ)
    filter_upwards [h, self_mem_nhdsWithin] with r hr hp
    rw [slope_def_field, slope_def_field, h₀, h₁, sub_zero, sub_zero, sub_zero, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hr.2 (le_of_lt hp)

omit [Fintype ι] in
/-- The surface comparison after integration, with area divided by 4π.
    The equality of total inward and outward fluxes is an explicit hypothesis. -/
theorem capacity_comparison {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (point normal : S → E) (density : S → ℝ) (θ γ β a b : ℝ)
    (hγ : 0 ≤ γ)
    (hdata : ∀ᵐ w ∂μ, x (point w) = 0 ∧ 0 ≤ t (point w) ∧
      0 ≤ slot x (normal w) (point w) ∧ slot x (normal w) (point w) ≤ θ * density w)
    (hint : Integrable (fun w => angleFlux x t (normal w) (point w)) μ)
    (hd : Integrable density μ)
    (hflux : (1 + β ^ 2) * b - 2 * β * a =
      γ * ∫ w, angleFlux x t (normal w) (point w) ∂μ) :
    (1 + β ^ 2) * b - 2 * β * a ≤ γ * θ * ∫ w, density w ∂μ := by
  rw [hflux, mul_assoc, ← integral_const_mul θ]
  apply mul_le_mul_of_nonneg_left _ hγ
  apply integral_mono_ae hint (hd.const_mul θ)
  filter_upwards [hdata] with w hw
  exact (angle_boundary (normal w) (θ * density w) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2).2

private theorem current_algebra {s c U X T : ℝ} (hunit : s ^ 2 + c ^ 2 = 1)
    (hscale : c * U + s * X = c * T) :
    2 * s * U - (s * U - c * X) - s ^ 2 * (s * U - c * X) = c * (X + s * c * T) ∧
      U - s * (s * U - c * X) = c ^ 2 * T := by
  constructor
  · linear_combination -s * U * hunit + s * c * hscale
  · linear_combination -U * hunit + c * hscale

omit [Fintype ι] in
/-- Identify the original currents with the angular and scale forms by
differentiating the two polar identities at a point. -/
theorem currents_in_polar_form (β γ : ℝ) (v : E)
    (hu : DifferentiableAt ℝ u p) (hx : DifferentiableAt ℝ x p)
    (ht : DifferentiableAt ℝ t p)
    (hs : φ =ᶠ[𝓝 p] fun q => β - exp (-u q) * sin (x q))
    (hc : (fun q => exp (-u q) * cos (x q)) =ᶠ[𝓝 p] fun q => γ * exp (-t q)) :
    sourceFlux β u φ v p = γ * angleFlux x t v p ∧
    slot u v p - (β - φ p) * electricFlux u φ v p = scaleFlux x t v p := by
  have U := hu.hasFDerivAt.neg.exp
  have X := hx.hasFDerivAt
  have hin := ((U.mul X.sin).const_sub β).congr_of_eventuallyEq hs
  have hout := (ht.hasFDerivAt.neg.exp.const_mul γ).congr_of_eventuallyEq hc
  have hscale : cos (x p) * slot u v p + sin (x p) * slot x v p =
      cos (x p) * slot t v p := by
    have d := DFunLike.congr_fun ((U.mul X.cos).unique hout) v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.neg_apply] at d
    have h := hc.eq_of_nhds
    unfold slot
    apply (mul_right_inj' (Real.exp_ne_zero (-u p))).mp
    linear_combination -d - fderiv ℝ t p v * h
  have dφ : slot φ v p =
      exp (-u p) * (sin (x p) * slot u v p - cos (x p) * slot x v p) := by
    unfold slot
    rw [hin.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.neg_apply]
    ring
  have hψ : β - φ p = exp (-u p) * sin (x p) := by
    rw [hs.eq_of_nhds]
    ring
  have hE : exp (-u p) ^ 2 * exp (2 * u p) = 1 := by
    rw [sq, ← exp_add, ← exp_add, show -u p + -u p + 2 * u p = 0 by ring, exp_zero]
  have h := hc.eq_of_nhds
  obtain ⟨h₁, h₂⟩ := current_algebra (sin_sq_add_cos_sq _) hscale
  simp only [sourceFlux, electricFlux, angleFlux, scaleFlux, dφ, hψ]
  constructor
  · linear_combination exp (-u p) * h₁ +
      (slot x v p + sin (x p) * cos (x p) * slot t v p) * h -
      exp (-u p) * sin (x p)^2 * (sin (x p) * slot u v p - cos (x p) * slot x v p) * hE
  · linear_combination h₂ - sin (x p) * (sin (x p) * slot u v p - cos (x p) * slot x v p) * hE

/-- The scale flux written in the two original potentials. -/
def materialFlux (β : ℝ) (u φ : E → ℝ) (v p : E) : ℝ :=
  slot u v p - (β - φ p) * electricFlux u φ v p

omit [Fintype ι] in
theorem material_slot (hu : TwiceAt e u p) (hφ : TwiceAt e φ p) (β : ℝ) (i : ι) :
    slot (materialFlux β u φ (e i)) (e i) p =
      slot (slot u (e i)) (e i) p + exp (2 * u p) * slot φ (e i) p ^ 2 -
      (β - φ p) * slot (electricFlux u φ (e i)) (e i) p := by
  have P := hφ.first.hasFDerivAt
  have he := (hu.first.hasFDerivAt.const_mul 2).exp.mul (hφ.second i).hasFDerivAt
  change HasFDerivAt (electricFlux u φ (e i)) _ p at he
  have hj := (hu.second i).hasFDerivAt.sub ((P.const_sub β).mul he.differentiableAt.hasFDerivAt)
  change HasFDerivAt (materialFlux β u φ (e i)) _ p at hj
  unfold slot
  rw [hj.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, electricFlux]
  unfold slot
  ring

theorem material_conservation (hu : TwiceAt e u p) (hφ : TwiceAt e φ p)
    (huΔ : fluxDiv e (slot u) p + exp (2 * u p) * sqDifferential e φ p = 0)
    (hGauss : fluxDiv e (electricFlux u φ) p = 0) (β : ℝ) :
    fluxDiv e (materialFlux β u φ) p = 0 := by
  unfold fluxDiv sqDifferential at *
  simp_rw [material_slot hu hφ]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, huΔ, hGauss]
  ring

/-- Conversely the two conserved currents force the angular equation. -/
theorem angle_equation (hx : TwiceAt e x p) (ht : TwiceAt e t p)
    (hc : cos (x p) ≠ 0)
    (hJ : fluxDiv e (angleFlux x t) p = 0)
    (hscale : fluxDiv e (scaleFlux x t) p = 0) :
    fluxDiv e (slot x) p = sin (x p) * cos (x p) * sqDifferential e t p := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => angle_slot hx ht i)
  unfold fluxDiv sqDifferential at *
  rw [← Finset.mul_sum, hJ, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hscale,
      mul_zero, mul_zero, add_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
    (exp_ne_zero _))).resolve_left hc)

/-- For positive S, the pair of conserved currents recovers the original
source-free equations. The determinant S is the squared polar radius. -/
theorem equations_of_currents (hu : TwiceAt e u p) (hφ : TwiceAt e φ p) (β : ℝ)
    (hS : 0 < exp (-(2 * u p)) - (β - φ p)^2)
    (hsource : fluxDiv e (sourceFlux β u φ) p = 0)
    (hmaterial : fluxDiv e (materialFlux β u φ) p = 0) :
    fluxDiv e (slot u) p + exp (2 * u p) * sqDifferential e φ p = 0 ∧
    fluxDiv e (electricFlux u φ) p = 0 := by
  unfold fluxDiv sqDifferential at *
  simp_rw [source_slot hu hφ] at hsource
  simp_rw [material_slot hu hφ] at hmaterial
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hsource
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at hmaterial
  have he : ∑ i, slot (electricFlux u φ (e i)) (e i) p = 0 := by
    apply (mul_right_inj' hS.ne').mp
    linear_combination 2 * (β - φ p) * hmaterial - hsource
  rw [he, mul_zero, sub_zero] at hmaterial
  exact ⟨hmaterial, he⟩

/-- From electrostatics to the two polar field equations. The only differential
hypotheses beyond regularity and the change of variables are the original
scalar field equation and the source-free electric equation, both at p. -/
theorem polar_field_equations (β γ : ℝ) (hγ : γ ≠ 0) (hc₀ : cos (x p) ≠ 0)
    (hu : TwiceAt e u p) (hφ : TwiceAt e φ p) (hx : TwiceAt e x p) (ht : TwiceAt e t p)
    (hreg : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ u q ∧ DifferentiableAt ℝ x q ∧
      DifferentiableAt ℝ t q)
    (hs : φ =ᶠ[𝓝 p] fun q => β - exp (-u q) * sin (x q))
    (hc : (fun q => exp (-u q) * cos (x q)) =ᶠ[𝓝 p] fun q => γ * exp (-t q))
    (huΔ : fluxDiv e (slot u) p + exp (2 * u p) * sqDifferential e φ p = 0)
    (hGauss : fluxDiv e (electricFlux u φ) p = 0) :
    fluxDiv e (scaleFlux x t) p = 0 ∧
      fluxDiv e (slot x) p = sin (x p) * cos (x p) * sqDifferential e t p := by
  have polar (v : E) : ∀ᶠ q in 𝓝 p, sourceFlux β u φ v q = γ * angleFlux x t v q ∧
      materialFlux β u φ v q = scaleFlux x t v q := by
    filter_upwards [hreg, eventually_eventually_nhds.mpr hs,
      eventually_eventually_nhds.mpr hc] with q hq h₁ h₂
    exact currents_in_polar_form β γ v hq.1 hq.2.1 hq.2.2 h₁ h₂
  have hscale : fluxDiv e (scaleFlux x t) p = 0 := by
    rw [← material_conservation hu hφ huΔ hGauss β]
    apply Finset.sum_congr rfl
    intro i _
    have h : scaleFlux x t (e i) =ᶠ[𝓝 p] materialFlux β u φ (e i) :=
      (polar _).mono fun _ hh => hh.2.symm
    exact DFunLike.congr_fun h.fderiv_eq (e i)
  refine ⟨hscale, angle_equation hx ht hc₀ ?_ hscale⟩
  apply (mul_right_inj' hγ).mp
  rw [mul_zero, ← source_conservation hu hφ huΔ hGauss β]
  unfold fluxDiv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : sourceFlux β u φ (e i) =ᶠ[𝓝 p] fun q => γ * angleFlux x t (e i) q :=
    (polar _).mono fun _ hh => hh.1
  have X := hx.first.hasFDerivAt
  have hj := ht.first.hasFDerivAt.neg.exp.mul ((hx.second i).hasFDerivAt.add
    ((X.sin.mul X.cos).mul (ht.second i).hasFDerivAt))
  change HasFDerivAt (angleFlux x t (e i)) _ p at hj
  have hd := (hj.differentiableAt.hasFDerivAt.const_mul γ).congr_of_eventuallyEq h
  exact (DFunLike.congr_fun hd.fderiv (e i)).symm

/-! ### The logarithmic variable in the time-dependent equation

Only in this section u denotes log K. The half-power is then expField (1/2) u.
The time direction need not belong to the family used for the spatial trace.
-/

def expField (k : ℝ) (u : E → ℝ) (q : E) : ℝ := exp (k * u q)

omit [Fintype ι] in
theorem exp_slot (k : ℝ) (v : E) (hu : DifferentiableAt ℝ u p) :
    slot (expField k u) v p = expField k u p * (k * slot u v p) := by
  have hd := (hu.hasFDerivAt.const_mul k).exp
  unfold slot expField
  rw [hd.fderiv]
  rfl

omit [Fintype ι] in
theorem exp_slot_twice (k : ℝ) (v : E) (hu : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ u q)
    (h₂ : DifferentiableAt ℝ (slot u v) p) :
    slot (slot (expField k u) v) v p =
      expField k u p * (k * slot (slot u v) v p + k ^ 2 * slot u v p ^ 2) := by
  have h : slot (expField k u) v =ᶠ[𝓝 p] fun q => expField k u q * (k * slot u v q) :=
    hu.mono fun _ hq => exp_slot k v hq
  have hu₀ := hu.self_of_nhds
  have hd := (((hu₀.hasFDerivAt.const_mul k).exp).mul
    (h₂.hasFDerivAt.const_mul k)).congr_of_eventuallyEq h
  refine (DFunLike.congr_fun hd.fderiv v).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    expField]
  unfold slot
  ring

theorem exp_trace (k : ℝ) (hu : TwiceAt e u p)
    (hreg : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ u q) :
    fluxDiv e (slot (expField k u)) p =
      expField k u p * (k * fluxDiv e (slot u) p + k ^ 2 * sqDifferential e u p) := by
  unfold fluxDiv sqDifferential
  simp_rw [fun i => exp_slot_twice k (e i) hreg (hu.second i)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem exp_squared (k : ℝ) (hu : DifferentiableAt ℝ u p) (e : ι → E) :
    sqDifferential e (expField k u) p = expField k u p ^ 2 *
      (k ^ 2 * sqDifferential e u p) := by
  unfold sqDifferential
  simp_rw [fun v => exp_slot k v hu, mul_pow]
  rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- Equation (59), with f the normalized matter and electromagnetic source.
The two gradient squares cancel by differentiating the actual exponentials. -/
theorem logarithmic_equation (hu : TwiceAt e u p)
    (hreg : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ u q)
    (τ : E) (hτ : DifferentiableAt ℝ (slot u τ) p) (f c : ℝ) (hc : c ≠ 0) :
    let K := expField 1 u
    let R := expField (1/2) u
    (fluxDiv e (slot R) p - K p ^ 2 / c ^ 2 * slot (slot R τ) τ p =
      -R p / 2 * (f - (sqDifferential e K p +
        K p ^ 2 / c ^ 2 * slot K τ p ^ 2) / (2 * K p ^ 2))) ↔
    (-fluxDiv e (slot u) p + K p * slot (slot K τ) τ p / c ^ 2 = f) := by
  dsimp only
  rw [exp_trace _ hu hreg, exp_slot_twice _ τ hreg hτ,
    exp_squared _ hu.first, exp_slot _ τ hu.first, exp_slot_twice _ τ hreg hτ]
  have h₁ : expField 1 u p ≠ 0 := exp_ne_zero _
  have h₂ : expField (1/2) u p ≠ 0 := exp_ne_zero _
  rw [← sub_eq_zero, ← sub_eq_zero (a := -fluxDiv e (slot u) p + _)]
  have h₃ : -expField (1/2) u p / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h₂) (by norm_num)
  conv_rhs => rw [← mul_eq_zero_iff_left h₃]
  apply Iff.of_eq
  congr 1
  field_simp
  ring

/-- The reciprocal identity used before averaging at a fixed point. -/
theorem reciprocal_equation (hu : TwiceAt e u p)
    (hreg : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ u q)
    (τ : E) (f c : ℝ)
    (h : -fluxDiv e (slot u) p + expField 1 u p *
        slot (slot (expField 1 u) τ) τ p / c ^ 2 = f) :
    fluxDiv e (slot (expField (-1) u)) p + slot (slot (expField 1 u) τ) τ p / c ^ 2 =
      (f + sqDifferential e u p) / expField 1 u p := by
  rw [exp_trace _ hu hreg, ← h]
  have hK : expField 1 u p ≠ 0 := exp_ne_zero _
  have hinv : expField (-1) u p = (expField 1 u p)⁻¹ := by
    simp [expField, exp_neg]
  rw [hinv]
  field_simp
  ring

end
end Puthoff
