import Mathlib
import StableBall.Jacobian

/-! A polynomial cap for the axial polar weight and its two weighted integral costs. -/

noncomputable section

namespace StableBall
open Real Set MeasureTheory

private def capR (u : ℝ) := u * √(2-u^2)
private def capNum (r : ℝ) := (8208/10000 + (441/10000)*r^2)*(8208/10000 + (4347/10000)*r^2)
private def capHeight (r : ℝ) := √((1+r)/2) * (114/100-(21/100)*r)

/-- The axial polar weight at latitude `|y| = 1-u²`. -/
def capWeight (u : ℝ) := capNum (capR u) / (capHeight (capR u))^5

private def capQuad (u : ℝ) := 418/1000 - (426/100)*u + (95/10)*u^2

/-- Decreasing majorant, supported on `0 ≤ u ≤ 7/50` on the latitude interval. -/
def capEnvelope (u : ℝ) := if u ≤ 7/50 then capQuad u else 0

private def capInner (r : ℝ) := 198/100 - (426/100)*(5/7)*r + (19/4)*r^2

/-- The following two certificates are Bernstein positivity checks. Homogenizing with
`r = a/z`, then setting `(a,z)=(L*v+U*w,v+w)`, makes the Bernstein coefficients the
ordinary monomial coefficients. `ring_nf` computes them exactly on each interval. -/
private def capNumHom (a z : ℝ) :=
  ((8208/10000)*z^2 + (441/10000)*a^2)*((8208/10000)*z^2 + (4347/10000)*a^2)

private def innerHom (a z : ℝ) :=
  ((198/100)*z^2-(426/100)*(5/7)*a*z+(19/4)*a^2)^2*(z+a)^5*((114/100)*z-(21/100)*a)^10
    -32*(capNumHom a z)^2*z^11

private def outerHom (a z : ℝ) :=
  (781/500:ℝ)^2*(z+a)^5*((114/100)*z-(21/100)*a)^10 - 32*(capNumHom a z)^2*z^7

set_option maxHeartbeats 1500000 in
private theorem inner_cert {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/5) :
    32*(capNum r)^2 ≤ (capInner r)^2*(1+r)^5*(114/100-(21/100)*r)^10 := by
  have B (v w : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) : 0 ≤ innerHom (w/5) (v+w) := by
    unfold innerHom capNumHom
    ring_nf
    positivity
  have hh := B (1/5-r) r (sub_nonneg.mpr hr') hr
  have eq : innerHom (r/5) (1/5-r+r) = (1/5:ℝ)^19 *
      ((capInner r)^2*(1+r)^5*(114/100-(21/100)*r)^10 - 32*(capNum r)^2) := by
    unfold innerHom capNumHom capInner capNum; ring
  rw [eq] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by norm_num))

set_option maxHeartbeats 1500000 in
private theorem outer_cert {r : ℝ} (hr : 49/250 ≤ r) (hr' : r ≤ 1) :
    32*(capNum r)^2 ≤ (781/500:ℝ)^2*(1+r)^5*(114/100-(21/100)*r)^10 := by
  have B (v w : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
      0 ≤ outerHom ((49/250)*v+w) (v+w) := by
    unfold outerHom capNumHom
    ring_nf
    positivity
  have hh := B (1-r) (r-49/250) (sub_nonneg.mpr hr') (sub_nonneg.mpr hr)
  have eq : outerHom ((49/250)*(1-r)+(r-49/250)) (1-r+(r-49/250)) = (201/250:ℝ)^15 *
      ((781/500:ℝ)^2*(1+r)^5*(114/100-(21/100)*r)^10 - 32*(capNum r)^2) := by
    unfold outerHom capNumHom capNum; ring
  rw [eq] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by norm_num))

private theorem cap_from_squared {r T : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hT : 0 ≤ T)
    (bound : 32*(capNum r)^2 ≤ T^2*(1+r)^5*(114/100-(21/100)*r)^10) :
    capNum r/(capHeight r)^5 ≤ T := by
  have hrad : 0 < (1+r)/2 := by linarith
  have hlin : 0 < 114/100-(21/100)*r := by linarith
  have hp : 0 < capHeight r := mul_pos (Real.sqrt_pos.mpr hrad) hlin
  apply (div_le_iff₀ (pow_pos hp _)).mpr
  have id : (T*capHeight r ^ 5)^2 = T^2*(1+r)^5*(114/100-(21/100)*r)^10/32 := by
    unfold capHeight
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, show 5*2 = 2*5 by decide, pow_mul, Real.sq_sqrt hrad.le]
    ring
  exact le_of_sq_le_sq (by rw [id]; linarith) (mul_nonneg hT (pow_nonneg hp.le _))

private theorem quad_pos {u : ℝ} (hu' : u ≤ 7/50) : 0 ≤ capQuad u := by
  unfold capQuad
  nlinarith [sq_nonneg (u-7/50), sub_nonneg.mpr hu']

/-- The exact weight is bounded by the quadratic cap all the way to the equator. -/
theorem cap_domination {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    max (capWeight u - 781/500) 0 ≤ capEnvelope u := by
  let r := capR u
  have us : u^2 ≤ 1 := pow_le_one₀ hu hu'
  have hr : 0 ≤ r := by dsimp [r,capR]; positivity
  have hrad : 0 ≤ 2-u^2 := by linarith
  have rr : r^2 = u^2*(2-u^2) := by dsimp [r,capR]; rw [mul_pow, Real.sq_sqrt hrad]
  have hr' : r ≤ 1 := by nlinarith only [rr,sq_nonneg (1-u^2),hr]
  by_cases cut : u ≤ 7/50
  · rw [capEnvelope, if_pos cut]
    have us' := mul_self_le_mul_self hu cut
    have small : r ≤ 1/5 := by nlinarith only [rr,us',sq_nonneg (u^2),hr]
    have ht : 0 ≤ capInner r := by unfold capInner; nlinarith [sq_nonneg r]
    have hh := cap_from_squared hr hr' ht (inner_cert hr small)
    have sqrtMin : 7/5 ≤ √(2-u^2) := by
      apply (Real.le_sqrt (by norm_num) hrad).mpr; nlinarith only [us']
    have minR : 7/5*u ≤ r := mul_le_mul_of_nonneg_right sqrtMin hu |>.trans_eq (mul_comm _ _)
    refine max_le ?_ (quad_pos cut)
    change capNum r/(capHeight r)^5 - 781/500 ≤ _
    unfold capInner at hh; unfold capQuad
    nlinarith only [hh,minR,rr,sq_nonneg (u^2)]
  · rw [capEnvelope, if_neg cut]
    have us' := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 7/50) (le_of_not_ge cut)
    have hprod := mul_nonneg (show 0 ≤ u^2-(7/50)^2 by nlinarith only [us'])
      (show 0 ≤ 2-u^2-(7/50)^2 by linarith only [us])
    have lo : 49/250 ≤ r := by nlinarith only [rr,hprod,hr]
    have hh := cap_from_squared hr hr' (by norm_num : (0:ℝ) ≤ 781/500) (outer_cert lo hr')
    exact max_le (sub_nonpos.mpr hh) (le_refl _)


theorem capEnvelope_nonneg (u : ℝ) : 0 ≤ capEnvelope u := by
  unfold capEnvelope
  split_ifs with h
  · exact quad_pos h
  · exact le_rfl

theorem capEnvelope_antitoneOn : AntitoneOn capEnvelope (Icc 0 1) := by
  intro x hx y hy hxy
  by_cases h : y ≤ 7/50
  · rw [capEnvelope, if_pos h, capEnvelope, if_pos (hxy.trans h)]
    unfold capQuad
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy)
      (show -(426/100)+(95/10)*(x+y) ≤ 0 by linarith only [h,hxy])]
  · rw [capEnvelope, if_neg h]
    exact capEnvelope_nonneg x

private theorem cap_clipped (g : ℝ → ℝ) :
    (∫ u in (0:ℝ)..1, g u*capEnvelope u) = ∫ u in (0:ℝ)..(7/50), g u*capQuad u := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le (by norm_num)]
  calc _ = ∫ u in Ioc (0:ℝ) (7/50), g u*capEnvelope u := by
          apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc
          · exact Ioc_subset_Ioc_right (by norm_num)
          · intro u hu
            have h : ¬u ≤ 7/50 := fun h => hu.2 ⟨hu.1.1,h⟩
            simp [capEnvelope,h]
       _ = _ := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro u hu
          simp [capEnvelope,hu.2]

/-- The extra digits in the cap mass allow a direct two-marginal estimate below. -/
theorem cap_exact_mass : (∫ u in (0:ℝ)..1, 2*u*capEnvelope u) = 11123/5000000 := by
  rw [cap_clipped (fun u => 2*u)]
  have eq (u : ℝ) : 2*u*capQuad u = (836/1000)*u + (-852/100)*u^2 + 19*u^3 := by unfold capQuad; ring
  simp_rw [eq]
  repeat rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num [intervalIntegral.integral_const_mul, integral_pow, integral_id]
  rw [intervalIntegral.integral_const_mul _ (fun x : ℝ => x), integral_id]
  norm_num

private theorem cap_exact_integral : (∫ u in (0:ℝ)..1, capEnvelope u) = 2387/93750 := by
  have hh := cap_clipped (fun _ => 1)
  simp only [one_mul] at hh
  rw [hh]
  have eq (u : ℝ) : capQuad u = 418/1000 + (-426/100)*u + (95/10)*u^2 := by unfold capQuad; ring
  simp_rw [eq]
  repeat rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num [intervalIntegral.integral_const_mul, integral_pow, integral_id]
  rw [intervalIntegral.integral_const_mul _ (fun x : ℝ => x), integral_id]
  norm_num

/-- The two constants after the one-dimensional decreasing-rearrangement reduction.
The inverse-amplitude denominator `0.72+0.42u²` is bounded below by `0.72`. -/
theorem cap_integral_bounds :
    (∫ u in (0:ℝ)..1, 2*u*capEnvelope u) ≤ 23/10000 ∧
    (∫ u in (0:ℝ)..1, (√2/(72/100))*capEnvelope u) ≤ 6/100 := by
  rw [cap_exact_mass, intervalIntegral.integral_const_mul, cap_exact_integral]
  have h : √(2:ℝ) ≤ 99/70 := by apply Real.sqrt_le_iff.mpr; norm_num
  constructor <;> linarith

/-- Law of `√t` under uniform Lebesgue measure on `0 ≤ t ≤ 1`. -/
def capRadialLaw : Measure ℝ :=
  (volume.restrict (Ioc 0 1)).withDensity (fun u : ℝ => ENNReal.ofReal (2*u))

theorem capRadialLaw_integral (g : ℝ → ℝ) :
    (∫ u, g u ∂capRadialLaw) = ∫ u in (0:ℝ)..1, 2*u*g u := by
  rw [capRadialLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g,
    intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  simp [smul_eq_mul, hu.1.le]

private theorem radial_pullback {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {z : Ω → ℝ}
    (hz : Measurable z) (hlaw : Measure.map z μ = capRadialLaw) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ x, g (z x) ∂μ) = ∫ u in (0:ℝ)..1, 2*u*g u := by
  rw [← capRadialLaw_integral, ← hlaw, integral_map hz.aemeasurable hg.aestronglyMeasurable]

private def layer (z : ℝ) := max (z⁻¹-(73/1000:ℝ)⁻¹) 0

private theorem layer_mass : (∫ u in (0:ℝ)..1, 2*u*layer u) = 73/1000 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc _ = ∫ u in Ioc (0:ℝ) (73/1000), 2*u*layer u := by
          apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc
          · exact Ioc_subset_Ioc_right (by norm_num)
          · intro u hu
            have h : 73/1000 < u := lt_of_not_ge (fun h => hu.2 ⟨hu.1.1,h⟩)
            have hi : u⁻¹ ≤ (73/1000:ℝ)⁻¹ := inv_anti₀ (by norm_num) h.le
            change 2*u*(max _ 0) = 0
            rw [max_eq_right (sub_nonpos.mpr hi),mul_zero]
       _ = ∫ u in (0:ℝ)..(73/1000), (2-2*(73/1000:ℝ)⁻¹*u) := by
          rw [intervalIntegral.integral_of_le (by norm_num)]
          apply setIntegral_congr_fun measurableSet_Ioc
          intro u hu
          have hi := inv_anti₀ hu.1 hu.2
          change 2*u*(max _ 0) = _
          rw [max_eq_left (sub_nonneg.mpr hi)]
          field_simp [hu.1.ne']
       _ = _ := by
          rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
            (by apply Continuous.intervalIntegrable; fun_prop)]
          norm_num [intervalIntegral.integral_const_mul, integral_id]
          rw [intervalIntegral.integral_const_mul _ (fun x : ℝ => x), integral_id]
          norm_num

/-- The angular marginal has this law independently of the choice of pole. -/
private theorem radial_support {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {z : Ω → ℝ}
    (hz : Measurable z) (hlaw : Measure.map z μ = capRadialLaw) :
    ∀ᵐ x ∂μ, z x ∈ Ioc 0 1 := by
  apply (ae_map_iff hz.aemeasurable measurableSet_Ioc).mp
  rw [hlaw]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

private def capExcess (u : ℝ) := max (capWeight u - 781/500) 0

private theorem excess_meas : Measurable capExcess := by
  unfold capExcess capWeight capNum capHeight capR
  fun_prop

private theorem cap_bounded {u : ℝ} (hu : u ∈ Ioc 0 1) : capEnvelope u ≤ 418/1000 := by
  have hh := capEnvelope_antitoneOn (show (0:ℝ) ∈ Icc 0 1 by norm_num)
    (show u ∈ Icc 0 1 from ⟨hu.1.le,hu.2⟩) hu.1.le
  exact hh.trans_eq (by norm_num [capEnvelope, capQuad])

private theorem cap_env_meas : Measurable capEnvelope :=
  Measurable.ite measurableSet_Iic (by unfold capQuad; fun_prop) measurable_const

private theorem bounded_radial_integrable {g : ℝ → ℝ} {C : ℝ} (hg : Measurable g)
    (hb : ∀ u ∈ Ioc (0:ℝ) 1, |2*u*g u| ≤ C) : Integrable g capRadialLaw := by
  rw [capRadialLaw, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hc : IntegrableOn (fun _ : ℝ => C) (Ioc (0:ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 intervalIntegrable_const
  apply hc.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  simpa [Real.norm_eq_abs,smul_eq_mul,hu.1.le] using hb u hu

private theorem envelope_int : Integrable capEnvelope capRadialLaw := by
  apply bounded_radial_integrable (C:=1) cap_env_meas
  intro u hu
  rw [abs_of_nonneg (mul_nonneg (by linarith [hu.1]) (capEnvelope_nonneg u))]
  nlinarith only [mul_le_mul_of_nonneg_left (cap_bounded hu) (by linarith [hu.1] : 0 ≤ 2*u),hu.2]

private theorem excess_int : Integrable capExcess capRadialLaw := by
  apply bounded_radial_integrable (C:=1) excess_meas
  intro u hu
  rw [abs_of_nonneg (mul_nonneg (by linarith [hu.1]) (le_max_right _ _))]
  have hh : capExcess u ≤ 418/1000 := (cap_domination hu.1.le hu.2).trans (cap_bounded hu)
  nlinarith only [mul_le_mul_of_nonneg_left hh (by linarith [hu.1] : 0 ≤ 2*u),hu.2]

private theorem layer_meas : Measurable layer := by unfold layer; fun_prop

private theorem layer_int : Integrable layer capRadialLaw := by
  apply bounded_radial_integrable (C:=2) layer_meas
  intro u hu
  have hh : layer u ≤ u⁻¹ := max_le (by norm_num) (inv_nonneg.mpr hu.1.le)
  rw [abs_of_nonneg (mul_nonneg (by linarith [hu.1]) (le_max_right _ _))]
  calc 2*u*layer u ≤ 2*u*u⁻¹ := mul_le_mul_of_nonneg_left hh (by linarith [hu.1])
       _ = 2 := by field_simp [hu.1.ne']

/-- The amplitude at radial coordinate `z=√t`. -/
def capAmplitude (z : ℝ) := (√2*z)*(72/100+(42/100)*z^2)

private theorem inverse_split {z G : ℝ} (hz : 0 < z) (hg : 0 ≤ G) (hg' : G ≤ 418/1000) :
    G / capAmplitude z ≤ (G*(73/1000:ℝ)⁻¹ + (418/1000)*layer z) / ((72/100)*√2) := by
  have hc : 0 < (72/100:ℝ)*√2 := by positivity
  have ha : z*((72/100)*√2) ≤ capAmplitude z := by
    unfold capAmplitude
    nlinarith only [mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hz.le) (sq_nonneg z)]
  have hl : 0 ≤ layer z := le_max_right _ _
  have split : G*z⁻¹ ≤ G*(73/1000:ℝ)⁻¹ + (418/1000)*layer z := by
    have hi : z⁻¹-(73/1000:ℝ)⁻¹ ≤ layer z := le_max_left _ _
    norm_num at hi ⊢
    nlinarith only [mul_le_mul_of_nonneg_left hi hg, mul_le_mul_of_nonneg_right hg' hl]
  calc G / capAmplitude z ≤ G / (z*((72/100)*√2)) :=
          div_le_div_of_nonneg_left hg (mul_pos hz hc) ha
       _ = (G*z⁻¹)/((72/100)*√2) := by ring
       _ ≤ _ := div_le_div_of_nonneg_right split hc.le

/-- Two arbitrary couplings of angular coordinates have the same polar bounds. A single
truncation of the inverse kernel at radius 0.073 avoids a rearrangement theorem. -/
theorem cap_joint_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u z : Ω → ℝ}
    (hu : Measurable u) (hz : Measurable z)
    (hulaw : Measure.map u μ = capRadialLaw) (hzlaw : Measure.map z μ = capRadialLaw) :
    (∫ x, max (capWeight (u x)-781/500) 0 ∂μ) ≤ 23/10000 ∧
    (∫ x, max (capWeight (u x)-781/500) 0 / capAmplitude (z x) ∂μ) ≤ 6/100 := by
  have H (g : ℝ → ℝ) (hg : Integrable g capRadialLaw) : Integrable (g ∘ u) μ :=
    ((hulaw.symm ▸ hg : Integrable g (Measure.map u μ))).comp_measurable hu
  have G : Integrable (fun x => capExcess (u x)) μ := H capExcess excess_int
  have E := H capEnvelope envelope_int
  have L : Integrable (fun x => layer (z x)) μ :=
    ((hzlaw.symm ▸ layer_int : Integrable layer (Measure.map z μ))).comp_measurable hz
  have he : (∫ x, capEnvelope (u x) ∂μ) = 11123/5000000 := by
    rw [radial_pullback hu hulaw cap_env_meas,cap_exact_mass]
  have mass : (∫ x, capExcess (u x) ∂μ) ≤ 11123/5000000 := by
    rw [← he]
    apply integral_mono_ae G E
    filter_upwards [radial_support hu hulaw] with x hx using cap_domination hx.1.le hx.2
  have ly : (∫ x, layer (z x) ∂μ) = 73/1000 := by
    rw [radial_pullback hz hzlaw layer_meas,layer_mass]
  change (∫ x, capExcess (u x) ∂μ) ≤ _ ∧ (∫ x, capExcess (u x)/capAmplitude (z x) ∂μ) ≤ _
  constructor
  · linarith
  · have hpos : 0 < (72/100:ℝ)*√2 := by positivity
    have B := ((G.mul_const (73/1000:ℝ)⁻¹).add (L.const_mul (418/1000:ℝ))).div_const ((72/100)*√2)
    calc _ ≤ ∫ x, (capExcess (u x)*(73/1000:ℝ)⁻¹+(418/1000)*layer (z x))/((72/100)*√2) ∂μ := by
            refine integral_mono_of_nonneg ?_ B ?_
            · filter_upwards [radial_support hz hzlaw] with x hx
              apply div_nonneg (le_max_right _ _)
              unfold capAmplitude
              have hh := hx.1
              positivity
            · filter_upwards [radial_support hu hulaw, radial_support hz hzlaw] with x hx hy
              exact inverse_split hy.1 (le_max_right _ _) ((cap_domination hx.1.le hx.2).trans (cap_bounded hx))
         _ ≤ _ := by
            rw [integral_div,integral_add (G.mul_const _) (L.const_mul _),integral_mul_const,integral_const_mul,ly]
            apply (div_le_iff₀ hpos).mpr
            have hh : (1414/1000:ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
            norm_num at *
            linarith only [mass,hh]

/-- Identification with the polar factors used in the Jacobian comparison. -/
theorem capWeight_eq_axial {y : ℝ} (hy : |y| ≤ 1) :
    capWeight (√(1-|y|)) = weight (jacAxialJ y) (jacAxialH y) := by
  let u := √(1-|y|)
  have hn : 0 ≤ 1-|y| := sub_nonneg.mpr hy
  have us : u^2 = 1-|y| := Real.sq_sqrt hn
  have rr : capR u = jacRadius y := by
    unfold capR jacRadius
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hr : 0 ≤ 2-u^2 := by rw [us]; linarith [abs_nonneg y]
    have hsq : 0 ≤ 1-y^2 := by nlinarith only [sq_abs y, mul_self_le_mul_self (abs_nonneg y) hy]
    exact (sq_eq_sq₀ (mul_nonneg hu (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp (by
      rw [mul_pow,Real.sq_sqrt hr,Real.sq_sqrt hsq,us]; nlinarith only [sq_abs y])
  change capNum (capR u)/(capHeight (capR u))^5 = _
  rw [rr]; unfold weight jacAxialJ jacAxialH capNum capHeight
  congr 1 <;> ring

/-- The polar radius is the square root of an ordinary uniform coordinate. -/
theorem capRadialLaw_eq_map_sqrt :
    Measure.map Real.sqrt (volume.restrict (Ioc (0:ℝ) 1)) = capRadialLaw := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg Real.continuous_sqrt.measurable, capRadialLaw,
    lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) hg.aemeasurable]
  have hi : (fun x : ℝ => x^2) '' Ioc 0 1 = Ioc 0 1 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨sq_pos_of_pos hy.1,pow_le_one₀ hy.1.le hy.2⟩
    · intro hx
      exact ⟨√x,⟨Real.sqrt_pos.mpr hx.1,Real.sqrt_le_one.mpr hx.2⟩, Real.sq_sqrt hx.1.le⟩
  have inj : InjOn (fun x : ℝ => x^2) (Ioc 0 1) := by
    intro x hx y hy hxy
    exact (sq_eq_sq₀ hx.1.le hy.1.le).mp hxy
  have der (x : ℝ) (_ : x ∈ Ioc (0:ℝ) 1) :
      HasDerivWithinAt (fun z : ℝ => z^2) (2*x) (Ioc 0 1) x := by
    convert (hasDerivAt_pow 2 x).hasDerivWithinAt using 1
    norm_num
  have sub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc der inj (fun t => g (√t))
  rw [hi] at sub
  refine sub.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simp [abs_of_nonneg (show 0 ≤ 2*x by linarith [hx.1]), Real.sqrt_sq hx.1.le]

/-- Pulling a uniform linear coordinate back through the square root gives the radial law. -/
theorem capRadialLaw_of_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {t : Ω → ℝ}
    (ht : Measurable t) (hlaw : Measure.map t μ = volume.restrict (Ioc 0 1)) :
    Measure.map (fun x => √(t x)) μ = capRadialLaw := by
  change Measure.map (Real.sqrt ∘ t) μ = _
  rw [← Measure.map_map Real.continuous_sqrt.measurable ht,hlaw,capRadialLaw_eq_map_sqrt]

/-- Exact, axis-independent amplitude second moment. -/
theorem cap_f₂ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {z : Ω → ℝ}
    (hz : Measurable z) (hzlaw : Measure.map z μ = capRadialLaw) :
    (∫ x, capAmplitude (z x)^2 ∂μ) = 1+(7/50:ℝ)^2/2 := by
  rw [radial_pullback hz hzlaw (g:=fun v => capAmplitude v ^ 2) (by unfold capAmplitude; fun_prop)]
  have poly (x : ℝ) : 2*x*(capAmplitude x)^2 =
      (4*(72/100)^2)*x^3+(8*(72/100)*(42/100))*x^5+(4*(42/100)^2)*x^7 := by
    unfold capAmplitude
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  simp_rw [poly]
  repeat rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num [intervalIntegral.integral_const_mul, integral_pow]

/-- Folding a uniform angular coordinate at its midpoint preserves its law. -/
theorem cap_uniform_fold :
    Measure.map (fun x : ℝ => 1-|2*x-1|) (volume.restrict (Ioc (0:ℝ) 1)) =
      volume.restrict (Ioc (0:ℝ) 1) := by
  let T (x : ℝ) := 1-|2*x-1|
  have hm : Measurable T := by dsimp [T]; fun_prop
  change Measure.map T _ = _
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc : Ioc (0:ℝ) 1 =ᵐ[volume] Icc 0 1)]
  refine Measure.ext_of_Iic _ _ fun r => ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply (hm measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  by_cases hn : r < 0
  · have a : T ⁻¹' Iic r ∩ Icc 0 1 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage,mem_Iic,mem_Icc,notMem_empty,iff_false,T]
      by_cases hs : 0 ≤ 2*x-1 <;> simp [abs_of_nonneg,abs_of_neg,hs,lt_of_not_ge] <;> grind
    have b : Iic r ∩ Icc 0 1 = ∅ := by ext x; simp; grind
    rw [a,b]
  by_cases hr : 1 ≤ r
  · have a : T ⁻¹' Iic r ∩ Icc 0 1 = Icc 0 1 := by
      apply inter_eq_right.mpr; intro x hx
      change 1-|2*x-1| ≤ r
      linarith [abs_nonneg (2*x-1)]
    have b : Iic r ∩ Icc 0 1 = Icc 0 1 := inter_eq_right.mpr (fun x hx => hx.2.trans hr)
    rw [a,b]
  have a : T ⁻¹' Iic r ∩ Icc 0 1 = Icc 0 (r/2) ∪ Icc (1-r/2) 1 := by
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_Icc,mem_union,T]
    by_cases hs : 0 ≤ 2*x-1
    · rw [abs_of_nonneg hs]
      constructor
      · rintro ⟨hl,_,hhi⟩
        exact Or.inr ⟨by linarith,hhi⟩
      · rintro (⟨hlo,hhi⟩|⟨hlo,hhi⟩) <;> exact ⟨by linarith,by linarith,by linarith⟩
    · rw [abs_of_neg (lt_of_not_ge hs)]
      constructor
      · rintro ⟨hl,hlo,_⟩
        exact Or.inl ⟨hlo,by linarith⟩
      · rintro (⟨hlo,hhi⟩|⟨hlo,hhi⟩) <;> exact ⟨by linarith,by linarith,by linarith⟩
  have b : Iic r ∩ Icc 0 1 = Icc 0 r := by ext x; simp; grind
  have hd : Disjoint (Icc 0 (r/2)) (Icc (1-r/2) 1) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    linarith only [hx.2,hx'.1,lt_of_not_ge hr]
  rw [a,b,measure_union hd measurableSet_Icc,Real.volume_Icc,Real.volume_Icc,Real.volume_Icc,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring

/-- Law of the cap coordinate when `t=(1+y)/2` is uniform on the unit interval. -/
theorem capRadialLaw_of_folded_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {t : Ω → ℝ} (ht : Measurable t) (hlaw : Measure.map t μ = volume.restrict (Ioc 0 1)) :
    Measure.map (fun x => √(1-|2*t x-1|)) μ = capRadialLaw := by
  apply capRadialLaw_of_uniform (by fun_prop)
  change Measure.map ((fun v : ℝ => 1-|2*v-1|) ∘ t) μ = _
  rw [← Measure.map_map (by fun_prop) ht,hlaw,cap_uniform_fold]

theorem capAmplitude_eq_axial {t : ℝ} (ht : 0 ≤ t) :
    capAmplitude (√t) = √(2*t)*axialA t := by
  unfold capAmplitude axialA
  rw [Real.sq_sqrt ht,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

/-- The polar factors in the original genus-two coordinates need only the two
uniform marginals. Their relative axes can be arbitrary. -/
theorem cap_uniform_phase_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s t : Ω → ℝ} (hs : Measurable s) (ht : Measurable t)
    (hs' : Measure.map s μ = volume.restrict (Ioc 0 1))
    (ht' : Measure.map t μ = volume.restrict (Ioc 0 1)) :
    let G (x : Ω) := max (weight (jacAxialJ (2*s x-1)) (jacAxialH (2*s x-1))-781/500) 0
    let f (x : Ω) := √(2*t x)*axialA (t x)
    (∫ x, G x ∂μ) ≤ 23/10000 ∧ (∫ x, G x / f x ∂μ) ≤ 6/100 ∧
      (∫ x, f x ^ 2 ∂μ) = 1+(7/50:ℝ)^2/2 := by
  dsimp only
  have us := capRadialLaw_of_folded_uniform hs hs'
  have ut := capRadialLaw_of_uniform ht ht'
  have bounds := cap_joint_bounds (by fun_prop) (by fun_prop) us ut
  have second := cap_f₂ (by fun_prop) ut
  have support {v : Ω → ℝ} (hv : Measurable v) (hv' : Measure.map v μ = volume.restrict (Ioc 0 1)) :
      ∀ᵐ x ∂μ, v x ∈ Ioc 0 1 := by
    apply (ae_map_iff hv.aemeasurable measurableSet_Ioc).mp
    rw [hv']
    exact ae_restrict_mem measurableSet_Ioc
  have hw : (fun x => capWeight (√(1-|2*s x-1|))) =ᵐ[μ]
      (fun x => weight (jacAxialJ (2*s x-1)) (jacAxialH (2*s x-1))) := by
    filter_upwards [support hs hs'] with x hx
    apply capWeight_eq_axial (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have hf : (fun x => capAmplitude (√(t x))) =ᵐ[μ] (fun x => √(2*t x)*axialA (t x)) := by
    filter_upwards [support ht ht'] with x hx using capAmplitude_eq_axial hx.1.le
  have e₁ := integral_congr_ae (μ:=μ) (hw.fun_comp (fun a : ℝ => max (a-781/500) 0))
  have e₂ := integral_congr_ae (μ:=μ) ((hw.fun_comp (fun a : ℝ => max (a-781/500) 0)).div hf)
  have e₃ := integral_congr_ae (μ:=μ) (hf.fun_comp (fun a : ℝ => a^2))
  exact ⟨e₁.symm.le.trans bounds.1,e₂.symm.le.trans bounds.2,e₃.symm.trans second⟩

end StableBall
