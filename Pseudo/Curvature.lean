import Pseudo.Derivatives
noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Pseudo

variable {W : ℝ → ℝ}

def density (W : ℝ → ℝ) (t : ℝ) := -deriv (h W) t

lemma Shape.dh (s : Shape W) {t : ℝ} (ht : t ∈ Ioo 0 π) : HasDerivAt (h W) (deriv (h W) t) t :=
  ((s.hc.differentiableOn le_rfl).differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt

lemma Shape.density_pos (s : Shape W) {t : ℝ} (ht : t ∈ Ioo 0 π) : 0 ≤ density W t := by
  rw [density, neg_nonneg, ← derivWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)]
  exact s.anti.antitoneOn.derivWithin_nonpos

lemma Shape.density_int (s : Shape W) : IntegrableOn (density W) (Ioo 0 π) := by
  let g := Function.update (Function.update (h W) π 0) 0 (π/2)
  have he : ∀ t ∈ Ioo 0 π, g t = h W t := by
    intro t ht
    simp [g, ht.1.ne', ht.2.ne]
  have hc : ContinuousOn g (Icc 0 π) := by
    rw [show g = _ from rfl, continuousOn_update_iff, Icc_diff_left,
        continuousOn_update_iff, Ioc_diff_right]
    refine ⟨⟨s.hc.continuousOn, fun _ => s.right.mono_left
      (nhdsWithin_mono _ Ioo_subset_Iio_self)⟩, fun _ => ?_⟩
    refine (s.left.mono_left (nhdsWithin_mono 0 Ioc_subset_Ioi_self)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds pi_pos)] with t ht
    simp [Function.update_of_ne (show t ≠ π from ne_of_lt ht)]
  have hd : ∀ t ∈ Ioo 0 π, HasDerivAt (fun u => -g u) (density W t) t := by
    intro t ht
    exact ((s.dh ht).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) he)).neg
  exact (intervalIntegral.integrableOn_deriv_of_nonneg hc.neg hd
    (fun _ ht => s.density_pos ht)).mono_set Ioo_subset_Ioc_self

lemma Shape.mass (s : Shape W) : (∫ t in Ioo 0 π, density W t) = π/2 := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f:=fun t => -h W t) (f':=(density W)) pi_pos (fun _ ht => (s.dh ht).neg)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le).2 s.density_int)
    s.left.neg s.right.neg
  rw [intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo] at he
  simpa using he

def cosInt (W : ℝ → ℝ) (x : ℝ) := ∫ t in Ioo 0 π, cos (x * t) * density W t

lemma Shape.cos_int (s : Shape W) (x : ℝ) :
    IntegrableOn (fun t => cos (x*t) * density W t) (Ioo 0 π) := by
  refine s.density_int.norm.mono'
    ((by fun_prop : Continuous (fun t : ℝ => cos (x*t))).aestronglyMeasurable.mul
      s.density_int.aestronglyMeasurable) ?_
  refine ae_of_all _ fun t => ?_
  simp only [norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

lemma Shape.cos_formula (s : Shape W) (x : ℝ) : x * H₂ W x = 2/π * (π/2 - cosInt W x) := by
  let f := fun t => -(cos (x*t) * h W t)
  let d := fun t => x * (sin (x*t) * h W t) + cos (x*t) * density W t
  have hd : ∀ t ∈ Ioo 0 π, HasDerivAt f (d t) t := by
    intro t ht
    unfold f d density
    convert (((hasDerivAt_id' t).const_mul x).cos.mul (s.dh ht)).neg using 1
    ring
  have hi : IntegrableOn d (Ioo 0 π) :=
    ((s.int_sin x).const_mul x).add (s.cos_int x)
  have cc : Continuous (fun t => cos (x*t)) := by fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    pi_pos hd ((intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le).2 hi)
    (((cc.continuousWithinAt (x:=0)).tendsto.mul s.left).neg)
    (((cc.continuousWithinAt (x:=π)).tendsto.mul s.right).neg)
  unfold d at he
  rw [intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo,
    integral_add ((s.int_sin x).const_mul x) (s.cos_int x), integral_const_mul] at he
  simp only [mul_zero, cos_zero, one_mul, neg_zero, sub_neg_eq_add, zero_add] at he
  unfold H₂ cosInt
  rw [mul_left_comm, eq_sub_of_add_eq he]

lemma Shape.inner_point (s : Shape W) {x : ℝ} (hx : x ≠ 0) :
    ∃ t ∈ Ioo 0 π, 0 < density W t ∧ |cos (x*t)| < 1 := by
  let b := min (π/2) (π/(2*|x|))
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < π := (min_le_left _ _).trans_lt (by linarith [pi_pos])
  have ha : 0 < b / 2 := half_pos hb
  have hab : b / 2 < b := by linarith
  have hsub : Icc (b/2) b ⊆ Ioo 0 π := fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb'⟩
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (h W) (deriv (h W)) hab
    (s.hc.continuousOn.mono hsub) (fun _ hu => s.dh (hsub (Ioo_subset_Icc_self hu)))
  have ht' := hsub (Ioo_subset_Icc_self ht)
  refine ⟨t, ht', ?_, ?_⟩
  · rw [density, he]
    exact neg_pos.mpr (div_neg_of_neg_of_pos (sub_neg.mpr
      (s.anti ⟨ha,hab.trans hb'⟩ ⟨hb,hb'⟩ hab)) (sub_pos.mpr hab))
  · have hbnd : |x| * t < π := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 2*|x|)).mp
        (ht.2.trans_le (min_le_right _ _))
      nlinarith [pi_pos]
    have hn : 0 < |x*t| := abs_pos.mpr (mul_ne_zero hx ht'.1.ne')
    have hup : |x*t| < π := by rwa [abs_mul, abs_of_pos ht'.1]
    have hs := sin_pos_of_pos_of_lt_pi hn hup
    have hc := sin_sq_add_cos_sq |x*t|
    rw [cos_abs] at hc
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩


/-- The probability density after normalization is positive on some open
interval where the absolute value of the cosine is strictly less than one. -/
lemma Shape.cos_lt (s : Shape W) {x : ℝ} (hx : x ≠ 0) : |cosInt W x| < π / 2 := by
  let g := fun t => density W t - |cos (x*t) * density W t|
  have hg : IntegrableOn g (Ioo 0 π) := s.density_int.sub (s.cos_int x).abs
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 π)] g := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    change 0 ≤ density W t - |cos (x*t) * density W t|
    rw [abs_mul, abs_of_nonneg (s.density_pos ht), sub_nonneg]
    exact mul_le_of_le_one_left (s.density_pos ht) (abs_cos_le_one _)
  have hc : ContinuousOn (density W) (Ioo 0 π) :=
    (s.hc.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).neg
  have hg' : ContinuousOn g (Ioo 0 π) :=
    hc.sub ((show ContinuousOn (fun t => cos (x*t)) (Ioo 0 π) by fun_prop).mul hc).abs
  have hp : 0 < ∫ t in Ioo 0 π, g t := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro e
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hg).mp e.symm
    obtain ⟨t, ht, ht₁, ht₂⟩ := s.inner_point hx
    have h₀ := Measure.eqOn_Ioo_of_ae_eq volume hz hg' continuousOn_const ht
    change density W t - |cos (x*t) * density W t| = 0 at h₀
    rw [abs_mul, abs_of_pos ht₁] at h₀
    nlinarith
  unfold g at hp
  rw [integral_sub s.density_int (s.cos_int x).abs, s.mass] at hp
  exact lt_of_le_of_lt (abs_integral_le_integral_abs) (sub_pos.mp hp)

theorem Shape.curvature (s : Shape W) {x : ℝ} (hx : x ≠ 0) :
    0 < x * deriv (deriv (H W)) x ∧ x * deriv (deriv (H W)) x < 2 := by
  rw [s.second, s.cos_formula x]
  obtain ⟨hl,hu⟩ := abs_lt.mp (s.cos_lt hx)
  constructor
  · exact mul_pos (by positivity) (sub_pos.mpr hu)
  · rw [div_mul_eq_mul_div, div_lt_iff₀ pi_pos]
    linarith

lemma Shape.cos_decay (s : Shape W) : Tendsto (cosInt W) (cocompact ℝ) (𝓝 0) := by
  let f := (Ioo 0 π).indicator (fun t => (density W t : ℂ))
  have hi : Integrable f := IntegrableOn.integrable_indicator
    (Integrable.ofReal s.density_int) measurableSet_Ioo
  let a := (2 * π)⁻¹
  have ha : a ≠ 0 := by unfold a; positivity
  have ht := (Real.tendsto_integral_exp_smul_cocompact f).comp
    (tendsto_cocompact_mul_right₀ ha)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp ht
  simp only [Complex.zero_re] at hr
  refine hr.congr' (.of_forall fun x => ?_)
  have hf : Integrable (fun t => fourierChar (-(t * (x*a))) • f t) := by
    simpa only [(show ∀ v w : ℝ, inner ℝ v w = w * v from fun _ _ => rfl), mul_comm (x*a)] using
      (Real.fourierIntegral_convergent_iff (x*a)).2 hi
  change Complex.reCLM (∫ t, fourierChar (-(t * (x*a))) • f t) = cosInt W x
  rw [← Complex.reCLM.integral_comp_comm hf]
  unfold cosInt
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [f]
  by_cases hm : t ∈ Ioo 0 π
  · rw [indicator_of_mem hm, indicator_of_mem hm, Circle.smul_def, smul_eq_mul,
      Real.fourierChar_apply]
    have he : 2 * π * -(t * (x * a)) = -(x * t) := by
      unfold a
      field_simp
    rw [he, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.exp_ofReal_mul_I_re, cos_neg, mul_zero, sub_zero]
  · simp [indicator_of_notMem hm]

theorem Shape.curvature_limit (s : Shape W) :
    Tendsto (fun x => x * deriv (deriv (H W)) x) (cocompact ℝ) (𝓝 1) := by
  simp_rw [s.second, s.cos_formula]
  have hr := (tendsto_const_nhds (x:=π/2) |>.sub s.cos_decay).const_mul (2/π)
  rwa [show 2/π * (π/2 - 0) = 1 by rw [sub_zero]; field_simp] at hr

theorem Shape.convex (s : Shape W) : StrictConvexOn ℝ (Ioi 0) (H W) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi _) ?_ ?_
  · exact (show Continuous (H W) from continuous_iff_continuousAt.mpr
      fun x => (s.deriv_H x).continuousAt).continuousOn
  · intro x hx
    change 0 < deriv (deriv (H W)) x
    exact pos_of_mul_pos_right (s.curvature (ne_of_gt hx)).1 (le_of_lt hx)

theorem Shape.concave (s : Shape W) : StrictConcaveOn ℝ (Iio 0) (H W) := by
  refine strictConcaveOn_of_deriv2_neg' (convex_Iio _) ?_ ?_
  · exact (show Continuous (H W) from continuous_iff_continuousAt.mpr
      fun x => (s.deriv_H x).continuousAt).continuousOn
  · intro x hx
    change deriv (deriv (H W)) x < 0
    exact neg_of_mul_pos_right (s.curvature (ne_of_lt hx)).1 (le_of_lt hx)

end Pseudo
