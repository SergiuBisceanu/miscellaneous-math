import Puthoff.Recovery
import Puthoff.Sharp

/-!
The half-width distribution realizes the extremum. We pass from the
recovered position marginal to arbitrary integrable observations, including
the coordinate itself and the signed radicals. The target is the explicit
probability density x exp(−x) on the positive half-line.
-/

noncomputable section
namespace Puthoff.Sweep

open MeasureTheory Set Real Filter

variable {a u k W : ℝ → ℝ} {μ : Measure ℝ} {w h : ℝ → ℝ → ℝ}

section Densities

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {r : X → ℝ}

private lemma density_int (ir : Integrable r ν) (nn : ∀ᵐ x ∂ν, 0 ≤ r x) (f : X → ℝ) :
    Integrable f (ν.withDensity (fun x => ENNReal.ofReal (r x))) ↔
      Integrable (fun x => r x * f x) ν := by
  rw [integrable_withDensity_iff_integrable_smul₀' ir.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [nn] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

private lemma density_eval (ir : Integrable r ν) (nn : ∀ᵐ x ∂ν, 0 ≤ r x) (f : X → ℝ) :
    (∫ x, f x ∂ν.withDensity (fun x => ENNReal.ofReal (r x))) = ∫ x, r x * f x ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ ir.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [nn] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

private lemma density_prob (ir : Integrable r ν) (nn : ∀ᵐ x ∂ν, 0 ≤ r x)
    (norm : (∫ x, r x ∂ν) = 1) :
    IsProbabilityMeasure (ν.withDensity (fun x => ENNReal.ofReal (r x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ir nn, norm, ENNReal.ofReal_one]

end Densities

/-- The probability law of half-width, in the anomaly clock. -/
def widths (u W : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun b => ENNReal.ofReal (rate u W b))

lemma widths_pos (u W : ℝ → ℝ) : ∀ᵐ b ∂widths u W, 0 < b :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

private lemma Data.rate_nonneg (D : Data a u k W) :
    ∀ᵐ b ∂volume.restrict (Ioi 0), 0 ≤ rate u W b := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
  exact (D.mass_rate_pos hb).le

theorem Data.widths_probability (D : Data a u k W) (B : BoundaryData μ a u k W w h) :
    IsProbabilityMeasure (widths u W) := by
  obtain ⟨ir,hr⟩ := D.normalized B.mc B.m0 B.mLim
  exact density_prob ir D.rate_nonneg hr

/-- Fubini, now for every integrable observation of the recovered marginal.
No boundedness or continuity of the test is needed. -/
theorem Data.transport (D : Data a u k W) [IsProbabilityMeasure μ]
    (B : BoundaryData μ a u k W w h) {f : ℝ → ℝ} (hf : Integrable f μ) :
    Integrable (fun b => arcsine (a b) b f) (widths u W) ∧
    (∫ b, arcsine (a b) b f ∂widths u W) = ∫ x, f x ∂μ := by
  have ir := (D.normalized B.mc B.m0 B.mLim).1
  have ij := D.joint_int ir
  have nn : ∀ᵐ z ∂plane, 0 ≤ joint a u W z := by
    have hb : ∀ᵐ z : ℝ × ℝ ∂plane, 0 < z.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hb] with z hz
    exact D.joint_nonneg hz z.2
  rw [← D.reconstruct B] at hf ⊢
  unfold marginal at hf ⊢
  have iz : Integrable (fun z => joint a u W z * f z.2) plane :=
    (density_int ij nn (f ∘ Prod.snd)).mp (hf.comp_measurable measurable_snd)
  have he : (fun b => ∫ x, joint a u W (b,x) * f x) =ᵐ[volume.restrict (Ioi 0)]
      (fun b => rate u W b * arcsine (a b) b f) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    simp_rw [mul_comm (joint a u W (b,_))]
    exact joint_average hb f
  unfold widths
  rw [density_int ir D.rate_nonneg, density_eval ir D.rate_nonneg,
    integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
    density_eval ij nn (fun z => f z.2)]
  unfold plane at iz ⊢
  rw [integral_prod _ iz]
  exact ⟨iz.integral_prod_left.congr he, integral_congr_ae he.symm⟩

/-- The gamma law in the scaled coordinate x = 2r. -/
def gammaLaw : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (x * exp (-x)))

private lemma gamma_eval (n : ℕ) :
    (∫ x in Ioi (0:ℝ), x^n * exp (-x)) = (n.factorial : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial n, Real.Gamma_eq_integral (by positivity)]
  simp_rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm (exp (-_))]

private lemma gamma_mass : (∫ x in Ioi (0:ℝ), x * exp (-x)) = 1 := by
  simpa using gamma_eval 1

private lemma gamma_int : IntegrableOn (fun x => x * exp (-x)) (Ioi (0:ℝ)) := by
  by_contra hn
  have h := gamma_mass
  rw [integral_undef hn] at h
  exact zero_ne_one h

private lemma gamma_nonneg :
    ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ x * exp (-x) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_nonneg (le_of_lt hx) (exp_pos _).le

instance gamma_probability : IsProbabilityMeasure gammaLaw :=
  density_prob gamma_int gamma_nonneg gamma_mass

theorem gamma_mean : (∫ x, x ∂gammaLaw) = 2 := by
  unfold gammaLaw
  rw [density_eval gamma_int gamma_nonneg]
  have h : (∫ x in Ioi (0:ℝ), x^2 * exp (-x)) = 2 := by
    simpa [Nat.factorial] using gamma_eval 2
  rw [← h]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem gamma_first : Integrable (fun x => x) gammaLaw := by
  by_contra hn
  have h := gamma_mean
  rw [integral_undef hn] at h
  norm_num at h

theorem gamma_tests (s d : ℝ) :
    (∫ x, Hinge.radical (s-d) (s+d) x ∂gammaLaw) = Compare.observation s d :=
  density_eval gamma_int gamma_nonneg _

theorem gamma_radical (s d : ℝ) :
    Integrable (Hinge.radical (s-d) (s+d)) gammaLaw := by
  have hm : Measurable (Hinge.radical (s-d) (s+d)) := by
    unfold Hinge.radical
    exact Measurable.ite measurableSet_Ioi (by fun_prop)
      (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)
  refine (gamma_first.sub (integrable_const s)).abs.mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  have hr : √((x-(s-d))*(x-(s+d))) ≤ |x-s| := by
    apply Real.sqrt_le_iff.mpr
    rw [sq_abs]
    exact ⟨abs_nonneg _, by nlinarith [sq_nonneg d]⟩
  change ‖Hinge.radical (s-d) (s+d) x‖ ≤ |x-s|
  rw [Real.norm_eq_abs]
  unfold Hinge.radical
  split_ifs
  · rwa [abs_of_nonneg (sqrt_nonneg _)]
  · rwa [abs_neg, abs_of_nonneg (sqrt_nonneg _)]
  · rw [abs_zero]
    exact abs_nonneg _

/-- For the mean, place the degenerate test at the left endpoint.
The signed radical on the entire orbit is x−(c−b). -/
theorem arcsine_coordinate (c : ℝ) {b : ℝ} (hb : 0 < b) :
    arcsine c b (fun x => x) = c := by
  have hp : c-b < c+b := by linarith
  let g := fun x => 1/√((x-(c-b))*((c+b)-x))
  let t := fun x => Hinge.radical (c-b) (c-b) x / √((x-(c-b))*((c+b)-x))
  have hg : (∫ x in Ioo (c-b) (c+b), g x) = π := Hinge.mass hp
  have ht : (∫ x in Ioo (c-b) (c+b), t x) / π = c-(c-b) := by
    have e := Hinge.outer (a := c) (b := b) (s := c-b) (d := 0)
      le_rfl (by linarith) (by linarith)
    rw [Hinge.orbit, if_neg hb.ne', sub_zero, add_zero] at e
    exact e
  have ig : IntegrableOn g (Ioo (c-b) (c+b)) := by
    by_contra hn
    rw [integral_undef hn] at hg
    exact Real.pi_pos.ne hg
  have it : IntegrableOn t (Ioo (c-b) (c+b)) := by
    by_contra hn
    rw [integral_undef hn, zero_div] at ht
    linarith
  have he : (∫ x in Ioo (c-b) (c+b), x / √((x-(c-b))*((c+b)-x))) =
      ∫ x in Ioo (c-b) (c+b), t x + (c-b)*g x := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only [t, g]
    rw [Hinge.radical, if_pos hx.1, ← sq, Real.sqrt_sq (sub_pos.mpr hx.1).le]
    ring
  unfold arcsine
  rw [he, integral_add it (ig.const_mul _), integral_const_mul, hg, add_div, ht,
    mul_div_cancel_right₀ _ Real.pi_pos.ne']
  ring

private lemma orbit_eq (c s d : ℝ) {b : ℝ} (hb : 0 < b) :
    Hinge.orbit c b s d = arcsine c b (Hinge.radical (s-d) (s+d)) := by
  rw [Hinge.orbit, if_neg hb.ne']
  rfl

/-- Admissibility is derived from the sweep and the endpoint identities,
including the first moment and the entire family of radical observations. -/
theorem Data.admissible (D : Data a u k W) (B : BoundaryData gammaLaw a u k W w h) :
    Compare.Mixture (widths u W) a id := by
  haveI := D.widths_probability B
  have hp := widths_pos u W
  have he : (fun b => arcsine (a b) b (fun x => x)) =ᵐ[widths u W] a := by
    filter_upwards [hp] with b hb
    exact arcsine_coordinate (a b) hb
  obtain ⟨hi,hm⟩ := D.transport B gamma_first
  have ia := hi.congr he
  have lp : ∀ᵐ b ∂widths u W, 0 < a b := by
    filter_upwards [hp] with b hb
    exact hb.trans (D.regular b hb)
  have inv : Integrable (fun b => (a b)⁻¹) (widths u W) := by
    refine (integrable_const ((a 0)⁻¹)).mono' ia.aemeasurable.inv.aestronglyMeasurable ?_
    filter_upwards [hp,lp] with b hb ha
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    simpa only [one_div] using one_div_le_one_div_of_le B.start
      (D.centers.monotoneOn left_mem_Ici hb.le hb.le)
  have eq : ∀ s d, (fun b => Hinge.orbit (a b) (id b) s d) =ᵐ[widths u W]
      (fun b => arcsine (a b) b (Hinge.radical (s-d) (s+d))) := by
    intro s d
    filter_upwards [hp] with b hb
    exact orbit_eq _ _ _ hb
  refine ⟨⟨lp,ia,inv⟩, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hp] with b hb
    exact ⟨hb.le,D.regular b hb⟩
  · rw [← integral_congr_ae he, hm, gamma_mean]
  · intro s d _
    exact (D.transport B (gamma_radical s d)).1.congr (eq s d).symm
  · intro s d _
    rw [integral_congr_ae (eq s d), (D.transport B (gamma_radical s d)).2, gamma_tests]

/-- The fourth-moment maximum for the explicit mixing law. -/
theorem Data.attain (D : Data a u k W) (B : BoundaryData gammaLaw a u k W w h) :
    IsGreatest Compare.attainable (Compare.moment (widths u W) a) := by
  haveI := D.widths_probability B
  exact Compare.maximum D (D.admissible B)

/-- The same maximum, written as a single real integral in the half-width. -/
theorem Data.attain_integral (D : Data a u k W) (B : BoundaryData gammaLaw a u k W w h) :
    IsGreatest Compare.attainable (8 - 6 * (∫ b in Ioi 0, rate u W b / a b)) := by
  have ir := (D.normalized B.mc B.m0 B.mLim).1
  have m := D.attain B
  unfold Compare.moment Compare.cost widths at m
  rw [density_eval ir D.rate_nonneg] at m
  simpa only [div_eq_mul_inv] using m

end Puthoff.Sweep
