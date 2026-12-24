import Puthoff.Hinge
import Puthoff.Sweep
import Puthoff.Stieltjes

/-!
The arcsine sweep as a measure. The exterior identities concern only the
prescribed law. They imply that mixing the individual arcsine laws with
the computed rate gives that very law on every Borel set.
-/

noncomputable section
namespace Puthoff.Sweep

open MeasureTheory Set Real Filter Topology BoundedContinuousFunction

/-- Average over one nondegenerate interval. -/
def arcsine (c b : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x in Ioo (c-b) (c+b), f x / √((x-(c-b))*((c+b)-x))) / π

/-- The weak description of a mixture, tested on bounded continuous functions. -/
def Mixture (ν : Measure ℝ) (a u W : ℝ → ℝ) : Prop :=
  ∀ f : ℝ →ᵇ ℝ, (∫ x, f x ∂ν) = ∫ b in Ioi 0, rate u W b * arcsine (a b) b f

variable {a u k W : ℝ → ℝ} {μ ν : Measure ℝ} {s : ℝ}

private def test (s : ℝ) (hs : 0 < s) : ℝ →ᵇ ℝ :=
  ofNormedAddCommGroup (fun x => 1/(s+|x|)) (by fun_prop (disch := intro x; positivity))
    (1/s) (by
      intro x
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1/(s+|x|))]
      exact div_le_div_of_nonneg_left zero_le_one hs (le_add_of_nonneg_right (abs_nonneg _)))

private lemma test_eq (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x) :
    test s hs x = 1/(s+x) := by
  change 1/(s+|x|) = _
  rw [abs_of_nonneg hx]

private lemma Data.interval_test (D : Data a u k W) (hs : 0 < s) {b : ℝ} (hb : 0 < b) :
    arcsine (a b) b (test s hs) = 1/distance a s b := by
  have ha := D.regular b hb
  have h : a b-b < a b+b := by linarith
  unfold arcsine
  have he : (∫ x in Ioo (a b-b) (a b+b), test s hs x / √((x-(a b-b))*((a b+b)-x))) =
      π/√((s+(a b-b))*(s+(a b+b))) := by
    refine Eq.trans ?_ (Hinge.resolvent h (by linarith : 0 < s+(a b-b)))
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only
    rw [test_eq hs ((sub_pos.mpr ha).trans hx.1).le]
  rw [he, show (s+(a b-b))*(s+(a b+b)) = (s+a b)^2-b^2 by ring]
  change π/distance a s b/π = _
  have := D.dist_pos hb hs
  have := Real.pi_pos
  field_simp

private def cutoff : ℝ →ᵇ ℝ :=
  ofNormedAddCommGroup (fun x => max (-x) 0 / (1+|x|))
    (by fun_prop (disch := intro x; positivity)) 1 (by
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ max (-x) 0 / (1+|x|)),
        div_le_iff₀ (by positivity)]
      exact max_le (by linarith [neg_le_abs x]) (by positivity))

private lemma cutoff_zero {x : ℝ} (hx : 0 ≤ x) : cutoff x = 0 := by
  change max (-x) 0 / (1+|x|) = _
  rw [max_eq_right (neg_nonpos.mpr hx), zero_div]

theorem Data.support (D : Data a u k W) [IsFiniteMeasure ν] (mix : Mixture ν a u W) :
    ∀ᵐ x ∂ν, 0 ≤ x := by
  have hc : (∫ x, cutoff x ∂ν) = 0 := by
    rw [mix cutoff]
    have he : ∀ b, 0 < b → arcsine (a b) b cutoff = 0 := by
      intro b hb
      unfold arcsine
      have hh : (∫ x in Ioo (a b-b) (a b+b), cutoff x / √((x-(a b-b))*((a b+b)-x))) =
          ∫ _ in Ioo (a b-b) (a b+b), (0:ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x hx
        dsimp only
        rw [cutoff_zero ((sub_pos.mpr (D.regular b hb)).trans hx.1).le, zero_div]
      rw [hh, integral_zero, zero_div]
    refine Eq.trans ?_ (integral_zero (α := ℝ) (G := ℝ) (μ := volume.restrict (Ioi 0)))
    apply setIntegral_congr_fun measurableSet_Ioi
    intro b hb
    dsimp only
    rw [he b hb, mul_zero]
  have nn : 0 ≤ (cutoff : ℝ → ℝ) := by
    intro x
    change 0 ≤ max (-x) 0 / (1+|x|)
    positivity
  filter_upwards [(integral_eq_zero_iff_of_nonneg nn (cutoff.integrable ν)).mp hc] with x hx
  by_contra! h
  have ht : 0 < cutoff x := by
    change 0 < max (-x) 0 / (1+|x|)
    exact div_pos ((neg_pos.mpr h).trans_le (le_max_left _ _)) (by positivity)
  exact ht.ne' hx

theorem Data.mixture_transform (D : Data a u k W) [IsFiniteMeasure ν]
    (mix : Mixture ν a u W) (hs : 0 < s) :
    (∫ x, 1/(s+x) ∂ν) = ∫ b in Ioi 0, rate u W b/distance a s b := by
  calc
    _ = ∫ x, test s hs x ∂ν := by
      apply integral_congr_ae
      filter_upwards [D.support mix] with x hx
      exact (test_eq hs hx).symm
    _ = _ := by
      rw [mix]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro b hb
      dsimp only
      rw [D.interval_test hs hb, mul_one_div]

variable {w h : ℝ → ℝ → ℝ}

/-- The analytic conditions at the two ends of the sweep and on the
exterior integral h(s,b). In particular hd is the differentiation under
the integral sign. None of these conditions assumes an arcsine mixture. -/
structure BoundaryData (μ : Measure ℝ) (a u k W : ℝ → ℝ) (w h : ℝ → ℝ → ℝ) : Prop where
  start : 0 < a 0
  mc : ContinuousWithinAt (mass a k W) (Ici 0) 0
  m0 : mass a k W 0 = 0
  mLim : Tendsto (mass a k W) atTop (𝓝 1)
  ext : ∀ b, 0 < b → Exterior μ (w b) (a b) b (1-mass a k W b)
  hc : ∀ s, 0 < s → ContinuousWithinAt (h s) (Ici 0) 0
  h0 : ∀ s, 0 < s → h s 0 = ∫ x, (x-a 0)/(s+x) ∂μ
  hv : ∀ s, 0 < s → ∀ b, 0 < b → h s b = ∫ x, ((x-a b)^2-b^2)*w b x/(s+x) ∂μ
  hd : ∀ s, 0 < s → ∀ b, 0 < b → HasDerivAt (h s)
    (∫ x, (-(x-a b)*u b-b)*w b x/(s+x) ∂μ) b

/-- A finite measure with the weak mixture formula agrees with the prescribed
probability law on all Borel sets, even if its support was not supplied. -/
theorem Data.identify (D : Data a u k W) [IsProbabilityMeasure μ]
    (B : BoundaryData μ a u k W w h) [IsFiniteMeasure ν] (mix : Mixture ν a u W) :
    ν = μ := by
  have supp := (B.ext 1 zero_lt_one).support
  apply Stieltjes.unique (D.support mix) supp
  intro s hs
  rw [D.mixture_transform mix hs]
  exact D.recovery hs B.start supp B.mc B.m0 B.mLim B.ext
    (B.hc s hs) (B.h0 s hs) (B.hv s hs) (B.hd s hs)

section Construction

/-- On the width and position plane the reference measure is db dx with b > 0. -/
def plane : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0 : ℝ))).prod volume

/-- The factor 1/√((x−p)(q−x)) is zero outside the open interval by
the real square root and inverse conventions. -/
private def arc (p q x : ℝ) := 1/√((x-p)*(q-x))

private lemma arc_eq {p q : ℝ} (pq : p < q) :
    arc p q = (Ioo p q).indicator (arc p q) := by
  ext x
  by_cases hx : x ∈ Ioo p q
  · rw [indicator_of_mem hx]
  rw [indicator_of_notMem hx]
  have h : (x-p)*(q-x) ≤ 0 := by
    by_cases h : p < x
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le)
        (sub_nonpos.mpr (le_of_not_gt fun h' => hx ⟨h,h'⟩))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h))
        (sub_nonneg.mpr ((le_of_not_gt h).trans pq.le))
  rw [arc, Real.sqrt_eq_zero_of_nonpos h, div_zero]

private lemma arc_int {p q : ℝ} (pq : p < q) : Integrable (arc p q) := by
  have hi : IntegrableOn (arc p q) (Ioo p q) := by
    by_contra hn
    have hm : (∫ x in Ioo p q, arc p q x) = π := Hinge.mass pq
    rw [integral_undef hn] at hm
    exact Real.pi_pos.ne hm
  rw [arc_eq pq]
  exact hi.integrable_indicator measurableSet_Ioo

private lemma arc_integral {p q : ℝ} (pq : p < q) : (∫ x, arc p q x) = π := by
  rw [arc_eq pq, integral_indicator measurableSet_Ioo]
  exact Hinge.mass pq

/-- Joint probability density of half-width b and position x. -/
def joint (a u W : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  rate u W z.1 / π * arc (a z.1-z.1) (a z.1+z.1) z.2

/-- The prescribed mixture is constructed independently of the target μ. -/
def marginal (a u W : ℝ → ℝ) : Measure ℝ :=
  (plane.withDensity (fun z => ENNReal.ofReal (joint a u W z))).map Prod.snd

lemma Data.joint_nonneg (D : Data a u k W) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    0 ≤ joint a u W (b,x) := by
  have hr : 0 < rate u W b := D.mass_rate_pos hb
  dsimp only [joint, arc]
  positivity

theorem Data.joint_int (D : Data a u k W) (ir : IntegrableOn (rate u W) (Ioi 0)) :
    Integrable (joint a u W) plane := by
  have hm : AEMeasurable (fun z : ℝ × ℝ => a z.1) plane :=
    ((D.center.mono Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have hr : AEMeasurable (fun z : ℝ × ℝ => rate u W z.1) plane :=
    ir.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hf : AEMeasurable (@Prod.fst ℝ ℝ) plane := measurable_fst.aemeasurable
  have hs : AEMeasurable (@Prod.snd ℝ ℝ) plane := measurable_snd.aemeasurable
  have hmj : AEMeasurable (joint a u W) plane := (hr.div aemeasurable_const).mul
    (aemeasurable_const.div (((hs.sub (hm.sub hf)).mul ((hm.add hf).sub hs)).sqrt))
  unfold plane at hmj ⊢
  refine (integrable_prod_iff hmj.aestronglyMeasurable).mpr ⟨?_, ir.congr ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    have hb' : 0 < b := hb
    exact (arc_int (by linarith : a b-b < a b+b)).const_mul (rate u W b / π)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    have hb' : 0 < b := hb
    simp_rw [Real.norm_of_nonneg (D.joint_nonneg hb' _)]
    dsimp only [joint]
    rw [integral_const_mul, arc_integral (by linarith : a b-b < a b+b)]
    exact (div_mul_cancel₀ _ Real.pi_pos.ne').symm

theorem Data.finite_marginal (D : Data a u k W) (ir : IntegrableOn (rate u W) (Ioi 0)) :
    IsFiniteMeasure (marginal a u W) := by
  have hg : IsFiniteMeasure (plane.withDensity (fun z => ENNReal.ofReal (joint a u W z))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (D.joint_int ir).lintegral_lt_top
  unfold marginal
  infer_instance

lemma joint_average {b : ℝ} (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ x, f x * joint a u W (b,x)) = rate u W b * arcsine (a b) b f := by
  have he : (fun x => f x * joint a u W (b,x)) = fun x =>
      rate u W b/π * (Ioo (a b-b) (a b+b)).indicator
        (fun x => f x/√((x-(a b-b))*((a b+b)-x))) x := by
    ext x
    dsimp only [joint]
    rw [arc_eq (by linarith : a b-b < a b+b)]
    by_cases hx : x ∈ Ioo (a b-b) (a b+b)
    · rw [indicator_of_mem hx, indicator_of_mem hx, arc]
      ring
    rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero, mul_zero]
  rw [he, integral_const_mul, integral_indicator measurableSet_Ioo, arcsine]
  ring

/-- Fubini gives the weak mixture formula for the explicit marginal. -/
theorem Data.marginal_mixture (D : Data a u k W)
    (ir : IntegrableOn (rate u W) (Ioi 0)) : Mixture (marginal a u W) a u W := by
  intro f
  have hi := D.joint_int ir
  have hf : Integrable (fun z : ℝ × ℝ => f z.2 * joint a u W z) plane :=
    hi.bdd_mul ((f.continuous.measurable.comp measurable_snd).aestronglyMeasurable)
      ⟨‖f‖, fun z => f.norm_coe_le_norm z.2⟩
  unfold marginal
  rw [integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ z, f z.2 * joint a u W z ∂plane := by
      apply integral_congr_ae
      have hb : ∀ᵐ z : ℝ × ℝ ∂plane, 0 < z.1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hb] with z hz
      rw [ENNReal.toReal_ofReal (D.joint_nonneg hz z.2), smul_eq_mul, mul_comm]
    _ = _ := by
      unfold plane at hf ⊢
      rw [integral_prod _ hf]
      apply setIntegral_congr_fun measurableSet_Ioi
      exact fun _ hb => joint_average hb f

/-- Identification of the explicit marginal from the analytic inputs alone. -/
theorem Data.reconstruct (D : Data a u k W) [IsProbabilityMeasure μ]
    (B : BoundaryData μ a u k W w h) : marginal a u W = μ := by
  have ir := (D.normalized B.mc B.m0 B.mLim).1
  haveI := D.finite_marginal ir
  exact D.identify B (D.marginal_mixture ir)

/-- In particular, the target integrates every bounded continuous test
function as the mixture of its normalized arcsine averages. -/
theorem Data.decomposition (D : Data a u k W) [IsProbabilityMeasure μ]
    (B : BoundaryData μ a u k W w h) : Mixture μ a u W := by
  rw [← D.reconstruct B]
  exact D.marginal_mixture (D.normalized B.mc B.m0 B.mLim).1

end Construction

end Puthoff.Sweep
