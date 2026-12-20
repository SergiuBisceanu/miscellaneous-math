import Pseudo.WeightBasic

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Pseudo

private def wgt_dK (t r : ℝ) : ℝ :=
  (cos t * (1 - 2 * r * cos t + r ^ 2) - sin t * (-(2 * r * -sin t))) /
    (1 - 2 * r * cos t + r ^ 2) ^ 2

private lemma wgt_Kder {t : ℝ} (ht : t ∈ Ioo 0 π) (r : ℝ) :
    HasDerivAt (K r) (wgt_dK t r) t := by
  have hd := (((hasDerivAt_cos t).const_mul (2 * r)).const_sub 1).add_const (r ^ 2)
  exact (hasDerivAt_sin t).div hd (wgt_denom ht r).ne'

variable (w : ℝ → ℝ)

private def wgt_F (t r : ℝ) := w r * K r t
private def wgt_D (t r : ℝ) := w r * wgt_dK t r
private def wgt_dS (t : ℝ) := ∫ r in Ioo (0 : ℝ) 1, wgt_D w t r

variable {w}

private lemma wgt_Dmeas (a : Admissible w) (t : ℝ) : Measurable (wgt_D w t) := by
  unfold wgt_D wgt_dK
  exact a.meas.mul (by fun_prop)

private lemma wgt_dominated (a : Admissible w) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    ∃ ε C : ℝ, 0 < ε ∧ Metric.ball t ε ⊆ Ioo 0 π ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Metric.ball t ε, ‖wgt_D w x r‖ ≤ C := by
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_Ioo.mem_nhds ht)
  let A := Metric.closedBall t ε ×ˢ Icc (0 : ℝ) 1
  have hc : ContinuousOn (fun p : ℝ × ℝ => wgt_dK p.1 p.2) A := by
    unfold wgt_dK
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun p hp => pow_ne_zero _ (wgt_denom (hb hp.1) p.2).ne'
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t ε).prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨ε, C, hε, Metric.ball_subset_closedBall.trans hb, ?_⟩
  intro r hr x hx
  have hw := a.bounds hr
  unfold wgt_D
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw.2).trans
    (hC (x, r) ⟨Metric.ball_subset_closedBall hx, Ioo_subset_Icc_self hr⟩)

private lemma wgt_Sder (a : Admissible w) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    HasDerivAt (S w) (wgt_dS w t) t := by
  obtain ⟨ε, C, hε, hb, hC⟩ := wgt_dominated a ht
  have hci : IntegrableOn (fun _ : ℝ => C) (Ioo 0 1) := integrableOn_const (by simp)
  have hm : ∀ᶠ x in 𝓝 t,
      AEStronglyMeasurable (wgt_F w x) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact (a.wgt_Sint hx).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := wgt_F w) (F' := wgt_D w) hε hm (a.wgt_Sint ht)
    (wgt_Dmeas a t).aestronglyMeasurable ?_ hci ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hC r hr
  · exact Eventually.of_forall fun r x hx => (wgt_Kder (hb hx) r).const_mul (w r)

private lemma wgt_dScont (a : Admissible w) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    ContinuousAt (wgt_dS w) t := by
  obtain ⟨ε, C, hε, _, hC⟩ := wgt_dominated a ht
  have hci : IntegrableOn (fun _ : ℝ => C) (Ioo 0 1) := integrableOn_const (by simp)
  refine continuousAt_of_dominated (F := wgt_D w)
    (Eventually.of_forall fun x => (wgt_Dmeas a x).aestronglyMeasurable) ?_ hci ?_
  · filter_upwards [Metric.ball_mem_nhds t hε] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hC r hr x hx
  · apply Eventually.of_forall
    intro r
    unfold wgt_D wgt_dK
    apply continuousAt_const.mul
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ (wgt_denom ht r).ne')

theorem Admissible.S_smooth (a : Admissible w) : ContDiffOn ℝ 1 (S w) (Ioo 0 π) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add _).symm,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo, contDiffOn_zero]
  refine ⟨fun _ ht => (wgt_Sder a ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hd : ContinuousOn (wgt_dS w) (Ioo 0 π) := fun _ ht => (wgt_dScont a ht).continuousWithinAt
  exact hd.congr (fun _ ht => (wgt_Sder a ht).deriv)

end Pseudo
