import MagneticTorus.Flow
import MagneticTorus.Probe

/-! Composition of the one-component and two-field arguments. -/

namespace MagneticTorus

open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] [ProperSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]

/-- After continuation of the scalar readings outside an enclosing sphere,
one fixed component for each of the two applied fields determines the exterior.
Curl-freeness is expressed as symmetry of the derivative of the difference. -/
theorem uniqueness_of_component {Ω Ω' : Set E} {F F' : Fin 2 → E → E}
    {a : Fin 2 → E} {q q' : Fin 2 → ℝ} {e : E} {R : ℝ}
    (h : ExteriorData μ Ω F a q) (h' : ExteriorData μ Ω' F' a q')
    (hli : LinearIndependent ℝ a) (he : ‖e‖ = 1)
    (hout : ∀ x, R < ‖x‖ → x ∈ Ω ∩ Ω')
    (hs : ∀ i x, R < ‖x‖ → ∀ u v,
      ⟪u,fderiv ℝ (F i - F' i) x v⟫ = ⟪fderiv ℝ (F i - F' i) x u,v⟫)
    (hm : ∀ i x, R < ‖x‖ → ⟪e,F i x⟫ = ⟪e,F' i x⟫) :
    Ω = Ω' := by
  apply two_field_uniqueness h h' hli
  intro i
  have hd : ∀ x, R < ‖x‖ → DifferentiableAt ℝ (F i - F' i) x := by
    intro x hx
    obtain ⟨hl,hr⟩ := hout x hx
    exact ((h.analytic i x hl).differentiableAt).sub ((h'.analytic i x hr).differentiableAt)
  have hc : ∀ x, R < ‖x‖ → ⟪e,(F i - F' i) x⟫ = 0 := by
    intro x hx
    rw [Pi.sub_apply, inner_sub_right, hm i x hx, sub_self]
  have hfar : Tendsto (F i - F' i) (Bornology.cobounded E) (𝓝 0) := by
    simpa only [sub_self] using (h.limit i).sub (h'.limit i)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)] with x hx
  exact sub_eq_zero.mp (one_component he hd (hs i) hc hfar x hx)

end MagneticTorus
