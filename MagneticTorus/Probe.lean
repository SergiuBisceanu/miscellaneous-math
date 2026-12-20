import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! Exterior recovery after applying the scalar maximum principle. -/

namespace MagneticTorus

open Filter Set Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At each exterior point, choose the outward one of the two rays parallel
to the probe. A field of zero derivative along that ray is constant on it. -/
theorem ray_zero {D : E → E} {e : E} (he : ‖e‖ = 1) {R : ℝ}
    (hd : ∀ x, R < ‖x‖ → DifferentiableAt ℝ D x)
    (hz : ∀ x, R < ‖x‖ → fderiv ℝ D x e = 0)
    (hfar : Tendsto D (Bornology.cobounded E) (𝓝 0)) {x : E} (hx : R < ‖x‖) :
    D x = 0 := by
  obtain ⟨v,hv,hp,hdv⟩ : ∃ v : E, ‖v‖ = 1 ∧ 0 ≤ ⟪x,v⟫ ∧
      ∀ y, R < ‖y‖ → fderiv ℝ D y v = 0 := by
    rcases le_total 0 ⟪x,e⟫ with h|h
    · exact ⟨e,he,h,hz⟩
    · exact ⟨-e, by simpa using he, by simpa using h,
        fun y hy ↦ by rw [map_neg, hz y hy, neg_zero]⟩
  let r := fun t : ℝ ↦ x + t • v
  have grow (t : ℝ) (ht : 0 ≤ t) : ‖x‖ ≤ ‖r t‖ ∧ t ≤ ‖r t‖ := by
    have hh : ‖r t‖^2 = ‖x‖^2 + 2 * (t * ⟪x,v⟫) + t^2 := by
      simp only [r, norm_add_sq_real, real_inner_smul_right, norm_smul, hv,
        Real.norm_eq_abs, abs_of_nonneg ht, mul_one]
    constructor <;> nlinarith [mul_nonneg ht hp, norm_nonneg (r t)]
  have hr : Tendsto r atTop (Bornology.cobounded E) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    exact tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono
      fun t ht ↦ (grow t ht).2) tendsto_id
  have hdr (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivAt (D ∘ r) 0 t := by
    have hray : HasDerivAt r v t := by
      simpa only [one_smul, id_eq] using (((hasDerivAt_id' t).smul_const v).const_add x)
    have h := hx.trans_le (grow t ht).1
    exact ((hd _ h).hasFDerivAt.comp_hasDerivAt t hray).congr_deriv (hdv _ h)
  have heq : D ∘ r =ᶠ[atTop] fun _ ↦ D x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun y hy ↦ (hdr y hy).differentiableAt)
      (C := 0) (fun y hy ↦ by rw [(hdr y hy).deriv, norm_zero])
      (convex_Ici (0 : ℝ)) (left_mem_Ici) ht
    rw [zero_mul] at h
    simpa [r] using sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  exact (tendsto_nhds_unique_of_eventuallyEq (hfar.comp hr) tendsto_const_nhds heq).symm

/-- Symmetry of the derivative is the curl-free hypothesis in Cartesian
coordinates. The measured component is assumed zero throughout the exterior
of the observation sphere after scalar continuation. -/
theorem one_component {D : E → E} {e : E} (he : ‖e‖ = 1) {R : ℝ}
    (hd : ∀ x, R < ‖x‖ → DifferentiableAt ℝ D x)
    (hs : ∀ x, R < ‖x‖ → ∀ u v, ⟪u,fderiv ℝ D x v⟫ = ⟪fderiv ℝ D x u,v⟫)
    (hm : ∀ x, R < ‖x‖ → ⟪e,D x⟫ = 0)
    (hfar : Tendsto D (Bornology.cobounded E) (𝓝 0)) :
    ∀ x, R < ‖x‖ → D x = 0 := by
  intro x hx
  refine ray_zero he hd ?_ hfar hx
  intro y hy
  have hz : (innerSL ℝ e) ∘ D =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
    ((isOpen_lt continuous_const continuous_norm).eventually_mem hy).mono fun z h ↦ hm z h
  have eq := (((innerSL ℝ e).hasFDerivAt).comp y (hd y hy).hasFDerivAt).unique
    ((hasFDerivAt_const (0 : ℝ) y (𝕜 := ℝ)).congr_of_eventuallyEq hz)
  have h : ⟪e,fderiv ℝ D y (fderiv ℝ D y e)⟫ = 0 :=
    DFunLike.congr_fun eq (fderiv ℝ D y e)
  rw [hs y hy, real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

end MagneticTorus
