import Puthoff.Kepler

/-!
The variable X = 2 r has density X exp(-X) after changing clock by 1/r.
The letters a and b are the midpoint and half-width of the range of X.
This file integrates the comparison against a continuum of thresholds.
It allows two unrelated sample spaces and arbitrary mixing measures.
-/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace Puthoff.Compare

def put (a s : ℝ) : ℝ := max (s - a) 0

def kernel (a s : ℝ) : ℝ := (2 / s ^ 3) * put a s

/-- The reciprocal is a positive superposition of hinges. -/
theorem inverse {a : ℝ} (ha : 0 < a) :
    (∫ s in Ioi (0 : ℝ), kernel a s) = a⁻¹ := by
  let G := fun s : ℝ => a * s⁻¹ ^ 2 - 2 * s⁻¹
  let D := fun s : ℝ => (2 / s^3) * (s-a)
  have hd : ∀ s ∈ Ici a, HasDerivAt G (D s) s := by
    intro s hs
    have hn := (lt_of_lt_of_le ha (show a ≤ s from hs)).ne'
    have h := (hasDerivAt_id' s).fun_inv hn
    convert (((h.fun_pow 2).const_mul a).sub (h.const_mul 2)) using 1
    dsimp [D]
    field_simp
    ring
  have hp : ∀ s ∈ Ioi a, 0 ≤ D s := by
    intro s hs
    have h₁ : a < s := hs
    have h₂ : 0 < s := ha.trans h₁
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h₁.le)
  have hl : Tendsto G atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero (𝕜 := ℝ)
    simpa [G] using ((h.pow 2).const_mul a).sub (h.const_mul 2)
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl
  have eq : kernel a = (Ioi a).indicator D := by
    ext s
    by_cases h : s ∈ Ioi a
    · rw [indicator_of_mem h, kernel, put, max_eq_left (sub_nonneg.mpr (le_of_lt (show a < s from h)))]
    · have h' : s ≤ a := le_of_not_gt h
      rw [indicator_of_notMem h, kernel, put, max_eq_right (sub_nonpos.mpr h'), mul_zero]
  rw [eq, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi ha.le), hI]
  dsimp [G]
  field_simp
  ring

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a : Ω → ℝ} {a' : Ξ → ℝ}

structure Centers (μ : Measure Ω) (a : Ω → ℝ) : Prop where
  pos : ∀ᵐ ω ∂μ, 0 < a ω
  first : Integrable a μ
  reciprocal : Integrable (fun ω => (a ω)⁻¹) μ

def cost (μ : Measure Ω) (a : Ω → ℝ) := ∫ ω, (a ω)⁻¹ ∂μ
def moment (μ : Measure Ω) (a : Ω → ℝ) := 8 - 6 * cost μ a

theorem Centers.put_int (h : Centers μ a) (s : ℝ) :
    Integrable (fun ω => put (a ω) s) μ :=
  ((integrable_const s).sub h.first).sup (integrable_const 0)

def premium (μ : Measure Ω) (a : Ω → ℝ) (s : ℝ) :=
  ∫ ω, put (a ω) s ∂μ

theorem Centers.integrate (h : Centers μ a) :
    IntegrableOn (fun s => 2 / s ^ 3 * premium μ a s) (Ioi (0:ℝ)) ∧
    (∫ s in Ioi (0:ℝ), 2 / s ^ 3 * premium μ a s) = cost μ a := by
  let K := fun ω s => kernel (a ω) s
  have hK : Integrable (Function.uncurry K) (μ.prod (volume.restrict (Ioi (0:ℝ)))) := by
    have m : AEStronglyMeasurable (Function.uncurry K)
        (μ.prod (volume.restrict (Ioi (0:ℝ)))) := by
      have m1 : AEMeasurable (fun z : Ω × ℝ => a z.1)
          (μ.prod (volume.restrict (Ioi (0:ℝ)))) :=
        h.first.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have m2 : Measurable (@Prod.snd Ω ℝ) := measurable_snd
      exact ((aemeasurable_const.div (m2.aemeasurable.pow_const 3)).mul
        ((m2.aemeasurable.sub m1).sup aemeasurable_const)).aestronglyMeasurable
    refine (integrable_prod_iff m).mpr ⟨?_, h.reciprocal.congr ?_⟩
    · filter_upwards [h.pos] with ω ho
      by_contra hn
      have e := inverse ho
      change ¬Integrable (kernel (a ω)) (volume.restrict (Ioi 0)) at hn
      rw [integral_undef hn] at e
      exact (inv_pos.mpr ho).ne e
    · filter_upwards [h.pos] with ω ho
      rw [← inverse ho]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
      have hs' : 0 < s := hs
      exact (Real.norm_of_nonneg (mul_nonneg (by positivity : 0 ≤ 2 / s^3)
        (le_max_right (s-a ω) 0))).symm
  have eq : (fun s => 2 / s ^ 3 * premium μ a s) = (fun s => ∫ ω, K ω s ∂μ) := by
    ext s
    simp only [premium, K, kernel, integral_const_mul]
  rw [eq]
  refine ⟨hK.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hK]
  exact integral_congr_ae (h.pos.mono fun _ ho => inverse ho)

theorem compare (h : Centers μ a) (h' : Centers ν a')
    (le : ∀ s > 0, premium μ a s ≤ premium ν a' s) :
    cost μ a ≤ cost ν a' ∧ moment ν a' ≤ moment μ a := by
  obtain ⟨hi,he⟩ := h.integrate
  obtain ⟨hi',he'⟩ := h'.integrate
  have c : cost μ a ≤ cost ν a' := by
    rw [← he, ← he']
    apply integral_mono_ae hi hi'
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    exact mul_le_mul_of_nonneg_left (le s hs') (by positivity)
  exact ⟨c, by unfold moment; linarith⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Only the weighted energy integral is needed to read the physical moment. -/
theorem clock {r Z A : Ω → ℝ} (h : Kepler.Balances μ r Z A)
    (tilt : (∫ ω, A ω * (r ω)⁻¹ ∂μ) = 2 * cost ν a') :
    (∫ ω, (Z ω)^2 ∂μ) = moment ν a' := by
  rw [h.fourth, ← h.weighted, tilt, moment]
  ring

end Puthoff.Compare
