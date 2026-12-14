import StableBall.Frame
import StableBall.Integration
import StableBall.Polar
import StableBall.Model

/-! # The stable-ball comparison in dimension four

This file states all the remaining geometric and spectral hypotheses explicitly.
The target measure is four-dimensional Lebesgue measure. -/
noncomputable section
namespace StableBall
open MeasureTheory Metric

variable {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    {ν : Measure U} {μ : Measure X} {d : U → ℝ} {b c : ℝ}

/-- The analytic inputs for one surface after choosing the principal frame.
The variables b and c parametrize the ordered covariance eigenvalues. -/
structure Surface (ν : Measure U) (μ : Measure X) (d : U → ℝ) (b c : ℝ) where
  frame : Frame ν b c
  pole : Pole μ b c
  forms : Forms U X
  ρ : X → ℝ
  split : Splitting ν μ forms b c
  regular : Regularity ν μ forms ρ frame.j frame.h
  base : X → ℝ
  phase : ∀ x, PhaseData (base x) (forms.meanCost ν frame.j frame.h x)
      (pole.sinSq x) (forms.localEnergy ν x)

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    [TopologicalSpace U] [CompactSpace U] [BorelSpace U]

/-- Comparison on the sphere from coarea and the two angular calculations. -/
theorem directional_bound (S : Surface ν μ d b c)
    (hd : ∀ u, 0 < d u) (cd : Continuous d) (cJ : Continuous S.frame.J)
    (cy : Continuous S.frame.y)
    (coarea : ∀ u, ∀ ψ ∈ S.forms.exactForms,
      d u ≤ ∫ x, ‖S.forms.moved u x + ψ x‖ * S.ρ x ∂μ)
    (moments : JacMomentBounds jacMeridianMoments) :
    4/3 + 0.00015 * tilt b c + 0.00029 * (1-anisotropy b c) ≤
       ∫ u, S.frame.J u / d u ^ 4 ∂ν := by
  have H := S.split.hodge coarea
  have cj : Continuous S.frame.j := by
    unfold Frame.j jacAxialJ jacRadius
    fun_prop
  have ch : Continuous S.frame.h := by
    unfold Frame.h jacAxialH jacRadius
    fun_prop
  have A : Angular ν d S.frame.J S.frame.j S.frame.h :=
    angular_of_continuous hd (fun u => jacAxialJ_pos _) (fun u => jacAxialH_pos _)
      S.frame.ratio cd cJ cj ch
  exact volume_gap A (H.toSurface S.regular A.jpos A.hpos) S.frame.normalization
    (S.frame.integrated_gain moments) (integrated_phase H S.regular S.pole S.base S.phase)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {A : ℝ} {N : E → ℝ} {D : sphere (0:E) 1 → ℝ}

/-- The comparison is strict whenever the canonical measure gives positive mass
to points off the polar axis. -/
theorem sharp_bound (dim : Module.finrank ℝ E = 4) (S : Surface (directions E) μ D b c)
    (C : Chart A N D S.frame.J) (cd : Continuous D) (cJ : Continuous S.frame.J)
    (cy : Continuous S.frame.y)
    (coarea : ∀ u, ∀ ψ ∈ S.forms.exactForms,
      D u ≤ ∫ x, ‖S.forms.moved u x + ψ x‖ * S.ρ x ∂μ)
    (moments : JacMomentBounds jacMeridianMoments) :
    2 * Real.pi ^ 2 / 3 < A^2 * volume.real {z | N z ≤ 1} := by
  letI := directions_prob dim
  have V := directional_bound S C.pos cd cJ cy coarea moments
  have m := (S.split.hodge coarea).anisotropy_le
  have strict : (4/3:ℝ) < ∫ u, S.frame.J u / D u ^ 4 ∂directions E := by
    linarith only [V, S.pole.pos, m]
  refine lt_of_lt_of_le ?_ (polar dim C)
  convert mul_lt_mul_of_pos_left strict (show 0 < Real.pi^2/2 by positivity) using 1
  ring

end StableBall
