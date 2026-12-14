import StableBall.Comparison
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Exact perturbations of the harmonic representative. -/
open MeasureTheory
noncomputable section
namespace StableBall

variable {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]

def tilt (b c : ℝ) := b/2 + 2*c/3
def anisotropy (b c : ℝ) :=
  (2/3)*(((-2+2*c)/4)^2 + ((-2+3*b+2*c)/4)^2 + ((4-3*b-4*c)/4)^2)

/-- A cotangent plane has been identified isometrically with ℂ. M is evaluation,
P is the harmonic part of the cubic, and R is the reflected orthogonal part. -/
structure Forms (U X : Type*) where
  M : U → X → ℂ
  t : U → X → ℝ
  P : U → X → ℂ
  R : U → X → ℂ
  exactForms : Submodule ℝ (X → ℂ)

namespace Forms
variable (L : Forms U X)

def Y (u : U) (x : X) := (2 - 3 * (L.t u x : ℂ)) * L.M u x
def v (u : U) (x : X) := L.Y u x - L.P u x
def Q (u : U) (x : X) := -(7/50 : ℂ) * L.R u x
def moved (u : U) (x : X) := L.M u x - (7/50 : ℂ) * L.P u x
def corrected (u : U) (x : X) :=
  ((1 - 2*(7/50)) + 3*(7/50)*(L.t u x : ℂ)) * L.M u x + L.Q u x

def kernel (j h : U → ℝ) (u : U) (x : X) :=
  weight (j u) (h u) * ‖L.corrected u x‖
def localEnergy (ν : Measure U) (x : X) := ∫ u, ‖L.Q u x‖^2 ∂ν
def meanCost (ν : Measure U) (j h : U → ℝ) (x : X) := ∫ u, L.kernel j h u x ∂ν

omit [MeasurableSpace U] [MeasurableSpace X] in
theorem correction (u : U) (x : X) :
    L.moved u x + ((-(7/50:ℝ)) • (L.v u + L.R u)) x = L.corrected u x := by
  simp only [moved, Pi.smul_apply, Pi.add_apply, Complex.real_smul, v, Y, corrected, Q]
  push_cast
  ring
end Forms

variable {ν : Measure U} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {L : Forms U X} {ρ : X → ℝ} {d j h : U → ℝ} {b c : ℝ}

/-- The two Hodge inputs are exactness of v + R and preservation of its original
remainder's L² norm. Neither asks for a length saving. -/
structure HodgeData (ν : Measure U) (μ : Measure X) (L : Forms U X)
    (ρ : X → ℝ) (d : U → ℝ) (b c : ℝ) : Prop where
  exact_sum : ∀ u, L.v u + L.R u ∈ L.exactForms
  coarea : ∀ u, ∀ ψ ∈ L.exactForms, d u ≤ ∫ x, ‖L.moved u x + ψ x‖ * ρ x ∂μ
  orthogonal : ∀ u, (∫ x, ‖L.v u x‖^2 ∂μ) + (∫ x, ‖L.P u x‖^2 ∂μ) =
      ∫ x, ‖L.Y u x‖^2 ∂μ
  reflection : ∀ u, (∫ x, ‖L.R u x‖^2 ∂μ) = ∫ x, ‖L.v u x‖^2 ∂μ
  y_moment : (∫ u, ∫ x, ‖L.Y u x‖^2 ∂μ ∂ν) = 1/2
  p_moment : (∫ u, ∫ x, ‖L.P u x‖^2 ∂μ ∂ν) = anisotropy b c / 2
  y_int : Integrable (fun u => ∫ x, ‖L.Y u x‖^2 ∂μ) ν
  p_int : Integrable (fun u => ∫ x, ‖L.P u x‖^2 ∂μ) ν
  q_int : Integrable (Function.uncurry (fun u x => ‖L.Q u x‖^2)) (ν.prod μ)

structure Regularity (ν : Measure U) (μ : Measure X) (L : Forms U X)
    (ρ : X → ℝ) (j h : U → ℝ) : Prop where
  area : (∫ x, (ρ x)^2 ∂μ) = 1
  joint : Integrable (Function.uncurry (fun u x => L.kernel j h u x * ρ x)) (ν.prod μ)
  dens_int : Integrable (fun x => (ρ x)^2) μ
  mean_int : Integrable (fun x => (L.meanCost ν j h x)^2) μ

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem HodgeData.toSurface (D : HodgeData ν μ L ρ d b c)
    (I : Regularity ν μ L ρ j h) (hj : ∀ u, 0 < j u) (hh : ∀ u, 0 < h u) :
    SurfaceData ν μ d j h ρ (L.meanCost ν j h) (L.kernel j h) := by
  refine ⟨I.area, ?_, fun _ => rfl, I.joint, I.dens_int, I.mean_int⟩
  intro u
  have e := D.coarea u _ (L.exactForms.smul_mem (-(7/50:ℝ)) (D.exact_sum u))
  simp_rw [L.correction] at e
  have hw : 0 ≤ weight (j u) (h u) := div_nonneg (hj u).le (pow_nonneg (hh u).le _)
  simp_rw [Forms.kernel, mul_assoc, integral_const_mul]
  exact mul_le_mul_of_nonneg_left e hw

theorem HodgeData.energy (D : HodgeData ν μ L ρ d b c) :
    (∫ x, L.localEnergy ν x ∂μ) = (7/50)^2 * (1-anisotropy b c) / 2 := by
  have ev (u : U) : (∫ x, ‖L.Q u x‖^2 ∂μ) = (7/50)^2 *
      ((∫ x, ‖L.Y u x‖^2 ∂μ) - (∫ x, ‖L.P u x‖^2 ∂μ)) := by
    have h : ‖-(7/50 : ℂ)‖ = 7/50 := by norm_num [norm_div]
    simp_rw [Forms.Q, norm_mul, h, mul_pow, integral_const_mul, D.reflection]
    rw [eq_sub_of_add_eq (D.orthogonal u)]
  unfold Forms.localEnergy
  rw [← integral_integral_swap D.q_int]
  simp_rw [ev]
  rw [integral_const_mul, integral_sub D.y_int D.p_int, D.y_moment, D.p_moment]
  ring

theorem HodgeData.anisotropy_le (D : HodgeData ν μ L ρ d b c) :
    anisotropy b c ≤ 1 := by
  have e : 0 ≤ ∫ x, L.localEnergy ν x ∂μ :=
    integral_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _))
  rw [D.energy] at e
  linarith

/-- The polar coordinate of the canonical map in a principal frame. -/
structure Pole (μ : Measure X) (b c : ℝ) where
  height : X → ℝ
  unit : ∀ x, (height x)^2 ≤ 1
  top : (∫ x, (height x)^2 ∂μ) = 1 - tilt b c
  int : Integrable (fun x => (height x)^2) μ
  off_axis : 0 < μ {x | (height x)^2 < 1}

def Pole.sinSq (P : Pole μ b c) (x : X) := 1 - (P.height x)^2

theorem Pole.mean (P : Pole μ b c) : (∫ x, P.sinSq x ∂μ) = tilt b c := by
  unfold sinSq
  rw [integral_sub (integrable_const _) P.int, P.top]
  simp

theorem Pole.pos (P : Pole μ b c) : 0 < tilt b c := by
  rw [← P.mean]
  apply (integral_pos_iff_support_of_nonneg (f := P.sinSq) (fun x => sub_nonneg.mpr (P.unit x))
      ((integrable_const 1).sub P.int)).mpr
  exact P.off_axis.trans_le (measure_mono (fun x hx => (sub_pos.mpr hx).ne'))

end StableBall
