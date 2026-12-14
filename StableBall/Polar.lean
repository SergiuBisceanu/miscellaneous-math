import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section
namespace StableBall

/-- Spherical probability in real dimension four. -/
def directions (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure (sphere (0 : E) 1) :=
  ENNReal.ofReal (1 / (2 * Real.pi ^ 2)) • (volume : Measure E).toSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem directions_prob (dim : Module.finrank ℝ E = 4) :
    IsProbabilityMeasure (directions E) := by
  constructor
  rw [directions, Measure.smul_apply, smul_eq_mul, Measure.toSphere_apply_univ,
    InnerProductSpace.volume_ball_of_dim_even (k := 2) dim, dim]
  norm_num [Nat.factorial]
  rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  convert ENNReal.ofReal_one
  have := Real.pi_pos
  field_simp
  ring

/-- Change variables only on the part mapping into the open unit ball.
No surjectivity or boundary regularity of the new ball is required. -/
structure Chart (A : ℝ) (N : E → ℝ) (d J : sphere (0:E) 1 → ℝ) where
  q : E → E
  D : E → E →L[ℝ] E
  area : 0 < A
  finite : volume {z | N z ≤ 1} ≠ ⊤
  meas : MeasurableSet {z | z ≠ 0 ∧ N (q z) < 1}
  deriv : ∀ z ≠ 0, HasFDerivAt q (D z) z
  inj : InjOn q {z | z ≠ 0}
  pos : ∀ u, 0 < d u
  cost : ∀ (u : sphere (0:E) 1) (r : ℝ), 0 < r →
    N (q (r • u.val)) = r * (Real.sqrt A * d u)
  jac : ∀ (u : sphere (0:E) 1) (r : ℝ), 0 < r → |(D (r • u.val)).det| = J u

variable {A : ℝ} {N : E → ℝ} {d J : sphere (0:E) 1 → ℝ}

omit [Nontrivial E] in
private theorem ray (C : Chart A N d J) (u : sphere (0:E) 1) :
    (∫ r : Ioi (0 : ℝ), ({z | z ≠ 0 ∧ N (C.q z) < 1} : Set E).indicator
       (fun z => |(C.D z).det|) (r.val • u.val) ∂Measure.volumeIoiPow 3)
    = (1/(4*A^2)) * (J u / d u^4) := by
  have ha := C.area
  have hd := C.pos u
  let R : Ioi (0 : ℝ) := ⟨1 / (Real.sqrt A * d u), mem_Ioi.mpr (div_pos one_pos (mul_pos (Real.sqrt_pos.mpr ha) hd))⟩
  have e : (fun r : Ioi (0 : ℝ) => ({z | z ≠ 0 ∧ N (C.q z) < 1} : Set E).indicator
      (fun z => |(C.D z).det|) (r.val • u.val)) = (Iio R).indicator (fun _ => J u) := by
    funext r
    have hr : 0 < r.val := r.2
    have hne := smul_ne_zero hr.ne' (ne_of_mem_sphere u.2 one_ne_zero)
    have hiff : r ∈ Iio R ↔ r.val * (Real.sqrt A * d u) < 1 :=
      lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr ha) hd)
    have hh : r.val • u.val ∈ {z | z ≠ 0 ∧ N (C.q z) < 1} ↔ r ∈ Iio R := by
      rw [mem_setOf_eq, hiff, C.cost u _ hr, and_iff_right hne]
    by_cases hr' : r ∈ Iio R
    · rw [indicator_of_mem (hh.mpr hr'), indicator_of_mem hr', C.jac u _ hr]
    · rw [indicator_of_notMem (mt hh.mp hr'), indicator_of_notMem hr']
  rw [e, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, measureReal_def,
      Measure.volumeIoiPow_apply_Iio, ENNReal.toReal_ofReal (by have hR : 0 < R.val := R.2; positivity)]
  dsimp [R]
  norm_num
  rw [mul_pow, inv_pow, inv_pow, show Real.sqrt A ^ 4 = A ^ 2 by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt ha.le]]
  ring

/-- Four-dimensional polar integration with an injective change of variables. -/
theorem polar (dim : Module.finrank ℝ E = 4) (C : Chart A N d J) :
    Real.pi^2 / 2 * (∫ u, J u / d u^4 ∂directions E)
      ≤ A^2 * volume.real {z | N z ≤ 1} := by
  let S := {z | z ≠ 0 ∧ N (C.q z) < 1}
  let f : E → ℝ := S.indicator fun z => |(C.D z).det|
  have sub : C.q '' S ⊆ {z | N z ≤ 1} := by
    rintro _ ⟨z,hz,rfl⟩
    exact hz.2.le
  have der : ∀ z ∈ S, HasFDerivWithinAt C.q (C.D z) S z :=
    fun z hz => (C.deriv z hz.1).hasFDerivWithinAt
  have inj : InjOn C.q S := C.inj.mono fun _ hz => hz.1
  have hi : IntegrableOn (fun _ => (1:ℝ)) (C.q '' S) volume :=
    integrableOn_const (ne_top_of_le_ne_top C.finite (measure_mono sub))
  have hf : Integrable f volume := by
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume C.meas der inj] at hi
    exact (integrable_indicator_iff C.meas).mpr (by simpa only [smul_eq_mul, mul_one] using hi)
  have he : volume.real (C.q '' S) = ∫ z, f z := by
    have e := integral_image_eq_integral_abs_det_fderiv_smul volume C.meas der inj (fun _ => (1:ℝ))
    rw [show f = _ from rfl, integral_indicator C.meas]
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using e
  have mp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  rw [dim, show (4:ℕ)-1=3 by decide] at mp
  let e := homeomorphUnitSphereProd E
  let g : sphere (0:E) 1 × Ioi (0:ℝ) → ℝ := fun z => f (e.symm z).val
  have hcomp : g ∘ e = f ∘ (Subtype.val : ({0}ᶜ : Set E) → E) := by
    funext z
    simp [g]
  have hg : Integrable g ((volume : Measure E).toSphere.prod (.volumeIoiPow 3)) := by
    rw [← mp.integrable_comp_emb (Homeomorph.measurableEmbedding _), hcomp,
      ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hf.integrableOn
  have eval : (∫ z, f z) =
      1/(4*A^2) * (∫ u, J u / d u^4 ∂(volume : Measure E).toSphere) := by
    calc
      _ = ∫ z : ({0}ᶜ : Set E), f z.val ∂(volume.comap Subtype.val) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
      _ = ∫ z, g z ∂(volume : Measure E).toSphere.prod (.volumeIoiPow 3) := by
        rw [← mp.integral_comp (Homeomorph.measurableEmbedding _) g]
        exact integral_congr_ae (Filter.Eventually.of_forall (congrFun hcomp.symm))
      _ = _ := by
        rw [integral_prod g hg, ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall (ray C))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (measureReal_mono sub C.finite) (sq_nonneg A))
  rw [he, eval, directions, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have := C.area
  have := Real.pi_pos
  apply le_of_eq
  field_simp
  ring

end StableBall
