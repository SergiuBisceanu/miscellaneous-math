import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # The four-dimensional two-torus model

Lebesgue volume on `ℂ × ℂ` is the product of the usual plane measures. Slicing
by the first complex coordinate gives planar disks; the remaining radial
integral computes the volume at every nonnegative radius.
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace StableBall

/-- The sublevel set for the sum of the two Euclidean displacements. -/
def sumBall (r : ℝ) : Set (ℂ × ℂ) := {z | ‖z.1‖ + ‖z.2‖ ≤ r}

/-- The stable unit ball of the two equal-area flat tori in Hodge coordinates. -/
def modelBall : Set (ℂ × ℂ) := sumBall (Real.sqrt 2)

theorem measurableSet_sumBall (r : ℝ) : MeasurableSet (sumBall r) :=
  (isClosed_le (continuous_fst.norm.add continuous_snd.norm) continuous_const).measurableSet

private theorem slice_sumBall (r : ℝ) (x : ℂ) :
    Prod.mk x ⁻¹' sumBall r = Metric.closedBall 0 (r - ‖x‖) := by
  ext y
  change ‖x‖ + ‖y‖ ≤ r ↔ dist y 0 ≤ r - ‖x‖
  rw [dist_zero_right]
  constructor <;> intro h <;> linarith

/-- Fubini followed by the planar disk-area formula. Radii can be negative,
so the positive part is essential outside the projection of the set. -/
private theorem disk_slicing {s : Set (ℂ × ℂ)} (hs : MeasurableSet s) (radius : ℂ → ℝ)
    (hf : ∀ x, Prod.mk x ⁻¹' s = Metric.closedBall 0 (radius x)) :
    (volume s).toReal = ∫ x : ℂ, max (radius x) 0 ^ 2 * Real.pi := by
  rw [Measure.volume_eq_prod ℂ ℂ, Measure.prod_apply hs, ← integral_toReal
    (measurable_measure_prodMk_left hs).aemeasurable]
  · apply integral_congr_ae
    filter_upwards with x
    rw [hf, Complex.volume_closedBall]
    simp [ENNReal.toReal_ofReal']
  · filter_upwards with x
    rw [hf, Complex.volume_closedBall]
    finiteness

private theorem radial_integral (r : ℝ) (hr : 0 ≤ r) :
    (∫ t in Ioi (0 : ℝ), t * (max (r - t) 0 ^ 2 * Real.pi)) = Real.pi * r ^ 4 / 12 := by
  calc
    _ = ∫ t in Ioc (0 : ℝ) r, t * (max (r - t) 0 ^ 2 * Real.pi) := by
      apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
      · exact fun _ hx => hx.1
      · intro t ht
        have hrt : r ≤ t := le_of_lt (lt_of_not_ge (fun h => ht.2 ⟨ht.1, h⟩))
        simp [max_eq_right (sub_nonpos.mpr hrt)]
    _ = ∫ t in (0 : ℝ)..r, t * ((r - t) ^ 2 * Real.pi) := by
      rw [intervalIntegral.integral_of_le hr]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      simp only [max_eq_left (sub_nonneg.mpr ht.2)]
    _ = (r ^ 2 * r ^ 2 / 2 - 2 * r * r ^ 3 / 3 + r ^ 4 / 4) * Real.pi -
          (r ^ 2 * 0 ^ 2 / 2 - 2 * r * 0 ^ 3 / 3 + 0 ^ 4 / 4) * Real.pi := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => (r ^ 2 * t ^ 2 / 2 - 2 * r * t ^ 3 / 3 + t ^ 4 / 4) * Real.pi)
      · intro t _
        convert (((((hasDerivAt_id t).pow 2).const_mul (r ^ 2)).div_const 2).sub
          ((((hasDerivAt_id t).pow 3).const_mul (2 * r)).div_const 3) |>.add
          (((hasDerivAt_id t).pow 4).div_const 4) |>.mul_const Real.pi) using 1
        simp
        ring
      · apply Continuous.intervalIntegrable
        fun_prop
    _ = _ := by ring

/-- Four-volume of the sum-norm ball at arbitrary nonnegative radius. -/
theorem sumBall_volume (r : ℝ) (hr : 0 ≤ r) :
    (volume (sumBall r)).toReal = Real.pi ^ 2 * r ^ 4 / 6 := by
  rw [disk_slicing (measurableSet_sumBall r) (fun x => r - ‖x‖) (slice_sumBall r)]
  rw [integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun t : ℝ => max (r - t) 0 ^ 2 * Real.pi)]
  simp [Complex.finrank_real_complex, measureReal_def, smul_eq_mul, radial_integral r hr]
  ring

/-- The sharp comparison model has lattice-normalized four-volume `2π²/3`. -/
theorem modelBall_volume : (volume modelBall).toReal = 2 * Real.pi ^ 2 / 3 := by
  rw [modelBall, sumBall_volume _ (Real.sqrt_nonneg _), show (Real.sqrt 2) ^ 4 = 4 by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num]
  ring

theorem sumBall_volume_ne_top (r : ℝ) : volume (sumBall r) ≠ ⊤ := by
  have h : sumBall r ⊆ Metric.closedBall (0 : ℂ × ℂ) r := by
    intro x hx
    change ‖x.1‖ + ‖x.2‖ ≤ r at hx
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    constructor <;> linarith [norm_nonneg x.1, norm_nonneg x.2]
  exact ne_top_of_le_ne_top (isCompact_closedBall (0 : ℂ × ℂ) r).measure_lt_top.ne
    (measure_mono h)

/-- The measure itself (and not merely its `toReal` projection) has this value. -/
theorem modelBall_measure : volume modelBall = ENNReal.ofReal (2 * Real.pi ^ 2 / 3) := by
  rw [← modelBall_volume]
  exact (ENNReal.ofReal_toReal (sumBall_volume_ne_top (Real.sqrt 2))).symm

/-- Stable unit ball when the two flat tori have areas `a` and `b`, after
rescaling their Euclidean coordinates to give each period lattice covolume one. -/
def torusPairBall (a b : ℝ) : Set (ℂ × ℂ) :=
  {z | Real.sqrt a * ‖z.1‖ + Real.sqrt b * ‖z.2‖ ≤ 1}

/-- The volume formula records the contribution of each torus area separately. -/
theorem torusPairBall_volume {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (volume (torusPairBall a b)).toReal = Real.pi ^ 2 / (6 * a * b) := by
  have hA := Real.sqrt_pos.2 ha
  have hB := Real.sqrt_pos.2 hb
  have hm : MeasurableSet (torusPairBall a b) :=
    (isClosed_le ((continuous_const.mul continuous_fst.norm).add
      (continuous_const.mul continuous_snd.norm)) continuous_const).measurableSet
  have hs (x : ℂ) : Prod.mk x ⁻¹' torusPairBall a b =
      Metric.closedBall 0 ((1 - Real.sqrt a * ‖x‖) / Real.sqrt b) := by
    ext y
    change Real.sqrt a * ‖x‖ + Real.sqrt b * ‖y‖ ≤ 1 ↔
      dist y 0 ≤ (1 - Real.sqrt a * ‖x‖) / Real.sqrt b
    rw [dist_zero_right, le_div_iff₀ hB]
    constructor <;> intro h <;> linarith
  have hr (x : ℂ) : max ((1 - Real.sqrt a * ‖x‖) / Real.sqrt b) 0 ^ 2 * Real.pi =
      (Real.sqrt a / Real.sqrt b) ^ 2 * (max (1 / Real.sqrt a - ‖x‖) 0 ^ 2 * Real.pi) := by
    have he : (1 - Real.sqrt a * ‖x‖) / Real.sqrt b =
        (Real.sqrt a / Real.sqrt b) * (1 / Real.sqrt a - ‖x‖) := by
      field_simp
    rw [he]
    by_cases hx : 0 ≤ 1 / Real.sqrt a - ‖x‖
    · rw [max_eq_left hx, max_eq_left (mul_nonneg (div_nonneg hA.le hB.le) hx)]
      ring
    · have hnx := le_of_lt (lt_of_not_ge hx)
      rw [max_eq_right hnx, max_eq_right (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg hA.le hB.le) hnx)]
      ring
  rw [disk_slicing hm _ hs, integral_congr_ae (Filter.Eventually.of_forall hr), integral_const_mul,
    ← disk_slicing (measurableSet_sumBall (1 / Real.sqrt a)) _ (slice_sumBall (1 / Real.sqrt a)),
    sumBall_volume _ (by positivity)]
  calc
    _ = Real.pi ^ 2 / (6 * Real.sqrt a ^ 2 * Real.sqrt b ^ 2) := by field_simp
    _ = _ := by rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

/-- Among wedge models of the same total area, the two handles must have equal
area for the normalized model four-volume to take its least value. -/
theorem torusPair_normalized_volume {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * Real.pi ^ 2 / 3 ≤ (a + b) ^ 2 * (volume (torusPairBall a b)).toReal := by
  rw [torusPairBall_volume ha hb]
  have hs : 0 ≤ Real.pi ^ 2 * (a - b) ^ 2 := by positivity
  field_simp
  nlinarith

theorem torusPair_normalized_volume_eq_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) ^ 2 * (volume (torusPairBall a b)).toReal = 2 * Real.pi ^ 2 / 3 ↔ a = b := by
  rw [torusPairBall_volume ha hb]
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · intro h
    field_simp at h
    have hzero : (a - b) ^ 2 = 0 := by nlinarith only [h]
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hzero)
  · rintro rfl
    field_simp
    ring

/-- Comparison of the two squared speeds in polar coordinates.  If a collar
has the larger angular coefficient, collapsing the central circle to a
point cannot increase length along any smooth arc. -/
theorem collar_speed_sq {r R : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) (u v : ℝ) :
    u^2 + (r*v)^2 ≤ u^2 + (R*v)^2 := by
  rw [mul_pow, mul_pow]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hR 2)
    (sq_nonneg v)) _

/-- A nonexpanding pinching map gives a finite bound at every neck width.
The area excess and the squared imbalance are the two errors. Constructing
the metric, controlling its area and obtaining the comparison on homology
are geometric inputs. -/
theorem collar_defect {N : ℂ × ℂ → ℝ} {A t : ℝ}
    (ht : |t| ≤ 1/4) (ha : 1 ≤ A) (hb : A ≤ 2)
    (hcomp : ∀ z, Real.sqrt (1/2+t) * ‖z.1‖ + Real.sqrt (1/2-t) * ‖z.2‖ ≤ N z) :
    A^2 * (volume {z | N z ≤ 1}).toReal / (Real.pi^2/2) - 4/3 ≤
      4/3 * ((A-1)*(A+1) + 4*t^2) / (1-4*t^2) ∧
    4/3 * ((A-1)*(A+1) + 4*t^2) / (1-4*t^2) ≤ 8*((A-1) + t^2) := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have hp : 0 < 1/2+t := by linarith
  have hm : 0 < 1/2-t := by linarith
  have hd : 3/4 ≤ 1-4*t^2 := by nlinarith
  have hpos : 0 < 1-4*t^2 := by linarith
  constructor
  · have hsub : {z | N z ≤ 1} ⊆ torusPairBall (1/2+t) (1/2-t) :=
      fun z hz => (hcomp z).trans hz
    have hv := torusPairBall_volume hp hm
    have hfin : volume (torusPairBall (1/2+t) (1/2-t)) ≠ ⊤ := by
      intro h
      rw [h, ENNReal.toReal_top] at hv
      exact (ne_of_gt (by positivity)) hv.symm
    have hvol := ENNReal.toReal_mono hfin (measure_mono hsub)
    rw [hv, show 6*(1/2+t)*(1/2-t) = 3/2 * (1-4*t^2) by ring] at hvol
    refine le_trans (sub_le_sub_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvol (sq_nonneg A)) (by positivity)) _) ?_
    apply le_of_eq
    field_simp [hpos.ne']
    ring
  · apply (div_le_iff₀ hpos).mpr
    have hfactor := mul_le_mul_of_nonneg_left hd
      (show 0 ≤ 8*((A-1) + t^2) by have h := sub_nonneg.mpr ha; positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha)]

/-- The volume consequence of the pinching comparison. Here `N j` can be the
stable length from the smooth approximating surface, `A j` its area and `L j`
the Lipschitz bound of its map to the wedge in fixed homology coordinates. -/
theorem pinch_volume_upper {N : ℕ → ℂ × ℂ → ℝ} {A L : ℕ → ℝ}
    (hA : Tendsto A atTop (𝓝 1)) (hL : Tendsto L atTop (𝓝 1))
    (hL₀ : ∀ j, 0 ≤ L j)
    (hcomp : ∀ j z, ‖z.1‖ + ‖z.2‖ ≤ Real.sqrt 2 * L j * N j z) :
    ∀ ε > 0, ∀ᶠ j in atTop,
      A j ^ 2 * (volume {z | N j z ≤ 1}).toReal < 2 * Real.pi ^ 2 / 3 + ε := by
  have hsqrt : (Real.sqrt 2) ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have hlim : Tendsto (fun j => A j ^ 2 * (2 * Real.pi ^ 2 / 3 * L j ^ 4))
      atTop (𝓝 (2 * Real.pi ^ 2 / 3)) := by
    simpa using (hA.pow 2).mul ((tendsto_const_nhds (x := 2 * Real.pi ^ 2 / 3)).mul (hL.pow 4))
  intro ε hε
  filter_upwards [hlim.eventually_lt_const (lt_add_of_pos_right _ hε)] with j hj
  apply lt_of_le_of_lt _ hj
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hsub : {z | N j z ≤ 1} ⊆ sumBall (Real.sqrt 2 * L j) := by
    intro z hz
    change N j z ≤ 1 at hz
    have hpos : 0 ≤ Real.sqrt 2 * L j := mul_nonneg (Real.sqrt_nonneg _) (hL₀ j)
    exact (hcomp j z).trans (by simpa using (mul_le_mul_of_nonneg_left hz hpos))
  calc
    _ ≤ (volume (sumBall (Real.sqrt 2 * L j))).toReal :=
      ENNReal.toReal_mono (sumBall_volume_ne_top _) (measure_mono hsub)
    _ = _ := by
      rw [sumBall_volume _ (mul_nonneg (Real.sqrt_nonneg _) (hL₀ j)), mul_pow, hsqrt]
      ring

end StableBall
