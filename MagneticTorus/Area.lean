import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The surface integral in §7. On the angular square with Lebesgue measure the
data are H = ϖ²(R² + Rθ²) and L = R |Ru|. The few lines where L vanishes
have measure zero. Neither a uniform lower bound on L nor integrability of
H/L is needed.
-/

open Filter MeasureTheory Topology

namespace MagneticTorus

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {H L : X → ℝ}

/-- Integrability and sign conditions for the two terms in the area element. -/
structure AreaData (μ : Measure X) (H L : X → ℝ) : Prop where
  base : ∀ᵐ x ∂μ, 0 ≤ H x
  sweep : ∀ᵐ x ∂μ, 0 < L x
  base_int : Integrable (fun x => Real.sqrt (H x)) μ
  sweep_int : Integrable L μ

/-- Surface area as a function of the number of folds. -/
noncomputable def foldArea (μ : Measure X) (H L : X → ℝ) (m : ℕ) : ℝ :=
  ∫ x, Real.sqrt (H x + (m * L x) ^ 2) ∂μ

private theorem density_bounds {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) :
    t ≤ Real.sqrt (h + t ^ 2) ∧ Real.sqrt (h + t ^ 2) ≤ Real.sqrt h + t := by
  constructor
  · exact (Real.le_sqrt ht (by positivity)).2 (le_add_of_nonneg_left hh)
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hh, mul_nonneg (Real.sqrt_nonneg h) ht]

private theorem density_limit {h l : ℝ} (hh : 0 ≤ h) (hl : 0 < l) :
    Tendsto (fun m : ℕ => Real.sqrt (h + (m * l) ^ 2) - m * l) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ) * l) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hl
  have hd : Tendsto (fun m : ℕ => Real.sqrt (h + (m * l) ^ 2) + m * l) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (Real.sqrt_nonneg _)) ht
  apply ((tendsto_const_nhds (x := h)).div_atTop hd).congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with m hm
  apply (div_eq_iff (by positivity)).2
  rw [mul_comm (_ - _), ← sq_sub_sq, Real.sq_sqrt (by positivity), add_sub_cancel_right]

private theorem positive_integral {f : X → ℝ} (hμ : μ ≠ 0) (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  haveI : (ae μ).NeBot := ae_neBot.mpr hμ
  have hn : 0 ≤ᶠ[ae μ] f := hp.mono fun _ h => le_of_lt h
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro eq
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hf).1 eq.symm
  obtain ⟨x, hpos, hx⟩ := (hp.and hz).exists
  exact hpos.ne' hx

namespace AreaData

theorem density_integrable (d : AreaData μ H L) (m : ℕ) :
    Integrable (fun x => Real.sqrt (H x + (m * L x) ^ 2)) μ := by
  have hm : AEMeasurable H μ :=
    (d.base_int.aemeasurable.pow_const 2).congr (d.base.mono fun _ h => Real.sq_sqrt h)
  have ht := d.sweep_int.const_mul (m : ℝ)
  refine (d.base_int.add ht).mono'
    (hm.add (ht.aemeasurable.pow_const 2)).sqrt.aestronglyMeasurable ?_
  filter_upwards [d.base, d.sweep] with x hx hl
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (density_bounds hx (mul_nonneg (Nat.cast_nonneg m) hl.le)).2

/-- The error in the area itself tends to zero, before any division by m. -/
theorem area_asymptotic (d : AreaData μ H L) :
    Tendsto (fun m : ℕ => foldArea μ H L m - m * ∫ x, L x ∂μ) atTop (𝓝 0) := by
  let F (m : ℕ) (x : X) := Real.sqrt (H x + (m * L x) ^ 2) - m * L x
  have hF (m : ℕ) : Integrable (F m) μ :=
    (d.density_integrable m).sub (d.sweep_int.const_mul (m : ℝ))
  have bound (m : ℕ) : ∀ᵐ x ∂μ, ‖F m x‖ ≤ Real.sqrt (H x) := by
    filter_upwards [d.base, d.sweep] with x hx hl
    have hb := density_bounds hx (mul_nonneg (Nat.cast_nonneg m) hl.le)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hb.1)]
    exact sub_le_iff_le_add.mpr hb.2
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun m => F m x) atTop (𝓝 0) := by
    filter_upwards [d.base, d.sweep] with x hx hl
    exact density_limit hx hl
  have hi := tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => 0)
    _ (fun m => (hF m).aestronglyMeasurable) d.base_int bound hlim
  rw [integral_zero] at hi
  apply hi.congr
  intro m
  exact (integral_sub (d.density_integrable m) (d.sweep_int.const_mul (m : ℝ))).trans
    (congrArg (fun z => foldArea μ H L m - z) (integral_const_mul (m : ℝ) L))

/-- One further fold costs the swept area per period in the limit. -/
theorem area_increment_limit (d : AreaData μ H L) :
    Tendsto (fun m : ℕ => foldArea μ H L (m+1) - foldArea μ H L m)
      atTop (𝓝 (∫ x, L x ∂μ)) := by
  have h := d.area_asymptotic
  have t := ((h.comp (tendsto_add_atTop_nat 1)).sub h).add_const (∫ x, L x ∂μ)
  rw [sub_zero, zero_add] at t
  apply t.congr
  intro m
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  abel

theorem area_strictMono (d : AreaData μ H L) (hμ : μ ≠ 0) :
    StrictMono (foldArea μ H L) := by
  intro m n hmn
  have hi := d.density_integrable
  apply sub_pos.mp
  unfold foldArea
  rw [← integral_sub (hi n) (hi m)]
  apply positive_integral hμ ((hi n).sub (hi m))
  filter_upwards [d.base, d.sweep] with x hx hl
  refine sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) (add_lt_add_left ?_ _))
  exact (sq_lt_sq₀ (by positivity) (by positivity)).2
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) hl)

theorem area_unbounded (d : AreaData μ H L) (hμ : μ ≠ 0) :
    Tendsto (foldArea μ H L) atTop atTop := by
  have hp := positive_integral hμ d.sweep_int d.sweep
  refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
  intro m
  rw [← integral_const_mul]
  apply integral_mono_ae (d.sweep_int.const_mul (m : ℝ)) (d.density_integrable m)
  filter_upwards [d.base, d.sweep] with x hx hl
  exact (density_bounds hx (mul_nonneg (Nat.cast_nonneg m) hl.le)).1

private theorem density_increment_lt {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (t : ℝ) :
    Real.sqrt (h + (t+l)^2) - Real.sqrt (h + t^2) <
      Real.sqrt (h + (t+2*l)^2) - Real.sqrt (h + (t+l)^2) := by
  -- The vectors (√h, t) and (√h, t+2l) have nonzero determinant.
  have hsum : h + t * (t+2*l) < Real.sqrt (h + t^2) * Real.sqrt (h + (t+2*l)^2) := by
    rw [← Real.sqrt_mul (by positivity)]
    calc
      _ ≤ |h + t * (t+2*l)| := le_abs_self _
      _ = Real.sqrt ((h + t * (t+2*l))^2) := (Real.sqrt_sq_eq_abs _).symm
      _ < _ := Real.sqrt_lt_sqrt (sq_nonneg _) (by
        nlinarith only [show 0 < h * l^2 by positivity])
  have hs : 2 * Real.sqrt (h + (t+l)^2) <
      Real.sqrt (h + t^2) + Real.sqrt (h + (t+2*l)^2) := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow, add_sq (Real.sqrt _) (Real.sqrt _), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    linarith
  linarith only [hs]

/-- Each new fold adds strictly more than its predecessor if H is positive a.e. -/
theorem area_increment_strictMono (d : AreaData μ H L) (hμ : μ ≠ 0)
    (hH : ∀ᵐ x ∂μ, 0 < H x) :
    StrictMono (fun m : ℕ => foldArea μ H L (m+1) - foldArea μ H L m) := by
  apply strictMono_nat_of_lt_succ
  intro m
  have hi := d.density_integrable
  apply sub_pos.mp
  unfold foldArea
  erw [← integral_sub (hi (m+1+1)) (hi (m+1)), ← integral_sub (hi (m+1)) (hi m),
    ← integral_sub ((hi (m+1+1)).sub (hi (m+1))) ((hi (m+1)).sub (hi m))]
  apply positive_integral hμ (((hi (m+1+1)).sub (hi (m+1))).sub ((hi (m+1)).sub (hi m)))
  filter_upwards [hH, d.sweep] with x hx hl
  simp only [Pi.sub_apply]
  apply sub_pos.mpr
  rw [show (↑(m+1+1) : ℝ) * L x = m * L x + 2 * L x by push_cast; ring,
    show (↑(m+1) : ℝ) * L x = m * L x + L x by push_cast; ring]
  exact density_increment_lt hx hl _

/-- The area gained per fold approaches the swept area from below. -/
theorem area_increment_lt (d : AreaData μ H L) (hμ : μ ≠ 0)
    (hH : ∀ᵐ x ∂μ, 0 < H x) (m : ℕ) :
    foldArea μ H L (m+1) - foldArea μ H L m < ∫ x, L x ∂μ := by
  have h := d.area_increment_strictMono hμ hH
  refine lt_of_lt_of_le (h (Nat.lt_succ_self m)) (ge_of_tendsto d.area_increment_limit ?_)
  exact (eventually_ge_atTop (m+1)).mono fun _ hm => h.monotone hm

end AreaData

open Real

/-- At fixed polar angle θ, let r(s) be the radius of the flux level s.
Here r' denotes the derivative in the level, not in the angle. -/
noncomputable def sweepRate (ε : ℝ) (r r' : ℝ → ℝ) (u : ℝ) : ℝ :=
  r (ε * cos u) * |r' (ε * cos u) * (ε * -sin u)|

/-- The rise and fall of the radius each sweep the same polar area. -/
theorem meridian_sweep {ε : ℝ} (hε : 0 ≤ ε) {r r' : ℝ → ℝ}
    (hd : ∀ s ∈ Set.Icc (-ε) ε, HasDerivAt r (r' s) s)
    (hc : ContinuousOn r' (Set.Icc (-ε) ε))
    (hn : ∀ s ∈ Set.Icc (-ε) ε, r' s ≤ 0) :
    (∫ u in (0 : ℝ)..(2 * π), sweepRate ε r r' u) = r (-ε)^2 - r ε^2 := by
  let s := fun u => ε * cos u
  let R := r ∘ s
  let v := fun u => r' (s u) * (ε * -sin u)
  have hs (u : ℝ) : s u ∈ Set.Icc (-ε) ε := by
    unfold s
    constructor
    · simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left (neg_one_le_cos u) hε
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (cos_le_one u) hε
  have ds (u : ℝ) : HasDerivAt s (ε * -sin u) u := (hasDerivAt_cos u).const_mul ε
  have dr (u : ℝ) : HasDerivAt R (v u) u := (hd _ (hs u)).comp u (ds u)
  have cv : Continuous v :=
    (hc.comp_continuous (continuous_const.mul continuous_cos) hs).mul
      (continuous_const.mul continuous_sin.neg)
  have cr : Continuous R := continuous_iff_continuousAt.mpr fun u => (dr u).continuousAt
  have ci : Continuous (sweepRate ε r r') := cr.mul cv.abs
  let F := fun u => R u ^ 2 / 2
  have dF (u : ℝ) : HasDerivAt F (R u * v u) u := by
    apply (((dr u).pow 2).div_const 2).congr_deriv
    norm_num
    ring
  have h₁ : ∀ u ∈ Set.uIcc (0 : ℝ) π, HasDerivAt F (sweepRate ε r r' u) u := by
    rw [Set.uIcc_of_le pi_pos.le]
    intro u hu
    have hu' := sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2
    have hv : 0 ≤ v u := mul_nonneg_of_nonpos_of_nonpos (hn _ (hs u))
      (mul_nonpos_of_nonneg_of_nonpos hε (neg_nonpos.mpr hu'))
    exact (dF u).congr_deriv (congrArg (R u * ·) (abs_of_nonneg hv).symm)
  have h₂ : ∀ u ∈ Set.uIcc π (2*π), HasDerivAt (-F) (sweepRate ε r r' u) u := by
    rw [Set.uIcc_of_le (by linarith [pi_pos] : π ≤ 2*π)]
    intro u hu
    have hu' : 0 ≤ -sin u := by
      rw [← sin_sub_pi]
      exact sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hu.1) (by linarith [hu.2])
    have hv : v u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hn _ (hs u)) (mul_nonneg hε hu')
    apply (dF u).neg.congr_deriv
    change -(R u * v u) = R u * |v u|
    rw [abs_of_nonpos hv, mul_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ci.intervalIntegrable 0 π)
    (ci.intervalIntegrable π (2*π)), intervalIntegral.integral_eq_sub_of_hasDerivAt h₁
      (ci.intervalIntegrable 0 π), intervalIntegral.integral_eq_sub_of_hasDerivAt h₂
      (ci.intervalIntegrable π (2*π))]
  simp only [F, R, s, Pi.neg_apply, Function.comp_apply, cos_zero, cos_pi, cos_two_pi,
    mul_neg_one, mul_one]
  ring

/-- Fubini gives the coefficient of m as twice the polar annulus area. -/
theorem sweep_coefficient [SFinite μ] {ε : ℝ} (hε : 0 ≤ ε) {r r' : X → ℝ → ℝ}
    (hd : ∀ θ s, s ∈ Set.Icc (-ε) ε → HasDerivAt (r θ) (r' θ s) s)
    (hc : ∀ θ, ContinuousOn (r' θ) (Set.Icc (-ε) ε))
    (hn : ∀ θ s, s ∈ Set.Icc (-ε) ε → r' θ s ≤ 0)
    (hi : Integrable (fun p : X × ℝ => sweepRate ε (r p.1) (r' p.1) p.2)
      (μ.prod (volume.restrict (Set.Ioc 0 (2*π))))) :
    (∫ p : X × ℝ, sweepRate ε (r p.1) (r' p.1) p.2
      ∂μ.prod (volume.restrict (Set.Ioc 0 (2*π)))) =
      2 * ∫ θ, (r θ (-ε)^2 - r θ ε^2) / 2 ∂μ := by
  rw [integral_prod _ hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with θ
  rw [← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π),
    meridian_sweep hε (hd θ) (hc θ) (hn θ)]
  ring

end MagneticTorus
