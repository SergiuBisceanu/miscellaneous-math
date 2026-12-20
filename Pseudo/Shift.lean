import Pseudo.Fourier

/-! The shifted log Gamma examples in the family of interpolants. -/

noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Pseudo

def shifted (β : ℝ) (r : ℝ) : ℝ := r ^ (β - 1) * weight r

theorem shifted_moment {β : ℝ} (hb : 1 ≤ β) (n : ℕ) :
    (∫ r in Ioo (0 : ℝ) 1, shifted β r * r ^ n) =
      log ((n : ℝ) + 1 + β) - log ((n : ℝ) + β) := by
  calc
    _ = ∫ r in Ioo (0 : ℝ) 1, weight r * r ^ (β - 1 + (n : ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      dsimp only [shifted]
      rw [rpow_add hr.1, rpow_natCast]
      ring
    _ = _ := by
      rw [weight_real_moment (add_nonneg (sub_nonneg.mpr hb) (Nat.cast_nonneg n)),
        show β - 1 + (n : ℝ) + 2 = n + 1 + β by ring,
        show β - 1 + (n : ℝ) + 1 = n + β by ring]

theorem shifted_ok {β : ℝ} (hb : 1 ≤ β) (a : Admissible weight) :
    Admissible (shifted β) where
  meas := (measurable_id.pow_const (β - 1)).mul a.meas
  mono := by
    intro x hx y hy hxy
    exact mul_le_mul (rpow_le_rpow hx.1.le hxy (sub_nonneg.mpr hb)) (a.mono hx hy hxy)
      (a.bounds hx).1 (rpow_nonneg hy.1.le _)
  bounds := by
    intro r hr
    have hn := rpow_nonneg hr.1.le (β - 1)
    exact ⟨mul_nonneg hn (a.bounds hr).1,
      (mul_le_of_le_one_right hn (a.bounds hr).2).trans
        (rpow_le_one hr.1.le hr.2.le (sub_nonneg.mpr hb))⟩
  limit := by
    have ht : Tendsto (fun r : ℝ => r ^ (β - 1)) (𝓝[<] 1) (𝓝 1) := by
      have hc := Real.continuousAt_rpow_const 1 (β - 1) (Or.inr (sub_nonneg.mpr hb))
      simpa only [Real.one_rpow] using hc.continuousWithinAt (s := Iio 1) |>.tendsto
    simpa only [mul_one] using ht.mul a.limit

/-- Nonnegative nodes for the odd extension of log(Γ(n+β)/Γ(β)). -/
def gammaData (β : ℝ) (n : ℕ) : ℝ := log (Gamma ((n : ℝ) + β) / Gamma β)

theorem gammaData_zero {β : ℝ} (hb : 1 ≤ β) : gammaData β 0 = 0 := by
  have hp := Real.Gamma_pos_of_pos (show 0 < β by linarith)
  simp [gammaData, hp.ne']

theorem gammaData_diff {β : ℝ} (hb : 1 ≤ β) (n : ℕ) :
    gammaData β (n+1) - gammaData β n = log ((n : ℝ) + β) := by
  have hp : 0 < β := by linarith
  have hx : 0 < (n : ℝ) + β := by positivity
  have hg := div_pos (Real.Gamma_pos_of_pos hx) (Real.Gamma_pos_of_pos hp)
  unfold gammaData
  rw [Nat.cast_succ, add_right_comm, Real.Gamma_add_one hx.ne', mul_div_assoc,
    Real.log_mul hx.ne' hg.ne', add_sub_cancel_right]

theorem gammaData_one {β : ℝ} (hb : 1 ≤ β) : gammaData β 1 = log β := by
  simpa only [gammaData_zero hb, Nat.cast_zero, zero_add, sub_zero] using gammaData_diff hb 0

theorem gammaData_second {β : ℝ} (hb : 1 ≤ β) (n : ℕ) :
    gammaData β (n+2) - gammaData β (n+1) - (gammaData β (n+1) - gammaData β n) =
      ∫ r in Ioo (0 : ℝ) 1, shifted β r * r ^ n := by
  rw [gammaData_diff hb (n+1), gammaData_diff hb n, Nat.cast_succ, shifted_moment hb]

end Pseudo
