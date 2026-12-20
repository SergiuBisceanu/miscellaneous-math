import Pseudo.Wave
import Pseudo.Fourier
import Pseudo.Derivatives
import Pseudo.Newton

/-!
The centered Newton expansion of H. For each fixed x, the terms of
the wave expansion have one sign past a finite index, uniformly in t.
This supplies an integrable majorant without a factorial estimate.
-/
noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Pseudo

/-- Coefficient of x times the product of the first m quadratic factors. -/
def coeff (w : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => 2 / π * ∫ t in Ioo 0 π,
      (-1 : ℝ) ^ m / ((2*m+3).factorial : ℝ) * (sin t * q t ^ m) * S w t

private def weighted (w : ℝ → ℝ) (x : ℝ) (m : ℕ) (t : ℝ) := waveTerm m x t * S w t

variable {w : ℝ → ℝ}

private lemma int_weighted (s : Shape w) (x : ℝ) (m : ℕ) :
    IntegrableOn (weighted w x m) (Ioo 0 π) := by
  have hc : Continuous (waveTerm m x) := by unfold waveTerm q; fun_prop
  have hi : IntegrableOn (waveTerm m x) (Ioo 0 π) :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine (hi.norm.mul_const (π / 2)).mono'
    ((hc.continuousOn.mul s.smooth.continuousOn).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  change ‖waveTerm m x t * S w t‖ ≤ ‖waveTerm m x t‖ * (π / 2)
  rw [norm_mul, Real.norm_eq_abs (S w t), abs_of_pos (s.bound ht).1]
  exact mul_le_mul_of_nonneg_left (by linarith [(s.bound ht).2, ht.1]) (norm_nonneg _)

/-- The only possible change of sign from m to m+1 comes from
the factor (m+2)² - x². -/
private lemma tail_sign (s : Shape w) (x : ℝ) :
    ∃ (N : ℕ) (ε : ℝ), ∀ m ≥ N, ∀ t ∈ Ioo 0 π, ‖weighted w x m t‖ = ε * weighted w x m t := by
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  let A (m : ℕ) := (-1 : ℝ)^m * basis (m+1) x
  have step (m : ℕ) : A (m+1) = A m * (((m : ℝ) + 2)^2 - x^2) := by
    unfold A basis
    rw [Finset.prod_range_succ _ (m+1), pow_succ (-1 : ℝ) m]
    push_cast
    ring
  obtain ⟨ε, hε, hA⟩ : ∃ ε : ℝ, |ε| = 1 ∧ 0 ≤ ε * A N := by
    rcases le_total 0 (A N) with h | h
    · exact ⟨1, abs_one, by simpa using h⟩
    · exact ⟨-1, by simp, by simpa using h⟩
  have hp (m : ℕ) (hm : N ≤ m) : 0 ≤ ε * A m := by
    induction m, hm using Nat.le_induction with
    | base => exact hA
    | succ m hm ih =>
      rw [step, ← mul_assoc]
      refine mul_nonneg ih (sub_nonneg.mpr ?_)
      rw [← sq_abs x]
      gcongr
      linarith [(Nat.cast_le (α := ℝ)).mpr hm]
  refine ⟨N, ε, ?_⟩
  intro m hm t ht
  have hn : 0 ≤ ε * weighted w x m t := by
    change 0 ≤ ε * (A m / ((2*m+3).factorial : ℝ) * (sin t * q t ^ m) * S w t)
    rw [← mul_assoc, ← mul_assoc, ← mul_div_assoc]
    exact mul_nonneg (mul_nonneg (div_nonneg (hp m hm) (by positivity))
      (mul_nonneg (sin_pos_of_pos_of_lt_pi ht.1 ht.2).le (pow_nonneg (qposI ht).le m)))
        (s.bound ht).1.le
  rw [Real.norm_eq_abs, ← abs_of_nonneg hn, abs_mul, hε, one_mul]

private lemma weighted_sum (w : ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    HasSum (fun m => weighted w x m t) (wave x t * S w t) :=
  (wave_sum x ht).mul_right _

/-- In the sum of absolute values only a finite correction is needed. -/
private lemma int_total (s : Shape w) (x : ℝ) :
    IntegrableOn (fun t => ∑' m, ‖weighted w x m t‖) (Ioo 0 π) := by
  obtain ⟨N, ε, hε⟩ := tail_sign s x
  let R (m : ℕ) (t : ℝ) := ‖weighted w x m t‖ - ε * weighted w x m t
  have hR (m : ℕ) : IntegrableOn (R m) (Ioo 0 π) :=
    (int_weighted s x m).norm.sub ((int_weighted s x m).const_mul ε)
  have hc : IntegrableOn (fun t => ∑ m ∈ Finset.range N, R m t) (Ioo 0 π) :=
    integrable_finset_sum _ (fun m _ => hR m)
  refine (hc.add ((s.int_wave x).const_mul ε)).congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  have hfin : HasSum (fun m => R m t) (∑ m ∈ Finset.range N, R m t) := by
    apply hasSum_sum_of_ne_finset_zero
    intro m hm
    exact sub_eq_zero.mpr (hε m (le_of_not_gt (mt Finset.mem_range.mpr hm)) t ht)
  have hs : HasSum (fun m => ‖weighted w x m t‖)
      ((∑ m ∈ Finset.range N, R m t) + ε * (wave x t * S w t)) := by
    apply (hfin.add ((weighted_sum w x ht).mul_left ε)).congr_fun
    intro m
    exact (sub_add_cancel _ _).symm
  exact hs.tsum_eq.symm

private lemma weighted_integral (w : ℝ → ℝ) (x : ℝ) (m : ℕ) :
    coeff w (m+1) * basis (m+1) x =
      2 / π * ∫ t in Ioo 0 π, weighted w x m t := by
  rw [coeff, mul_assoc, ← integral_mul_const]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  unfold weighted waveTerm
  ring

/-- The integrated centered Newton series equals H everywhere. -/
theorem Shape.newton_sum (s : Shape w) (x : ℝ) :
    HasSum (fun m => coeff w m * basis m x) (H w x) := by
  have hs : HasSum (fun m => ∫ t in Ioo 0 π, weighted w x m t)
      (∫ t in Ioo 0 π, wave x t * S w t) := by
    refine hasSum_integral_of_dominated_convergence (fun m t => ‖weighted w x m t‖)
      (fun m => (int_weighted s x m).aestronglyMeasurable)
      (fun m => Eventually.of_forall (fun _ => le_rfl)) ?_ (int_total s x) ?_
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      exact (weighted_sum w x ht).summable.norm
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      exact weighted_sum w x ht
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, coeff, zero_mul, sub_zero]
  exact (hs.mul_left (2 / π)).congr_fun (weighted_integral w x)

private lemma wave_difference (y : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    wave (y+2) t - wave (y+1) t - (wave (y+1) t - wave y t) = sin ((y+1)*t) := by
  have hp := (qposI ht).ne'
  unfold wave
  rw [show (y+2)*t = (y+1)*t + t by ring, Real.sin_add,
    show y*t = (y+1)*t - t by ring, Real.sin_sub]
  field_simp
  unfold q
  ring

private lemma second_difference (s : Shape w) (a : Admissible w) (n : ℕ) :
    H w (n+2) - H w (n+1) - (H w (n+1) - H w n) =
      (∫ r in Ioo (0 : ℝ) 1, w r * r^n) := by
  rw [← a.fourier n]
  unfold H
  rw [← mul_sub, ← mul_sub, ← mul_sub,
    ← integral_sub (s.int_wave (n+2)) (s.int_wave (n+1)),
    ← integral_sub (s.int_wave (n+1)) (s.int_wave n),
    ← integral_sub ((s.int_wave (n+2)).sub' (s.int_wave (n+1)))
      ((s.int_wave (n+1)).sub' (s.int_wave n))]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp only [← sub_mul, wave_difference (n : ℝ) ht, mul_comm (S w t)]

/-- Every sequence beginning at zero whose second differences are moments
of w is recovered at the integers after restoring its linear part. -/
theorem Shape.interpolates (s : Shape w) (a : Admissible w) (u : ℕ → ℝ) (h0 : u 0 = 0)
    (hu : ∀ n : ℕ, u (n+2) - u (n+1) - (u (n+1) - u n) =
      ∫ r in Ioo (0 : ℝ) 1, w r * r^n) (n : ℕ) :
    H w n + u 1 * n = u n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [H, wave, h0]
  | one => simp [H, wave]
  | more n h₁ h₂ =>
    have step := hu n
    rw [← second_difference s a n] at step
    push_cast at h₂ ⊢
    linarith

private lemma log_factorial_difference (n : ℕ) :
    log ((n+1).factorial : ℝ) - log (n.factorial : ℝ) = log ((n : ℝ)+1) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul
    (by positivity) (by positivity), add_sub_cancel_right]

theorem Shape.H_nat (s : Shape weight) (a : Admissible weight) (n : ℕ) :
    H weight n = log (n.factorial : ℝ) := by
  let u (k : ℕ) := log (k.factorial : ℝ)
  have hu (k : ℕ) : u (k+2) - u (k+1) - (u (k+1) - u k) =
      ∫ r in Ioo (0 : ℝ) 1, weight r * r^k := by
    unfold u
    rw [log_factorial_difference (k+1), log_factorial_difference k, weight_moment,
      Nat.cast_succ, show (k : ℝ) + 1 + 1 = k + 2 by ring]
  simpa [u] using s.interpolates a u (by simp [u]) hu n

/-- At each positive integer n the series terminates just before index n. -/
theorem Shape.newton_nat (s : Shape weight) (a : Admissible weight) (n : ℕ) :
    (∑ j ∈ Finset.range n, coeff weight j * basis j n) = Real.log (n.factorial : ℝ) := by
  rw [← s.H_nat a n]
  refine HasSum.unique ?_ (s.newton_sum n)
  apply hasSum_sum_of_ne_finset_zero
  intro m hm
  rw [vanishing (le_of_not_gt (mt Finset.mem_range.mpr hm)), mul_zero]

end Pseudo
