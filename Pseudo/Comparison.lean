import Pseudo.Examples

/-! The half-integer data in the comparison with Carneiro and Vaaler. -/

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Pseudo

private lemma frullani_aux {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun t => (exp (-t) - exp (-t * a)) / t) (Ioi (0 : ℝ)) ∧
    (∫ t in Ioi (0 : ℝ), (exp (-t) - exp (-t * a)) / t) = log a := by
  let F (t s : ℝ) := exp (-s * t)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo 1 a))) := by
    have hc : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
    refine ((integrableOn_exp_neg_Ioi 0).comp_fst (volume.restrict (Ioo 1 a))).mono'
      hc.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    change ‖exp (-p.2 * p.1)‖ ≤ exp (-p.1)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hp.2.1)) (le_of_lt hp.1)]
  have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      (∫ s in Ioo 1 a, F t s) = (exp (-t) - exp (-t * a)) / t := by
    have ht' : 0 < t := ht
    have hf : F t = fun s => exp (-t * s) := by
      funext s
      unfold F
      rw [neg_mul, neg_mul, mul_comm]
    rw [hf, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha,
      intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr ht'.ne'), integral_exp]
    simp only [mul_one, smul_eq_mul]
    field_simp
    ring
  constructor
  · refine hi.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact he t ht
  · calc
      _ = ∫ t in Ioi (0 : ℝ), ∫ s in Ioo 1 a, F t s :=
        (setIntegral_congr_fun measurableSet_Ioi he).symm
      _ = ∫ s in Ioo 1 a, ∫ t in Ioi (0 : ℝ), F t s := integral_integral_swap hi
      _ = ∫ s in Ioo 1 a, 1 / s := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        have h : 0 < s := zero_lt_one.trans hs.1
        dsimp only [F]
        rw [integral_exp_mul_Ioi (neg_neg_of_pos h) 0, mul_zero, exp_zero]
        ring
      _ = log a := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha,
          integral_one_div_of_pos zero_lt_one (zero_lt_one.trans_le ha), div_one]

/-- Carneiro and Vaaler's function at the positive half-integers for
the measure exp(-t/2) dt / t. -/
theorem frullani (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), (exp (-t * |(k : ℝ) + 1/2|) - exp (-t)) * (exp (-t/2) / t)) =
      log (3/2) - log ((k : ℝ) + 1) := by
  obtain ⟨h₁, e₁⟩ := frullani_aux (by norm_num : (1 : ℝ) ≤ 3/2)
  obtain ⟨h₂, e₂⟩ := frullani_aux (show (1 : ℝ) ≤ (k : ℝ) + 1 by simp)
  rw [← e₁, ← e₂, ← integral_sub h₁ h₂]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [abs_of_pos (by positivity : 0 < (k : ℝ) + 1/2), ← mul_div_assoc, sub_mul,
    ← Real.exp_add, ← Real.exp_add,
    show -t * ((k : ℝ) + 1/2) + -t/2 = -t * (k + 1 : ℝ) by ring,
    show -t + -t/2 = -t * (3/2) by ring]
  ring

/-- The comparison in the footnote with the actual first difference of Pₙ. -/
theorem half_integer_data {k n : ℕ} (hk : k < n) :
    (∫ t in Ioi (0 : ℝ), (exp (-t * |(k : ℝ) + 1/2|) - exp (-t)) * (exp (-t/2) / t)) =
      log (3/2) - (P n (k+1 : ℕ) - P n k) := by
  rw [frullani, P, P, (polynomial_nodes n (k+1) hk).1, (polynomial_nodes n k hk.le).1,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul (by positivity) (by positivity),
    add_sub_cancel_right]

end Pseudo
