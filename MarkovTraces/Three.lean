import MarkovTraces.Stochastic

/-! A one-parameter family of three-state chains sharing all two-state traces.
The labels 0, 1, 2 in this file correspond to 1, 2, 3 in the paper. -/

noncomputable section
namespace MarkovTraces.Three

abbrev State := Fin 3

def weight : State → ℝ := ![1, 2, 1]

def scale (t : ℝ) : ℝ := 4 + 2*t^2

def entries (t : ℝ) : State → State → ℝ :=
  ![![1 + 2*t^2, 2*(1+t), 1-2*t],
    ![1-t, 2 + 2*t^2, 1+t],
    ![1+2*t, 2*(1-t), 1 + 2*t^2]]

def kernel (t : ℝ) (i j : State) : ℝ := entries t i j / scale t

private theorem scale_pos (t : ℝ) : 0 < scale t := by
  unfold scale
  positivity

theorem row_sum (t : ℝ) (i : State) : ∑ j, kernel t i j = 1 := by
  simp only [kernel, ← Finset.sum_div]
  rw [div_eq_iff (scale_pos t).ne']
  fin_cases i <;> simp [Fin.sum_univ_succ, entries, scale] <;> ring

/-- The weights (1,2,1) are stationary throughout the family. -/
theorem stationary (t : ℝ) (j : State) :
    ∑ i, weight i * kernel t i j = weight j := by
  simp only [kernel, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_eq_iff (scale_pos t).ne']
  fin_cases j <;> simp [Fin.sum_univ_succ, entries, weight, scale] <;> ring

variable {t : ℝ}

theorem stochastic (ht : |t| ≤ 1/2) :
    (∀ i j, 0 ≤ kernel t i j) ∧ (∀ i, ∑ j, kernel t i j = 1) := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  refine ⟨fun i j => div_nonneg ?_ (scale_pos t).le, row_sum t⟩
  fin_cases i <;> fin_cases j <;> simp [entries] <;> linarith [sq_nonneg t]

theorem positive (ht : |t| < 1/2) (i j : State) : 0 < kernel t i j := by
  obtain ⟨hl, hu⟩ := abs_lt.mp ht
  apply div_pos _ (scale_pos t)
  fin_cases i <;> fin_cases j <;> simp [entries] <;> linarith [sq_nonneg t]

private theorem departure (t : ℝ) (k : State) :
    1 - kernel t k k = (4 - weight k) / scale t := by
  unfold kernel
  field_simp [(scale_pos t).ne']
  fin_cases k <;> simp [entries, scale, weight]

/-- Clearing the denominator leaves a polynomial identity for every visible pair. -/
private theorem elimination (t : ℝ) (k i j : State) (hi : i ≠ k) (hj : j ≠ k) :
    entries t i j * (4-weight k) + entries t i k * entries t k j = weight j * scale t := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [entries, scale, weight] at hi hj ⊢ <;> ring

/-- Erase k and sum over all possible stays there. Each visible row is
the restriction of (1,2,1) normalized by the two remaining weights. -/
theorem pair_trace (ht : |t| ≤ 1/2) (k i j : State) (hi : i ≠ k) (hj : j ≠ k) :
    step (kernel t i j) (kernel t i k) (kernel t k k) (kernel t k j) =
      weight j / (4 - weight k) := by
  have hw : 0 < 4 - weight k := by fin_cases k <;> norm_num [weight]
  have hs := scale_pos t
  have hk : kernel t k k < 1 := sub_pos.mp (by rw [departure]; exact div_pos hw hs)
  rw [step_eq ((stochastic ht).1 k k) hk, departure]
  unfold kernel
  field_simp
  linear_combination elimination t k i j hi hj

/-- The full matrix determines the parameter from its two outer entries
in the middle column. -/
theorem recover (t : ℝ) :
    (kernel t 0 1 - kernel t 2 1) / (kernel t 0 1 + kernel t 2 1) = t := by
  have hs := scale_pos t
  have h : kernel t 0 1 + kernel t 2 1 = 4 / scale t := by
    simp [kernel, entries, ← add_div]
    ring
  rw [h]
  simp [kernel, entries]
  field_simp
  ring

theorem injective : Function.Injective kernel := by
  intro t u he
  calc
    t = _ := (recover t).symm
    _ = u := by rw [he, recover]

end MarkovTraces.Three
