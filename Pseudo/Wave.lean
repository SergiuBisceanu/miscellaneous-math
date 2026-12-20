import Pseudo.Base

/-!
For fixed x we approximate sin(x t) by a finite sum of sine polynomials.
The operator d²/dt² + x² sends each term to the difference of two
consecutive residuals. A Wronskian estimate then bounds the error of the
whole sum by the last residual.
-/
noncomputable section
open Real Set Filter
open scoped BigOperators Topology

namespace Pseudo
namespace WaveProof

private def D (n : ℕ) : ℝ := (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3)

private def c (x : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * basis (n + 1) x / ((2*n+3).factorial : ℝ)

private def d (x : ℝ) (n : ℕ) : ℝ := D n * c x n

private lemma D_ge (n : ℕ) : 1 ≤ D n := by
  unfold D
  nlinarith [(Nat.cast_nonneg (α := ℝ) n)]

private lemma d_zero (x : ℝ) : d x 0 = x * (x ^ 2 - 1) := by
  norm_num [d, c, D, basis, Nat.factorial]
  ring

private lemma d_succ (x : ℝ) (n : ℕ) :
    d x (n + 1) = ((n + 2 : ℝ) ^ 2 - x ^ 2) * c x n := by
  have fact : (2*(n+1)+3).factorial =
      (2*n+5) * ((2*n+4) * (2*n+3).factorial) := by
    rw [show 2*(n+1)+3 = 2*n+5 by omega, Nat.factorial_succ (2*n+4),
      Nat.factorial_succ (2*n+3)]
  unfold d c D basis
  rw [fact, pow_succ (-1 : ℝ) n, Finset.prod_range_succ _ (n + 1)]
  push_cast
  field_simp
  ring

private def F (n : ℕ) (s : ℝ) := sin s * q s ^ (n + 1)

private def G (n : ℕ) (s : ℝ) :=
  (((n : ℝ) + 2) * cos s + (n + 1)) * q s ^ (n + 1)

private lemma deriv_q (s : ℝ) : HasDerivAt q (2 * sin s) s := by
  unfold q
  convert ((hasDerivAt_cos s).const_mul 2).const_sub 2 using 1
  ring

private lemma deriv_F (n : ℕ) (s : ℝ) : HasDerivAt (F n) (G n s) s := by
  have hp : HasDerivAt (fun y => q y ^ (n+1)) (((n : ℝ) + 1) * q s ^ n * (2 * sin s)) s := by
    simpa only [Pi.pow_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      using (deriv_q s).pow (n+1)
  unfold F G
  convert (hasDerivAt_sin s).mul hp using 1
  rw [pow_succ]
  unfold q
  linear_combination -2 * ((n : ℝ) + 1) * (2 - 2 * cos s)^n * Real.sin_sq_add_cos_sq s

private lemma deriv_G (n : ℕ) (s : ℝ) :
    HasDerivAt (G n) (D n * (sin s * q s ^ n) - ((n : ℝ) + 2)^2 * F n s) s := by
  have hp : HasDerivAt (fun y => q y ^ (n+1)) (((n : ℝ) + 1) * q s ^ n * (2 * sin s)) s := by
    simpa only [Pi.pow_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      using (deriv_q s).pow (n+1)
  unfold G D F
  convert (((hasDerivAt_cos s).const_mul ((n : ℝ)+2)).add_const (n + 1 : ℝ)).mul hp using 1
  rw [pow_succ]
  unfold q
  ring

/-- Pair a function and its derivative with the backwards sine wave. -/
private def wr (x t : ℝ) (u v : ℝ → ℝ) (s : ℝ) :=
  v s * sin (x * (t - s)) + x * u s * cos (x * (t - s))

private lemma deriv_wr (x t s : ℝ) {u v : ℝ → ℝ} {a : ℝ}
    (hu : HasDerivAt u (v s) s) (hv : HasDerivAt v a s) :
    HasDerivAt (wr x t u v) ((a + x ^ 2 * u s) * sin (x * (t - s))) s := by
  have hz := ((hasDerivAt_id' s).const_sub t).const_mul x
  unfold wr
  convert (hv.mul hz.sin).add ((hu.const_mul x).mul hz.cos) using 1
  ring

private def W (x t : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  x * wr x t sin cos s - ∑ j ∈ Finset.range n, c x j * wr x t (F j) (G j) s

private lemma W_succ (x t : ℝ) (n : ℕ) :
    W x t (n+1) = fun s => W x t n s - c x n * wr x t (F n) (G n) s := by
  funext s
  simp only [W, Finset.sum_range_succ, sub_add_eq_sub_sub]

private lemma deriv_W (x t : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (W x t n) (d x n * (sin s * q s ^ n) * sin (x * (t - s))) s := by
  induction n with
  | zero =>
    rw [show W x t 0 = fun y => x * wr x t sin cos y by funext y; simp [W], d_zero]
    convert (deriv_wr x t s (hasDerivAt_sin s) (hasDerivAt_cos s)).const_mul x using 1
    ring
  | succ n ih =>
    rw [W_succ, d_succ]
    convert ih.sub ((deriv_wr x t s (deriv_F n s) (deriv_G n s)).const_mul (c x n)) using 1
    unfold F d
    ring

private lemma W_zero (x t : ℝ) (n : ℕ) : W x t n 0 = x * sin (x*t) := by
  induction n with
  | zero => simp [W, wr]
  | succ n ih => simp [W_succ, ih, wr, F, G, q]

private lemma W_end (x t : ℝ) (n : ℕ) :
    W x t n t = x * (x * sin t - q t * ∑ m ∈ Finset.range n, waveTerm m x t) := by
  induction n with
  | zero => simp [W, wr]
  | succ n ih =>
    simp only [W_succ, ih, Finset.sum_range_succ, wr, F, pow_succ (q t) n, sub_self, mul_zero,
      Real.sin_zero, Real.cos_zero]
    change _ = x * (x * sin t - q t * (_ + c x n * (sin t * q t ^ n)))
    ring

private lemma q_bounds {t : ℝ} (ht : t ∈ Ioo 0 π) : 0 < q t ∧ q t < 4 := by
  have h₁ := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2.le ht.1
  have h₂ := Real.cos_lt_cos_of_nonneg_of_le_pi ht.1.le le_rfl ht.2
  rw [Real.cos_zero] at h₁
  rw [Real.cos_pi] at h₂
  unfold q
  constructor <;> linarith

private lemma wr_bound (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 π) (n : ℕ) :
    |W x t n t - W x t n 0| ≤ |d x n * q t ^ n| * t := by
  let B := |d x n * q t ^ n|
  have hb : ∀ s ∈ Ico 0 t, ‖d x n * (sin s * q s ^ n) * sin (x * (t - s))‖ ≤ B := by
    intro s hs
    have hq : 0 ≤ q s := by unfold q; linarith [Real.cos_le_one s]
    have hle : q s ≤ q t := by
      unfold q
      linarith [Real.cos_le_cos_of_nonneg_of_le_pi hs.1 ht.2.le hs.2.le]
    unfold B
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hq,
      abs_of_pos (q_bounds ht).1]
    calc
      _ ≤ |d x n| * (1 * q t ^ n) * 1 := by
        have ht0 := (q_bounds ht).1
        gcongr
        · exact Real.abs_sin_le_one s
        · exact Real.abs_sin_le_one _
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s (_ : s ∈ Icc 0 t) => (deriv_W x t n s).hasDerivWithinAt)
    hb t (right_mem_Icc.mpr ht.1.le)
  simpa only [Real.norm_eq_abs, sub_zero, B] using h

/-- The residuals at t have eventual norm ratio at most r for any q(t)/4 < r < 1.
The inequality works unchanged if a coefficient vanishes. -/
private lemma residual_sum (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    Summable (fun n => d x n * q t ^ n) := by
  obtain ⟨hq, hq4⟩ := q_bounds ht
  obtain ⟨r, hr, hr1⟩ := exists_between (show q t / 4 < 1 by linarith)
  have hr0 : 0 < r := by linarith
  have hδ : 0 < 4*r - q t := by linarith
  refine summable_of_ratio_norm_eventually_le hr1 ?_
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually (eventually_ge_atTop (4*q t / (4*r - q t))),
    hnat.eventually (eventually_ge_atTop |x|), hnat.eventually (eventually_ge_atTop 1)]
      with n hN hx hn
  have hN' := (div_le_iff₀ hδ).mp hN
  have hs : x ^ 2 ≤ ((n : ℝ) + 2)^2 := by
    rw [← sq_abs x]
    gcongr
    linarith
  have hd : (((n : ℝ) + 2)^2 - x ^ 2) * q t ≤ r * D n := by
    unfold D
    nlinarith only [mul_le_mul_of_nonneg_right hN' (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hn hr0.le, hr, mul_nonneg (sq_nonneg x) hq.le]
  have hD : 0 < D n := lt_of_lt_of_le zero_lt_one (D_ge n)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, d_succ, pow_succ (q t) n]
  simp only [d, abs_mul, abs_pow, abs_of_pos hq, abs_of_pos hD]
  rw [abs_of_nonneg (sub_nonneg.mpr hs)]
  convert mul_le_mul_of_nonneg_right hd (mul_nonneg (abs_nonneg (c x n))
    (pow_nonneg hq.le n)) using 1 <;> ring

private lemma term_sum (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    Summable (fun n => waveTerm n x t) := by
  refine (residual_sum x ht).norm.of_norm_bounded ?_
  intro n
  change ‖c x n * (sin t * q t ^ n)‖ ≤ ‖D n * c x n * q t ^ n‖
  have hD : 0 < D n := lt_of_lt_of_le zero_lt_one (D_ge n)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hD]
  rw [← mul_assoc, mul_comm |c x n|]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((Real.abs_sin_le_one t).trans (D_ge n)) (abs_nonneg _)) (abs_nonneg _)

private lemma err_bound {x t : ℝ} (hx : x ≠ 0) (ht : t ∈ Ioo 0 π) (n : ℕ) :
    ‖(∑ m ∈ Finset.range n, waveTerm m x t) - wave x t‖ ≤
      |d x n * q t ^ n| * t / |x * q t| := by
  have hq := (q_bounds ht).1
  rw [Real.norm_eq_abs, le_div_iff₀ (abs_pos.mpr (mul_ne_zero hx hq.ne')),
    ← abs_mul, ← abs_neg]
  have h := wr_bound x ht n
  rw [W_end, W_zero] at h
  convert h using 2
  unfold wave
  field_simp
  ring

end WaveProof

open WaveProof in
theorem wave_sum (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    HasSum (fun m => waveTerm m x t) (wave x t) := by
  by_cases hx : x = 0
  · subst x
    simp [waveTerm, basis, wave]
    exact hasSum_zero
  rw [(term_sum x ht).hasSum_iff_tendsto_nat, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (err_bound hx ht) ?_
  simpa only [Real.norm_eq_abs, zero_mul, zero_div] using
    (((residual_sum x ht).norm.tendsto_atTop_zero.mul_const t).div_const |x * q t|)

end Pseudo
