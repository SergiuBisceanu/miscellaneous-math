import Interpolation.Fibres
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Cast

/-!
# Inverting the exponential on the small ball

In the coordinate a = t*x both series have integral coefficients. Their
composition differs from the identity by at most the square of the radius.
Its compatibility with multiplication by p then forces equality.
-/

namespace Interpolation.Inverse

open Coefficients Fibres IsLocalRing IsUltrametricDist

variable {K : Type*} [NormedField K] {p : ℕ} {R : Type*} [CommRing R] {t : R}

noncomputable def E (a : K) : K := ∑' n : ℕ, a ^ n / (n.factorial : K)

/-- The series for (exp(t*x) - 1) / t with integral coefficients. -/
noncomputable def scaled (p : ℕ) (f : R →+* K) (t : R) (x : K) : K :=
  ∑' n : ℕ, f (Exponential.divided p t (cycloUnit p t) n) * x ^ (n + 1)

private theorem norm_summable_scaled (p : ℕ) (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (t : R)
    {x : K} (hx : ‖x‖ < 1) :
    Summable fun n : ℕ => ‖f (Exponential.divided p t (cycloUnit p t) n) * x ^ (n + 1)‖ := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    _ ((summable_geometric_of_lt_one (norm_nonneg _) hx).mul_right ‖x‖)
  intro n
  rw [norm_mul, norm_pow, pow_succ]
  exact mul_le_of_le_one_left (by positivity) (hf _)

section Estimates

variable [IsUltrametricDist K]

theorem scaled_bound (p : ℕ) (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (t : R)
    {x : K} (hx : ‖x‖ < 1) : ‖scaled p f t x‖ ≤ ‖x‖ := by
  refine (norm_tsum_le _).trans (ciSup_le fun n => ?_)
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (hf _)).trans
    (pow_le_of_le_one (norm_nonneg _) hx.le (Nat.succ_ne_zero n))

variable [CompleteSpace K]

theorem scaled_error (p : ℕ) (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (t : R)
    {x : K} (hx : ‖x‖ < 1) : ‖scaled p f t x - x‖ ≤ ‖x‖ ^ 2 := by
  have h := (norm_summable_scaled p f hf t hx).of_norm.tsum_eq_zero_add
  unfold scaled
  rw [h]
  have h0 : Exponential.divided p t (cycloUnit p t) 0 = 1 := by
    simp [Exponential.divided, freePart, Ring.inverse_one]
  rw [h0, map_one, one_mul, pow_one, add_sub_cancel_left]
  refine (norm_tsum_le _).trans (ciSup_le fun n => ?_)
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (hf _)).trans
    (pow_le_pow_of_le_one (norm_nonneg _) hx.le (by omega))

theorem log_error (hp : p.Prime) (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (t : R)
    {x : K} (hx : ‖x‖ < 1) : ‖L p f t x + x‖ ≤ ‖x‖ ^ 2 := by
  have hsmall : ‖f t * x‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans_lt hx
  have hs := (Estimates.logarithm hp f hf t (cycloUnit p t) x hsmall).hasSum.add
    (hasSum_ite_eq (1 : ℕ) x)
  unfold L
  rw [← hs.tsum_eq]
  refine (norm_tsum_le _).trans (ciSup_le fun n => ?_)
  match n with
  | 0 => simp [coefficient]
  | 1 => simp [coefficient_one]
  | n + 2 =>
    rw [if_neg (by omega : n + 2 ≠ 1), add_zero, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (hf _)).trans
      (pow_le_pow_of_le_one (norm_nonneg _) hx.le (by omega))

theorem composition_error (hp : p.Prime) (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (t : R)
    {x : K} (hx : ‖x‖ < 1) : ‖L p f t (scaled p f t x) + x‖ ≤ ‖x‖ ^ 2 := by
  have hb := scaled_bound p f hf t hx
  have h := norm_add_le_max (L p f t (scaled p f t x) + scaled p f t x) (-(scaled p f t x - x))
  rw [norm_neg, ← sub_eq_add_neg, sub_sub_eq_add_sub, add_right_comm, add_sub_cancel_right] at h
  exact h.trans (max_le ((log_error hp f hf t (hb.trans_lt hx)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hb 2)) (scaled_error p f hf t hx))

end Estimates

section Exponential

variable [CharZero K] [IsDomain R] [IsLocalRing R] [CharP (ResidueField R) p]

private theorem term (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (x : K) (n : ℕ) :
    (f t * x) ^ (n + 1) / ((n + 1).factorial : K) =
      f t * (f (Exponential.divided p t (cycloUnit p t) n) * x ^ (n + 1)) := by
  have h := congrArg f (Exponential.divided_mul hp (cyclo_ramification hp ht hroot) n)
  rw [map_mul, map_natCast, map_pow] at h
  apply (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr
  rw [mul_pow, pow_succ' (f t), ← h]
  ring

theorem norm_summable_exp (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) {x : K} (hx : ‖x‖ < 1) :
    Summable fun n : ℕ => ‖(f t * x) ^ n / (n.factorial : K)‖ := by
  rw [← summable_nat_add_iff 1]
  apply ((norm_summable_scaled p f hf t hx).mul_left ‖f t‖).congr
  intro n
  dsimp only
  rw [term hp ht hroot f x n, norm_mul (f t)]

variable [CompleteSpace K]

theorem exp_eq (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) {x : K} (hx : ‖x‖ < 1) :
    E (f t * x) = 1 + f t * scaled p f t x := by
  rw [E, (norm_summable_exp hp ht hroot f hf hx).of_norm.tsum_eq_zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one]
  apply congrArg (1 + ·)
  have h := ((norm_summable_scaled p f hf t hx).of_norm.hasSum.mul_left (f t)).tsum_eq
  exact (tsum_congr (term hp ht hroot f x)).trans h

omit [IsDomain R] [IsLocalRing R] [CharP (ResidueField R) p] in
private theorem exp_add {a b : K}
    (ha : Summable fun n : ℕ => ‖a ^ n / (n.factorial : K)‖)
    (hb : Summable fun n : ℕ => ‖b ^ n / (n.factorial : K)‖) : E (a + b) = E a * E b := by
  unfold E
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb]
  apply tsum_congr
  intro n
  rw [(Commute.all a b).add_pow' n, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [nsmul_eq_mul, ← Finset.mem_antidiagonal.mp hij, Nat.cast_add_choose]
  field_simp [Nat.factorial_ne_zero]

variable [IsUltrametricDist K]

omit [CharZero K] [CompleteSpace K] in
private theorem nat_mul_small (n : ℕ) {x : K} (hx : ‖x‖ < 1) : ‖(n : K) * x‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one _ n)).trans_lt hx

/-- Compatibility of the convergent Taylor series with natural multiples. -/
theorem exp_nat_mul (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) {x : K} (hx : ‖x‖ < 1) (n : ℕ) :
    E (f t * ((n : K) * x)) = E (f t * x) ^ n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, pow_zero, exp_eq hp ht hroot f hf (by simp)]
    simp [scaled]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, mul_add, pow_succ,
      exp_add (norm_summable_exp hp ht hroot f hf (nat_mul_small n hx))
        (norm_summable_exp hp ht hroot f hf hx), ih]

omit [CharZero K] [IsDomain R] [IsLocalRing R] [CompleteSpace K] in
private theorem in_domain (p : ℕ) (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (t : R)
    {x : K} (hx : ‖x‖ < 1) : ‖f t * scaled p f t x‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans_lt
    ((scaled_bound p f hf t hx).trans_lt hx)

theorem composition_nat_mul (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (hft : f t ≠ 0)
    (ha : Kernel.AdditiveOnUnits (logSeries (K := K))) {x : K} (hx : ‖x‖ < 1) (n : ℕ) :
    L p f t (scaled p f t ((n : K) * x)) = (n : K) * L p f t (scaled p f t x) := by
  have he : ‖E (f t * x) - 1‖ < 1 := by
    rw [exp_eq hp ht hroot f hf hx, add_sub_cancel_left]
    exact in_domain p f hf t hx
  have h := Kernel.log_pow ha he n
  have hn := nat_mul_small n hx
  rw [← exp_nat_mul hp ht hroot f hf hx n, exp_eq hp ht hroot f hf hn,
    exp_eq hp ht hroot f hf hx, generic hp ht hroot f hf _ (in_domain p f hf t hn),
    generic hp ht hroot f hf _ (in_domain p f hf t hx), mul_left_comm (n : K)] at h
  exact mul_left_cancel₀ (neg_ne_zero.mpr hft) h

/-- Divide the bound for the composition error at p^n x by the norm of
p^n. The resulting bound tends to zero because the error is quadratic. -/
theorem scaled_inverse (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (hft : f t ≠ 0) (hsmall : ‖(p : K)‖ < 1)
    (ha : Kernel.AdditiveOnUnits (logSeries (K := K))) {x : K} (hx : ‖x‖ < 1) :
    L p f t (scaled p f t x) = -x := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hsmall).mul_const
    (‖x‖ ^ 2)
  rw [zero_mul] at hlim
  apply eq_neg_of_add_eq_zero_left
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply ge_of_tendsto' hlim
  intro n
  have h := composition_error hp f hf t (nat_mul_small (p ^ n) hx)
  rw [composition_nat_mul hp ht hroot f hf hft ha hx, ← mul_add, Nat.cast_pow, norm_mul,
    norm_mul, norm_pow, mul_pow, sq (‖(p : K)‖ ^ n), mul_assoc] at h
  exact le_of_mul_le_mul_left h (pow_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) n)

/-- Inverse identity on the full small ball, including the dyadic case.
Only the product law for the logarithm is assumed. -/
theorem log_exp (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (hft : f t ≠ 0) (hsmall : ‖(p : K)‖ < 1)
    (ha : Kernel.AdditiveOnUnits (logSeries (K := K))) (a : K) (ha' : ‖a‖ < ‖f t‖) :
    logSeries (∑' n : ℕ, a ^ n / (n.factorial : K)) = a := by
  let x := a / f t
  have hx : ‖x‖ < 1 := by
    rw [show x = _ by rfl, norm_div, div_lt_one (norm_pos_iff.mpr hft)]
    exact ha'
  have he : f t * x = a := mul_div_cancel₀ _ hft
  change logSeries (E a) = a
  rw [← he, exp_eq hp ht hroot f hf hx, generic hp ht hroot f hf _ (in_domain p f hf t hx),
    scaled_inverse hp ht hroot f hf hft hsmall ha hx, neg_mul_neg]

/-- Surjectivity with the inverse identity discharged. -/
theorem generic_surjective [IsAlgClosed K] (hp : p.Prime) (ht : t ≠ 0)
    (hroot : (1 + t) ^ p = 1) (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (hft : f t ≠ 0)
    (ha : Kernel.AdditiveOnUnits (logSeries (K := K)))
    (hsmall : ‖(p : K)‖ < 1) (y : K) :
    ∃ x : K, ‖f t * x‖ < 1 ∧ L p f t x = y :=
  Fibres.generic_surjective hp ht hroot f hf hft ha
    (log_exp hp ht hroot f hf hft hsmall ha) hsmall y

end Exponential

end Interpolation.Inverse
