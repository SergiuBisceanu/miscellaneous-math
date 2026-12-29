import Interpolation.Coefficients
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Estimates for both divided series in a complete normed ring.
The parameter is allowed to vanish on part of the spectrum. -/

namespace Interpolation.Estimates

open Coefficients

variable {p : ℕ}

private theorem digit_zero (b : ℕ) (l : List ℕ) (h : l.sum = 0) : Nat.ofDigits b l = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons] at h
    rw [Nat.ofDigits_cons, ih (by omega), show a = 0 by omega]
    simp

/-- In degree n+1 the factorial costs at most n powers of the parameter. -/
theorem factorial_bound [Fact p.Prime] (n : ℕ) :
    (p - 1) * padicValNat p (n + 1).factorial ≤ n := by
  rw [sub_one_mul_padicValNat_factorial]
  have h : (p.digits (n + 1)).sum ≠ 0 := by
    intro he
    have := digit_zero p _ he
    rw [Nat.ofDigits_digits] at this
    omega
  omega

/-- A polynomial majorant for the loss coming from division by n. -/
theorem loss_bound (hp : 1 < p) {A : ℝ} (hA : 0 ≤ A) :
    ∃ d : ℕ, ∀ n : ℕ, 0 < n →
      A ^ ((p - 1) * padicValNat p n) ≤ (n : ℝ) ^ d := by
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (A ^ (p - 1)) (show (1 : ℝ) < p by exact_mod_cast hp)
  refine ⟨d, fun n hn => ?_⟩
  have hv : (p : ℝ) ^ padicValNat p n ≤ (n : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hn (pow_padicValNat_dvd (p := p))
  rw [pow_mul]
  refine le_trans (pow_le_pow_left₀ (by positivity) hd.le _) ?_
  rw [← pow_mul, mul_comm d, pow_mul]
  exact pow_le_pow_left₀ (by positivity) hv _

variable {R : Type*} [NormedCommRing R] [NormOneClass R] [CompleteSpace R]

/-- Summability on the larger chart ‖py‖ < 1. In degree n+1 the bounded
factor is (−1)^(n+1) (p/λ^(p−1)) λ^n / (n+1)! after cancellation. -/
theorem exponential (y py : R) (v : ℕ → R)
    (hv : ∀ n, ‖v n‖ ≤ 1) (hy : ‖py‖ < 1) :
    Summable fun n : ℕ => v n * y * py ^ n := by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hy).mul_left ‖y‖)
  intro n
  apply (norm_mul_le _ _).trans
  refine mul_le_mul ?_ (norm_pow_le _ _) (norm_nonneg _) (norm_nonneg _)
  simpa only [one_mul] using
    (norm_mul_le (v n) y).trans (mul_le_mul_of_nonneg_right (hv n) (norm_nonneg _))

omit [CompleteSpace R] in
/-- Absolute convergence on the entire domain, for any contractive
specialization of the integral coefficient ring. -/
theorem logarithm_norm {O : Type*} [CommRing O] (hp : p.Prime) (f : O →+* R)
    (hf : ∀ a, ‖f a‖ ≤ 1) (t u : O) (x : R) (hx : ‖f t * x‖ < 1) :
    Summable fun n : ℕ => ‖f (coefficient p t u n) * x ^ n‖ := by
  obtain ⟨r, hr, hr'⟩ := exists_between hx
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hr
  let A := ‖x‖ / r
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨d, hd⟩ := loss_bound hp.one_lt hA
  have hg := summable_pow_mul_geometric_of_norm_lt_one d
    (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hr0])
  rw [← summable_nat_add_iff 1]
  apply Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr (hg.mul_left A))
  intro i
  rw [norm_norm]
  let n := i + 1
  let j := (p - 1) * padicValNat p n
  let k := exponent p n
  have hn : 0 < n := Nat.succ_pos _
  have hkj : k + (j + 1) = n := by
    have : j ≤ n - 1 := loss_le hp hn
    change n - 1 - j + (j + 1) = n
    omega
  change ‖f (coefficient p t u n) * x ^ n‖ ≤ A * ((n : ℝ) ^ d * r ^ n)
  have he : f (coefficient p t u n) * x ^ n =
      f (factor p u n) * (f t * x) ^ k * x ^ (j + 1) := by
    rw [coefficient, if_neg hn.ne', map_mul, map_pow, mul_comm (f t ^ _), mul_pow,
        mul_assoc (f (factor _ _ _)) (_ * _), mul_assoc, mul_assoc (f t ^ k), ← pow_add, hkj]
  rw [he]
  calc
    _ ≤ (1 * r ^ k) * ‖x‖ ^ (j + 1) := by
      apply (norm_mul_le _ _).trans
      refine mul_le_mul ?_ (norm_pow_le _ _) (norm_nonneg _) (by positivity)
      exact (norm_mul_le _ _).trans (mul_le_mul (hf _) ((norm_pow_le _ _).trans
        (pow_le_pow_left₀ (norm_nonneg _) hr.le k)) (norm_nonneg _) zero_le_one)
    _ = A * (A ^ j * r ^ n) := by
      conv_rhs => rw [← hkj, pow_add, pow_succ r]
      unfold A
      rw [one_mul, pow_succ, div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hd n hn) (by positivity)) hA

theorem logarithm {O : Type*} [CommRing O] (hp : p.Prime) (f : O →+* R)
    (hf : ∀ a, ‖f a‖ ≤ 1) (t u : O) (x : R) (hx : ‖f t * x‖ < 1) :
    Summable fun n : ℕ => f (coefficient p t u n) * x ^ n :=
  (logarithm_norm hp f hf t u x hx).of_norm

end Interpolation.Estimates
