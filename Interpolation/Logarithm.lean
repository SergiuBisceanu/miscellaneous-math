import Interpolation.Binomial
import Interpolation.Product
import Interpolation.SmallBall
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The product formula for the convergent logarithm

Divide the binomial expansion of z^(p^n) - 1 by p^n. Its term in
degree k > 0 is bounded by the norm of the k-th logarithm term,
uniformly in n. Tannery's theorem identifies the limit of the power
quotients, and multiplication of principal units gives additivity.
-/

namespace Interpolation.Logarithm

open Filter Topology IsUltrametricDist Coefficients IsLocalRing Fibres

variable {p : ℕ} {K : Type*} [NormedField K] [CharZero K]

private def term (p : ℕ) (z : K) (n k : ℕ) : K :=
  ((p ^ n - 1).choose (k - 1) : K) * (z - 1) ^ k / (k : K)

private theorem expansion (hp : p.Prime) (z : K) (n : ℕ) :
    ∑' k, term p z n k = (z ^ (p ^ n) - 1) / (p : K) ^ n := by
  rw [tsum_eq_sum (s := Finset.range (p ^ n + 1))]
  · have e := add_pow (z - 1) (1 : K) (p ^ n)
    simp only [sub_add_cancel, one_pow, mul_one, Finset.sum_range_succ',
      pow_zero, Nat.choose_zero_right, Nat.cast_one] at e
    rw [e, add_sub_cancel_right, div_eq_mul_inv, Finset.sum_mul, Finset.sum_range_succ',
      show term p z n 0 = 0 by simp [term], add_zero]
    apply Finset.sum_congr rfl
    intro m _
    have hcast : ((m + 1 : ℕ) : K) * ((p ^ n).choose (m + 1) : K) =
        (p : K) ^ n * ((p ^ n - 1).choose m : K) := by
      exact_mod_cast Binomial.choose_succ hp n m
    have hm : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hpn := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero : (p : K) ≠ 0)
    rw [term, Nat.add_sub_cancel, ← div_eq_mul_inv, div_eq_div_iff hm hpn]
    linear_combination -(z - 1) ^ (m + 1) * hcast
  · intro k hk
    have hq := pow_pos hp.pos n
    rw [Finset.mem_range] at hk
    simp [term, Nat.choose_eq_zero_of_lt (by omega : p ^ n - 1 < k - 1)]

variable [IsUltrametricDist K] [CompleteSpace K]

theorem limit_of_summable (hp : p.Prime) (hsmall : ‖(p : K)‖ < 1) (z : K)
    (hs : Summable (fun k : ℕ => ‖(-1 : K) ^ (k + 1) * (z - 1) ^ k / (k : K)‖)) :
    Tendsto (fun n : ℕ => (z ^ (p ^ n) - 1) / (p : K) ^ n) atTop (𝓝 (logSeries z)) := by
  simp_rw [← expansion hp]
  unfold logSeries
  refine tendsto_tsum_of_dominated_convergence (f := term p z) hs ?_ ?_
  · intro k
    cases k with
    | zero => simp [term]
    | succ k =>
      have h := ((Binomial.choose_limit hp hsmall k).mul_const
        ((z - 1) ^ (k + 1))).div_const ((k + 1 : ℕ) : K)
      simpa only [term, Nat.add_sub_cancel, Nat.succ_eq_add_one, pow_succ (-1 : K) (k + 1),
        pow_succ (-1 : K) k, mul_neg_one, neg_neg] using h
  · refine Eventually.of_forall fun n k => ?_
    rw [term, norm_div, norm_div, norm_mul, norm_mul, norm_pow (-1 : K),
      norm_neg, norm_one, one_pow]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (norm_natCast_le_one _ _) (norm_nonneg _)) (norm_nonneg _)

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [CharP (ResidueField R) p]
    {t : R}

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem summable_norm (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (hft : f t ≠ 0)
    (z : K) (hz : ‖z - 1‖ < 1) :
    Summable (fun k : ℕ => ‖(-1 : K) ^ (k + 1) * (z - 1) ^ k / (k : K)‖) := by
  let x := (z - 1) / f t
  have he : f t * x = z - 1 := mul_div_cancel₀ _ hft
  have hs := (Estimates.logarithm_norm hp f hf t (cycloUnit p t) x
    (by rwa [he])).mul_left ‖-f t‖
  refine hs.congr fun k => ?_
  rw [← norm_mul]
  cases k with
  | zero => simp [coefficient]
  | succ k =>
    rw [map_coefficient f hp k.succ_pos (cyclo_ramification hp ht hroot), ← he,
      mul_pow, Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ (-1 : K) (k + 1),
      pow_succ (f t)]
    congr 1
    ring

theorem additive (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (hft : f t ≠ 0) (hsmall : ‖(p : K)‖ < 1) :
    Kernel.AdditiveOnUnits (logSeries (K := K)) :=
  Product.additive_of_limit hp hsmall fun z hz =>
    limit_of_summable hp hsmall z (summable_norm hp ht hroot f hf hft z hz)

theorem generic_kernel (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (hft : f t ≠ 0) (hsmall : ‖(p : K)‖ < 1) (x : K) :
    (‖f t * x‖ < 1 ∧ L p f t x = 0) ↔ ∃ n : ℕ, (1 + f t * x) ^ (p ^ n) = 1 :=
  SmallBall.generic_kernel hp ht hroot f hf hft hsmall (additive hp ht hroot f hf hft hsmall) x

end Interpolation.Logarithm
