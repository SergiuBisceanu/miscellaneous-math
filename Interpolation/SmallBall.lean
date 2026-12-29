import Interpolation.Fibres

/-!
# Injectivity on the small ball

In the integral coordinate the linear term is minus the identity. All
higher terms together have Lipschitz constant at most r on every closed
ball of radius r < 1 centered at zero.
-/

namespace Interpolation.SmallBall

open Coefficients Fibres IsLocalRing IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- One step of the geometric sum for the difference of two powers. -/
private theorem step {x y : K} {n : ℕ} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ^ n ≤ r)
    (ih : ‖x ^ n - y ^ n‖ ≤ ‖x - y‖) :
    ‖x ^ (n + 1) - y ^ (n + 1)‖ ≤ r * ‖x - y‖ := by
  rw [show x ^ (n + 1) - y ^ (n + 1) =
    x * (x ^ n - y ^ n) + y ^ n * (x - y) by ring]
  apply (norm_add_le_max _ _).trans
  rw [norm_mul, norm_mul, norm_pow]
  exact max_le (mul_le_mul hx ih (norm_nonneg _) ((norm_nonneg _).trans hx))
    (mul_le_mul_of_nonneg_right hy (norm_nonneg _))

theorem power_bound {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (n : ℕ) :
    ‖x ^ (n + 2) - y ^ (n + 2)‖ ≤ max ‖x‖ ‖y‖ * ‖x - y‖ := by
  have h : ∀ i : ℕ, ‖x ^ i - y ^ i‖ ≤ ‖x - y‖ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      simpa only [one_mul] using step hx.le (pow_le_one₀ (norm_nonneg _) hy.le) ih
  exact step (le_max_left _ _) (le_max_of_le_right
    (pow_le_of_le_one (norm_nonneg _) hy.le (Nat.succ_ne_zero n))) (h (n + 1))

variable [CompleteSpace K] {p : ℕ} {R : Type*} [CommRing R] {t : R}

/-- The nonlinear part is strictly contracting on every closed subdisc. -/
theorem nonlinear_bound (hp : p.Prime) (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (t : R)
    {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖L p f t x - L p f t y + (x - y)‖ ≤ max ‖x‖ ‖y‖ * ‖x - y‖ := by
  have hsmall : ∀ z : K, ‖z‖ < 1 → ‖f t * z‖ < 1 := by
    intro z hz
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans_lt hz
  have hsum : ∀ z : K, ‖z‖ < 1 →
      HasSum (fun n => f (coefficient p t (cycloUnit p t) n) * z ^ n) (L p f t z) :=
    fun z hz => (Estimates.logarithm hp f hf t (cycloUnit p t) z (hsmall z hz)).hasSum
  have h := ((hsum x hx).sub (hsum y hy)).add (hasSum_ite_eq (1 : ℕ) (x - y))
  have hpos : 0 ≤ max ‖x‖ ‖y‖ * ‖x - y‖ := by positivity
  rw [← h.tsum_eq]
  refine (norm_tsum_le _).trans (ciSup_le fun n => ?_)
  match n with
  | 0 => simpa [coefficient] using hpos
  | 1 =>
    rw [coefficient_one, map_neg, map_one, if_pos rfl, pow_one, pow_one]
    rw [show -1 * x - -1 * y + (x - y) = 0 by ring, norm_zero]
    exact hpos
  | n + 2 =>
    rw [if_neg (by omega : n + 2 ≠ 1), add_zero, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (power_bound hx hy n)

/-- Injectivity in the integral coordinate needs no logarithm identities. -/
theorem integral_injective (hp : p.Prime) (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (t : R) :
    Set.InjOn (L p f t) {x : K | ‖x‖ < 1} := by
  intro x hx y hy he
  have h := nonlinear_bound hp f hf t (x := x) (y := y) hx hy
  rw [he, sub_self, zero_add] at h
  by_contra hne
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    (max_lt hx hy)).not_ge h

variable [CharZero K] [IsDomain R] [IsLocalRing R] [CharP (ResidueField R) p]

/-- The usual logarithm is injective inside the radius of the first
nontrivial pth roots of unity. -/
theorem log_injective (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (hft : f t ≠ 0) :
    Set.InjOn logSeries {z : K | ‖z - 1‖ < ‖f t‖} := by
  have hcoord : ∀ z : K, ‖z - 1‖ < ‖f t‖ →
      ∃ x : K, ‖x‖ < 1 ∧ ‖f t * x‖ < 1 ∧ z = 1 + f t * x := by
    intro z hz
    refine ⟨(z - 1) / f t, ?_, ?_, ?_⟩
    · rw [norm_div, div_lt_one (norm_pos_iff.mpr hft)]
      exact hz
    · rw [mul_div_cancel₀ _ hft]
      exact hz.trans_le (hf _)
    · rw [mul_div_cancel₀ _ hft, add_sub_cancel]
  intro z hz w hw he
  obtain ⟨x, hx, hx', rfl⟩ := hcoord z hz
  obtain ⟨y, hy, hy', rfl⟩ := hcoord w hw
  rw [generic hp ht hroot f hf x hx', generic hp ht hroot f hf y hy'] at he
  have hxy := integral_injective hp f hf t (x₁ := x) (x₂ := y) hx hy
    (mul_left_cancel₀ (neg_ne_zero.mpr hft) he)
  rw [hxy]

/-- The only logarithm law used here is the product identity. -/
theorem generic_kernel (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (hft : f t ≠ 0) (hsmall : ‖(p : K)‖ < 1)
    (ha : Kernel.AdditiveOnUnits (logSeries (K := K))) (x : K) :
    (‖f t * x‖ < 1 ∧ L p f t x = 0) ↔ ∃ n : ℕ, (1 + f t * x) ^ (p ^ n) = 1 :=
  Fibres.generic_kernel hp ht hroot f hf hft hsmall ha (log_injective hp ht hroot f hf hft) x

end Interpolation.SmallBall
