import Interpolation.Kummer
import Interpolation.Exponential

/-!
# The two analytic forms of the first chart

The same integral equation specializes to a Kummer equation with the
exponential Taylor series on one fibre and to Artin–Schreier on the other.
Convergence of the series is recorded using HasSum before passing to tsum.
-/

namespace Interpolation.Chart

open Coefficients IsLocalRing

variable {p : ℕ} {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
variable [CharP (ResidueField R) p] {t : R}

section Generic

variable {K : Type*} [NormedField K] [CharZero K]

/-- The nonconstant terms of the exponential series after multiplication
by the pth power of the parameter. -/
theorem term (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hft : f t ≠ 0) (y : K) (n : ℕ) :
    (-(p : K) * f t * y) ^ (n + 1) / ((n + 1).factorial : K) =
      f t ^ p * (f (Exponential.coefficient p t (cycloUnit p t) (n + 1)) * y ^ (n + 1)) := by
  have hu := cyclo_residue hp ht hroot
  have hunit := (residue_ne_zero_iff_isUnit (cycloUnit p t)).mp (by simp [hu])
  rw [Exponential.map_coefficient f hp (cyclo_ramification hp ht hroot) hunit hft,
    mul_pow (-(p : K) * f t) y]
  have hfac : ((n + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- The usual exponential series converges here, and its sum is
one plus the scaled integral series. -/
theorem exp_hasSum [CompleteSpace K] (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (hft : f t ≠ 0)
    (y : K) (hy : ‖(p : K) * y‖ < 1) :
    HasSum (fun n : ℕ => (-(p : K) * f t * y) ^ n / (n.factorial : K))
      (1 + f t ^ p * ∑' n : ℕ, f (Exponential.coefficient p t (cycloUnit p t) n) * y ^ n) := by
  have hs := (Exponential.summable p f hf t (cycloUnit p t) y hy).hasSum
  have h := (hasSum_ite_eq (0 : ℕ) (1 : K)).add (hs.mul_left (f t ^ p))
  have heq : (fun n : ℕ => (-(p : K) * f t * y) ^ n / (n.factorial : K)) =
      (fun n : ℕ => (if n = 0 then 1 else 0) +
        f t ^ p * (f (Exponential.coefficient p t (cycloUnit p t) n) * y ^ n)) := by
    funext n
    cases n with
    | zero => simp [Exponential.coefficient]
    | succ n =>
      simpa only [Nat.succ_ne_zero, if_false, zero_add] using
        term hp ht hroot f hft y n
  rw [heq]
  exact h

/-- The generic analytic equation, with the Taylor series written out. -/
theorem generic_iff [CompleteSpace K] (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (hft : f t ≠ 0)
    (x y : K) (hy : ‖(p : K) * y‖ < 1) :
    (Kummer.normalized t p).eval₂ f x =
      (∑' n : ℕ, f (Exponential.coefficient p t (cycloUnit p t) n) * y ^ n) ↔
    (1 + f t * x) ^ p = (∑' n : ℕ, (-(p : K) * f t * y) ^ n / (n.factorial : K)) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← Kummer.chart ht hroot f x, (exp_hasSum hp ht hroot f hf hft y hy).tsum_eq,
    add_right_inj, mul_right_inj' (pow_ne_zero p hft)]

end Generic

section Special

variable {S : Type*} [NormedCommRing S]

/-- The specialized series has just its linear term. No size condition on y
or completeness assumption on the target is needed. -/
theorem special_hasSum (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* S) (hft : f t = 0) (y : S) :
    HasSum (fun n : ℕ => f (Exponential.coefficient p t (cycloUnit p t) n) * y ^ n) y := by
  have heq : (fun n : ℕ => f (Exponential.coefficient p t (cycloUnit p t) n) * y ^ n) =
      (fun n : ℕ => if n = 1 then y else 0) := by
    funext n
    have h := congrArg (PowerSeries.coeff n) (Exponential.cyclo_reduce_series f hp ht hroot hft)
    rw [PowerSeries.coeff_map, Exponential.series, PowerSeries.coeff_mk, PowerSeries.coeff_X] at h
    rw [h]
    by_cases hn : n = 1 <;> simp [hn]
  rw [heq]
  exact hasSum_ite_eq 1 y

/-- Killing the parameter forces characteristic p, so the very same
integral equation becomes Artin–Schreier on the whole special fibre. -/
theorem special_iff [Nontrivial S] (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* S) (hft : f t = 0) (x y : S) :
    (Kummer.normalized t p).eval₂ f x =
      (∑' n : ℕ, f (Exponential.coefficient p t (cycloUnit p t) n) * y ^ n) ↔
    x ^ p - x = y := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : S) = 0 := by
    have h := congrArg f (Kummer.linear_coefficient ht hroot)
    rw [map_mul, map_pow, hft, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), zero_mul,
      map_natCast] at h
    exact h.symm
  letI : CharP S p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
  rw [← Polynomial.eval_map, Kummer.special_fibre f hft, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, (special_hasSum hp ht hroot f hft y).tsum_eq]

end Special

end Interpolation.Chart
