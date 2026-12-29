import Interpolation.Estimates

/-!
# Integral divided exponential

For a nontrivial pth root of unity 1+t, we construct the coefficients of
(exp(-p t Y) - 1) / t^p inside the coefficient ring. Factoring out p^n
in degree n+1 gives convergence on the larger chart ‖pY‖ < 1.
-/

namespace Interpolation.Exponential

open Coefficients IsLocalRing

variable {p n : ℕ} {R : Type*} [CommRing R] {t u : R}

/-- Integral part of t^n / (n+1)! after canceling the p-primary denominator. -/
noncomputable def divided (p : ℕ) (t u : R) (n : ℕ) : R :=
  t ^ (n - (p - 1) * padicValNat p (n + 1).factorial) *
    u ^ padicValNat p (n + 1).factorial *
    Ring.inverse (freePart p (n + 1).factorial : R)

/-- What remains in degree n+1 after the visible p^n is removed. -/
noncomputable def boundedPart (p : ℕ) (t u : R) (n : ℕ) : R :=
  (-1) ^ (n + 1) * Ring.inverse u * divided p t u n

noncomputable def coefficient (p : ℕ) (t u : R) : ℕ → R
  | 0 => 0
  | n + 1 => boundedPart p t u n * (p : R) ^ n

noncomputable def series (p : ℕ) (t u : R) : PowerSeries R :=
  PowerSeries.mk (coefficient p t u)

theorem coefficient_one (p : ℕ) (t u : R) :
    coefficient p t u 1 = -Ring.inverse u := by
  simp [coefficient, boundedPart, divided, Nat.factorial_one, freePart, Ring.inverse_one]

theorem tail_dvd (p : ℕ) (t u : R) (b : ℕ) (h : b ≤ n) :
    (p : R) ^ b ∣ coefficient p t u (n + 1) := by
  rw [coefficient]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _

/-- This congruence works even for nonreduced targets in characteristic p. -/
theorem reduce_series {S : Type*} [CommRing S] (π : R →+* S) (p : ℕ)
    (hp0 : (p : S) = 0) (hu : IsUnit u) (hu' : π u = -1) (t : R) :
    PowerSeries.map π (series p t u) = PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, series, PowerSeries.coeff_mk, PowerSeries.coeff_X]
  match n with
  | 0 => simp [coefficient]
  | 1 =>
    have h := congrArg π (Ring.inverse_mul_cancel _ hu)
    rw [map_mul, hu', mul_neg_one, map_one] at h
    rw [coefficient_one, map_neg, h, if_pos rfl]
  | n + 2 =>
    rw [coefficient, map_mul, map_pow, map_natCast, hp0, zero_pow (Nat.succ_ne_zero n),
      mul_zero, if_neg (by omega)]

/-- Convergence of the actual integral power series for any contractive map. -/
theorem summable {A : Type*} [NormedCommRing A] [NormOneClass A] [CompleteSpace A]
    (p : ℕ) (f : R →+* A) (hf : ∀ a, ‖f a‖ ≤ 1) (t u : R) (y : A)
    (hy : ‖(p : A) * y‖ < 1) :
    Summable fun n : ℕ => f (coefficient p t u n) * y ^ n := by
  rw [← summable_nat_add_iff 1]
  apply (Estimates.exponential y ((p : A) * y)
    (fun n => f (boundedPart p t u n)) (fun _ => hf _) hy).congr
  intro n
  dsimp only
  rw [coefficient, map_mul, map_pow, map_natCast, mul_pow, pow_succ]
  ring

section Local

variable [IsLocalRing R] [CharP (ResidueField R) p]

theorem divided_mul (hp : p.Prime) (ht : t ^ (p - 1) = (p : R) * u) (n : ℕ) :
    divided p t u n * ((n + 1).factorial : R) = t ^ n := by
  letI : Fact p.Prime := ⟨hp⟩
  let k := padicValNat p (n + 1).factorial
  let m := freePart p (n + 1).factorial
  have hm : IsUnit (m : R) := freePart_unit hp (Nat.factorial_pos _)
  have he : n - (p - 1) * k + (p - 1) * k = n :=
    Nat.sub_add_cancel (Estimates.factorial_bound n)
  have hf : ((n + 1).factorial : R) = (p : R) ^ k * (m : R) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, freePart_spec]
  rw [hf]
  calc
    _ = t ^ (n - (p - 1) * k) * ((p : R) * u) ^ k *
        (Ring.inverse (m : R) * (m : R)) := by
          unfold divided k m
          rw [mul_pow]
          ring
    _ = _ := by
      rw [Ring.inverse_mul_cancel _ hm, mul_one, ← ht, ← pow_mul, ← pow_add, he]

/-- Clearing denominators identifies the integral coefficients intrinsically. -/
theorem coefficient_mul (hp : p.Prime) (ht : t ^ (p - 1) = (p : R) * u)
    (hu : IsUnit u) (n : ℕ) :
    coefficient p t u (n + 1) * (((n + 1).factorial : R) * t ^ p) =
      (-(p : R) * t) ^ (n + 1) := by
  have htp : t ^ p = (p : R) * u * t := by
    rw [← ht, ← pow_succ, Nat.sub_add_cancel hp.pos]
  rw [coefficient, boundedPart, htp]
  calc
    _ = (-1 : R) ^ (n + 1) * (p : R) ^ (n + 1) * t *
        (divided p t u n * ((n + 1).factorial : R)) *
        (Ring.inverse u * u) := by ring
    _ = _ := by
      rw [divided_mul hp ht, Ring.inverse_mul_cancel _ hu, mul_one, neg_eq_neg_one_mul (p : R),
        mul_pow, mul_pow, pow_succ t]
      ring

/-- Taylor coefficient identity in any characteristic-zero field receiving
the local ring and in which the image of the parameter is nonzero. -/
theorem map_coefficient {K : Type*} [Field K] [CharZero K] (ι : R →+* K)
    (hp : p.Prime) (ht : t ^ (p - 1) = (p : R) * u) (hu : IsUnit u) (ht' : ι t ≠ 0)
    (n : ℕ) :
    ι (coefficient p t u (n + 1)) =
      (-(p : K) * ι t) ^ (n + 1) / (((n + 1).factorial : K) * ι t ^ p) := by
  apply (eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (pow_ne_zero _ ht'))).mpr
  simpa only [map_mul, map_pow, map_natCast, map_neg] using
    congrArg ι (coefficient_mul hp ht hu n)

theorem residue_series (hu : residue R u = -1) (t : R) :
    PowerSeries.map (residue R) (series p t u) = PowerSeries.X :=
  reduce_series _ p (CharP.cast_eq_zero _ p)
    ((residue_ne_zero_iff_isUnit _).mp (by simp [hu])) hu t

/-- For a nontrivial pth root of unity 1+t, the divided exponential
specializes to the identity along every ring map annihilating t. -/
theorem cyclo_reduce_series [IsDomain R] {S : Type*} [CommRing S] (π : R →+* S)
    (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1) (hzero : π t = 0) :
    PowerSeries.map π (series p t (cycloUnit p t)) = PowerSeries.X := by
  have hu := map_cycloUnit π hp hzero
  have hu' := cyclo_residue hp ht hroot
  have hunit := (residue_ne_zero_iff_isUnit (cycloUnit p t)).mp (by simp [hu'])
  have hp0 : (p : S) = 0 := by
    have h := congrArg π (cyclo_ramification hp ht hroot)
    rw [map_pow, hzero, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), map_mul,
      map_natCast, hu, mul_neg_one] at h
    exact neg_eq_zero.mp h.symm
  exact reduce_series π p hp0 hunit hu t

end Local

end Interpolation.Exponential
