import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integral coefficients of the normalized logarithm

The sign convention is `-log(1 + t X) / t`.  We construct the coefficients
in a local ring itself and identify them in characteristic zero by clearing
denominators.  We use `t^(p-1) = p * u`, where `u` reduces to `-1`.
-/

namespace Interpolation.Coefficients

open Filter IsLocalRing

/-- The order of the coefficient of degree `n > 0`. -/
def exponent (p n : ℕ) : ℕ := n - 1 - (p - 1) * padicValNat p n

variable {p n : ℕ}

private theorem lower_bound (hp : p.Prime) (k : ℕ) :
    p + 2 * ((p - 1) * k) ≤ p ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 2 ≤ p ^ (k + 1) := hp.two_le.trans (Nat.le_self_pow (by omega) p)
    rw [pow_succ _ (k + 1), Nat.mul_succ (p - 1)]
    nlinarith [Nat.sub_add_cancel hp.pos, Nat.mul_le_mul_right (p - 1) h]

/-- No truncation occurs in the natural number subtraction. -/
theorem loss_le (hp : p.Prime) (hn : 0 < n) :
    (p - 1) * padicValNat p n ≤ n - 1 := by
  have h : p ^ padicValNat p n ≤ n := Nat.le_of_dvd hn pow_padicValNat_dvd
  cases hv : padicValNat p n with
  | zero => simp
  | succ k =>
    rw [hv] at h
    rw [Nat.mul_succ]
    have := (lower_bound hp k).trans h
    omega

theorem exponent_eq (hp : p.Prime) (hn : 0 < n) :
    (exponent p n : ℤ) = (n : ℤ) - 1 - ((p : ℤ) - 1) * padicValNat p n := by
  unfold exponent
  rw [Nat.cast_sub (loss_le hp hn), Nat.cast_sub hn, Nat.cast_mul, Nat.cast_sub hp.pos,
    Nat.cast_one]

/-- A uniform linear estimate, including the dyadic case. -/
theorem growth (hp : p.Prime) (n : ℕ) : n ≤ p + 2 * exponent p n := by
  have hp2 := hp.two_le
  by_cases hn : n = 0
  · simp [hn]
  have h : p ^ padicValNat p n ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  unfold exponent
  cases hv : padicValNat p n with
  | zero => rw [Nat.mul_zero]; omega
  | succ k =>
    rw [hv] at h
    rw [Nat.mul_succ]
    have := (lower_bound hp k).trans h
    omega

theorem exponent_tendsto (hp : p.Prime) : Tendsto (exponent p) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  refine eventually_atTop.mpr ⟨p + 2 * b, ?_⟩
  intro n hn
  have := growth hp n
  omega

theorem exponent_zero_iff (hp : p.Prime) (hn : 0 < n) :
    exponent p n = 0 ↔ n = 1 ∨ n = p := by
  constructor
  · intro h
    have hg := growth hp n
    by_cases hnp : n = p
    · exact Or.inr hnp
    have hlt : n < p := by omega
    have hv := padicValNat.eq_zero_of_not_dvd (show ¬ p ∣ n from
      fun hd => hlt.not_ge (Nat.le_of_dvd hn hd))
    simp [exponent, hv] at h
    omega
  · rintro (rfl | rfl)
    · simp [exponent]
    · simp [exponent, padicValNat.self hp.one_lt]

/-- Prime-to-`p` part of the denominator. -/
def freePart (p n : ℕ) : ℕ := n / p ^ padicValNat p n

theorem freePart_spec (p n : ℕ) : p ^ padicValNat p n * freePart p n = n :=
  Nat.mul_div_cancel' pow_padicValNat_dvd

theorem prime_not_dvd_freePart (hp : p.Prime) (hn : 0 < n) : ¬ p ∣ freePart p n := by
  letI : Fact p.Prime := ⟨hp⟩
  intro h
  apply pow_succ_padicValNat_not_dvd (p := p) hn.ne'
  rw [pow_succ]
  have hh := mul_dvd_mul_left (p ^ padicValNat p n) h
  rwa [freePart_spec] at hh

section Ring

variable {R : Type*} [CommRing R]

/-- The factor left after division by the exact power of `t`. -/
noncomputable def factor (p : ℕ) (u : R) (n : ℕ) : R :=
  (-1) ^ n * u ^ padicValNat p n * Ring.inverse (freePart p n : R)

/-- An integral candidate for the coefficient, including the zero constant term. -/
noncomputable def coefficient (p : ℕ) (t u : R) (n : ℕ) : R :=
  if n = 0 then 0 else t ^ exponent p n * factor p u n

noncomputable def series (p : ℕ) (t u : R) : PowerSeries R :=
  PowerSeries.mk (coefficient p t u)

variable {t u : R}

theorem coefficient_one (p : ℕ) (t u : R) : coefficient p t u 1 = -1 := by
  simp [coefficient, exponent, factor, freePart, Ring.inverse_one]

theorem coefficient_prime (hp : p.Prime) (t u : R) :
    coefficient p t u p = (-1) ^ p * u := by
  simp [coefficient, exponent, factor, freePart, hp.ne_zero, padicValNat.self hp.one_lt,
    Nat.div_self hp.pos, Ring.inverse_one]

variable [IsLocalRing R] [CharP (ResidueField R) p]

theorem freePart_unit (hp : p.Prime) (hn : 0 < n) :
    IsUnit (freePart p n : R) := by
  rw [← residue_ne_zero_iff_isUnit, map_natCast, ne_eq, CharP.cast_eq_zero_iff _ p]
  exact prime_not_dvd_freePart hp hn

theorem factor_unit (hp : p.Prime) (hn : 0 < n) (hu : residue R u = -1) :
    IsUnit (factor p u n) := by
  have h : IsUnit u := (residue_ne_zero_iff_isUnit _).mp (by simp [hu])
  exact ((isUnit_one.neg.pow n).mul (h.pow _)).mul (freePart_unit (R := R) hp hn).ringInverse

/-- The denominator-clearing identity for the logarithmic coefficient. -/
theorem coefficient_mul (hp : p.Prime) (hn : 0 < n)
    (ht : t ^ (p - 1) = (p : R) * u) :
    coefficient p t u n * (n : R) = (-1) ^ n * t ^ (n - 1) := by
  have hn' : (n : R) = (p : R) ^ padicValNat p n * (freePart p n : R) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, freePart_spec]
  have he : exponent p n + (p - 1) * padicValNat p n = n - 1 := Nat.sub_add_cancel (loss_le hp hn)
  rw [coefficient, if_neg hn.ne', factor, hn']
  calc
    _ = (-1) ^ n * (t ^ exponent p n * ((p : R) * u) ^ padicValNat p n) *
        (Ring.inverse (freePart p n : R) * (freePart p n : R)) := by
          rw [mul_pow]
          ring
    _ = _ := by
      rw [Ring.inverse_mul_cancel _ (freePart_unit (R := R) hp hn), mul_one, ← ht,
        ← pow_mul, ← pow_add, he]

/-- In a characteristic-zero field these are exactly the Taylor coefficients. -/
theorem map_coefficient {K : Type*} [Field K] [CharZero K] (ι : R →+* K)
    (hp : p.Prime) (hn : 0 < n) (ht : t ^ (p - 1) = (p : R) * u) :
    ι (coefficient p t u n) = (-1 : K) ^ n * ι t ^ (n - 1) / (n : K) := by
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hn.ne')).mpr
  simpa only [map_mul, map_natCast, map_pow, map_neg, map_one] using
    congrArg ι (coefficient_mul hp hn ht)

omit [IsLocalRing R] [CharP (ResidueField R) p] in
/-- Every prescribed power divides the entire tail, with explicit cutoff. -/
theorem tail_dvd (hp : p.Prime) (t u : R) (b : ℕ) (hn : p + 2 * b ≤ n) :
    t ^ b ∣ coefficient p t u n := by
  have := growth hp n
  have := hp.two_le
  rw [coefficient, if_neg (by omega : n ≠ 0)]
  exact dvd_mul_of_dvd_left (pow_dvd_pow t (by omega)) _

theorem residue_t (hp : p.Prime) (ht : t ^ (p - 1) = (p : R) * u) :
    residue R t = 0 := by
  have h : residue R t ^ (p - 1) = 0 := by
    rw [← map_pow, ht, map_mul, map_natCast, CharP.cast_eq_zero _ p, zero_mul]
  exact (pow_eq_zero_iff (Nat.sub_ne_zero_of_lt hp.one_lt)).mp h

/-- Exact order as a divisibility equivalence, without assuming the ring is a DVR. -/
theorem pow_dvd_coefficient_iff [IsDomain R] [CharZero R] (hp : p.Prime) (hn : 0 < n)
    (ht : t ^ (p - 1) = (p : R) * u) (hu : residue R u = -1) (b : ℕ) :
    t ^ b ∣ coefficient p t u n ↔ b ≤ exponent p n := by
  have hnu : ¬ IsUnit t := by
    rw [← residue_ne_zero_iff_isUnit, residue_t hp ht]
    simp
  have hnt : t ≠ 0 := by
    intro hz
    have hu' := (residue_ne_zero_iff_isUnit u).mp (by simp [hu])
    have hpos := hp.two_le
    rw [hz, zero_pow (by omega : p - 1 ≠ 0)] at ht
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) hu'.ne_zero ht.symm
  rw [coefficient, if_neg hn.ne', (factor_unit hp hn hu).dvd_mul_right,
    pow_dvd_pow_iff hnt hnu]

section
omit [IsLocalRing R] [CharP (ResidueField R) p]
variable {S : Type*} [CommRing S]

private theorem sign_prime (hp : p.Prime) (hp0 : (p : S) = 0) :
    (-1 : S) ^ p = -1 := by
  by_cases h : p = 2
  · have hh : (2 : S) = 0 := by
      simpa only [h, Nat.cast_two] using hp0
    have hneg : (-1 : S) = 1 := by
      rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two, hh]
    rw [hneg, one_pow]
  · exact (hp.odd_of_ne_two h).neg_one_pow

theorem reduce_coefficient (π : R →+* S) (hp : p.Prime)
    (ht : t ^ (p - 1) = (p : R) * u) (hzero : π t = 0) (hu : π u = -1) (n : ℕ) :
    π (coefficient p t u n) =
      (if n = p then 1 else 0) - (if n = 1 then 1 else 0) := by
  have hp0 : (p : S) = 0 := by
    have h := congrArg π ht
    rw [map_pow, hzero, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), map_mul,
      map_natCast, hu, mul_neg_one] at h
    exact neg_eq_zero.mp h.symm
  by_cases hn : n = 0
  · simp [hn, coefficient, hp.ne_zero.symm]
  by_cases ho : n = 1
  · simp [ho, hp.ne_one.symm, coefficient_one]
  by_cases hnp : n = p
  · rw [hnp, coefficient_prime hp, map_mul, map_pow, map_neg, map_one, sign_prime hp hp0, hu]
    simp [hp.ne_one]
  have hpos : exponent p n ≠ 0 := by
    rw [ne_eq, exponent_zero_iff hp (Nat.pos_of_ne_zero hn)]
    simp [ho, hnp]
  rw [coefficient, if_neg hn, map_mul, map_pow, hzero, zero_pow hpos]
  simp [ho, hnp]

/-- The reduction works in every quotient in which the parameter vanishes
and the unit becomes minus one, including quotients with nilpotents. -/
theorem reduce_series (π : R →+* S) (hp : p.Prime)
    (ht : t ^ (p - 1) = (p : R) * u) (hzero : π t = 0) (hu : π u = -1) :
    PowerSeries.map π (series p t u) = PowerSeries.X ^ p - PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, series, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X, reduce_coefficient π hp ht hzero hu]

end

theorem residue_coefficient (hp : p.Prime)
    (ht : t ^ (p - 1) = (p : R) * u) (hu : residue R u = -1) (n : ℕ) :
    residue R (coefficient p t u n) =
      (if n = p then 1 else 0) - (if n = 1 then 1 else 0) :=
  reduce_coefficient (residue R) hp ht (residue_t hp ht) hu n

/-- Equality of formal power series over the residue field, also for `p = 2`. -/
theorem residue_series (hp : p.Prime)
    (ht : t ^ (p - 1) = (p : R) * u) (hu : residue R u = -1) :
    PowerSeries.map (residue R) (series p t u) = PowerSeries.X ^ p - PowerSeries.X :=
  reduce_series (residue R) hp ht (residue_t hp ht) hu

end Ring

section Cyclotomic

variable {R : Type*} [CommRing R] {t : R}

/-- The cyclotomic unit written as a finite binomial sum.
Division by `p` in the summand is natural number division. -/
def cycloUnit (p : ℕ) (t : R) : R :=
  -(∑ k ∈ Finset.Ioo 0 p, t ^ (k - 1) * ((p.choose k / p : ℕ) : R))

theorem cyclo_ramification [IsDomain R] (hp : p.Prime) (ht : t ≠ 0)
    (hroot : (1 + t) ^ p = 1) :
    t ^ (p - 1) = (p : R) * cycloUnit p t := by
  have hsum : t * (-cycloUnit p t) =
      ∑ k ∈ Finset.Ioo 0 p, t ^ k * ((p.choose k / p : ℕ) : R) := by
    rw [cycloUnit, neg_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hpos := (Finset.mem_Ioo.mp hk).1
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos]
  rw [add_comm, add_pow_prime_eq hp] at hroot
  simp only [one_pow, mul_one, ← hsum, mul_neg] at hroot
  apply mul_left_cancel₀ ht
  rw [← pow_succ', Nat.sub_add_cancel hp.pos]
  linear_combination hroot

theorem map_cycloUnit {S : Type*} [CommRing S] (π : R →+* S)
    (hp : p.Prime) (hzero : π t = 0) : π (cycloUnit p t) = -1 := by
  have hmem : 1 ∈ Finset.Ioo 0 p := Finset.mem_Ioo.mpr ⟨by decide, hp.one_lt⟩
  rw [cycloUnit, map_neg, map_sum, Finset.sum_eq_single_of_mem 1 hmem]
  · simp [Nat.div_self hp.pos]
  · intro k hk hne
    have hpos := (Finset.mem_Ioo.mp hk).1
    rw [map_mul, map_pow, hzero, zero_pow (by omega : k - 1 ≠ 0), zero_mul]

/-- Specialization along any ring map killing the cyclotomic parameter.
In particular, this proves the congruence modulo the parameter itself. -/
theorem cyclo_reduce_series [IsDomain R] {S : Type*} [CommRing S] (π : R →+* S)
    (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1) (hzero : π t = 0) :
    PowerSeries.map π (series p t (cycloUnit p t)) = PowerSeries.X ^ p - PowerSeries.X :=
  reduce_series π hp (cyclo_ramification hp ht hroot) hzero (map_cycloUnit π hp hzero)

variable [IsLocalRing R] [CharP (ResidueField R) p]

theorem cyclo_residue [IsDomain R] (hp : p.Prime) (ht : t ≠ 0)
    (hroot : (1 + t) ^ p = 1) : residue R (cycloUnit p t) = -1 :=
  map_cycloUnit (residue R) hp (residue_t hp (cyclo_ramification hp ht hroot))

/-- At every nontrivial `p`th root of unity `1+t`, the integral normalized
logarithm reduces to the Artin–Schreier polynomial. -/
theorem cyclo_series [IsDomain R] (hp : p.Prime) (ht : t ≠ 0)
    (hroot : (1 + t) ^ p = 1) :
    PowerSeries.map (residue R) (series p t (cycloUnit p t)) =
      PowerSeries.X ^ p - PowerSeries.X :=
  residue_series hp (cyclo_ramification hp ht hroot) (cyclo_residue hp ht hroot)

end Cyclotomic

end Interpolation.Coefficients
