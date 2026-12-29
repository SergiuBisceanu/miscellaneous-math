import Mathlib.FieldTheory.IsAlgClosed.Basic
import Interpolation.Chart
import Interpolation.Kernel

/-!
The actual values of the integral series over both fibres. The generic
identification uses only the Taylor coefficients. The kernel result
specifies the two standard input properties of the ordinary logarithm.
-/

namespace Interpolation.Fibres

open Coefficients IsLocalRing

variable {p : ℕ} {R : Type*} [CommRing R] [IsDomain R] {t : R}

/-- The sum of the integral series after scalar extension. -/
noncomputable def L {S : Type*} [NormedCommRing S] (p : ℕ) (f : R →+* S) (t : R) (x : S) : S :=
  ∑' n, f (coefficient p t (cycloUnit p t) n) * x ^ n

theorem special {S : Type*} [NormedCommRing S]
    (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* S) (hft : f t = 0) (x : S) : L p f t x = x ^ p - x := by
  have h := (hasSum_ite_eq p (x ^ p)).sub (hasSum_ite_eq 1 x)
  have e : (fun n : ℕ => f (coefficient p t (cycloUnit p t) n) * x ^ n) =
      fun n => (if n = p then x ^ p else 0) - (if n = 1 then x else 0) := by
    funext n
    rw [reduce_coefficient f hp (cyclo_ramification hp ht hroot) hft (map_cycloUnit f hp hft)]
    by_cases hn : n = p
    · simp [hn, hp.ne_one]
    by_cases h1 : n = 1 <;> simp [hn, h1, hp.ne_one.symm]
  rw [L, e]
  exact h.tsum_eq

variable {K : Type*} [NormedField K] [CharZero K]
variable [IsLocalRing R] [CharP (ResidueField R) p]

/-- The constant term is zero by the convention 0⁻¹ = 0. -/
noncomputable def logSeries (z : K) : K :=
  ∑' n : ℕ, (-1 : K) ^ (n + 1) * (z - 1) ^ n / (n : K)

theorem generic_hasSum [CompleteSpace K] (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (x : K) (hx : ‖f t * x‖ < 1) :
    HasSum (fun n : ℕ => (-1 : K) ^ (n + 1) * (1 + f t * x - 1) ^ n / (n : K))
      (-f t * L p f t x) := by
  have h := (Estimates.logarithm hp f hf t (cycloUnit p t) x hx).hasSum.mul_left (-f t)
  convert h using 1
  funext n
  cases n with
  | zero => simp [coefficient]
  | succ n =>
    rw [map_coefficient f hp n.succ_pos (cyclo_ramification hp ht hroot), add_sub_cancel_left,
      mul_pow, Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ (-1 : K) (n + 1), pow_succ (f t)]
    ring

theorem generic [CompleteSpace K] (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (x : K) (hx : ‖f t * x‖ < 1) :
    logSeries (1 + f t * x) = -f t * L p f t x :=
  (generic_hasSum hp ht hroot f hf x hx).tsum_eq

variable [CompleteSpace K] [IsUltrametricDist K]

open IsUltrametricDist

omit [IsDomain R] [CharZero K] [IsLocalRing R] [CharP (ResidueField R) p] [CompleteSpace K] in
theorem divided_bound (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (y : K)
    (hy : ‖(p : K) * y‖ < 1) :
    ‖∑' n : ℕ, f (Exponential.coefficient p t (cycloUnit p t) n) * y ^ n‖ ≤ ‖y‖ := by
  refine (norm_tsum_le _).trans (ciSup_le fun n => ?_)
  cases n with
  | zero => simp [Exponential.coefficient]
  | succ n =>
    rw [Exponential.coefficient, map_mul, map_pow, map_natCast, pow_succ y,
      ← mul_assoc, mul_assoc (f _), ← mul_pow, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      rw [norm_mul, norm_pow]
      exact mul_le_one₀ (hf _) (by positivity) (pow_le_one₀ (norm_nonneg _) hy.le))

omit [CharZero K] [IsLocalRing R] [CharP (ResidueField R) p] [CompleteSpace K] in
theorem near_one (hp : p.Prime) (hsmall : ‖(p : K)‖ < 1) (z : K)
    (h : ‖z ^ p - 1‖ < 1) : ‖z - 1‖ < 1 := by
  have hb : ‖z‖ ≤ 1 := by
    have hc := norm_add_le_max (z ^ p - 1) 1
    rw [sub_add_cancel, norm_pow, norm_one] at hc
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one hp.ne_zero).mp (by
      rw [one_pow]; exact hc.trans (max_le h.le le_rfl))
  have hz : ‖z - 1‖ ≤ 1 := by
    simpa only [sub_eq_add_neg, norm_neg, norm_one] using
      (norm_add_le_max z (-1)).trans (max_le hb (by simp))
  have he := (Kernel.error_bound hp hz).trans_lt
    ((mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hsmall)
  have hc := norm_add_le_max (z ^ p - 1) (-((z ^ p - 1) - (z - 1) ^ p))
  rw [← sub_eq_add_neg, sub_sub_cancel, norm_neg, norm_pow] at hc
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) zero_le_one hp.ne_zero).mp (by
    rw [one_pow]; exact hc.trans_lt (max_lt h he))

theorem generic_kernel (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (hft : f t ≠ 0) (hsmall : ‖(p : K)‖ < 1)
    (ha : Kernel.AdditiveOnUnits (logSeries (K := K)))
    (hi : Set.InjOn logSeries {w : K | ‖w - 1‖ < ‖f t‖}) (x : K) :
    (‖f t * x‖ < 1 ∧ L p f t x = 0) ↔ ∃ n : ℕ, (1 + f t * x) ^ (p ^ n) = 1 := by
  rw [← Kernel.kernel_iff hp hsmall ha (norm_pos_iff.mpr hft) hi, add_sub_cancel_left]
  apply and_congr_right
  intro hx
  rw [generic hp ht hroot f hf x hx, mul_eq_zero, neg_eq_zero, or_iff_right hft]

/-- Every solution of the finite chart lifts y, assuming the usual
logarithm product law and its inverse identity at this exponent. -/
theorem lift (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (hft : f t ≠ 0)
    (ha : Kernel.AdditiveOnUnits (logSeries (K := K)))
    (x y : K) (hy : ‖(p : K) * y‖ < 1)
    (hinv : ∀ a : K, ‖a‖ < ‖f t‖ →
      logSeries (∑' n : ℕ, a ^ n / (n.factorial : K)) = a)
    (hsmall : ‖(p : K)‖ < 1)
    (hc : (Kummer.normalized t p).eval₂ f x =
      ∑' n : ℕ, f (Exponential.coefficient p t (cycloUnit p t) n) * y ^ n) :
    ‖f t * x‖ < 1 ∧ L p f t x = y := by
  have he := (Chart.generic_iff hp ht hroot f hf hft x y hy).mp hc
  have hb : ‖-(p : K) * f t * y‖ < ‖f t‖ := by
    rw [show -(p : K) * f t * y = -(f t * ((p : K) * y)) by ring, norm_neg, norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hft) hy
  have hc' : ‖(1 + f t * x) ^ p - 1‖ < 1 := by
    have htp : ‖f t ^ p‖ ≤ ‖(p : K)‖ := by
      have hh := congrArg f (cyclo_ramification hp ht hroot)
      rw [map_pow, map_mul, map_natCast] at hh
      conv_lhs => rw [← Nat.sub_add_cancel hp.pos, pow_succ, hh, mul_assoc, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by
        rw [norm_mul]; exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _))
    rw [he, (Chart.exp_hasSum hp ht hroot f hf hft y hy).tsum_eq, add_sub_cancel_left, norm_mul]
    rw [norm_mul] at hy
    exact (mul_le_mul htp (divided_bound f hf y (by rwa [norm_mul]))
      (norm_nonneg _) (norm_nonneg _)).trans_lt hy
  have hx := near_one hp hsmall _ hc'
  rw [add_sub_cancel_left] at hx
  refine ⟨hx, ?_⟩
  have h := hinv _ hb
  rw [← he, Kernel.log_pow ha (by simpa using hx), generic hp ht hroot f hf x hx] at h
  apply mul_left_cancel₀ (show (p : K) * (-f t) ≠ 0 from
    mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) (neg_ne_zero.mpr hft))
  linear_combination h

open Polynomial

omit [CharZero K] [IsUltrametricDist K] [IsLocalRing R] [CharP (ResidueField R) p]
    [CompleteSpace K] in
theorem finite_lift [IsAlgClosed K] (hp : p.Prime) (f : R →+* K) (t b : R) (y : K) :
    ∃ x : K, (Kummer.normalized t p).eval₂ f x =
      ∑' n : ℕ, f (Exponential.coefficient p t b n) * y ^ n := by
  let c := ∑' n : ℕ, f (Exponential.coefficient p t b n) * y ^ n
  let P := (Kummer.normalized t p).map f - C c
  have h : P.natDegree = p := by
    rw [show P = _ by rfl, natDegree_sub_C, (Kummer.monic_normalized t p).natDegree_map,
      Kummer.natDegree_normalized]
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P (by
    intro he
    have : P.natDegree = 0 := by simp [Polynomial.natDegree, he]
    exact hp.ne_zero (h.symm.trans this))
  rw [IsRoot.def, show P = _ by rfl, eval_sub, eval_map, eval_C, sub_eq_zero] at hx
  exact ⟨x, hx⟩

omit [CharZero K] [IsUltrametricDist K] [CompleteSpace K] in
theorem special_surjective [IsAlgClosed K] (hp : p.Prime) (ht : t ≠ 0)
    (hroot : (1 + t) ^ p = 1) (f : R →+* K) (hft : f t = 0) (y : K) :
    ∃ x : K, ‖f t * x‖ < 1 ∧ L p f t x = y := by
  obtain ⟨x, hx⟩ := finite_lift hp f t (cycloUnit p t) y
  refine ⟨x, by simp [hft], ?_⟩
  rw [special hp ht hroot f hft x]
  exact (Chart.special_iff hp ht hroot f hft x y).mp hx

/-- Surjectivity on the entire geometric generic fibre, by lifting first
on the degree-p chart and then extracting a p-power root. -/
theorem generic_surjective [IsAlgClosed K] (hp : p.Prime) (ht : t ≠ 0)
    (hroot : (1 + t) ^ p = 1) (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (hft : f t ≠ 0)
    (ha : Kernel.AdditiveOnUnits (logSeries (K := K)))
    (hinv : ∀ a : K, ‖a‖ < ‖f t‖ →
      logSeries (∑' n : ℕ, a ^ n / (n.factorial : K)) = a)
    (hsmall : ‖(p : K)‖ < 1) (y : K) :
    ∃ x : K, ‖f t * x‖ < 1 ∧ L p f t x = y := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hsmall).mul_const
    ‖(p : K) * y‖
  rw [zero_mul] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const zero_lt_one).exists
  have hy : ‖(p : K) * ((p : K) ^ n * y)‖ < 1 := by
    rw [mul_left_comm, norm_mul, norm_pow]
    exact hn
  obtain ⟨x, hx⟩ := finite_lift hp f t (cycloUnit p t) ((p : K) ^ n * y)
  obtain ⟨hb, he⟩ := lift hp ht hroot f hf hft ha x _ hy hinv hsmall hx
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (1 + f t * x) (pow_pos hp.pos n)
  have hc : ∀ m : ℕ, ‖z ^ (p ^ m) - 1‖ < 1 → ‖z - 1‖ < 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_mul]
      exact fun h => ih (near_one hp hsmall _ h)
  have hnz := hc n (by rw [hz, add_sub_cancel_left]; exact hb)
  let w := (z - 1) / f t
  have hw : f t * w = z - 1 := mul_div_cancel₀ _ hft
  have hw' : ‖f t * w‖ < 1 := by rwa [hw]
  refine ⟨w, hw', ?_⟩
  have h := Kernel.log_pow ha hnz (p ^ n)
  have e := generic hp ht hroot f hf w hw'
  rw [hw, add_sub_cancel] at e
  rw [hz, generic hp ht hroot f hf x hb, he, e, Nat.cast_pow] at h
  apply mul_left_cancel₀ (mul_ne_zero (show -f t ≠ 0 from neg_ne_zero.mpr hft)
    (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero : (p : K) ≠ 0)))
  linear_combination -h

end Interpolation.Fibres
