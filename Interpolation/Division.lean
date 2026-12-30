import Interpolation.Logarithm
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Integral reversion and the first Kummer chart

If `f = -X + O(X²)`, substitution by `f` is triangular with diagonal
`(-1)^n`. Its inverse therefore needs no denominators. For the normalized
logarithm write this inverse as `J`. The identity `t^(p-1) = p * u`
then makes `J(pY) / t^(p-1)` integral, even before passing to a field.
-/

namespace Interpolation.Division

open PowerSeries

noncomputable section

variable {R : Type*} [CommRing R]

/-- Successive solution of the equations `[X^n] g(f(X)) = [X^n] X`. -/
private def entry (f : PowerSeries R) : ℕ → R :=
  WellFounded.fix (C := fun _ => R) Nat.lt_wfRel.wf fun n prev =>
    (coeff n X - ∑ d ∈ (Finset.range n).attach,
      prev d.val (Finset.mem_range.mp d.property) * coeff n (f ^ d.val)) * (-1) ^ n

private theorem recursion (f : PowerSeries R) (n : ℕ) :
    entry f n = (coeff n X - ∑ d ∈ Finset.range n,
      entry f d * coeff n (f ^ d)) * (-1) ^ n := by
  rw [← Finset.sum_attach (Finset.range n) (fun d => entry f d * coeff n (f ^ d))]
  unfold entry
  rw [WellFounded.fix_eq]

/-- Compositional inverse of a series beginning with `-X`. -/
def revertSeries (f : PowerSeries R) : PowerSeries R := PowerSeries.mk (entry f)

@[simp] theorem revert_zero (f : PowerSeries R) : constantCoeff (revertSeries f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, revertSeries, coeff_mk, recursion]
  simp

@[simp] theorem revert_one (f : PowerSeries R) : coeff 1 (revertSeries f) = -1 := by
  rw [revertSeries, coeff_mk, recursion]
  simp [coeff_one]

private theorem diagonal {f : PowerSeries R} (h₀ : constantCoeff f = 0)
    (h₁ : coeff 1 f = -1) (n : ℕ) : coeff n (f ^ n) = (-1) ^ n := by
  obtain ⟨a, rfl⟩ := X_dvd_iff.mpr h₀
  have ha : constantCoeff a = -1 := by
    simpa [coeff_one_mul] using h₁
  rw [mul_pow]
  simpa only [zero_add, coeff_zero_eq_constantCoeff_apply, map_pow, ha] using
    coeff_X_pow_mul (a ^ n) n 0

/-- Substitution on the right, with no hypothesis on the characteristic. -/
theorem revert_subst {f : PowerSeries R} (h₀ : constantCoeff f = 0)
    (h₁ : coeff 1 f = -1) : subst f (revertSeries f) = (X : PowerSeries R) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' h₀),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)) ?_]
  · simp only [Finset.sum_range_succ, revertSeries, coeff_mk, smul_eq_mul, diagonal h₀ h₁ n]
    rw [recursion f n, mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]
    exact add_sub_cancel _ _
  · rw [Function.support_subset_iff']
    intro d hd
    have hnd : n < d := by simpa using hd
    rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h₀) d) n hnd, smul_zero]

/-- Associativity gives the reverse identity by reverting twice. -/
theorem subst_revert {f : PowerSeries R} (h₀ : constantCoeff f = 0)
    (h₁ : coeff 1 f = -1) : subst (revertSeries f) f = (X : PowerSeries R) := by
  have hg := HasSubst.of_constantCoeff_zero' (revert_zero f)
  have hf := HasSubst.of_constantCoeff_zero' h₀
  have h := subst_comp_subst_apply hg hf (revertSeries (revertSeries f))
  rw [revert_subst (revert_zero f) (revert_one f), subst_X hf, revert_subst h₀ h₁,
    ← map_algebraMap_eq_subst_X, Algebra.algebraMap_self, PowerSeries.map_id, id_eq] at h
  exact (congrArg (subst (revertSeries f)) h).trans (revert_subst (revert_zero f) (revert_one f))

open Coefficients IsLocalRing

/-- The normalized logarithm at the parameter `t = ζ - 1`. -/
def L (p : ℕ) (t : R) : PowerSeries R := series p t (cycloUnit p t)

/-- The integral inverse, before any division or extension of scalars. -/
def J (p : ℕ) (t : R) : PowerSeries R := revertSeries (L p t)

@[simp] theorem L_zero (p : ℕ) (t : R) : constantCoeff (L p t) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, L, series, coeff_mk, coefficient, if_pos rfl]

@[simp] theorem L_one (p : ℕ) (t : R) : coeff 1 (L p t) = -1 := by
  rw [L, series, coeff_mk, coefficient_one]

@[simp] theorem J_zero (p : ℕ) (t : R) : constantCoeff (J p t) = 0 := revert_zero _

@[simp] theorem J_one (p : ℕ) (t : R) : coeff 1 (J p t) = -1 := revert_one _

theorem J_subst_L (p : ℕ) (t : R) : subst (L p t) (J p t) = (X : PowerSeries R) :=
  revert_subst (L_zero p t) (L_one p t)

theorem L_subst_J (p : ℕ) (t : R) : subst (J p t) (L p t) = (X : PowerSeries R) :=
  subst_revert (L_zero p t) (L_one p t)

/-- The coefficient of degree `n+1` in the first chart has a factor `p^n`. -/
def E (p : ℕ) (t : R) : PowerSeries R :=
  PowerSeries.mk fun
    | 0 => 0
    | n + 1 => Ring.inverse (cycloUnit p t) * coeff (n + 1) (J p t) * (p : R) ^ n

@[simp] theorem E_zero (p : ℕ) (t : R) : coeff 0 (E p t) = 0 := by
  simp [E]

theorem E_succ (p : ℕ) (t : R) (n : ℕ) :
    coeff (n + 1) (E p t) =
      Ring.inverse (cycloUnit p t) * coeff (n + 1) (J p t) * (p : R) ^ n := by
  simp only [E, coeff_mk]

section Local

variable {p : ℕ} {t : R} [IsDomain R] [IsLocalRing R] [CharP (ResidueField R) p]

omit [IsLocalRing R] [CharP (ResidueField R) p] in
private theorem prime_vanishes {S : Type*} [CommRing S] (π : R →+* S) (hp : p.Prime)
    (ht : t ≠ 0) (hζ : (1 + t) ^ p = 1) (hzero : π t = 0) : (p : S) = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hr := congrArg π (Kummer.linear_coefficient ht hζ)
  rw [map_mul, map_pow, hzero, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt),
    zero_mul, map_natCast] at hr
  exact hr.symm

private theorem unit (hp : p.Prime) (ht : t ≠ 0) (hζ : (1 + t) ^ p = 1) :
    IsUnit (cycloUnit p t) :=
  (residue_ne_zero_iff_isUnit _).mp (by simp [cyclo_residue hp ht hζ])

/-- Exact division in `R⟦X⟧`, with no division by a nonunit in the construction. -/
theorem division (hp : p.Prime) (ht : t ≠ 0) (hζ : (1 + t) ^ p = 1) :
    C (t ^ (p - 1)) * E p t = rescale (p : R) (J p t) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_C_mul, coeff_rescale]
  match n with
  | 0 => simp [coeff_zero_eq_constantCoeff_apply (J p t)]
  | n + 1 =>
    rw [cyclo_ramification hp ht hζ, E_succ, pow_succ]
    have hu := Ring.mul_inverse_cancel _ (unit hp ht hζ)
    linear_combination ((p : R) ^ n * (p : R) * coeff (n + 1) (J p t)) * hu

/-- The quotient reduces to the identity along every map killing `t`. -/
theorem reduce_E {S : Type*} [CommRing S] (π : R →+* S) (hp : p.Prime)
    (ht : t ≠ 0) (hζ : (1 + t) ^ p = 1) (hzero : π t = 0) :
    PowerSeries.map π (E p t) = X := by
  have hu := map_cycloUnit π hp hzero
  have hp0 := prime_vanishes π hp ht hζ hzero
  apply PowerSeries.ext
  intro n
  rw [coeff_map]
  match n with
  | 0 => simp
  | 1 =>
    have h := congrArg π (Ring.inverse_mul_cancel _ (unit hp ht hζ))
    rw [map_mul, hu, map_one] at h
    rw [E_succ p t 0, J_one, pow_zero, mul_one, map_mul, map_neg, map_one, coeff_one_X, h]
  | n + 2 =>
    rw [E_succ, map_mul, map_pow, map_natCast, hp0, zero_pow (Nat.succ_ne_zero n),
      mul_zero, coeff_X, if_neg (by omega)]

end Local

section Evaluation

variable {A : Type*} [NormedCommRing A]

/-- Evaluation of an integral series in a normed algebra. -/
def value (ι : R →+* A) (f : PowerSeries R) (x : A) : A :=
  ∑' n, ι (coeff n f) * x ^ n

variable (ι : R →+* A) (hι : ∀ a, ‖ι a‖ ≤ 1) {x : A}

theorem value_X (x : A) : value ι X x = x := by
  rw [value, tsum_eq_single 1]
  · simp
  · intro n hn
    simp [coeff_X, hn]

theorem value_C (a : R) (x : A) : value ι (C a) x = ι a := by
  rw [value, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [coeff_C, hn]

variable [NormOneClass A]
include hι

private theorem term_bound (f : PowerSeries R) (x : A) (n : ℕ) :
    ‖ι (coeff n f) * x ^ n‖ ≤ ‖x‖ ^ n :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hι _)).trans
    (norm_pow_le _ _))

theorem summable_norm (f : PowerSeries R) (hx : ‖x‖ < 1) :
    Summable fun n : ℕ => ‖ι (coeff n f) * x ^ n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound ι hι f x)
    (summable_geometric_of_lt_one (norm_nonneg _) hx)

variable [CompleteSpace A]

private theorem value_add (f g : PowerSeries R) (hx : ‖x‖ < 1) :
    value ι (f + g) x = value ι f x + value ι g x := by
  unfold value
  rw [← Summable.tsum_add (summable_norm ι hι f hx).of_norm (summable_norm ι hι g hx).of_norm]
  exact tsum_congr fun n => by rw [map_add, map_add, add_mul]

private theorem value_mul (f g : PowerSeries R) (hx : ‖x‖ < 1) :
    value ι (f * g) x = value ι f x * value ι g x := by
  unfold value
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm ι hι f hx) (summable_norm ι hι g hx)]
  apply tsum_congr
  intro n
  rw [coeff_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [map_mul, ← Finset.mem_antidiagonal.mp hij, pow_add]
  ring

/-- The extra factor of `p` in every successive degree gives the larger chart. -/
theorem summable_E (p : ℕ) (t : R) (y : A) (hy : ‖(p : A) * y‖ < 1) :
    Summable fun n : ℕ => ι (coeff n (E p t)) * y ^ n := by
  rw [← summable_nat_add_iff 1]
  apply (Estimates.exponential y ((p : A) * y)
    (fun n => ι (Ring.inverse (cycloUnit p t) * coeff (n + 1) (J p t)))
    (fun _ => hι _) hy).congr
  intro n
  dsimp only
  rw [E_succ, map_mul _ _ ((p : R) ^ n), map_pow, map_natCast, mul_pow, pow_succ]
  ring

variable [IsUltrametricDist A]

omit [CompleteSpace A] in
private theorem value_bound (f : PowerSeries R) (hx : ‖x‖ < 1) : ‖value ι f x‖ ≤ 1 :=
  (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun n =>
    (term_bound ι hι f x n).trans (pow_le_one₀ (norm_nonneg _) hx.le))

omit [CompleteSpace A] in
theorem value_small {g : PowerSeries R} (hg : constantCoeff g = 0)
    (hx : ‖x‖ < 1) : ‖value ι g x‖ ≤ ‖x‖ := by
  refine (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun n => ?_)
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, hg]
  | succ n =>
    exact (term_bound ι hι g x _).trans (pow_le_of_le_one (norm_nonneg _) hx.le n.succ_ne_zero)

/-- For each coefficient stripped from the outer series the discrepancy
acquires a factor of the inner value. Its norm is bounded by every
power of the radius. -/
theorem value_subst (f : PowerSeries R) {g : PowerSeries R}
    (hg : constantCoeff g = 0) (hx : ‖x‖ < 1) :
    value ι (subst g f) x = value ι f (value ι g x) := by
  have hb := value_small ι hι hg hx
  have hs := HasSubst.of_constantCoeff_zero' hg
  have hc (a : R) : subst g (C a) = C a := by
    rw [← coe_substAlgHom hs, C_eq_algebraMap, AlgHom.commutes]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  refine le_antisymm ?_ (norm_nonneg _)
  apply ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hx)
  intro n
  induction n generalizing f with
  | zero =>
    rw [pow_zero, sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg]
    exact max_le (value_bound ι hι _ hx) (value_bound ι hι _ (hb.trans_lt hx))
  | succ n ih =>
    rw [eq_X_mul_shift_add_const f, subst_add hs, subst_mul hs, subst_X hs, hc,
      value_add ι hι _ _ hx, value_mul ι hι _ _ hx, value_C,
      value_add ι hι _ _ (hb.trans_lt hx), value_mul ι hι _ _ (hb.trans_lt hx),
      value_C, value_X, add_sub_add_right_eq_sub, ← mul_sub, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul hb (ih _) (norm_nonneg _) (norm_nonneg _))

omit hι [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] in
theorem value_L (p : ℕ) (t : R) (x : A) :
    value ι (L p t) x = Fibres.L p ι t x := by
  simp only [value, L, series, coeff_mk, Fibres.L]

theorem L_J (p : ℕ) (t : R) (hx : ‖x‖ < 1) :
    Fibres.L p ι t (value ι (J p t) x) = x := by
  rw [← value_L, ← value_subst ι hι _ (J_zero p t) hx, L_subst_J, value_X]

theorem J_L (p : ℕ) (t : R) (hx : ‖x‖ < 1) :
    value ι (J p t) (Fibres.L p ι t x) = x := by
  rw [← value_L, ← value_subst ι hι _ (L_zero p t) hx, J_subst_L, value_X]

/-- The series inverse preserves the norm on the open unit ball. -/
theorem norm_J (p : ℕ) (t : R) (hx : ‖x‖ < 1) :
    ‖value ι (J p t) x‖ = ‖x‖ := by
  have hb := value_small ι hι (J_zero p t) hx
  have hl := value_small ι hι (L_zero p t) (hb.trans_lt hx)
  rw [value_L, L_J ι hι p t hx] at hl
  exact le_antisymm hb hl

private theorem nonexpanding (f : PowerSeries R) {y : A} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖value ι f x - value ι f y‖ ≤ ‖x - y‖ := by
  have hs := (summable_norm ι hι f hx).of_norm.hasSum.sub
    (summable_norm ι hι f hy).of_norm.hasSum
  unfold value
  rw [← hs.tsum_eq]
  refine (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun n => ?_)
  rw [← mul_sub]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hι _)).trans ?_)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n by ring]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    have hb := (norm_pow_le y n).trans (pow_le_one₀ (norm_nonneg _) hy.le)
    exact max_le ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx.le).trans ih))
      ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hb))

/-- The normalized logarithm is an isometry on the open unit ball. -/
theorem isometry (p : ℕ) (t : R) {y : A} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖Fibres.L p ι t x - Fibres.L p ι t y‖ = ‖x - y‖ := by
  have h := nonexpanding ι hι (J p t) ((value_small ι hι (L_zero p t) hx).trans_lt hx)
    ((value_small ι hι (L_zero p t) hy).trans_lt hy)
  rw [value_L, value_L, J_L ι hι p t hx, J_L ι hι p t hy] at h
  exact le_antisymm (by simpa only [value_L] using nonexpanding ι hι (L p t) hx hy) h

variable {p : ℕ} {t : R} [IsDomain R] [IsLocalRing R] [CharP (ResidueField R) p]

omit [IsUltrametricDist A] in
/-- Analytic division on the whole first chart, including the special fibre. -/
theorem value_division (hp : p.Prime) (ht : t ≠ 0) (hζ : (1 + t) ^ p = 1)
    (y : A) (hy : ‖(p : A) * y‖ < 1) :
    ι t ^ (p - 1) * value ι (E p t) y = value ι (J p t) ((p : A) * y) := by
  have hs := (summable_E ι hι p t y hy).hasSum.mul_left (ι t ^ (p - 1))
  rw [value, ← hs.tsum_eq, value]
  apply tsum_congr
  intro n
  have h := congrArg (coeff n) (division hp ht hζ)
  rw [coeff_C_mul, coeff_rescale] at h
  rw [← mul_assoc, ← map_pow, ← map_mul, h, map_mul, map_pow, map_natCast, mul_pow]
  ring

/-- The logarithm of the scaled quotient recovers `p y` on this chart. -/
theorem L_division (hp : p.Prime) (ht : t ≠ 0) (hζ : (1 + t) ^ p = 1)
    (y : A) (hy : ‖(p : A) * y‖ < 1) :
    Fibres.L p ι t (ι t ^ (p - 1) * value ι (E p t) y) = (p : A) * y := by
  rw [value_division ι hι hp ht hζ y hy, L_J ι hι p t hy]

end Evaluation

section Charts

variable {p : ℕ} {t : R}

/-- Multiplication by `p` in the integral coordinate. -/
def F {S : Type*} [CommRing S] (p : ℕ) (ι : R →+* S) (t : R) (x : S) : S :=
  ι t ^ (p - 1) * (Kummer.normalized t p).eval₂ ι x

variable [IsDomain R]

theorem power {S : Type*} [CommRing S] (hp : p.Prime) (ht : t ≠ 0)
    (hζ : (1 + t) ^ p = 1) (ι : R →+* S) (x : S) (n : ℕ) :
    1 + ι t * (F p ι t)^[n] x = (1 + ι t * x) ^ (p ^ n) := by
  letI : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ p n, pow_mul, ← ih, F, ← mul_assoc,
      ← pow_succ', Nat.sub_add_cancel hp.pos, Kummer.chart ht hζ]

variable [IsLocalRing R] [CharP (ResidueField R) p]
  {K : Type*} [NormedField K] (ι : R →+* K)

private theorem generic_characteristic (hp : p.Prime) (ht : t ≠ 0)
    (hζ : (1 + t) ^ p = 1) (hιt : ι t ≠ 0) : CharZero K := by
  apply (CharZero.charZero_iff_forall_prime_ne_zero K).mpr
  intro q hq
  by_cases h : p = q
  · subst q
    intro he
    have hr := congrArg ι (cyclo_ramification hp ht hζ)
    rw [map_pow, map_mul, map_natCast, he, zero_mul] at hr
    exact pow_ne_zero _ hιt hr
  · have hu : IsUnit (q : R) := (residue_ne_zero_iff_isUnit _).mp (by
      rw [map_natCast]
      exact CharP.cast_ne_zero_of_ne_of_prime _ hq h)
    simpa only [map_natCast] using (hu.map ι).ne_zero

variable [IsUltrametricDist K] [CompleteSpace K] (hι : ∀ a, ‖ι a‖ ≤ 1)

omit [CompleteSpace K] in
private theorem near_one (hp : p.Prime) (hsmall : ‖(p : K)‖ < 1)
    (n : ℕ) (z : K) (hz : ‖z ^ (p ^ n) - 1‖ < 1) : ‖z - 1‖ < 1 := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [pow_succ, pow_mul] at hz
    exact ih (Fibres.near_one hp hsmall _ hz)

omit [CompleteSpace K] [IsLocalRing R] [CharP (ResidueField R) p] in
/-- Uniform contraction on every smaller disc, including at the special fibre. -/
theorem iterate_bound (hp : p.Prime) (ht : t ≠ 0) (hζ : (1 + t) ^ p = 1)
    (hsmall : ‖(p : K)‖ < 1) (x : K) (hx : ‖ι t * x‖ < 1) (n : ℕ) :
    ‖(F p ι t)^[n] x‖ ≤ (max ‖(p : K)‖ (‖ι t * x‖ ^ (p - 1))) ^ n * ‖x‖ := by
  by_cases hιt : ι t = 0
  · cases n with
    | zero => simp
    | succ n =>
      rw [Function.iterate_succ_apply', F, hιt, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt),
        zero_mul, norm_zero]
      positivity
  · have hb := Kernel.iterated_bound hp hsmall hx (z := 1 + ι t * x) (by simp) n
    rw [← power hp ht hζ ι x n, add_sub_cancel_left, norm_mul] at hb
    conv_rhs at hb => rhs; rw [norm_mul]
    rw [mul_left_comm _ ‖ι t‖] at hb
    exact le_of_mul_le_mul_left hb (norm_pos_iff.mpr hιt)

include hι

/-- On the generic fibre, the restriction of `L` to the inverse image of
the open unit ball under `[p^n]` is the pullback of `[p^n]` along `J(p^n y)`. -/
theorem generic_graph (hp : p.Prime) (ht : t ≠ 0) (hζ : (1 + t) ^ p = 1)
    (hιt : ι t ≠ 0) (hsmall : ‖(p : K)‖ < 1) (n : ℕ) (x y : K)
    (hy : ‖(p : K) ^ n * y‖ < 1) :
    (F p ι t)^[n] x = value ι (J p t) ((p : K) ^ n * y) ↔
      ‖ι t * x‖ < 1 ∧ ‖(F p ι t)^[n] x‖ < 1 ∧ Fibres.L p ι t x = y := by
  letI : CharZero K := generic_characteristic ι hp ht hζ hιt
  have ha := Logarithm.additive hp ht hζ ι hι hιt hsmall
  have hpow := power hp ht hζ ι x n
  have hlog (hx : ‖ι t * x‖ < 1) :
      Fibres.L p ι t ((F p ι t)^[n] x) = (p : K) ^ n * Fibres.L p ι t x := by
    have hz : ‖1 + ι t * x - 1‖ < 1 := by simpa using hx
    have hw := Kernel.pow_mem hz (p ^ n)
    rw [← hpow, add_sub_cancel_left] at hw
    have h := Kernel.log_pow ha hz (p ^ n)
    rw [← hpow, Fibres.generic hp ht hζ ι hι _ hw,
      Fibres.generic hp ht hζ ι hι _ hx, Nat.cast_pow, mul_left_comm ((p : K) ^ n)] at h
    exact mul_left_cancel₀ (neg_ne_zero.mpr hιt) h
  constructor
  · intro he
    have hw : ‖(F p ι t)^[n] x‖ < 1 := by rw [he, norm_J ι hι p t hy]; exact hy
    have hx : ‖ι t * x‖ < 1 := by
      have hz := near_one hp hsmall n (1 + ι t * x) (by
        rw [← hpow, add_sub_cancel_left, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hι _)).trans_lt hw)
      rwa [add_sub_cancel_left] at hz
    refine ⟨hx, hw, mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero :
      (p : K) ≠ 0)) ?_⟩
    rw [← hlog hx, he, L_J ι hι p t hy]
  · rintro ⟨hx, hw, rfl⟩
    rw [← hlog hx, J_L ι hι p t hw]

/-- Every higher chart is literally a power equation in the multiplicative coordinate. -/
theorem higher_graph (hp : p.Prime) (ht : t ≠ 0) (hζ : (1 + t) ^ p = 1)
    (hιt : ι t ≠ 0) (hsmall : ‖(p : K)‖ < 1) (n : ℕ) (x y : K)
    (hy : ‖(p : K) ^ n * y‖ < 1) :
    (1 + ι t * x) ^ (p ^ n) = 1 + ι t * value ι (J p t) ((p : K) ^ n * y) ↔
      ‖ι t * x‖ < 1 ∧ ‖(F p ι t)^[n] x‖ < 1 ∧ Fibres.L p ι t x = y := by
  rw [← power hp ht hζ ι x n, add_right_inj, mul_right_inj' hιt,
    generic_graph ι hι hp ht hζ hιt hsmall n x y hy]

/-- The first graph extends over the whole special fibre.
No characteristic assumption on the target field is needed. -/
theorem first_graph (hp : p.Prime) (ht : t ≠ 0) (hζ : (1 + t) ^ p = 1)
    (hsmall : ‖(p : K)‖ < 1) (x y : K) (hy : ‖(p : K) * y‖ < 1) :
    (Kummer.normalized t p).eval₂ ι x = value ι (E p t) y ↔
      ‖ι t * x‖ < 1 ∧ ‖F p ι t x‖ < 1 ∧ Fibres.L p ι t x = y := by
  by_cases hιt : ι t = 0
  · letI : Fact p.Prime := ⟨hp⟩
    letI : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr (prime_vanishes ι hp ht hζ hιt)
    have he : value ι (E p t) y = y := by
      have h := reduce_E ι hp ht hζ hιt
      have hc (n : ℕ) : ι (coeff n (E p t)) = coeff n (X : PowerSeries K) := by
        rw [← coeff_map, h]
      simpa only [value, hc, RingHom.id_apply] using value_X (RingHom.id K) y
    rw [he, ← Polynomial.eval_map, Kummer.special_fibre ι hιt, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Fibres.special hp ht hζ ι hιt]
    simp [F, hιt, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)]
  · have h := generic_graph ι hι hp ht hζ hιt hsmall 1 x y (by simpa using hy)
    rw [Function.iterate_one, pow_one, ← value_division ι hι hp ht hζ y hy] at h
    rw [← h, F, mul_right_inj' (pow_ne_zero _ hιt)]

/-- The first graph has a point above each point of the first chart. -/
theorem first_lift [IsAlgClosed K] (hp : p.Prime) (ht : t ≠ 0) (hζ : (1 + t) ^ p = 1)
    (hsmall : ‖(p : K)‖ < 1) (y : K) (hy : ‖(p : K) * y‖ < 1) :
    ∃ x : K, ‖ι t * x‖ < 1 ∧ ‖F p ι t x‖ < 1 ∧ Fibres.L p ι t x = y := by
  let P := (Kummer.normalized t p).map ι - Polynomial.C (value ι (E p t) y)
  have hd : P.natDegree = p := by
    unfold P
    rw [Polynomial.natDegree_sub_C, (Kummer.monic_normalized t p).natDegree_map,
      Kummer.natDegree_normalized]
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P (by
    intro he
    have : P.natDegree = 0 := by simp [Polynomial.natDegree, he]
    exact hp.ne_zero (hd.symm.trans this))
  refine ⟨x, (first_graph ι hι hp ht hζ hsmall x y hy).mp ?_⟩
  simpa only [Polynomial.IsRoot.def, P, Polynomial.eval_sub, Polynomial.eval_map,
    Polynomial.eval_C, sub_eq_zero] using hx

/-- Surjectivity over every geometric point by the integral inverse alone. -/
theorem surjective [IsAlgClosed K] (hp : p.Prime) (ht : t ≠ 0) (hζ : (1 + t) ^ p = 1)
    (hsmall : ‖(p : K)‖ < 1) (y : K) :
    ∃ x : K, ‖ι t * x‖ < 1 ∧ Fibres.L p ι t x = y := by
  by_cases hy : ‖(p : K) * y‖ < 1
  · obtain ⟨x, hx, _, he⟩ := first_lift ι hι hp ht hζ hsmall y hy
    exact ⟨x, hx, he⟩
  have hιt : ι t ≠ 0 := by
    intro h
    exact hy (by simp [prime_vanishes ι hp ht hζ h])
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hsmall).mul_const ‖y‖
  rw [zero_mul] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const zero_lt_one).exists
  have hn' : ‖(p : K) ^ n * y‖ < 1 := by rwa [norm_mul, norm_pow]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
    (1 + ι t * value ι (J p t) ((p : K) ^ n * y)) (pow_pos hp.pos n)
  let x := (z - 1) / ι t
  have he : 1 + ι t * x = z := by
    rw [show ι t * x = z - 1 from mul_div_cancel₀ _ hιt, add_sub_cancel]
  obtain ⟨hx, _, hxy⟩ := (higher_graph ι hι hp ht hζ hιt hsmall n x y hn').mp (by rwa [he])
  exact ⟨x, hx, hxy⟩

end Charts

end

end Interpolation.Division
