import Interpolation.Logarithm
import Interpolation.Inverse

/-!
# Exactness over geometric points

The only analytic conditions on a specialization in characteristic zero
are contractivity of the coefficient map and smallness of p. In particular
the group law, the local inverse identity and the description of the kernel
are conclusions. Descent from points to the arc-site is a separate argument.
-/

namespace Interpolation.Exact

open Fibres Coefficients IsLocalRing

variable {p : ℕ} {R : Type*} [CommRing R] [IsDomain R] {t : R}
    {K : Type*} [NormedField K]

/-- Additivity for the law on the deformed group, including closure. -/
def Additive (p : ℕ) (f : R →+* K) (t : R) : Prop :=
  ∀ x y : K, ‖f t * x‖ < 1 → ‖f t * y‖ < 1 →
    ‖f t * Kummer.law (f t) x y‖ < 1 ∧
    L p f t (Kummer.law (f t) x y) = L p f t x + L p f t y

theorem special [IsLocalRing R] [CharP (ResidueField R) p] [CharP K p] [IsAlgClosed K] (hp : p.Prime) (ht : t ≠ 0)
    (hroot : (1 + t) ^ p = 1) (f : R →+* K) (hft : f t = 0) :
    Additive p f t ∧
    (∀ x : K, L p f t x = 0 ↔ ∃ i < p, x = (i : K)) ∧
    (∀ y : K, ∃ x : K, ‖f t * x‖ < 1 ∧ L p f t x = y) := by
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_, special_surjective hp ht hroot f hft⟩
  · intro x y _ _
    constructor
    · simp [hft]
    · simp only [Fibres.special hp ht hroot f hft, Kummer.law, hft, zero_mul,
        add_zero, add_pow_char]
      ring
  · intro x
    have h := Kummer.kernel f t p x
    rw [← Polynomial.eval_map, Kummer.special_fibre f hft, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X] at h
    simp only [Kummer.map_label f hft] at h
    rwa [Fibres.special hp ht hroot f hft]

variable [CharZero K] [IsLocalRing R] [CharP (ResidueField R) p]

theorem ramification (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (hsmall : ‖(p : K)‖ < 1) :
    f t ≠ 0 ∧ ‖f t‖ < 1 ∧ ‖(p : K)‖ = ‖f t‖ ^ (p - 1) := by
  have hu := (residue_ne_zero_iff_isUnit (cycloUnit p t)).mp
    (by rw [cyclo_residue hp ht hroot]; simp)
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  have hunit : ‖f (cycloUnit p t)‖ = 1 := by
    refine le_antisymm (hf _) ?_
    have h := congrArg (fun x => ‖f x‖) hv
    simp only [map_mul, norm_mul, map_one, norm_one] at h
    exact h.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (hf v))
  have hr := congrArg (fun x => ‖f x‖) (cyclo_ramification hp ht hroot)
  simp only [map_pow, norm_pow, map_mul, map_natCast, norm_mul, hunit, mul_one] at hr
  refine ⟨?_, ?_, hr.symm⟩
  · intro he
    rw [he, norm_zero, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)] at hr
    exact (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero : (p : K) ≠ 0)).ne hr
  · by_contra! h
    exact hsmall.not_ge ((one_le_pow₀ h).trans_eq hr)

variable [CompleteSpace K] [IsUltrametricDist K]

theorem generic [IsAlgClosed K] (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (hsmall : ‖(p : K)‖ < 1) :
    Additive p f t ∧
    (∀ x : K, (‖f t * x‖ < 1 ∧ L p f t x = 0) ↔
      ∃ n : ℕ, (1 + f t * x) ^ (p ^ n) = 1) ∧
    (∀ y : K, ∃ x : K, ‖f t * x‖ < 1 ∧ L p f t x = y) := by
  obtain ⟨hft, _, _⟩ := ramification hp ht hroot f hf hsmall
  have ha := Logarithm.additive hp ht hroot f hf hft hsmall
  refine ⟨?_, Logarithm.generic_kernel hp ht hroot f hf hft hsmall,
    Inverse.generic_surjective hp ht hroot f hf hft ha hsmall⟩
  intro x y hx hy
  have h₁ : ‖1 + f t * x - 1‖ < 1 := by simpa using hx
  have h₂ : ‖1 + f t * y - 1‖ < 1 := by simpa using hy
  have e : (1 + f t * x) * (1 + f t * y) = 1 + f t * Kummer.law (f t) x y := by
    unfold Kummer.law
    ring
  have h := Kernel.mul_mem h₁ h₂
  rw [e, add_sub_cancel_left] at h
  refine ⟨h, mul_left_cancel₀ (neg_ne_zero.mpr hft) ?_⟩
  rw [mul_add, ← Fibres.generic hp ht hroot f hf _ h, ← e, ha _ _ h₁ h₂,
    Fibres.generic hp ht hroot f hf x hx, Fibres.generic hp ht hroot f hf y hy]

/-- The window meeting the entire special fibre contains no higher roots. -/
theorem first_layer (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (hsmall : ‖(p : K)‖ < 1)
    {x : K} (hx : ‖(p : K)‖ * ‖x‖ ^ p < 1) (hg : ‖f t * x‖ < 1)
    (he : L p f t x = 0) : (1 + f t * x) ^ p = 1 := by
  obtain ⟨hft, ht1, hr⟩ := ramification hp ht hroot f hf hsmall
  refine Kernel.first_layer hp (norm_pos_iff.mpr hft) ht1 hr
    (Logarithm.additive hp ht hroot f hf hft hsmall)
    (SmallBall.log_injective hp ht hroot f hf hft) ?_ ?_ hx
  · simpa using hg
  · rw [Fibres.generic hp ht hroot f hf x hg, he, mul_zero]

/-- Every solution of the degree-p chart is a lift, with the logarithm
and exponential identities supplied by the preceding modules. -/
theorem lift (hp : p.Prime) (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1)
    (f : R →+* K) (hf : ∀ a, ‖f a‖ ≤ 1) (hsmall : ‖(p : K)‖ < 1)
    (x y : K) (hy : ‖(p : K) * y‖ < 1)
    (hc : (Kummer.normalized t p).eval₂ f x =
      ∑' n : ℕ, f (Exponential.coefficient p t (cycloUnit p t) n) * y ^ n) :
    ‖f t * x‖ < 1 ∧ L p f t x = y := by
  have hft := (ramification hp ht hroot f hf hsmall).1
  have ha := Logarithm.additive hp ht hroot f hf hft hsmall
  exact Fibres.lift hp ht hroot f hf hft ha x y hy
    (Inverse.log_exp hp ht hroot f hf hft hsmall ha) hsmall hc

end Interpolation.Exact
