import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Ring

/-!
# The conormal coordinate

In A modulo the square of a principal ideal (d), multiplication by d
identifies the quotient R with that ideal. Apply this to a character on
the additive group of p-adic integers whose values reduce to one.
-/

namespace Interpolation.Conormal

variable {p : ℕ} [Fact p.Prime] {A R : Type*} [CommRing A] [CommRing R]

/-- Additivity determines a function on ℤₚ with values in a p-adically
separated ℤₚ-algebra. No continuity is assumed. -/
theorem additive_scalar (ι : ℤ_[p] →+* R)
    (sep : ∀ x : R, (∀ n : ℕ, (p : R) ^ n ∣ x) → x = 0)
    (f : ℤ_[p] →+ R) (a : ℤ_[p]) : f a = ι a * f 1 := by
  apply sub_eq_zero.mp
  apply sep
  intro n
  let m := ((PadicInt.toZModPow n) a).val
  have hd : (p : ℤ_[p]) ^ n ∣ a - (m : ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨b, hb⟩ := hd
  refine ⟨f b - ι b * f 1, ?_⟩
  have nat (c : ℕ) (x : ℤ_[p]) : f (c * x) = c * f x := by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have ha := sub_eq_iff_eq_add.mp hb
  have h₁ : f ((p : ℤ_[p]) ^ n * b) = (p : R) ^ n * f b := by
    simpa only [Nat.cast_pow] using nat (p ^ n) b
  have h₂ : f (m : ℤ_[p]) = m * f 1 := by simpa only [mul_one] using nat m 1
  rw [ha, map_add f, h₁, h₂, map_add ι, map_mul ι, map_pow ι,
    map_natCast ι, map_natCast ι]
  ring

/-- A principal first infinitesimal neighbourhood. The cancellation
hypothesis is the injectivity of R → (d), x ↦ dx. -/
structure Neighbourhood (A R : Type*) [CommRing A] [CommRing R] where
  θ : A →+* R
  d : A
  reduce : θ d = 0
  cancel : ∀ {x y : A}, d * x = d * y → θ x = θ y

namespace Neighbourhood

variable (U : Neighbourhood A R) (e t : ℤ_[p] → A)
  (mult : ∀ x y, e (x + y) = e x * e y)
  (first : ∀ x, e x - 1 = U.d * t x)

include mult first in
/-- The first-order coefficient of an exponential is additive. -/
theorem differential (x y : ℤ_[p]) :
    U.θ (t (x + y)) = U.θ (t x) + U.θ (t y) := by
  have h : U.d * t (x + y) = U.d * (t x + t y + U.d * (t x * t y)) := by
    rw [← first, mult, sub_eq_iff_eq_add.mp (first x), sub_eq_iff_eq_add.mp (first y)]
    ring
  simpa only [map_add, map_mul, U.reduce, zero_mul, add_zero] using U.cancel h

include mult first in
theorem scaling (ι : ℤ_[p] →+* R)
    (sep : ∀ x : R, (∀ n : ℕ, (p : R) ^ n ∣ x) → x = 0) (a : ℤ_[p]) :
    U.θ (t a) = ι a * U.θ (t 1) := by
  have add := U.differential e t mult first
  let f : ℤ_[p] →+ R := {
    toFun x := U.θ (t x)
    map_zero' := by simpa using (add 0 0).symm
    map_add' := add }
  exact additive_scalar ι sep f a

include mult first in
/-- Write d' = d r. If e(a) − 1 = d' l' with θ(l') = u θ(t(1)),
the new conormal generator is obtained by the factor a/u. -/
theorem frame (ι : ℤ_[p] →+* R)
    (sep : ∀ x : R, (∀ n : ℕ, (p : R) ^ n ∣ x) → x = 0) (a : ℤ_[p])
    (hl : IsRightRegular (U.θ (t 1))) (r l' : A) (u : R)
    (h : e a - 1 = U.d * r * l') (change : U.θ l' = u * U.θ (t 1)) :
    U.θ r * u = ι a := by
  have eq := U.cancel (show U.d * t a = U.d * (r * l') by
    rw [← first, h, mul_assoc])
  rw [U.scaling e t mult first ι sep a, map_mul, change, ← mul_assoc] at eq
  exact hl eq.symm

end Neighbourhood

end Interpolation.Conormal
