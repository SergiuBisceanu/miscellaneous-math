import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! Character lines on the finite charts. We allow any commutative group of
units G. Restriction, unlike a trivialization, is independent of the chosen lift.
The number d is the first level used on an overlap. -/

namespace Interpolation.Tower

variable {G R : Type*} [CommGroup G] [CommRing R]

/-- The group of p-power roots of unity. -/
def roots (p : ℕ) (G : Type*) [CommGroup G] : Subgroup G where
  carrier := {x | ∃ n : ℕ, x ^ (p ^ n) = 1}
  one_mem' := ⟨0, one_pow _⟩
  mul_mem' := by
    rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨i + j, ?_⟩
    rw [mul_pow, pow_add, pow_mul a, hi, one_pow, mul_comm (p ^ i), pow_mul b, hj,
      one_pow, one_mul]
  inv_mem' := by
    rintro a ⟨i, hi⟩
    exact ⟨i, by rw [inv_pow, hi, inv_one]⟩

/-- On a common domain b n is the exponential of the rescaled argument. -/
structure System (p : ℕ) (G : Type*) [CommGroup G] where
  d : ℕ
  b : ℕ → G
  next : ∀ n, b (n + 1) = b n ^ p

namespace System

variable {p : ℕ} (B : System p G) (χ : roots p G →* Rˣ)
variable {n m k : ℕ}

def lifts (n : ℕ) := {x : G // x ^ (p ^ (B.d + n)) = B.b n}

theorem later {x : G} (h : n ≤ m) (hx : x ^ (p ^ (B.d + n)) = B.b n) :
    x ^ (p ^ (B.d + m)) = B.b m := by
  induction m, h using Nat.le_induction with
  | base => exact hx
  | succ m _ ih => rw [← Nat.add_assoc, pow_succ, pow_mul, ih, B.next]

def includeLift (h : n ≤ m) (x : B.lifts n) : B.lifts m :=
  ⟨x.val, B.later h x.property⟩

def ratio (x y : B.lifts n) : roots p G :=
  ⟨x.val / y.val, B.d + n, by rw [div_pow, x.property, y.property, div_self']⟩

theorem ratio_chain (x y z : B.lifts n) :
    B.ratio x y * B.ratio y z = B.ratio x z := by
  apply Subtype.ext
  exact div_mul_div_cancel _ _ _

/-- Coordinates relative to the frame at a lift. -/
def line (n : ℕ) : Submodule R (B.lifts n → R) where
  carrier := {f | ∀ x y, f y = (χ (B.ratio x y)).val * f x}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro f g hf hg x y
    rw [Pi.add_apply, Pi.add_apply, hf x y, hg x y, mul_add]
  smul_mem' := by
    intro r f hf x y
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hf x y, mul_left_comm]

/-- A lift trivializes the line by evaluation. -/
def atLift (x : B.lifts n) : B.line χ n ≃ₗ[R] R where
  toFun f := f.val x
  invFun r := ⟨fun y => (χ (B.ratio x y)).val * r, by
    intro y z
    change (χ (B.ratio x z)).val * r = _ * ((χ (B.ratio x y)).val * r)
    rw [← B.ratio_chain x y z, map_mul, Units.val_mul, mul_assoc, mul_left_comm]⟩
  left_inv f := by
    apply Subtype.ext
    funext y
    exact (f.property x y).symm
  right_inv r := by
    have e : B.ratio x x = 1 := Subtype.ext (div_self' _)
    change (χ (B.ratio x x)).val * r = r
    rw [e, map_one, Units.val_one, one_mul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- No choice enters the map of character lines. -/
def restrict (h : n ≤ m) : B.line χ m →ₗ[R] B.line χ n where
  toFun f := ⟨fun x => f.val (B.includeLift h x), fun x y =>
    f.property (B.includeLift h x) (B.includeLift h y)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_bijective (h : n ≤ m) (x : B.lifts n) :
    Function.Bijective (B.restrict χ h) := by
  have he : B.restrict χ h = ((B.atLift χ (B.includeLift h x)).trans
      (B.atLift χ x).symm).toLinearMap := by
    apply LinearMap.ext
    intro f
    apply (B.atLift χ x).injective
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  rw [he]
  exact LinearEquiv.bijective _

theorem restrict_cocycle (h : n ≤ m) (g : m ≤ k) :
    (B.restrict χ h).comp (B.restrict χ g) = B.restrict χ (h.trans g) := rfl

end System
end Interpolation.Tower
