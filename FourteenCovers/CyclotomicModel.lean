import FourteenCovers.GoldenSquare
import FourteenCovers.CyclotomicIdeal

/-! The two descriptions of the square at a primitive tenth root.
The eigenvalue y satisfies Φ₁₀(y)² = 0. Conversely such an eigenvalue
over any algebra of characteristic p > 5 determines a map out of the
iterated quadratic algebra, by correcting its trace. -/
namespace FourteenCovers.CyclotomicSquare
open Polynomial GoldenSquare
open scoped QuadraticAlgebra
noncomputable section

theorem tenth : cyclotomic 10 ℤ = X^4 - X^3 + X^2 - X + 1 := by
  have five : cyclotomic 5 ℤ = X^4 + X^3 + X^2 + X + 1 := by
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [cyclotomic_prime]
    norm_num [Finset.sum_range_succ]
    ring
  apply mul_right_cancel₀ (cyclotomic_ne_zero 5 ℤ)
  rw [show 10 = 5 * 2 from rfl,← cyclotomic_expand_eq_cyclotomic_mul (by decide)
    (by decide),five]
  simp only [map_add,map_pow,expand_X,map_one]
  ring

variable {C : Type*} [CommRing C]

theorem tenth_eval (u v : C) (h : u*v = 1) :
    aeval u (cyclotomic 10 ℤ) = u^2 * ((u+v)^2 - (u+v) - 1) := by
  rw [tenth]
  simp only [map_add,map_sub,map_pow,aeval_X,map_one]
  linear_combination (-2*u^2 - u*v + u - 1)*h

theorem tenth_square {u v : C} (h : u*v = 1) :
    aeval u (cyclotomic 10 ℤ) ^ 2 = 0 ↔ ((u+v)^2 - (u+v) - 1)^2 = 0 := by
  have hu : IsUnit u := ⟨⟨u,v,h,(mul_comm _ _).trans h⟩,rfl⟩
  rw [tenth_eval u v h,mul_pow]
  exact ((hu.pow 2).pow 2).mul_right_eq_zero

variable {p : ℕ} [Fact p.Prime]

theorem y_square (p : ℕ) : aeval (y p) (cyclotomic 10 ℤ)^2 = 0 := by
  rw [tenth_square (eigen p),add_sub_cancel]
  have h : (x p + e p)^2 - (x p + e p) - 1 = (2*x p-1)*e p := by
    linear_combination golden p + nilpotent p
  rw [h,mul_pow,nilpotent,mul_zero]

theorem y_root (hp : 5 < p) : aeval (y p) (cyclotomic (10*p) ℤ) = 0 := by
  have he : cyclotomic (10*p) (Split p) = (cyclotomic 10 (Split p))^(p-1) := by
    rw [← map_cyclotomic _ (algebraMap (ZMod p) (Split p)),
      cyclotomic_mul_prime_eq_pow_of_not_dvd _ (not_dvd_ten hp),Polynomial.map_pow,
      map_cyclotomic]
  rw [aeval_def,← eval_map,map_cyclotomic,he,eval_pow,← map_cyclotomic 10
    (algebraMap ℤ (Split p)),eval_map,← aeval_def]
  exact pow_eq_zero_of_le (by omega : 2 ≤ p-1) (y_square p)

def quadLift {R : Type*} [CommRing R] {a b : R} (f : R →+* C) (u : C)
    (hu : u^2 = f a + f b * u) : QuadraticAlgebra R a b →+* C where
  toFun z := f z.re + f z.im * u
  map_zero' := by simp
  map_one' := by simp
  map_add' z w := by simp; ring
  map_mul' z w := by
    simp
    linear_combination -(f z.im * f w.im) * hu


theorem quadLift_apply {R : Type*} [CommRing R] {a b : R} (f : R →+* C) (u : C)
    (hu : u^2 = f a + f b * u) (r s : R) :
    quadLift f u hu (⟨r,s⟩ : QuadraticAlgebra R a b) = f r + f s * u := rfl

theorem interpolate (hp : 5 < p) (i : ZMod p →+* C) {u v : C}
    (hu : u*v = 1) (hs : aeval u (cyclotomic 10 ℤ)^2 = 0) :
    ∃ f : Split p →+* C, f (y p) = u := by
  let t := u+v
  let g := t^2-t-1
  let j := i (5 : ZMod p)⁻¹
  let d := (2*t-1)*g*j
  have hj : 5*j = 1 := by
    simpa [j,map_ofNat] using congrArg i (mul_inv_cancel₀ (Voltage.five_ne_zero hp))
  have hg : g^2 = 0 := (tenth_square hu).mp hs
  have hd : d^2 = 0 := by unfold d; rw [mul_pow,mul_pow,hg,mul_zero,zero_mul]
  have hc : (2*t-1)*d = g := by
    unfold d
    rw [← mul_assoc,← mul_assoc,← pow_two,show (2*t-1)^2 = 5+4*g by unfold g; ring]
    linear_combination 4*j*hg + g*hj
  have hx : (t-d)^2 = i 1 + i 1 * (t-d) := by
    rw [map_one]
    unfold g at hc
    linear_combination hd - hc
  let f₀ : B p →+* C := quadLift i (t-d) hx
  have hd' : d^2 = f₀ 0 + f₀ 0 * d := by rw [hd,map_zero,zero_mul,zero_add]
  let f₁ : Dual p →+* C := quadLift f₀ d hd'
  have et : f₁ (trace p) = t := by
    simp [trace,root,f₁,f₀,quadLift_apply]
  have eq : u^2 = f₁ (-1) + f₁ (trace p) * u := by
    rw [et,map_neg,map_one]
    unfold t
    linear_combination -hu
  exact ⟨quadLift f₁ u eq,by simp [y,quadLift_apply]⟩

end
end FourteenCovers.CyclotomicSquare
