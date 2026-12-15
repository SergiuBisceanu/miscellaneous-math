import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The local fifth-power calculation and the genus obstruction in §§5, 15–17.
The character computations and subgroup classification are separate inputs. -/
namespace FourteenCovers

/-- Cayley–Hamilton over a ring, including the first infinitesimal neighbourhood. -/
theorem fifth_power {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (x t : R) (T : A) (hx : x^2 = 2 + t) (hT : T^2 = x • T - 1) :
    T^5 = (t^2+t-1) • T - (x^3-2*x) • (1 : A) := by
  have step (i : ℕ) (u v : R) (hi : T^i = u • T - v • (1 : A)) :
      T^(i+1) = (u*x-v) • T - u • (1 : A) := by
    rw [pow_succ, hi, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← pow_two, hT,
        smul_sub, smul_smul, sub_smul]
    exact sub_right_comm _ _ _
  have h2 : T^2 = x • T - (1 : R) • (1 : A) := by rw [one_smul, hT]
  have h3 := step _ _ _ h2
  have h4 := step _ _ _ h3
  have h5 := step _ _ _ h4
  have e : (x*x-1)*x-x = x^3-2*x := by ring
  have f : ((x*x-1)*x-x)*x-(x*x-1) = t^2+t-1 := by
    linear_combination (x^2+t-1)*hx
  rw [f,e] at h5
  exact h5

/-- The order at the square from its first layer and residue. -/
theorem order_at_square {G S : Type*} [Group G] [Group S]
    (ρ : G →* S) (T : G) {p : ℕ} (h : orderOf (ρ T) = 5)
    (ht : orderOf (T^5) = p) : orderOf T = 5*p := by
  have hd : 5 ∣ orderOf T := by
    rw [← h, orderOf_dvd_iff_pow_eq_one, ← map_pow, pow_orderOf_eq_one, map_one]
  rw [orderOf_pow' T (by decide : (5:ℕ) ≠ 0), Nat.gcd_eq_right hd] at ht
  rw [← ht, Nat.mul_div_cancel' hd]

/-- Class bounds from the four rows of the exceptional table, or the
uniform estimate. The three entries control every *proper* power. -/
inductive FixedBounds (q r a b c : ℚ) : Prop
  | general (large : (49 ≤ q ∧ 25 ≤ r) ∨ (625 ≤ q ∧ 7 ≤ r))
      (ha : a ≤ 2/(q-1)) (hb : b ≤ 2/(q-1)) (hc : c ≤ 2/(q-1))
  | nonsplit (hq : q = 125) (hr : r = 7)
      (ha : a ≤ 1/63) (hb : b ≤ 1/125) (hc : c ≤ 1/125)
  | point (hq : q = 25) (hr : r = 13)
      (ha : a ≤ 1/13) (hb : b ≤ 1/13) (hc : c ≤ 0)
  | other (hq : q = 25) (hr : r = 13)
      (ha : a ≤ 1/13) (hb : b ≤ 1/30) (hc : c ≤ 1/300)
  | kernel (hq : q = 25) (hr : r = 13)
      (ha : a ≤ 1/25) (hb : b ≤ 1/25) (hc : c ≤ 1/25)

theorem residual_margin {q r a b c : ℚ} (h : FixedBounds q r a b c) :
    0 ≤ 1/6 - 1/r - (a/2 + 2*b/3 + (r-1)/r*c) := by
  cases h with
  | general large ha hb hc =>
    have hq : 1 < q := by rcases large with h | h <;> linarith
    have hr : 1 < r := by rcases large with h | h <;> linarith
    have pos : 0 < r := by linarith
    have pq : 0 < q - 1 := by linarith
    have h1 : (r-1)/r*c ≤ 2/(q-1) := by
      calc
        _ ≤ (r-1)/r*(2/(q-1)) := mul_le_mul_of_nonneg_left hc
          (div_nonneg (by linarith) pos.le)
        _ ≤ 1*(2/(q-1)) := mul_le_mul_of_nonneg_right
          ((div_le_iff₀ pos).mpr (by linarith)) (div_nonneg (by norm_num) pq.le)
        _ = _ := one_mul _
    rcases large with ⟨l,m⟩ | ⟨l,m⟩
    · have h2 : 2/(q-1) ≤ 2/48 := (div_le_iff₀ pq).mpr (by linarith)
      have h3 : 1/r ≤ 1/25 := (div_le_iff₀ pos).mpr (by linarith)
      linarith
    · have h2 : 2/(q-1) ≤ 2/624 := (div_le_iff₀ pq).mpr (by linarith)
      have h3 : 1/r ≤ 1/7 := (div_le_iff₀ pos).mpr (by linarith)
      linarith
  | _ => subst r; norm_num; linarith

/-- A moving block with a certified fixed fraction excludes a sphere.
Non-strict inequalities matter at q = 25, r = 13. -/
theorem moving_block_positive_genus {q r a b c : ℚ} {g n : ℕ}
    (h : FixedBounds q r a b c) (hn : 0 < n)
    (rh : 1/6 - 1/r - (a/2 + 2*b/3 + (r-1)/r*c) ≤
      (2*(g:ℚ)-2)/(n:ℚ)) : 0 < g := by
  have e := (le_div_iff₀ (by exact_mod_cast hn : (0:ℚ) < n)).mp
    ((residual_margin h).trans rh)
  by_contra! h0
  rw [Nat.eq_zero_of_le_zero h0] at e
  norm_num at e

end FourteenCovers
