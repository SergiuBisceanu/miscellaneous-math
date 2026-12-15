import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
## The genus gap at the square level (§§7–12)

We start at the two Riemann–Hurwitz formulas, with the fixed-point estimates
and the orbit restrictions proved geometrically in the paper. All genera
are natural numbers. The equalities use integers to keep the signs at
genus zero. In particular we need no division by the group order.
-/

namespace FourteenCovers

/-- Inputs for the nonresidual case. Here `r` is the rank of the elementary
abelian quotient, `b` the number of branch points, `d = |D|`, and `g` the
genus of the final quotient. The indices of `fixed` label the nonidentity
elements of `D`. For higher rank the proper-subgroup bound is `d ≤ b`,
and the last alternative is the sharper estimate for the full group. -/
structure SphereData (p r b d g : ℕ) where
  hp : 7 ≤ p
  hr : 1 ≤ r
  hd : 1 ≤ d
  hb : 2 ≤ b ∧ Even b
  upstairs : ℕ
  fixed : Fin (d - 1) → ℕ
  firstRH : 2 * (upstairs : ℤ) - 2 =
    (p : ℤ) ^ (r - 1) * ((b : ℤ) * (p - 1) - 2 * p)
  secondRH : (d : ℤ) * (2 * (g : ℤ) - 2) =
    2 * (upstairs : ℤ) - 2 - ∑ i, (fixed i : ℤ)
  fibre : ∀ i, (fixed i : ℤ) ≤ 2 * (p : ℤ) ^ (r - 1)
  scalar : 4 ≤ b → r = 1 → d ∣ b ∧ (Odd d ∨ d = 2)
  higher : 4 ≤ b → 2 ≤ r → d ≤ b ∨
    (d = 60 ∧ b = 12 ∧ ∀ i, (fixed i : ℤ) ≤ 2 * (p : ℤ) ^ (r - 2))
  involution : r = 1 → b = 4 → d = 2 → ∀ i, fixed i = 2

namespace SphereData

variable {p r b d g : ℕ} (a : SphereData p r b d g)

private theorem sum_bound {m : ℤ} (h : ∀ i, (a.fixed i : ℤ) ≤ m) :
    (∑ i, (a.fixed i : ℤ)) ≤ ((d : ℤ) - 1) * m := by
  have hd := a.hd
  have hn : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
  calc
    _ ≤ ∑ _ : Fin (d - 1), m := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp [Finset.sum_const, hn]

include a in
/-- The uniform version of inequality (1), allowing codimension one. -/
theorem fibre_bound :
    (p : ℤ) ^ (r - 1) * ((b : ℤ) * (p - 1) - 2 * p - 2 * (d - 1 : ℤ)) ≤
      (d : ℤ) * (2 * (g : ℤ) - 2) := by
  rw [a.secondRH, a.firstRH]
  linarith only [a.sum_bound a.fibre]

private theorem power_ge {n : ℕ} (hp : 7 ≤ p) : 1 ≤ (p : ℤ) ^ n :=
  one_le_pow₀ (by omega)

private theorem power_ge_base {n : ℕ} (hp : 7 ≤ p) (h : 1 ≤ n) :
    (p : ℤ) ≤ (p : ℤ) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_one]
  exact le_mul_of_one_le_right (by omega) (power_ge hp)

/-- Even the rank-one conclusion for a two-point cover follows from the
genus formulas. -/
theorem two_points (h : b = 2) : r = 1 ∧ a.upstairs = 0 ∧ g = 0 := by
  have h₁ := a.firstRH
  have h₂ := a.secondRH
  have hp := a.hp
  have hr := a.hr
  have hd := a.hd
  subst b
  push_cast at h₁
  have hu : (p : ℤ) ^ (r - 1) ≤ 1 := by linarith
  have hy : a.upstairs = 0 := by linarith [@power_ge p (r - 1) hp]
  refine ⟨?_, hy, ?_⟩
  · by_contra hn
    have := power_ge_base (n := r - 1) hp (by omega)
    omega
  · have hs : 0 ≤ ∑ i, (a.fixed i : ℤ) := Finset.sum_nonneg (fun _ _ => by omega)
    by_contra hg
    have : 0 ≤ (d : ℤ) * (2 * (g : ℤ) - 2) := mul_nonneg (by omega) (by omega)
    omega

include a

private theorem scalar_size (hb : 4 ≤ b) (h : r = 1) : 2 * d ≤ b := by
  obtain ⟨⟨k, hk⟩, hodd | he⟩ := a.scalar hb h
  · have ⟨j, hj⟩ := hodd
    have ⟨m, hm⟩ := a.hb.2
    have hk' : 2 ≤ k := by
      by_contra hn
      rcases (show k = 0 ∨ k = 1 by omega) with h₀ | h₁
      · rw [h₀, mul_zero] at hk
        omega
      · rw [h₁, mul_one] at hk
        omega
    rw [hk, mul_comm 2]
    exact Nat.mul_le_mul_left d hk'
  · omega

/-- At rank one the excess above the target, after multiplication by
the order, is bounded below by the simple product on the left. -/
theorem scalar_excess (h : r = 1) :
    ((b : ℤ) - d - 2) * (p - 1) ≤ (d : ℤ) * (2 * (g : ℤ) - (p - 1)) := by
  have he := a.fibre_bound
  rw [h, Nat.sub_self, pow_zero] at he
  linarith only [he]

private theorem proper_strict (hb : 4 ≤ b) (hr : 2 ≤ r) (hd : d ≤ b) :
    p - 1 < 2 * g := by
  have hp := a.hp
  have h₁ : 0 ≤ (b : ℤ) * (p - 1) - 2 * p - 2 * (d - 1 : ℤ) := by
    nlinarith [mul_nonneg (show 0 ≤ (b : ℤ) - 4 by omega)
      (show 0 ≤ (p : ℤ) - 3 by omega)]
  have h₂ : (d : ℤ) * (p - 3) <
      (p : ℤ) * ((b : ℤ) * (p - 1) - 2 * p - 2 * (d - 1 : ℤ)) := by
    have hbd : 0 ≤ (b : ℤ) - d := by omega
    have hb4 : 0 ≤ (b : ℤ) - 4 := by omega
    have hp6 : 0 < (p : ℤ) - 6 := by omega
    have hp3 : 0 ≤ (p : ℤ) - 3 := by omega
    have hp1 : 0 < (p : ℤ) - 1 := by omega
    linarith only [mul_nonneg hbd (show 0 ≤ 3 * (p : ℤ) - 3 by omega),
      mul_nonneg hb4 (mul_nonneg hp1.le hp3), mul_pos hp1 hp6]
  have h₃ := mul_le_mul_of_nonneg_right (power_ge_base (n := r - 1) hp (by omega)) h₁
  have h₄ := h₂.trans_le (h₃.trans a.fibre_bound)
  have := lt_of_mul_lt_mul_left h₄ (show 0 ≤ (d : ℤ) by omega)
  omega

private theorem full_strict (hr : 2 ≤ r) (hd : d = 60) (hb : b = 12)
    (hf : ∀ i, (a.fixed i : ℤ) ≤ 2 * (p : ℤ) ^ (r - 2)) : p - 1 < 2 * g := by
  have hp := a.hp
  have he := a.secondRH
  rw [a.firstRH, show r - 1 = r - 2 + 1 by omega, pow_succ] at he
  have hs := a.sum_bound hf
  subst d b
  push_cast at he hs
  have ht : 60 * ((p : ℤ) - 3) < (10 * (p : ℤ) - 12) * p - 118 := by
    nlinarith [sq_nonneg ((p : ℤ) - 7)]
  have h₁ : 0 ≤ (10 * (p : ℤ) - 12) * p - 118 := by linarith
  have h₂ := le_mul_of_one_le_left h₁ (power_ge (n := r - 2) hp)
  have : (p : ℤ) - 3 < 2 * (g : ℤ) - 2 := by linarith only [he, hs, ht, h₂]
  omega

theorem higher_strict (hb : 4 ≤ b) (hr : 2 ≤ r) : p - 1 < 2 * g := by
  rcases a.higher hb hr with h | ⟨h, h', hf⟩
  · exact a.proper_strict hb hr h
  · exact a.full_strict hr h h' hf

/-- The gap and the unique numerical case of equality. -/
theorem genus_gap (hb : 4 ≤ b) :
    p - 1 ≤ 2 * g ∧ (2 * g = p - 1 ↔ r = 1 ∧ b = 4 ∧ d = 2) := by
  have hp := a.hp
  have hd := a.hd
  have hr := a.hr
  by_cases h : r = 1
  · have hs := a.scalar_size hb h
    have he := a.scalar_excess h
    have hp' : 0 < (p : ℤ) - 1 := by omega
    have h₁ : 0 ≤ (b : ℤ) - d - 2 := by omega
    have h₂ := (mul_nonneg h₁ hp'.le).trans he
    have h₃ := nonneg_of_mul_nonneg_right h₂ (show 0 < (d : ℤ) by omega)
    refine ⟨by omega, ?_, ?_⟩
    · intro hg
      have hh : 2 * (g : ℤ) - (p - 1) = 0 := by omega
      rw [hh, mul_zero] at he
      have := nonpos_of_mul_nonpos_left he hp'
      omega
    · rintro ⟨_, hb', hd'⟩
      have heq := a.secondRH
      have hf := a.involution h hb' hd'
      rw [a.firstRH] at heq
      subst r b d
      have hsum : (∑ i, (a.fixed i : ℤ)) = 2 := by simp [hf]
      rw [hsum] at heq
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_ofNat] at heq
      omega
  · have := a.higher_strict hb (by omega)
    omega

/-- At the square level a nonresidual sphere is exactly a two-point
quotient. The two-point condition forces rank one. -/
theorem sphere_iff : g = 0 ↔ b = 2 := by
  have hp := a.hp
  obtain ⟨h, k, hk⟩ := a.hb
  refine ⟨?_, fun hb => (a.two_points hb).2.2⟩
  intro hg
  by_contra hn
  have := (a.genus_gap (by omega)).1
  omega

end SphereData
end FourteenCovers
