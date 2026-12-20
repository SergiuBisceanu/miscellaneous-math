import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A deterministic check for the least-squares classifier used in the appendix.
The vectors are half-differences. No stochastic assumptions are needed. -/

namespace MagneticTorus

variable {ι : Type*} [Fintype ι]

/-- Difference between the squared errors for a competitor b and the proposed
answer a, evaluated on the signal x. Positive means that a wins strictly. -/
noncomputable def gap (x a b : ι → ℝ) : ℝ :=
  ∑ j, ((x j - b j)^2 - (x j - a j)^2)

/-- A sitewise error changes the gap by a linear functional. -/
theorem gap_change (x a b e : ι → ℝ) :
    gap (x + e) a b = gap x a b + 2 * ∑ j, e j * (a j - b j) := by
  unfold gap
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.add_apply]
  ring

/-- Sharp uniform tolerance for comparison with one competing template.
For the reverse implication the worst error takes only the values ±δ. -/
theorem robust_iff (x a b : ι → ℝ) {δ : ℝ} (hd : 0 ≤ δ) :
    (∀ e : ι → ℝ, (∀ j, |e j| ≤ δ) → 0 < gap (x + e) a b) ↔
      2 * δ * ∑ j, |a j - b j| < gap x a b := by
  constructor
  · intro h
    let e := fun j ↦ if 0 ≤ a j - b j then -δ else δ
    have he : ∀ j, |e j| ≤ δ := by
      intro j
      dsimp [e]
      split <;> simp [abs_of_nonneg hd]
    have hsum : ∑ j, e j * (a j - b j) = -δ * ∑ j, |a j - b j| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [e]
      split
      · next hpos => rw [abs_of_nonneg hpos]
      · next hneg => rw [abs_of_neg (not_le.mp hneg)]; ring
    have hw := h e he
    rw [gap_change, hsum] at hw
    linarith
  · intro h e he
    have hsum : -δ * ∑ j, |a j - b j| ≤ ∑ j, e j * (a j - b j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [neg_mul]
      have h' := mul_le_mul_of_nonneg_right (he j) (abs_nonneg (a j - b j))
      rw [← abs_mul] at h'
      exact (abs_le.mp h').1
    rw [gap_change]
    linarith

end MagneticTorus
