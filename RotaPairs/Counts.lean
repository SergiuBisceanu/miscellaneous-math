import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.LinearCombination

/-!
Derive the three integer weight equations by counting images of a pair.
Cancellation is over the integers, before reduction to characteristic `p`.
-/

namespace RotaPairs

/-- The transposition count, intersection count and total count determine
all three weights. The last two hypotheses have been cleared of fractions. -/
theorem pair_count_equations {p n : ℕ} (hn4 : 4 ≤ n) (hn : n = p + 1)
    {A μ W₂ W₁ W₀ : ℤ}
    (hμ : (n.factorial : ℤ) * μ = A)
    (h₂ : (n : ℤ) * ((n : ℤ) - 1) * W₂ = 2 * μ)
    (hint : ((n : ℤ) - 1) * (2 * W₂ + 2 * ((n : ℤ) - 2) * W₁) = 2 * μ)
    (htotal : 2 * W₂ + 4 * ((n : ℤ) - 2) * W₁ +
      ((n : ℤ) - 2) * ((n : ℤ) - 3) * W₀ = 2 * μ) :
    W₂ * n * p * n.factorial = 2 * A ∧
    W₁ * n * p * n.factorial = A ∧
    W₀ * n * ((p : ℤ) - 2) * n.factorial = 2 * A := by
  have hn₁ : (n : ℤ) - 1 ≠ 0 := by omega
  have hn₂ : (n : ℤ) - 2 ≠ 0 := by omega
  have h₁ : (n : ℤ) * ((n : ℤ) - 1) * W₁ = μ := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (2 : ℤ) ≠ 0) hn₂)
    linear_combination (n : ℤ) * hint - 2 * h₂
  have h₀ : (n : ℤ) * ((n : ℤ) - 3) * W₀ = 2 * μ := by
    apply mul_left_cancel₀ (mul_ne_zero hn₁ hn₂)
    linear_combination (n : ℤ) * ((n : ℤ) - 1) * htotal - 2 * h₂ -
      4 * ((n : ℤ) - 2) * h₁
  rw [show (p : ℤ) = (n : ℤ) - 1 by omega]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (n.factorial : ℤ) * h₂ + 2 * hμ
  · linear_combination (n.factorial : ℤ) * h₁ + hμ
  · linear_combination (n.factorial : ℤ) * h₀ + 2 * hμ

end RotaPairs
