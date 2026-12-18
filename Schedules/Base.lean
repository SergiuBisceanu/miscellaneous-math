import Mathlib

/-! The closed dyadic cells and the labels used in the cubical schedule theorem. -/
noncomputable section
namespace Schedules
abbrev Cube (n : ℕ) := Fin n → unitInterval
def cell (k : ℕ) (j : Fin (2^k)) : Set ℝ :=
  Set.Icc ((j.val : ℝ) / (2:ℝ)^k) (((j.val : ℝ)+1) / (2:ℝ)^k)
abbrev Grid (n : ℕ) (A : Type) := Σ k : ℕ, ((Fin n → Fin (2^k)) → A)
def Grid.Fits {n : ℕ} {A X : Type} (U : A → Set X) (g : Grid n A)
    (f : Cube n → X) : Prop :=
  ∀ j : Fin n → Fin (2^g.1), ∀ x : Cube n, (∀ i, (x i : ℝ) ∈ cell g.1 (j i)) → f x ∈ U (g.2 j)
end Schedules
