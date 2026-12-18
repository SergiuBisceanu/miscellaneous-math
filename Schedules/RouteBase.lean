import Schedules.Upper
/-! Full hyperplanes with continuously varying positions. -/
noncomputable section
namespace Schedules.Upper
abbrev DataCube (ι : Type) := ι → Set.Icc (-1 : ℝ) 1
abbrev Test (n : ℕ) (ι : Type) := Fin n × C(DataCube ι, unitInterval)
variable {n : ℕ} {ι : Type}
def Avoid (T : Finset (Test n ι)) (z : DataCube ι) (x : Cube n) : Prop :=
  ∀ a ∈ T, x a.1 ≠ a.2 z
def Side (T : Finset (Test n ι)) (z : DataCube ι) (x y : Cube n) : Prop :=
  ∀ a ∈ T, (x a.1 < a.2 z ↔ y a.1 < a.2 z)
def ActiveTests (T : Finset (Test n ι)) (z : DataCube ι) : Set (Test n ι) :=
  {a | a ∈ T ∧ 0 < a.2 z ∧ a.2 z < 1}
end Schedules.Upper
