import RotaPairs.Placement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Returning a sequential strategy to the original coordinates

The first basis, in prescribed order, is the coordinate basis in the
normalized problem. Left multiplication by its matrix returns every
vector to the original coordinates and preserves every chosen placement.
-/

namespace RotaPairs

open Equiv Matrix

noncomputable section

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

section Ring

variable [CommRing K]

/-- Apply the same linear transformation to every vector in the table. -/
def transformTable (B : Matrix ι ι K) (A : Table ι K) : Table ι K :=
  fun j => B * A j

theorem transform_place (B : Matrix ι ι K) (A : Table ι K) (i : ι)
    (C : Matrix ι ι K) (τ : Perm ι) :
    transformTable B (place A i C τ) = place (transformTable B A) i (B * C) τ := by
  funext j
  unfold transformTable place
  rw [Matrix.mul_updateCol]
  rfl

end Ring

variable [Field K]

private theorem undo_normalization (B C : Matrix ι ι K) (hB : B.det ≠ 0) :
    B * (B⁻¹ * C) = C := by
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), Matrix.one_mul]

theorem normalized_nonsingular (B C : Matrix ι ι K)
    (hB : B.det ≠ 0) (hC : C.det ≠ 0) : (B⁻¹ * C).det ≠ 0 := by
  intro hz
  apply hC
  calc
    C.det = (B * (B⁻¹ * C)).det := congrArg Matrix.det (undo_normalization B C hB).symm
    _ = 0 := by rw [Matrix.det_mul, hz, mul_zero]

/-- Normalize each new input on arrival and use the same permutation
chosen by the strategy in normalized coordinates. -/
theorem wins_transform (B : Matrix ι ι K) (hB : B.det ≠ 0)
    (is : List ι) (A : Table ι K) (hw : Wins is A) :
    Wins is (transformTable B A) := by
  induction is generalizing A with
  | nil =>
    intro j
    rw [transformTable, Matrix.det_mul]
    exact mul_ne_zero hB (hw j)
  | cons i is ih =>
    intro C hC
    obtain ⟨τ, hτ⟩ := hw (B⁻¹ * C) (normalized_nonsingular B C hB hC)
    have h := ih _ hτ
    rw [transform_place, undo_normalization B C hB] at h
    exact ⟨τ, h⟩

/-- Return from a normalized first row and normalized second basis to
the original inputs, keeping the prescribed first order and second placement. -/
theorem wins_original (first i : ι) (is : List ι) (B C : Matrix ι ι K)
    (hB : B.det ≠ 0) (τ : Perm ι)
    (hw : Wins is (place (place 0 first 1 1) i (B⁻¹ * C) τ)) :
    Wins is (place (place 0 first B 1) i C τ) := by
  have hz : transformTable B 0 = 0 := by
    funext j
    exact Matrix.mul_zero B
  have h := wins_transform B hB is _ hw
  rw [transform_place, transform_place, hz, Matrix.mul_one, undo_normalization B C hB] at h
  exact h

end
end RotaPairs
