import FourteenCovers.AllLevels
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
## The six first-layer vectors

The row of the signed adjacency matrix at axis i gives the coordinates
of multiplication by 2x−1 on the ith vector. This identity is valid over
a commutative algebra, including the split case.
-/

namespace FourteenCovers.FirstLayer

open Lifting Module

variable {B : Type*} [CommRing B]

def vectors (x : B) : Axis → V B :=
  ![(0,1,0), (2,-1,0), (x-1,0,-x), (-x,x,-1), (-x,x,1), (x-1,0,x)]

def conference (K : Type*) [Field K] : Matrix Axis Axis K :=
  !![0, 1, 1, 1, 1, 1;
     1, 0, 1,-1,-1, 1;
     1, 1, 0, 1,-1,-1;
     1,-1, 1, 0, 1,-1;
     1,-1,-1, 1, 0, 1;
     1, 1,-1,-1, 1, 0]

variable (K : Type*) [Field K]

theorem conference_diag (i : Axis) : conference K i i = 0 := by
  fin_cases i <;> rfl

theorem conference_off (i j : Axis) (h : i ≠ j) :
    conference K i j = 1 ∨ conference K i j = -1 := by
  fin_cases i <;> fin_cases j <;> first | exact .inl rfl | exact .inr rfl | exact (h rfl).elim

set_option maxHeartbeats 1500000 in
theorem conference_sq :
    conference K * conference K = (5 : K) • (1 : Matrix Axis Axis K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [conference, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

variable [Algebra K B]

set_option maxHeartbeats 1500000 in
theorem vectors_action (x : B) (hx : x^2 = x+1) (i : Axis) :
    (2*x-1) • vectors x i = ∑ j, conference K i j • vectors x j := by
  fin_cases i <;> ext <;> simp [vectors, conference, Fin.sum_univ_succ] <;>
    first | ring1 | linear_combination 2 * hx | linear_combination -2 * hx

variable {K}

/-- The coordinates are unchanged under any B-linear transport which
takes the six displayed vectors to a K-basis. -/
theorem axisMatrix_eq (x : B) (hx : x^2 = x+1) (F : V B →ₗ[B] V B)
    (v : Basis Axis K (V B)) (hv : ∀ i, v i = F (vectors x i)) :
    axisMatrix v (2*x-1) = conference K := by
  have h (i : Axis) : (2*x-1) • v i = ∑ j, conference K i j • v j := by
    simp_rw [hv, ← F.map_smul, vectors_action K x hx, map_sum]
    exact Finset.sum_congr rfl fun j _ =>
      (F.restrictScalars K).map_smul (conference K i j) (vectors x j)
  ext i j
  have hh := congrArg (v.coord j) (h i)
  simpa [axisMatrix, map_sum, Basis.coord_apply, Finsupp.single_apply, smul_eq_mul] using hh

end FourteenCovers.FirstLayer
