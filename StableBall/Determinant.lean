import StableBall.Jacobian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.Module.Determinant

/-! # The real block Jacobian

Rotate the point to the first complex coordinate. A traceless symmetric
three-by-three tensor then supplies five independent entries. The real
four-by-four derivative and its Schur matrix are computed at these entries.
-/

noncomputable section

namespace StableBall

/-- The traceless tensor has rows `(H,K,B)`, `(K,−X−H,C)`, `(B,C,X)`. -/
structure BlockCoordinates where
  H : ℝ
  K : ℝ
  B : ℝ
  C : ℝ
  X : ℝ

namespace BlockCoordinates

variable (P : BlockCoordinates)

def T := -P.X-P.H
def Z := P.X^2+P.B^2+P.C^2
def m := (2/3)*(P.H^2+P.T^2+P.X^2+2*(P.K^2+P.B^2+P.C^2))
def d := P.H*P.T*P.X+2*P.K*P.B*P.C-P.X*P.K^2-P.T*P.B^2-P.H*P.C^2

def tensor : Matrix (Fin 3) (Fin 3) ℝ := !![P.H, P.K, P.B; P.K, P.T, P.C; P.B, P.C, P.X]

theorem tensor_det : P.tensor.det = P.d := by
  simp [tensor, Matrix.det_fin_three, d]; ring

/-- The two pairs of real coordinates are the two complex entries of the point. -/
def derivativeMatrix (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1+a*P.X, 0, 3*a*P.B, 3*a*P.C;
     0, 1+a*P.X, -a*P.C, a*P.B;
     a*P.B, -a*P.C, 1-a*P.X+2*a*P.H, 2*a*P.K;
     a*P.C, a*P.B, 2*a*P.K, 1-a*P.X+2*a*P.T]

/-- The polynomial Schur matrix is valid even when `1+aX` vanishes. -/
def schurMatrix (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let U := 1-a^2*P.Z
  let k := 2*a*(1+a*P.X)*P.K-2*a^2*P.B*P.C
  !![U+2*a*(1+a*P.X)*P.H-2*a^2*P.B^2, k;
     k, U+2*a*(1+a*P.X)*P.T-2*a^2*P.C^2]

theorem det_eq_schur (a : ℝ) : (P.derivativeMatrix a).det = (P.schurMatrix a).det := by
  rw [Matrix.det_succ_row_zero]
  simp [derivativeMatrix, schurMatrix, Matrix.det_fin_three, Matrix.det_fin_two, Matrix.submatrix_apply,
    Fin.sum_univ_succ, Fin.succAbove, Z]
  ring

/-- The actual derivative determinant as a polynomial in the tensor invariants. -/
theorem det_eq_invariants (a : ℝ) : (P.derivativeMatrix a).det =
    1-2*a*P.X-3*a^2*P.m + a^3*((6*P.Z-3*P.m)*P.X+4*P.d) + a^4*(3*P.Z^2+4*P.X*P.d) := by
  rw [P.det_eq_schur, Matrix.det_fin_two]
  change _ - (2*a*(1+a*P.X)*P.K-2*a^2*P.B*P.C)*(2*a*(1+a*P.X)*P.K-2*a^2*P.B*P.C) = _
  rw [← sq]
  exact jacobian_schur a P.H P.K P.B P.C P.X

end BlockCoordinates

/-- Eigenvalues of the traceless tensor in the ordered eigenvalue triangle. -/
def blockEigenvalues (b c : ℝ) : Fin 3 → ℝ :=
  ![(-2+2*c)/4, (-2+3*b+2*c)/4, (4-3*b-4*c)/4]

/-- The rotated entries and principal eigenvalues describe the same four
invariants. The direction has squared coordinates `((1−z)v,(1−z)(1−v),z)`. -/
structure BlockEigenframe (P : BlockCoordinates) (b c z v : ℝ) : Prop where
  linear : P.X = blockEigenvalues b c 0*(1-z)*v + blockEigenvalues b c 1*(1-z)*(1-v) + blockEigenvalues b c 2*z
  quadratic : P.Z = (blockEigenvalues b c 0)^2*(1-z)*v + (blockEigenvalues b c 1)^2*(1-z)*(1-v) + (blockEigenvalues b c 2)^2*z
  trace_sq : P.m = (2/3)*((blockEigenvalues b c 0)^2+(blockEigenvalues b c 1)^2+(blockEigenvalues b c 2)^2)
  determinant : P.d = blockEigenvalues b c 0*blockEigenvalues b c 1*blockEigenvalues b c 2

/-- The invariant dictionary follows from an orthogonal diagonalization.
The last row of `Q` is the direction in the principal frame. -/
theorem BlockEigenframe.of_orthogonal {P : BlockCoordinates} {b c z v : ℝ}
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (ho : Q.transpose * Q = 1)
    (hd : P.tensor = Q * Matrix.diagonal (blockEigenvalues b c) * Q.transpose)
    (h₀ : Q 2 0 ^ 2 = (1-z)*v) (h₁ : Q 2 1 ^ 2 = (1-z)*(1-v)) (h₂ : Q 2 2 ^ 2 = z) :
    BlockEigenframe P b c z v := by
  let e := blockEigenvalues b c
  let D := Matrix.diagonal e
  let e₂ := fun i => e i ^ 2
  have hD₂ : D * D = Matrix.diagonal e₂ := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [e₂, sq]
  have hs : P.tensor * P.tensor = Q * Matrix.diagonal e₂ * Q.transpose := by
    rw [hd, ← hD₂]
    change Q * D * Q.transpose * (Q * D * Q.transpose) = Q * (D * D) * Q.transpose
    calc
      _ = Q * D * (Q.transpose * Q) * D * Q.transpose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [ho, mul_one, Matrix.mul_assoc Q D D]
  have he (f : Fin 3 → ℝ) : (Q * Matrix.diagonal f * Q.transpose) 2 2 =
      f 0*((1-z)*v) + f 1*((1-z)*(1-v)) + f 2*z := by
    calc
      _ = f 0*(Q 2 0)^2 + f 1*(Q 2 1)^2 + f 2*(Q 2 2)^2 := by
        rw [Matrix.mul_apply]
        simp [Fin.sum_univ_succ, Matrix.mul_diagonal, Matrix.transpose_apply]; ring
      _ = _ := by rw [h₀, h₁, h₂]
  constructor
  · calc
      _ = P.tensor 2 2 := rfl
      _ = _ := by rw [hd, he]; ring
  · calc
      _ = (P.tensor * P.tensor) 2 2 := by
        simp [BlockCoordinates.tensor, BlockCoordinates.Z, Matrix.mul_apply, Fin.sum_univ_succ]; ring
      _ = _ := by rw [hs, he]; dsimp [e₂, e]; ring
  · have htr := congrArg Matrix.trace hs
    rw [Matrix.trace_mul_comm (Q * Matrix.diagonal e₂) Q.transpose, ← Matrix.mul_assoc,
      ho, one_mul, Matrix.trace_diagonal] at htr
    have hl : Matrix.trace (P.tensor * P.tensor) = 3/2*P.m := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, BlockCoordinates.tensor,
        BlockCoordinates.m, Fin.sum_univ_succ]; ring
    rw [hl] at htr
    simp [Fin.sum_univ_succ, e₂, e] at htr
    linarith
  · have hdet := congrArg Matrix.det ho
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    have hp := congrArg Matrix.det hd
    rw [P.tensor_det, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hp
    simp [Fin.prod_univ_succ] at hp
    calc
      _ = _ := hp
      _ = _ := by linear_combination (blockEigenvalues b c 0 * blockEigenvalues b c 1 * blockEigenvalues b c 2) * hdet

theorem BlockEigenframe.det {P : BlockCoordinates} {b c z v : ℝ} (F : BlockEigenframe P b c z v) :
    (P.derivativeMatrix (7/50)).det = jacobianQuartic b c z v := by
  rw [P.det_eq_invariants, F.linear, F.quadratic, F.trace_sq, F.determinant]
  rfl

/-- A real linear derivative in any basis admitting the rotated normal form. -/
structure BlockData {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b c z v : ℝ) : Prop where
  normal : ∃ (basis : Module.Basis (Fin 4) ℝ E) (P : BlockCoordinates),
    LinearMap.toMatrix basis basis A.toLinearMap = P.derivativeMatrix (7/50) ∧ BlockEigenframe P b c z v

namespace BlockData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →L[ℝ] E} {b c z v : ℝ}

theorem det (D : BlockData A b c z v) : A.det = jacobianQuartic b c z v := by
  obtain ⟨basis, P, hmat, F⟩ := D.normal
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix basis, hmat, F.det]

theorem abs_det (D : BlockData A b c z v) (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : b+c ≤ 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) : |A.det| = jacobianQuartic b c z v := by
  have hy : Real.sqrt z ∈ Set.Icc (0:ℝ) 1 := ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one).mpr hz.2⟩
  have hj := jacobian_ratio hb hc hbc hy hv
  rw [Real.sq_sqrt hz.1] at hj
  rw [D.det, abs_of_nonneg (by linarith [jacAxialJ_pos (Real.sqrt z)])]

end BlockData
end StableBall
