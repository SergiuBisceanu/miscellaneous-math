import Puthoff.Terminals

/-! A traceless involution encoded by its two real eigenlines.
All results precede any choice of spatial domain. -/
noncomputable section
namespace Puthoff.Incidence

open Matrix Terminals Set
abbrev Plane := Fin 2 → ℝ
abbrev End₂ := Matrix (Fin 2) (Fin 2) ℝ

def line (u : ℝ) : Plane := ![u, 1]

def X (y u : ℝ) : End₂ :=
  !![u / y, (y^2 - u^2) / y; 1/y, -u/y]

theorem eigenlines {y : ℝ} (hy : 0 < y) (u : ℝ) :
    X y u *ᵥ line (u+y) = line (u+y) ∧ X y u *ᵥ line (u-y) = -line (u-y) := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [X, line, mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring

theorem involution {y : ℝ} (hy : 0 < y) (u : ℝ) :
    X y u * X y u = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem contraction {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    (X a u * X b v).trace / 2 = pairing a b (v - u) := by
  simp [X, trace, Fin.sum_univ_two, pairing]
  field_simp
  ring

/-- Connect the projective calculation to admissibility of the entire chord. -/
theorem admissible {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    -1 < (X a u * X b v).trace / 2 ↔
    ∀ z ∈ Icc (0:ℝ) 1, 0 < poly a b (v-u) z := by
  rw [contraction ha hb, pairing_iff ha hb, positive_iff ha hb]

/-- Every solution of the affine interpolation lies in the same central section. -/
theorem section_plane {a b y u v z : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y)
    (hp : y^2 = poly a b (v-u) z) :
    y • X y ((1-z)*u+z*v) =
      ((1-z)*a) • X a u + (z*b) • X b v := by
  unfold poly at hp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X] <;> field_simp <;> linarith only [hp]

end Puthoff.Incidence
