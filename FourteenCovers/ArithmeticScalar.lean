import FourteenCovers.ArithmeticLinear

/-! The rotation action is linear over the full residue algebra.
The same conjugation formula works whether the quadratic algebra is
a field or a product. -/

namespace FourteenCovers.CyclotomicSquare.Arithmetic
open Lifting MatrixLayer
noncomputable section

variable {p n : ℕ} [Fact p.Prime] (hp : 5 < p) (hn : 2 ≤ n)

attribute [local instance] Coset.rotation_normal

theorem ad_matrix (d : Letters) (v : V (GoldenSquare.B p)) :
    ad hp hn (project hp hn (marked hp hn d)) v =
      entries (AxisMatrices.ad ((data hp hn).red.mapMatrix ((pair hp hn).rep d))
        (matrix v)) := by
  obtain ⟨x,_,hx,rfl⟩ := full hp hn v
  rw [ad_coeff hp hn _ _ hx]
  exact Congruence.coeff_conj (data hp hn) (pair hp hn).realization
    le_rfl (data hp hn).length d hx

theorem ad_scalar (g : Rot hp hn) (a : GoldenSquare.B p) (v : V (GoldenSquare.B p)) :
    ad hp hn g (a • v) = a • ad hp hn g v := by
  obtain ⟨x,rfl⟩ := onto_project hp hn g
  obtain ⟨d,rfl⟩ := (pair hp hn).realization.onto x
  have e : matrix (a • v) = a • matrix v := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [matrix]
  rw [ad_matrix,ad_matrix,e,map_smul,map_smul]

theorem ad_t (g : Rot hp hn) (v : V (GoldenSquare.B p)) :
    ad hp hn g ((axes hp hn).t • v) = (axes hp hn).t • ad hp hn g v :=
  ad_scalar hp hn g _ _

end
end FourteenCovers.CyclotomicSquare.Arithmetic
