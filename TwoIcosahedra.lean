import TwoIcosahedra.Boundary
import TwoIcosahedra.Contour
import TwoIcosahedra.Tangency
import TwoIcosahedra.Invariant
import TwoIcosahedra.Pencil
import TwoIcosahedra.Example
import TwoIcosahedra.Faces

/-!
The six-axis contour test of §4. Given the harmonic evaluation formula
and the common orthogonal line, integrate each matrix entry and apply the
Gram criterion. All pairings below are complex bilinear.
-/

namespace TwoIcosahedra

open Complex Metric Module
open scoped Real Matrix

/-- All six poles are in the chosen affine chart. The radii need only keep
the other pole out of each closed disc. -/
theorem six_contours_iff_null {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (B : LinearMap.BilinForm ℂ V) (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hdim : finrank ℂ V = 7) (F : V) (hF : F ≠ 0) (v : Fin 6 → V)
    (u : Fin 6 → Fin 3 → ℂ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (heval : ∀ i j, B (v i) (v j) = (u i ⬝ᵥ u j) ^ 3 - 3 / 5 * (u i ⬝ᵥ u j))
    (huniq : B.orthogonal (Submodule.span ℂ (Set.range v)) = ℂ ∙ F)
    (r : Fin 6 → ℂ) (hr : ∀ i, axisQuad (u i) (r i) = 0)
    (hd : ∀ i, 2 * quadA (u i) * r i + quadB (u i) = 2)
    (R : Fin 6 → ℝ) (hR : ∀ i, 0 < R i)
    (haway : ∀ i, ∀ z ∈ closedBall (r i) (R i), 2 + quadA (u i) * (z - r i) ≠ 0) :
    axisDet (Matrix.of fun i j =>
      2 * ((2 * π * I)⁻¹ * (∮ z in C(r i, R i),
        axisQuad (u j) z ^ 3 / axisQuad (u i) z ^ 4))) = 0 ↔
      B F F = 0 := by
  apply six_axis_det_iff_null B hs hn hdim F hF v u heval huniq
  intro i j
  exact legendre_contour (u i) (u j) (hu j)
    (r i) (hr i) (hd i) (R i) (hR i) (haway i)

end TwoIcosahedra
