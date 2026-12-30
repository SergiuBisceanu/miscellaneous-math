import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
The sign in the comparison between reduction modulo n and a boundary at a real
slice. The calculation is formal in a pretriangulated category.
-/
open CategoryTheory CategoryTheory.Category CategoryTheory.Pretriangulated
  CategoryTheory.Preadditive CategoryTheory.Limits

namespace Interpolation.Trace

universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ i : ℤ, Functor.Additive (shiftFunctor C i)] [Pretriangulated C]

/-- Rotate the multiplication triangle. The minus in its last arrow
determines the extension of the square on the first two objects. -/
theorem bockstein {U V X Q : C} (n : ℕ) [IsIso (n • 𝟙 X)]
    {i : U ⟶ V} {s : V ⟶ X} {δ : X ⟶ U⟦(1 : ℤ)⟧}
    {k : U ⟶ Q} {β : Q ⟶ U⟦(1 : ℤ)⟧}
    (cut : Triangle.mk i s δ ∈ distTriang C)
    (red : Triangle.mk (n • 𝟙 U) k β ∈ distTriang C)
    (r : V ⟶ Q) (hr : i ≫ r = k) :
    r ≫ β = -(s ≫ inv (n • 𝟙 X) ≫ δ) := by
  obtain ⟨x, h, h'⟩ := complete_distinguished_triangle_morphism _ _ cut
    (rot_of_distTriang _ red) (𝟙 U) r (by simpa using hr)
  change (X ⟶ U⟦(1 : ℤ)⟧) at x
  change s ≫ x = r ≫ β at h
  change δ ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 U) =
    x ≫ (-((shiftFunctor C (1 : ℤ)).map (n • 𝟙 U))) at h'
  have hx : (n • 𝟙 X) ≫ x = -δ := by
    rw [CategoryTheory.Functor.map_id, comp_id, Functor.map_nsmul, CategoryTheory.Functor.map_id, comp_neg,
      comp_nsmul, comp_id] at h'
    rw [nsmul_comp, id_comp, h', neg_neg]
  have hx' : x = -(inv (n • 𝟙 X) ≫ δ) := by
    rw [← comp_neg, ← hx, IsIso.inv_hom_id_assoc]
  rw [← h, hx', comp_neg]

/-- After mapping the left boundary into a common target, the boundary
from the opposite half-interval has the positive sign. -/
theorem oriented_boundary {U V X Q Y : C} (n : ℕ) [IsIso (n • 𝟙 X)]
    {i : U ⟶ V} {s : V ⟶ X} {δ : X ⟶ U⟦(1 : ℤ)⟧}
    {k : U ⟶ Q} {β : Q ⟶ U⟦(1 : ℤ)⟧}
    (cut : Triangle.mk i s δ ∈ distTriang C)
    (red : Triangle.mk (n • 𝟙 U) k β ∈ distTriang C)
    (r : V ⟶ Q) (hr : i ≫ r = k)
    (f : U⟦(1 : ℤ)⟧ ⟶ Y) (g : X ⟶ Y) (sides : δ ≫ f + g = 0) :
    r ≫ β ≫ f = s ≫ inv (n • 𝟙 X) ≫ g := by
  rw [← Category.assoc, bockstein n cut red r hr, neg_comp,
    Category.assoc, Category.assoc, eq_neg_of_add_eq_zero_left sides,
    comp_neg, comp_neg, neg_neg]

end Interpolation.Trace
