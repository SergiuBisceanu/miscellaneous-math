import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# A retraction criterion for vanishing

Let `F` denote the cone of a comparison. Only the image of the triangle
`X → X → A ⊗ X` enters the argument. If `A → B` splits and `F(B ⊗ X)`
vanishes, its retract `F(A ⊗ X)` vanishes as well. The first arrow becomes
invertible, which forces `F(X)` to vanish if that arrow was nilpotent.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.Pretriangulated
open scoped MonoidalCategory

namespace Interpolation.Retraction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {A B X : C}

/-- A lift of the identity under precomposition is precisely a retraction. -/
theorem identity_iff_split (i : A ⟶ B) :
    𝟙 A ∈ Set.range (fun r : B ⟶ A => i ≫ r) ↔ IsSplitMono i := by
  constructor
  · rintro ⟨r, hr⟩
    exact IsSplitMono.mk' ⟨r, hr⟩
  · intro h
    exact ⟨retraction i, IsSplitMono.id i⟩

/-- It suffices to test surjectivity on the identity of `A`. -/
theorem surjective_iff_split (i : A ⟶ B) :
    Function.Surjective (fun r : B ⟶ A => i ≫ r) ↔ IsSplitMono i := by
  constructor
  · exact fun h => (identity_iff_split i).mp (h (𝟙 A))
  · intro h e
    refine ⟨retraction i ≫ e, ?_⟩
    exact (assoc i (retraction i) e).symm.trans (by rw [IsSplitMono.id, id_comp])

variable [MonoidalCategory C]
  [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : C ⥤ D)

/-- Tensoring and then applying `F` preserves the splitting. -/
theorem comparison_isIso (i : A ⟶ B) [IsSplitMono i]
    (hB : IsZero (F.obj (B ⊗ X))) (p : X ⟶ X)
    {g : F.obj X ⟶ F.obj (A ⊗ X)} {δ : F.obj (A ⊗ X) ⟶ (F.obj X)⟦(1 : ℤ)⟧}
    (hTriangle : Triangle.mk (F.map p) g δ ∈ distinguishedTriangles) :
    IsIso (F.map p) := by
  have hA : IsZero (F.obj (A ⊗ X)) :=
    IsZero.of_mono (F.map ((tensorRight X).map i)) hB
  exact (Triangle.isZero₃_iff_isIso₁ _ hTriangle).mp hA

variable [Preadditive C]

/-- A power annihilating the original endomorphism becomes invertible.
Thus the zero endomorphism of the image is invertible. -/
theorem nilpotent_vanishing [F.PreservesZeroMorphisms] (i : A ⟶ B) [IsSplitMono i]
    (hB : IsZero (F.obj (B ⊗ X))) (p : End X) (hp : IsNilpotent p)
    {g : F.obj X ⟶ F.obj (A ⊗ X)} {δ : F.obj (A ⊗ X) ⟶ (F.obj X)⟦(1 : ℤ)⟧}
    (hTriangle : Triangle.mk (F.map p) g δ ∈ distinguishedTriangles) :
    IsZero (F.obj X) := by
  obtain ⟨n, hn⟩ := hp
  have hu : IsUnit (F.mapEnd X p) :=
    (isUnit_iff_isIso _).mpr (comparison_isIso F i hB p hTriangle)
  have h := hu.pow n
  rw [← map_pow, hn] at h
  have hz : IsIso (F.map (0 : X ⟶ X)) := (isUnit_iff_isIso _).mp h
  exact IsZero.of_mono_eq_zero (F.map (0 : X ⟶ X)) (F.map_zero X X)

variable [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- For an exact functor one may instead give the source triangle and
a lift of the identity of `A`. -/
theorem exact_vanishing [F.CommShift ℤ] [F.IsTriangulated] (i : A ⟶ B)
    (lift : 𝟙 A ∈ Set.range (fun r : B ⟶ A => i ≫ r))
    (hB : IsZero (F.obj (B ⊗ X))) (p : End X) (hp : IsNilpotent p)
    {g : X ⟶ A ⊗ X} {δ : A ⊗ X ⟶ X⟦(1 : ℤ)⟧}
    (hTriangle : Triangle.mk p g δ ∈ distinguishedTriangles) : IsZero (F.obj X) := by
  have : IsSplitMono i := (identity_iff_split i).mp lift
  exact nilpotent_vanishing F i hB p hp (F.map_distinguished _ hTriangle)

end Interpolation.Retraction
