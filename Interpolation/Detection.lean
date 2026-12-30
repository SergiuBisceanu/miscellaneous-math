import Interpolation.Rigidity
import Mathlib.Algebra.GroupWithZero.Idempotent
import Mathlib.Algebra.Ring.Regular
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Products.Basic

/-!
# Detecting support and clopen summands

Two arguments in the ordinary categories of motives. For density the
input is the splitting from `Rigidity.split_unit`. For connectedness the
input is a conservative additive pullback whose pulled-back unit has a
domain as its endomorphism ring. Neither argument assumes faithfulness.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.Pretriangulated
open scoped MonoidalCategory

namespace Interpolation.Detection

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]

section Density

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [MonoidalCategory C] [MonoidalPreadditive C]

/-- The arrow out of the closed restriction factors through the first
arrow of the localization triangle. Once the second arrow splits, the
first vanishes. Tensoring now makes the zero arrow an isomorphism. -/
theorem closed_zero (T : Triangle C) (hT : T ∈ distinguishedTriangles)
    (split : ∃ r, T.mor₂ ≫ r = 𝟙 T.obj₂) (unit : T.obj₂ ≅ 𝟙_ C)
    {X : C} (a : X ⟶ 𝟙_ C) (factor : ∃ b, b ≫ T.mor₁ ≫ unit.hom = a)
    (coidempotent : IsIso (X ◁ a)) : IsZero X := by
  obtain ⟨r, hr⟩ := split
  have h : T.mor₁ = 0 := by
    calc
      _ = T.mor₁ ≫ T.mor₂ ≫ r := by rw [hr, comp_id]
      _ = 0 := by rw [← assoc, comp_distTriang_mor_zero₁₂ T hT, zero_comp]
  obtain ⟨b, hb⟩ := factor
  have ha : a = 0 := by rw [← hb, h, zero_comp, comp_zero]
  have hx := IsZero.of_epi_eq_zero (X ◁ a) (by rw [ha, MonoidalPreadditive.whiskerLeft_zero])
  exact hx.of_iso (ρ_ X).symm

/-- Joint conservativity of the open and closed restrictions suffices:
the zero endomorphism becomes the identity in both factors. -/
theorem density [HasZeroMorphisms D] (i : D ⥤ C) (j : D ⥤ E)
    [(i.prod' j).ReflectsIsomorphisms] (P : D) (generic : IsZero (j.obj P))
    (T : Triangle C) (hT : T ∈ distinguishedTriangles)
    (split : ∃ r, T.mor₂ ≫ r = 𝟙 T.obj₂) (unit : T.obj₂ ≅ 𝟙_ C)
    (a : i.obj P ⟶ 𝟙_ C) (factor : ∃ b, b ≫ T.mor₁ ≫ unit.hom = a)
    (coidempotent : IsIso (i.obj P ◁ a)) : IsZero P := by
  have special := closed_zero T hT split unit a factor coidempotent
  have h : (i.prod' j).map (0 : P ⟶ P) = 𝟙 ((i.prod' j).obj P) :=
    Prod.ext (special.eq_of_src _ _) (generic.eq_of_src _ _)
  have : IsIso (0 : P ⟶ P) := by
    rw [← isIso_iff_of_reflects_iso _ (i.prod' j), h]
    infer_instance
  exact IsZero.of_mono_zero P P

end Density

section Connectedness

variable [Preadditive C] [Preadditive D] {R : Type*} [CommRing R] [IsDomain R]
  (F : C ⥤ D) [F.Additive] [F.ReflectsIsomorphisms]

/-- A conservative additive functor detects trivial projectors if the
endomorphism ring upstairs is a domain. To detect zero one reflects
invertibility of the complementary projector. -/
theorem projector {U : C} (scalar : End (F.obj U) ≃+* R)
    (e : U ⟶ U) (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 U := by
  let p : End (F.obj U) := F.map e
  have hp : p * p = p := by
    change F.map e ≫ F.map e = F.map e
    rw [← F.map_comp, he]
  have hs : IsIdempotentElem (scalar p) := by
    unfold IsIdempotentElem
    rw [← map_mul, hp]
  rcases (IsIdempotentElem.iff_eq_zero_or_one (p := scalar p)).mp hs with h | h
  · left
    have hz : F.map e = 0 := scalar.injective (h.trans (map_zero scalar).symm)
    have : IsIso (𝟙 U - e) := by
      rw [← isIso_iff_of_reflects_iso _ F, F.map_sub, F.map_id, hz, sub_zero]
      infer_instance
    apply (cancel_mono (𝟙 U - e)).mp
    rw [Preadditive.comp_sub, comp_id, he, sub_self, zero_comp]
  · right
    have hi : F.map e = 𝟙 _ := scalar.injective (h.trans (map_one scalar).symm)
    have : IsIso e := by
      rw [← isIso_iff_of_reflects_iso _ F, hi]
      infer_instance
    exact (cancel_mono e).mp (he.trans (id_comp e).symm)

/-- A clopen projector which is the identity on one nonempty test is
the identity everywhere. The test pullback only needs to preserve zero
morphisms and identify the unit. -/
theorem connectedness [MonoidalCategory C] [MonoidalCategory E] [HasZeroMorphisms E]
    (scalar : End (F.obj (𝟙_ C)) ≃+* R)
    (G : C ⥤ E) [G.PreservesZeroMorphisms] (unit : G.obj (𝟙_ C) ≅ 𝟙_ E)
    (nonempty : ¬ IsZero (𝟙_ E)) (e : 𝟙_ C ⟶ 𝟙_ C) (he : e ≫ e = e)
    (test : G.map e = 𝟙 _) : e = 𝟙 _ := by
  refine (projector F scalar e he).resolve_left fun hz => nonempty ?_
  apply IsZero.of_iso _ unit.symm
  rw [IsZero.iff_id_eq_zero, ← test, hz, G.map_zero]

end Connectedness

end Interpolation.Detection
