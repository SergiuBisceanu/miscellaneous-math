import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Rigidity with a fixed generic trivialization

In the ordinary categorical model of recollement the remaining datum is
a map from the special object to the nearby object. An isomorphism over
the latter preserves the generic trivialization. The geometric inputs
are the localization triangle, the two evaluations, full faithfulness
and the tensor comparison.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.MonoidalCategory
open CategoryTheory.Pretriangulated
open scoped MonoidalCategory

namespace Interpolation.Rigidity

universe v₁ v₂ u₁ u₂
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

section Evaluation

variable {F : C ⥤ D} [F.Full] {s : D ⥤ C} (ε : F ⋙ s ≅ 𝟭 C)

/-- Evaluation of an arrow between pullbacks recovers its preimage. -/
theorem evaluate {Y Z : C} (f : F.obj Y ⟶ F.obj Z) :
    (ε.app Y).inv ≫ s.map f ≫ (ε.app Z).hom = F.preimage f := by
  simpa only [Functor.comp_map, Functor.map_preimage, Functor.id_map] using
    NatIso.naturality_1 ε (F.preimage f)

variable [Limits.HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The arrow supported at zero has zero evaluation at one. Exactness
then splits the second map in the localization triangle. -/
theorem split_unit (T : Triangle C) (hT : T ∈ distinguishedTriangles)
    {t : D ⥤ C} (δ : F ⋙ t ≅ 𝟭 C) (f : F.obj T.obj₁ ⟶ F.obj T.obj₂)
    (atZero : (ε.app _).inv ≫ s.map f ≫ (ε.app _).hom = T.mor₁)
    (atOne : t.map f = 0) : ∃ r, T.mor₂ ≫ r = 𝟙 T.obj₂ := by
  have h : T.mor₁ = 0 := by
    rw [← atZero, evaluate ε f, ← evaluate δ f, atOne]
    simp
  obtain ⟨r, hr⟩ := T.yoneda_exact₂ hT (𝟙 _) (by simp [h])
  exact ⟨r, hr.symm⟩

end Evaluation

section Descent

variable (F : C ⥤ D) [F.Full] [F.Faithful] [IsIdempotentComplete C]

/-- Split the projector downstairs and compare its two splittings upstairs. -/
theorem image_of_retract {T : C} {X : D} (h : Retract X (F.obj T)) :
    F.essImage X := by
  let p := F.preimage (h.r ≫ h.i)
  have hp : p ≫ p = p := by
    apply F.map_injective
    simp [p]
  obtain ⟨Y, i, r, hi, hr⟩ := IsIdempotentComplete.idempotents_split T p hp
  have he : F.map r ≫ F.map i = h.r ≫ h.i := by rw [← F.map_comp, hr, F.map_preimage]
  have hi' : F.map i ≫ F.map r = 𝟙 _ := by rw [← F.map_comp, hi, F.map_id]
  refine ⟨Y, ⟨⟨F.map i ≫ h.r, h.i ≫ F.map r, ?_, ?_⟩⟩⟩
  · rw [assoc, ← reassoc_of% he, reassoc_of% hi', hi']
  · rw [assoc, reassoc_of% he, h.retract_assoc, h.retract]

/-- Tensoring the splitting of the unit by X exhibits X as a retract
of the pulled-back nearby object. -/
theorem tensor_image [MonoidalCategory D] {U T : C} {X : D}
    (unit : F.obj U ≅ 𝟙_ D) (h : Retract U T) (e : X ⊗ F.obj T ≅ F.obj T) :
    F.essImage X := by
  let a := (ρ_ X).symm ≪≫ (Iso.refl X ⊗ᵢ unit.symm)
  exact image_of_retract F (a.retract.trans (((h.map F).map (tensorLeft X)).trans e.retract))

end Descent

section Gluing

variable {F : C ⥤ D} [F.Full] {s : D ⥤ C} (ε : F ⋙ s ≅ 𝟭 C)
  {X : D} {U T : C}

include ε in
/-- Evaluation at the section detects arrows out of any object in the image. -/
theorem section_injective (h : F.essImage X) {f g : X ⟶ F.obj U}
    (e : s.map f = s.map g) : f = g := by
  obtain ⟨Y, ⟨a⟩⟩ := h
  apply (cancel_epi a.hom).mp
  have eq : F.preimage (a.hom ≫ f) = F.preimage (a.hom ≫ g) := by
    rw [← evaluate ε, ← evaluate ε, Functor.map_comp, Functor.map_comp, e]
  simpa using congrArg F.map eq

/-- With the generic datum fixed, the gluing arrows are objects in a slice.
There is exactly one isomorphism of these objects inducing the rigidification. -/
theorem glue (h : F.essImage X) (u : U ⟶ T) (g : X ⟶ F.obj T)
    (a : s.obj X ≅ U) (ha : s.map g ≫ (ε.app T).hom = a.hom ≫ u) :
    ∃! e : Over.mk g ≅ Over.mk (F.map u),
      s.map e.hom.left ≫ (ε.app U).hom = a.hom := by
  let b := h.getIso
  let d := (ε.app h.witness).symm ≪≫ s.mapIso b ≪≫ a
  let l := b.symm ≪≫ F.mapIso d
  have nat {A B : C} (f : A ⟶ B) :
      s.map (F.map f) ≫ (ε.app B).hom = (ε.app A).hom ≫ f := ε.hom.naturality f
  have hl : s.map l.hom ≫ (ε.app U).hom = a.hom := by
    change s.map (b.inv ≫ F.map d.hom) ≫ _ = _
    rw [Functor.map_comp, assoc, nat]
    simp [d]
  have hg : l.hom ≫ F.map u = g := by
    apply section_injective ε h
    apply (cancel_mono (ε.app T).hom).mp
    rw [Functor.map_comp, assoc, nat, ← assoc, hl, ha]
  refine ⟨Over.isoMk l hg, hl, ?_⟩
  intro e he
  apply Iso.ext
  apply Over.OverMorphism.ext
  apply section_injective ε h
  exact (cancel_mono (ε.app U).hom).mp (he.trans hl.symm)

end Gluing

universe v₃ u₃

variable {E : Type u₃} [Category.{v₃} E]
  [Limits.HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsIdempotentComplete C] [MonoidalCategory D]

/-- The extension theorem for ordinary gluing data. The two evaluations
are on the auxiliary affine line. The final section is the origin of
the affine space on which we seek the extension. -/
theorem rigidity (T : Triangle C) (hT : T ∈ distinguishedTriangles)
    {q : C ⥤ E} [q.Full] {z o : E ⥤ C} (ε₀ : q ⋙ z ≅ 𝟭 C) (ε₁ : q ⋙ o ≅ 𝟭 C)
    (f : q.obj T.obj₁ ⟶ q.obj T.obj₂)
    (atZero : (ε₀.app _).inv ≫ z.map f ≫ (ε₀.app _).hom = T.mor₁)
    (atOne : o.map f = 0)
    {π : C ⥤ D} [π.Full] [π.Faithful] {s : D ⥤ C} (ε : π ⋙ s ≅ 𝟭 C)
    (unit : π.obj T.obj₂ ≅ 𝟙_ D) {X : D}
    (cmp : X ⊗ π.obj T.obj₃ ≅ π.obj T.obj₃)
    (g : X ⟶ π.obj T.obj₃) (a : s.obj X ≅ T.obj₂)
    (ha : s.map g ≫ (ε.app T.obj₃).hom = a.hom ≫ T.mor₂) :
    ∃! e : Over.mk g ≅ Over.mk (π.map T.mor₂),
      s.map e.hom.left ≫ (ε.app T.obj₂).hom = a.hom := by
  obtain ⟨r, hr⟩ := split_unit ε₀ T hT ε₁ f atZero atOne
  have h := tensor_image π unit ⟨T.mor₂, r, hr⟩ cmp
  exact glue ε h T.mor₂ g a ha

end Interpolation.Rigidity
