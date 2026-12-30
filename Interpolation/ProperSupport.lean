import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Whiskering

/-!
Formal excision for a comparison of functors. Joint conservativity,
vanishing on the second restriction and compatibility with composition
are hypotheses.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace Interpolation.ProperSupport

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅
variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {H : Type u₄} {T : Type u₅}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [Category.{v₄} H] [Category.{v₅} T]

variable (U : D ⥤ E) (V : D ⥤ H)
  (joint : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), IsIso (U.map f) → IsIso (V.map f) → IsIso f)

include joint

/-- The second restriction is automatically invertible between zero objects. -/
theorem excision_isIso {X Y : D} (f : X ⟶ Y) (onU : IsIso (U.map f))
    (zeroX : IsZero (V.obj X)) (zeroY : IsZero (V.obj Y)) : IsIso f := by
  apply joint f onU
  exact ⟨⟨zeroX.from_ _, zeroX.eq_of_src _ _, zeroY.eq_of_src _ _⟩⟩

/-- Any pushforward preserves the isomorphism obtained by excision. -/
theorem pushforward_isIso {X Y : D} (f : X ⟶ Y) (onU : IsIso (U.map f))
    (zeroX : IsZero (V.obj X)) (zeroY : IsZero (V.obj Y)) (P : D ⥤ T) :
    IsIso (P.map f) := by
  haveI := excision_isIso U V joint f onU zeroX zeroY
  infer_instance

/-- For a composite, transport across the two functorial identifications.
The outer comparison is required to be invertible only at the given object. -/
theorem comparison_isIso {J₁ J₂ : C ⥤ D} {P₁ P₂ : D ⥤ T} {F G : C ⥤ T}
    (a : J₁ ⟶ J₂) (b : P₁ ⟶ P₂) (c : F ⟶ G)
    (l : F ≅ J₁ ⋙ P₁) (r : G ≅ J₂ ⋙ P₂)
    (compat : c ≫ r.hom = l.hom ≫ Functor.whiskerLeft J₁ b ≫ Functor.whiskerRight a P₂)
    (X : C) (onU : IsIso (U.map (a.app X)))
    (zero₁ : IsZero (V.obj (J₁.obj X))) (zero₂ : IsZero (V.obj (J₂.obj X)))
    (outer : IsIso (b.app (J₁.obj X))) : IsIso (c.app X) := by
  haveI := pushforward_isIso U V joint (a.app X) onU zero₁ zero₂ P₂
  have h := NatTrans.congr_app compat X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h
  rw [← comp_id (c.app X), ← r.hom_inv_id_app X, ← Category.assoc, h]
  infer_instance

end Interpolation.ProperSupport
