import Interpolation.Fourier
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Inversion in the category of kernels

We use the ordinary category obtained by taking isomorphism classes
of kernels. In particular we do not need the action on global objects
to be faithful. The input for the last step is the commutative algebra
map supplied by an additive character.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped MonoidalCategory

namespace Interpolation.Fourier.Calculus

universe u v w w'
variable {B C K T U V : Type u}
  [Category.{v} B] [Category.{v} C] [Category.{v} K]
  [Category.{v} T] [Category.{v} U] [Category.{v} V]
  [Preadditive B] [HasZeroMorphisms U] [MonoidalCategory C] [MonoidalCategory T]
  (A : Calculus B C K T U V) {χ : C}

/-- Convolution of two copies of the Fourier kernel before acting on motives. -/
def square (χ : C) : K :=
  A.middle.obj (A.left.obj ((A.pair 1).obj χ) ⊗ A.right.obj ((A.pair 1).obj χ))

/-- The antidiagonal formula in the kernel category. -/
noncomputable def squareIso (h : A.Character χ) (vanish : IsZero (A.integral.obj χ)) :
    A.square χ ≅ A.graphPush.obj A.thom :=
  A.middle.mapIso (((A.leftPair 1).app χ ⊗ᵢ (A.rightPair 1).app χ) ≪≫
      (by simpa only [add_zero, zero_add] using h.add 1 0 0 1 :
        (A.phase 1 0).obj χ ⊗ (A.phase 0 1).obj χ ≅ (A.phase 1 1).obj χ)) ≪≫
    A.supported h vanish

variable {E : Type w} [Category.{w'} E]

/-- Class of a kernel as an endomorphism, with the composition law. -/
structure Realization (X : E) where
  arrow : K → (X ⟶ X)
  congr : ∀ {P Q : K}, (P ≅ Q) → arrow P = arrow Q
  composition : ∀ P Q, arrow P ≫ arrow Q =
    arrow (A.middle.obj (A.left.obj P ⊗ A.right.obj Q))

private theorem invert {X : E} (f : X ⟶ X) [IsIso (f ≫ f)] : IsIso f := by
  let g := inv (f ≫ f)
  have gr : f ≫ f ≫ g = 𝟙 X := by rw [← assoc]; exact IsIso.hom_inv_id _
  have gl : g ≫ f ≫ f = 𝟙 X := IsIso.inv_hom_id _
  have aux : f ≫ g = g ≫ f := by
    calc
      _ = (g ≫ f ≫ f) ≫ f ≫ g := by rw [gl, id_comp]
      _ = _ := by simp only [assoc, gr, comp_id]
  exact ⟨⟨f ≫ g, gr, by rw [aux, assoc, gl]⟩⟩

/-- The arrow is invertible already in the category of kernels. -/
theorem kernel_isIso (h : A.Character χ) (vanish : IsZero (A.integral.obj χ))
    {X : E} (r : A.Realization X) (graph : IsIso (r.arrow (A.graphPush.obj A.thom))) :
    IsIso (r.arrow ((A.pair 1).obj χ)) := by
  haveI : IsIso (r.arrow ((A.pair 1).obj χ) ≫ r.arrow ((A.pair 1).obj χ)) := by
    rw [r.composition]
    exact (r.congr (A.squareIso h vanish)).symm ▸ graph
  exact invert _

/-- Apply the kernel computation to the algebra morphism from convolution
to pointwise multiplication. The two algebras have the same carrier. -/
theorem cartier [MonoidalCategory E] [BraidedCategory E]
    {D : Type u} [Category.{v} D] {R : Type*} [CommRing R] [Linear R B]
    (h : A.Character χ) {z : R} (tr : Translation (A.integral.obj χ) D z)
    (u : IsUnit (z - 1)) (X : E) (r : A.Realization X)
    (graph : IsIso (r.arrow (A.graphPush.obj A.thom)))
    (P Q : CommMon E) (f : P ⟶ Q) (i : P.X ≅ X) (j : Q.X ≅ X)
    (kernel : f.hom = i.hom ≫ r.arrow ((A.pair 1).obj χ) ≫ j.inv) : IsIso f := by
  haveI := A.kernel_isIso h (tr.vanish u) r graph
  haveI : IsIso ((Mon.forget E).map ((CommMon.forget₂Mon E).map f)) := by
    change IsIso f.hom
    rw [kernel]
    infer_instance
  haveI := isIso_of_reflects_iso ((CommMon.forget₂Mon E).map f) (Mon.forget E)
  exact isIso_of_reflects_iso f (CommMon.forget₂Mon E)

end Interpolation.Fourier.Calculus
