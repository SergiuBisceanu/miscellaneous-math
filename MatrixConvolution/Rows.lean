import MatrixConvolution.Finite
import MatrixConvolution.Glue

/-! The additional vertical laws and the index type of the matrices in (2). -/
noncomputable section
namespace MatrixConvolution.Plane
open Classical
variable {X H V O : Type} (D : Plane X H V O)
structure Vertical where
  unit : Units D.v
  unTop : ∀ a, D.v.s (unit.id a) = a
  unBottom : ∀ a, D.v.t (unit.id a) = a
  unAlong : D.hor.Over D.h unit.id
  rev : X → X
  revTop : ∀ x, D.v.s (rev x) = D.v.t x
  revBottom : ∀ x, D.v.t (rev x) = D.v.s x
  revAlong : D.h.Over D.h rev
  leftInv : ∀ x, D.v.mul (rev x) x = unit.id (D.v.t x)
  rightInv : ∀ x, D.v.mul x (rev x) = unit.id (D.v.s x)
  assoc : D.v.associative

abbrev Objects (n : ℕ) := {u : Line n H // D.hor.Path u}

end MatrixConvolution.Plane
