import GridTower.Primary

/-!
# Transvections of a binary vector space

The point of a transvection is its unique nonzero displacement. Two
transvections have the same fixed hyperplane precisely when they fix the
same vectors.
-/

namespace GridTower.Geometry

abbrev V (q : ℕ) := Fin q → ZMod 2
abbrev G (q : ℕ) := AddAut (V q)

variable {q : ℕ}

def Point (x : V q) (a : G q) : Prop :=
  x ≠ 0 ∧ a ≠ 1 ∧ ∀ v, a v = v ∨ a v = v + x

def Transvection (a : G q) : Prop := ∃ x, Point x a

def SameLine (a b : G q) : Prop := ∀ v, a v = v ↔ b v = v

end GridTower.Geometry
