import TriangularFiniteness.Reduction
import TriangularFiniteness.Local

/-! The two matrix checks in §§7 and 9. -/
namespace TriangularFiniteness.Reduction
open Local
variable {K : Type*} [Field K]

def tr (X : Mat K) : K := X.a + X.d

/-- A nonscalar determinant-one matrix whose square is scalar has trace
zero in every characteristic. -/
theorem tr_zero_of_involution (X : Mat K)
    (nonscalar : X.b ≠ 0 ∨ X.c ≠ 0 ∨ X.a ≠ X.d)
    (hb : (X.mul X).b = 0) (hc : (X.mul X).c = 0)
    (hd : (X.mul X).a = (X.mul X).d) : tr X = 0 := by
  simp only [Mat.mul] at hb hc hd
  rcases nonscalar with h|h|h
  · exact (mul_eq_zero.mp (show X.b * tr X = 0 by unfold tr; linear_combination hb)).resolve_left h
  · exact (mul_eq_zero.mp (show X.c * tr X = 0 by unfold tr; linear_combination hc)).resolve_left h
  · exact (mul_eq_zero.mp (show (X.a-X.d) * tr X = 0 by unfold tr; linear_combination hd)).resolve_left
      (sub_ne_zero.mpr h)

theorem trace_squares (X Y : Mat K) :
    tr ((X.mul X).mul (Y.mul Y)) =
      tr X * tr Y * tr (X.mul Y) - tr X^2 * Y.det - tr Y^2 * X.det + 2 * X.det * Y.det := by
  simp only [tr,Mat.mul,Mat.det]
  ring

/-- In signature (3,4,4) the product of the squares cannot be
a projective involution in odd characteristic. -/
theorem exclude_octahedral (X Y : Mat K) (odd : (2 : K) ≠ 0)
    (hx : X.det = 1) (hy : Y.det = 1)
    (ex : tr X ^ 2 = 2) (ey : tr Y = tr X) (et : tr (X.mul Y) = -1) :
    tr ((X.mul X).mul (Y.mul Y)) ≠ 0 := by
  rw [trace_squares, hx, hy, et, ey, ← pow_two, ex]
  convert neg_ne_zero.mpr (mul_ne_zero odd odd) using 1
  ring

abbrev Tangent (K : Type*) := K × K × K

def traceless (x : Tangent K) : Mat K := ⟨x.1,x.2.1,x.2.2,-x.1⟩

def horizontal (K : Type*) [Field K] : Tangent K →+ Tangent K where
  toFun x := (x.1,-x.2.1,-x.2.2)
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp [add_comm]

def vertical (K : Type*) [Field K] : Tangent K →+ Tangent K where
  toFun x := (-x.1,-x.2.2,-x.2.1)
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp [add_comm]

def halfTurns (odd : (2 : K) ≠ 0) : Turns (Tangent K) where
  a := horizontal K
  b := vertical K
  aa x := by simp [horizontal]
  bb x := by simp [vertical]
  ab x := by simp [horizontal,vertical]
  separate x ha hb := by
    have eq (z : K) (hz : -z = z) : z = 0 :=
      (mul_eq_zero.mp (show 2*z = 0 by linear_combination -hz)).resolve_left odd
    rcases x with ⟨x,y,z⟩
    simp [horizontal] at ha
    simp [vertical] at hb
    exact Prod.ext (eq x hb.1) (Prod.ext (eq y ha.1) (eq z ha.2))

/-- After diagonalizing one lift the other can be normalized by a
diagonal change of basis over the algebraic closure. -/
theorem adjoint_half_turns (odd : (2 : K) ≠ 0) (i : K) (hi : i^2 = -1)
    (x : Tangent K) :
    let A : Mat K := ⟨i,0,0,-i⟩
    let B : Mat K := ⟨0,1,-1,0⟩
    (A.mul (traceless x)).mul A.adj = traceless ((halfTurns odd).a x) ∧
    (B.mul (traceless x)).mul B.adj = traceless ((halfTurns odd).b x) := by
  simp [Mat.mul,Mat.adj,traceless,halfTurns,horizontal,vertical]
  all_goals ring_nf
  all_goals simp [hi]

end TriangularFiniteness.Reduction
