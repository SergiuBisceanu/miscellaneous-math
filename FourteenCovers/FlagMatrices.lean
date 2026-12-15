import FourteenCovers.FlagWords
import FourteenCovers.AxisMatrices

/-!
The projective relation test for the degree 60p family. Use the same
determinant-one traces as in the triangle representation. The residue
algebra need not be a field. No order or size of the image is assumed.
-/
namespace FourteenCovers.FlagTable
open AxisMatrices
variable {A : Type*} [CommRing A]

structure Matrices (A : Type*) [CommRing A] where
  R : Mat A
  T : Mat A
  x : A
  e : A
  golden : x^2 = x+1
  square : e^2 = 0
  detR : R.det = 1
  detT : T.det = 1
  trR : R.trace = 0
  trT : T.trace = x+e
  trRT : (R*T).trace = -1

namespace Matrices
variable (D : Matrices A)

def generator (b : Bool) := if b then D.R else D.T

def word : Word → Mat A
  | [] => 1
  | b::w => D.generator b * word w

theorem rr : D.R * D.R = -1 := by rw [square_of_det_one D.detR,D.trR,zero_smul,zero_sub]

theorem tt : D.T * D.T = (D.x+D.e) • D.T - 1 := by
  rw [square_of_det_one D.detT,D.trT]

theorem tr : D.T * D.R = (D.x+D.e) • D.R - 1 - D.R * D.T := by
  have eq := anticommutator D.R D.T
  rw [D.trR,D.trT,D.trRT,zero_smul,zero_add,zero_mul,sub_zero,
    neg_smul,one_smul,← sub_eq_add_neg] at eq
  exact eq_sub_of_add_eq' eq

theorem trt : D.T * (D.R * D.T) = D.R - D.T := by
  rw [← mul_assoc,D.tr,sub_mul,sub_mul,smul_mul_assoc,one_mul,mul_assoc D.R D.T D.T,
    D.tt,mul_sub,mul_smul_comm,mul_one]
  module

def num (z : FlagTable.Pair) : A := (z.1 : A) + z.2 * D.x

def eval (z : Quad) : Mat A :=
  D.num z.1 • (1 : Mat A) + D.num z.2.1 • D.R + D.num z.2.2.1 • D.T +
    D.num z.2.2.2 • (D.R * D.T)

theorem eval_add (y z : Quad) : D.eval (y+z) = D.eval y + D.eval z := by
  simp [eval,num,add_mul,add_smul]
  module

theorem eval_smul (k : ℤ) (y : Quad) : D.eval (k • y) = k • D.eval y := by
  rw [← Int.cast_smul_eq_zsmul A k (D.eval y)]
  simp [eval,num]
  module

theorem num_gold (z : FlagTable.Pair) : D.num (gold z) = D.x * D.num z := by
  simp [num,gold]
  linear_combination -(z.2 : A) * D.golden

theorem evaluate (b : Bool) (z : Quad) :
    D.generator b * D.eval z = D.eval (left b z) + D.e • D.eval (diff b z) := by
  cases b
  · simp only [generator,Bool.false_eq_true,if_false,eval,left,diff,mul_add,mul_smul_comm,
      mul_one,D.tr,D.trt,D.tt]
    have plus (y z : FlagTable.Pair) : D.num (y+z) = D.num y + D.num z := by
      simp [num]; ring
    have minus (y z : FlagTable.Pair) : D.num (y-z) = D.num y - D.num z := by
      simp [num]; ring
    have neg (y : FlagTable.Pair) : D.num (-y) = - D.num y := by simp [num]; ring
    have nil : D.num 0 = 0 := by simp [num]
    simp only [plus,minus,neg,nil,D.num_gold]
    module
  · simp only [generator,if_true,eval,left,diff,mul_add,mul_smul_comm,mul_one,
      ← mul_assoc D.R D.R,D.rr,neg_mul,one_mul]
    simp [num]
    module

def encode (a d : Quad) : Mat A := (5 : ℤ) • D.eval a + D.e • D.eval d

theorem transfer (b : Bool) (a d : Quad) :
    D.generator b * D.encode a d =
    D.encode (left b a) (left b d + (5 : ℤ) • diff b a) := by
  simp only [encode,mul_add,mul_smul_comm,D.evaluate,D.eval_add,D.eval_smul,smul_add]
  rw [smul_smul D.e D.e, ← pow_two,D.square,zero_smul,add_zero,smul_comm (5 : ℤ) D.e]
  abel

theorem read (w : Word) :
    (5 : ℤ) • D.word w = orientation w •
      D.encode (row (flagOf w)).base (shift (flagOf w) (increments w)) := by
  induction w with
  | nil =>
    rw [flagOf,increments,start_base,start_shift]
    simp [word,orientation,encode,eval,initial,num]
  | cons b w ih =>
    rw [word,← mul_smul_comm,ih,mul_smul_comm,D.transfer,base_step,shift_step,
      flagOf,increments,orientation,mul_smul]
    simp only [encode,D.eval_smul,smul_add,smul_comm (sign b (flagOf w)) D.e,
      smul_comm (sign b (flagOf w)) (5 : ℤ)]

end Matrices
end FourteenCovers.FlagTable
