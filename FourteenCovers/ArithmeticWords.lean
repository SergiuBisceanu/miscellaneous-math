import FourteenCovers.ArithmeticPair
import FourteenCovers.RealCongruence

/-! Universal coordinates for words with traces 0, X, −1. When X²−3
is invertible the trace pairing detects each coordinate separately. -/

namespace FourteenCovers.CyclotomicSquare.Arithmetic

open FlagTable AxisMatrices
noncomputable section

def letters : Word → Letters := Congruence.Residue.word r t

abbrev Coeffs (A : Type*) := A × A × A × A

variable {A C : Type*} [CommRing A] [CommRing C]

def coords (X : A) : Word → Coeffs A
  | [] => (1,0,0,0)
  | true :: w => let (a,b,c,d) := coords X w; (-b,a,-d,c)
  | false :: w => let (a,b,c,d) := coords X w; (-b-c,X*b+d,a+X*c-d,-b)

namespace TracePair
variable {X : A} (D : TracePair X)

theorem rr : D.R * D.R = -1 := by
  rw [square_of_det_one D.detR, D.trR, zero_smul, zero_sub]

theorem tt : D.T * D.T = X • D.T - 1 := by
  rw [square_of_det_one D.detT, D.trT]

theorem tr : D.T * D.R = X • D.R - 1 - D.R * D.T := by
  have eq := anticommutator D.R D.T
  rw [D.trR,D.trT,D.trRT,zero_smul,zero_add,zero_mul,sub_zero,neg_smul,one_smul,
    ← sub_eq_add_neg] at eq
  exact eq_sub_of_add_eq' eq

theorem trt : D.T * (D.R * D.T) = D.R - D.T := by
  rw [← mul_assoc,D.tr,sub_mul,sub_mul,smul_mul_assoc,one_mul,mul_assoc D.R D.T D.T,
    D.tt,mul_sub,mul_smul_comm,mul_one]
  module

def combine (a b c d : A) : Mat A := a • 1 + b • D.R + c • D.T + d • (D.R*D.T)

theorem independent (disc : IsUnit (X^2-3)) {a b c d : A} (h : D.combine a b c d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  unfold combine at h
  have tr1 : (1 : Mat A).trace = 2 := by simp
  have tt : (D.T*D.T).trace = X^2 - 2 := by
    rw [D.tt,Matrix.trace_sub,Matrix.trace_smul,tr1,D.trT,smul_eq_mul,pow_two]
  have rt : (D.T*D.R).trace = -1 := by rw [Matrix.trace_mul_comm,D.trRT]
  have trr : (D.R*D.R).trace = -2 := by rw [D.rr, Matrix.trace_neg,tr1]
  have rtR : (D.R*D.T*D.R).trace = -X := by
    rw [Matrix.trace_mul_comm,← mul_assoc,D.rr,neg_mul,one_mul,Matrix.trace_neg,D.trT]
  have rtT : (D.R*D.T*D.T).trace = -X := by
    rw [mul_assoc,D.tt,mul_sub,mul_smul_comm,mul_one,Matrix.trace_sub,Matrix.trace_smul,D.trR,D.trRT]
    simp
  have rt2 : (D.R*D.T*(D.R*D.T)).trace = -1 := by
    rw [square_of_det_one (by rw [Matrix.det_mul,D.detR,D.detT,one_mul]),
      Matrix.trace_sub,Matrix.trace_smul,tr1,D.trRT,smul_eq_mul]
    ring
  have pair (Y : Mat A) :
      a * Y.trace + b * (D.R*Y).trace + c * (D.T*Y).trace + d * (D.R*D.T*Y).trace = 0 := by
    have e := congrArg Matrix.trace (congrArg (fun M => M * Y) h)
    simpa only [add_mul,smul_mul_assoc,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,
      zero_mul,Matrix.trace_zero,one_mul] using e
  have h₀ := pair 1
  have h₁ := pair D.R
  have h₂ := pair D.T
  have h₃ := pair (D.R*D.T)
  rw [mul_one,mul_one,mul_one,tr1,D.trR,D.trT,D.trRT] at h₀
  rw [D.trR,trr,rt,rtR] at h₁
  rw [D.trT,D.trRT,tt,rtT] at h₂
  rw [← mul_assoc D.R D.R,← mul_assoc D.T D.R,D.rr,neg_mul,one_mul,Matrix.trace_neg,
    D.trRT,D.trT,show (D.T*D.R*D.T).trace = -X by rw [mul_assoc,D.trt,Matrix.trace_sub,
      D.trR,D.trT,zero_sub],rt2] at h₃
  have cancel (t : A) (e : (X^2-3)*t = 0) : t = 0 := disc.mul_right_eq_zero.mp e
  refine ⟨cancel a ?_,cancel b ?_,cancel c ?_,cancel d ?_⟩
  · linear_combination (X^2-1)*h₀ - X*h₂ + h₃
  · linear_combination 2*h₁ - h₂ - X*h₃
  · linear_combination -X*h₀ - h₁ + 2*h₂
  · linear_combination h₀ - X*h₁ + 2*h₃

theorem combine_zero (disc : IsUnit (X^2-3)) {a b c d : A} :
    D.combine a b c d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  refine ⟨D.independent disc, ?_⟩
  rintro ⟨rfl,rfl,rfl,rfl⟩
  simp [combine]

def baseChange (f : A →+* C) : TracePair (f X) where
  R := f.mapMatrix D.R
  T := f.mapMatrix D.T
  detR := by rw [← RingHom.map_det,D.detR,map_one]
  detT := by rw [← RingHom.map_det,D.detT,map_one]
  trR := by simpa [Matrix.trace_fin_two] using congrArg f D.trR
  trT := by simpa [Matrix.trace_fin_two] using congrArg f D.trT
  trRT := by
    have e := congrArg f D.trRT
    rw [Matrix.trace_fin_two,map_add,map_neg,map_one] at e
    rw [← map_mul,Matrix.trace_fin_two]
    exact e

theorem map_combine (f : A →+* C) (a b c d : A) :
    f.mapMatrix (D.combine a b c d) = (D.baseChange f).combine (f a) (f b) (f c) (f d) := by
  have sm (u : A) (Y : Mat A) : f.mapMatrix (u • Y) = f u • f.mapMatrix Y :=
    Matrix.ext fun i j => map_mul f u (Y i j)
  simp only [combine, map_add, sm, map_mul, map_one, baseChange]

theorem combine_sub (a b c d k : A) :
    D.combine a b c d - k • (1 : Mat A) = D.combine (a-k) b c d := by
  unfold combine
  rw [sub_smul,sub_add_eq_add_sub,sub_add_eq_add_sub,sub_add_eq_add_sub]

theorem expansion (f : C →+* A) (Z : C) (hx : f Z = X) (w : Word) :
    let (a,b,c,d) := coords Z w
    D.rep (letters w) = D.combine (f a) (f b) (f c) (f d) := by
  induction w with
  | nil => simp [letters,Congruence.Residue.word,coords,combine]
  | cons g w ih =>
    obtain ⟨a,b,c,d,e⟩ : ∃ a b c d, coords Z w = (a,b,c,d) := by
      exact ⟨_,_,_,_,rfl⟩
    rw [e] at ih
    change D.rep (letters w) = D.combine (f a) (f b) (f c) (f d) at ih
    cases g
    · change D.rep (t * letters w) = _
      rw [map_mul,D.rep_t,ih]
      simp only [e,combine,map_sub,map_add,map_mul,map_neg,hx,mul_add,mul_smul_comm,
        mul_one,D.tr,D.tt,D.trt]
      module
    · change D.rep (r * letters w) = _
      rw [map_mul,D.rep_r,ih]
      simp only [e,combine,map_neg,mul_add,mul_smul_comm,mul_one,← mul_assoc D.R D.R,
        D.rr,neg_mul,one_mul]
      module

end TracePair

variable {p : ℕ}

def original (L : Lifts p) : TracePair (realTrace p).val where
  R := L.R
  T := L.T
  detR := L.detR
  detT := L.detT
  trR := L.trR
  trT := L.trT
  trRT := L.trRT

theorem original_word (L : Lifts p) (w : Word) :
    L.word w = (original L).rep (letters w) := by
  induction w with
  | nil => simp [Lifts.word,letters,Congruence.Residue.word]
  | cons b w ih =>
    cases b
    · change L.T * L.word w = (original L).rep (t * letters w)
      rw [map_mul,TracePair.rep_t,ih]
      rfl
    · change L.R * L.word w = (original L).rep (r * letters w)
      rw [map_mul,TracePair.rep_r,ih]
      rfl

theorem original_expansion (L : Lifts p) (w : Word) :
    let (a,b,c,d) := coords (realTrace p) w
    L.word w = (original L).combine a.val b.val c.val d.val := by
  rw [original_word]
  exact (original L).expansion (realOrder p).val.toRingHom (realTrace p) rfl w

end
end FourteenCovers.CyclotomicSquare.Arithmetic
