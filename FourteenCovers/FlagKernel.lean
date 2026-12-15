import FourteenCovers.FlagMatrices

/-!
Test a scalar word in either direction. The trace pairing separates the
four quaternion coordinates. The six remaining coordinates separate
the six increments, with only 2 and 5 in the denominator.
-/
namespace FourteenCovers.FlagTable
open AxisMatrices Voltage
variable {A : Type*} [CommRing A]

namespace Matrices
variable (D : Matrices A)

/-- A unit even if the golden quadratic algebra splits. -/
theorem disc : IsUnit ((D.x+D.e)^2-3) := by
  let y := -(D.x+1)
  have hy : (D.x-2)*y = 1 := by unfold y; linear_combination -D.golden
  have ee : ((2*D.x)*D.e)^2 = 0 := by rw [mul_pow,D.square,mul_zero]
  have add : (D.x+D.e)^2-3 = D.x-2 + (2*D.x)*D.e := by
    linear_combination D.golden + D.square
  rw [add]
  let z := y - y^2 * (2*D.x*D.e)
  suffices (D.x-2+2*D.x*D.e)*z = 1 from ⟨⟨_,z,this,(mul_comm _ _).trans this⟩,rfl⟩
  unfold z
  linear_combination (1 - y * (2*D.x*D.e)) * hy - y^2 * ee

theorem independent (a b c d : A)
    (h : a • (1 : Mat A) + b • D.R + c • D.T + d • (D.R*D.T) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  let X := D.x + D.e
  have tr1 : (1 : Mat A).trace = 2 := by simp
  have tt : (D.T*D.T).trace = X^2 - 2 := by
    rw [D.tt,Matrix.trace_sub,Matrix.trace_smul,tr1,D.trT,smul_eq_mul,pow_two]
  have rt : (D.T*D.R).trace = -1 := by rw [Matrix.trace_mul_comm,D.trRT]
  have trr : (D.R*D.R).trace = -2 := by rw [D.rr, Matrix.trace_neg,tr1]
  have rtR : (D.R*D.T*D.R).trace = -X := by
    rw [Matrix.trace_mul_comm,← mul_assoc,D.rr,neg_mul,one_mul,Matrix.trace_neg,D.trT]
  have rtT : (D.R*D.T*D.T).trace = -X := by
    rw [mul_assoc,D.tt,mul_sub,mul_smul_comm,mul_one,Matrix.trace_sub,Matrix.trace_smul,D.trR,D.trRT]
    simp [X]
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
  have cancel (t : A) (e : (X^2-3)*t = 0) : t = 0 := D.disc.mul_right_eq_zero.mp e
  refine ⟨cancel a ?_,cancel b ?_,cancel c ?_,cancel d ?_⟩
  · linear_combination (X^2-1)*h₀ - X*h₂ + h₃
  · linear_combination 2*h₁ - h₂ - X*h₃
  · linear_combination -X*h₀ - h₁ + 2*h₂
  · linear_combination h₀ - X*h₁ + 2*h₃

/-- The order at the square has four independent scalar directions.
The condition is stated over the prime field and allows a larger
coefficient ring for realizing the two by two matrices. -/
def Separated (p : ℕ) : Prop :=
  ∀ a b c d : ℤ, (a : A) + b*D.x + D.e * (c + d*D.x) = 0 →
    (a : ZMod p) = 0 ∧ (b : ZMod p) = 0 ∧ (c : ZMod p) = 0 ∧ (d : ZMod p) = 0

def part (a c : FlagTable.Pair) : A := 5 * D.num a + D.e * D.num c

theorem scalar_parts (a d : Quad) (k : A)
    (h : D.encode a d = k • (1 : Mat A)) :
    D.part a.2.1 d.2.1 = 0 ∧ D.part a.2.2.1 d.2.2.1 = 0 ∧
    D.part a.2.2.2 d.2.2.2 = 0 := by
  refine (D.independent (D.part a.1 d.1 - k) _ _ _ ?_).2
  rw [← sub_eq_zero,encode,← Int.cast_smul_eq_zsmul A (5 : ℤ)] at h
  simp only [eval,Int.cast_ofNat] at h
  rw [← h]
  simp only [part]
  module

variable {p : ℕ} [Fact p.Prime]

def Killed (p : ℕ) (u : FlagTable.Pair) := (u.1 : ZMod p) = 0 ∧ (u.2 : ZMod p) = 0

theorem read_part (hp : 5 < p) (hsep : D.Separated p) (a c : FlagTable.Pair)
    (h : D.part a c = 0) : Killed p a ∧ Killed p c := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hsep (5*a.1) (5*a.2) c.1 c.2 (by
    simp only [part,num] at h
    push_cast
    linear_combination h)
  simp only [Int.cast_mul,Int.cast_ofNat,mul_eq_zero,(five_ne_zero hp),false_or] at h₁ h₂
  exact ⟨⟨h₁,h₂⟩,h₃,h₄⟩

theorem no_unit (a : ℤ) (h : (a : ZMod p) = 0) : a.natAbs ≠ 1 := by
  intro u
  rcases (show a = 1 ∨ a = -1 by omega) with rfl|rfl <;> simp at h

theorem origin (i : Flag) (v : Axis → ℤ) (hp : 5 < p) (hsep : D.Separated p)
    (k : A) (h : D.encode (row i).base (shift i v) = k • (1 : Mat A)) : i = 0 := by
  obtain ⟨e,f,g⟩ := D.scalar_parts _ _ _ h
  obtain ⟨a,b⟩ := (D.read_part hp hsep _ _ e).1
  obtain ⟨c,d⟩ := (D.read_part hp hsep _ _ f).1
  obtain ⟨u,z⟩ := (D.read_part hp hsep _ _ g).1
  exact (base_nonzero i).resolve_right (by
    simp only [no_unit _ a,no_unit _ b,no_unit _ c,no_unit _ d,no_unit _ u,no_unit _ z,or_self,not_false_eq_true])

theorem initial_column : ∀ i : Axis, column 0 i = ray i := by decide +kernel

set_option maxHeartbeats 1800000 in
/-- An integral left inverse, with common denominator 20. -/
theorem recover_increments (v : Axis → ℤ) (hp : 5 < p)
    (b : Killed p (shift 0 v).2.1) (c : Killed p (shift 0 v).2.2.1)
    (d : Killed p (shift 0 v).2.2.2) : ∀ i, (v i : ZMod p) = 0 := by
  have n2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    simp [ZMod.val_ofNat,Nat.mod_eq_of_lt (by omega : 2 < p)] at this
  have n20 : (20 : ZMod p) ≠ 0 := by
    rw [show (20 : ZMod p) = 2*2*5 by norm_num]
    exact mul_ne_zero (mul_ne_zero n2 n2) (five_ne_zero hp)
  have st : (row 0).shift = 0 := rfl
  obtain ⟨b₁,b₂⟩ := b
  obtain ⟨c₁,c₂⟩ := c
  obtain ⟨d₁,d₂⟩ := d
  simp [shift,st,lin,initial_column,ray] at b₁ b₂ c₁ c₂ d₁ d₂
  intro i
  apply (mul_eq_zero.mp (show (20 : ZMod p) * (v i : ZMod p) = 0 from ?_)).resolve_left n20
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 from (by decide : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5) i) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · linear_combination -4*b₁ - 2*b₂ - 5*c₁ - d₁ - 3*d₂
  · linear_combination -4*b₁ - 2*b₂ + c₁ - 2*c₂ - d₁ - 3*d₂
  · linear_combination 2*b₁ - 4*b₂ + c₁ - 2*c₂ - 3*d₁ + d₂
  · linear_combination c₁ - 2*c₂ + 3*d₁ - d₂
  · linear_combination c₁ - 2*c₂ - 3*d₁ + d₂
  · linear_combination 2*b₁ - 4*b₂ + c₁ - 2*c₂ - d₁ - 3*d₂

theorem scalar_word (w : Word) (hp : 5 < p) (hsep : D.Separated p)
    (k : A) (h : D.word w = k • (1 : Mat A)) : perm p w = 1 := by
  have read := D.read w
  rw [h] at read
  obtain ⟨r,hr⟩ : ∃ r : A, D.encode (row (flagOf w)).base (shift (flagOf w) (increments w)) =
      r • (1 : Mat A) := by
    rw [← Int.cast_smul_eq_zsmul A (5 : ℤ),smul_smul] at read
    rcases orientation_pm w with e|e
    · rw [e,one_smul] at read; exact ⟨_,read.symm⟩
    · rw [e,neg_smul,one_smul] at read
      exact ⟨_,by rw [← neg_eq_iff_eq_neg.mpr read,neg_smul]⟩
  have hi := D.origin _ _ hp hsep _ hr
  rw [hi] at hr
  obtain ⟨a,b,c⟩ := D.scalar_parts _ _ _ hr
  exact (trivial_iff hp w).mpr ⟨hi,recover_increments _ hp (D.read_part hp hsep _ _ a).2
    (D.read_part hp hsep _ _ b).2 (D.read_part hp hsep _ _ c).2⟩

variable [Algebra (ZMod p) A]

theorem zero_displacements (v : Axis → ℤ) (hv : ∀ i, (v i : ZMod p) = 0) :
    D.eval (shift 0 v) = 0 := by
  have st : (row 0).shift = 0 := rfl
  have vanish (i : Axis) (M : Mat A) : v i • M = 0 := by
    have e : (v i : A) = 0 := by simpa using congrArg (algebraMap (ZMod p) A) (hv i)
    rw [← Int.cast_smul_eq_zsmul A,e,zero_smul]
  simp only [shift,st,zero_add,lin,D.eval_add,D.eval_smul,vanish,add_zero]

theorem sign_word (hp : 5 < p) (w : Word) (h : perm p w = 1) :
    D.word w = 1 ∨ D.word w = -1 := by
  obtain ⟨hi,hv⟩ := (trivial_iff hp w).mp h
  have e := D.read w
  rw [hi,start_base,encode,D.zero_displacements _ hv,smul_zero,add_zero,
    show D.eval initial = 1 by simp [eval,initial,num],smul_comm] at e
  have hu : IsUnit (5 : A) := by
    simpa [map_ofNat] using (isUnit_iff_ne_zero.mpr (five_ne_zero hp)).map (algebraMap (ZMod p) A)
  have he : D.word w = orientation w • (1 : Mat A) := by
    rw [← Int.cast_smul_eq_zsmul A (5 : ℤ),← Int.cast_smul_eq_zsmul A (5 : ℤ),
      Int.cast_ofNat] at e
    exact hu.smul_left_cancel.mp e
  rcases orientation_pm w with ho|ho
  · exact .inl (by simpa [ho] using he)
  · exact .inr (by simpa [ho] using he)

/-- The voltage action and simultaneous reduction modulo the common
sign have precisely the same relations. -/
theorem kernel (hp : 5 < p) (sep : D.Separated p) (w : Word) :
    perm p w = 1 ↔ D.word w = 1 ∨ D.word w = -1 := by
  refine ⟨D.sign_word hp w,?_⟩
  rintro (h|h)
  · exact D.scalar_word w hp sep 1 (by simpa using h)
  · exact D.scalar_word w hp sep (-1) (by simpa using h)

theorem scalar_iff (hp : 5 < p) (sep : D.Separated p) (w : Word) :
    (∃ k : A, D.word w = k • (1 : Mat A)) ↔ perm p w = 1 := by
  refine ⟨fun ⟨k,h⟩ => D.scalar_word w hp sep k h,fun h => ?_⟩
  rcases D.sign_word hp w h with e|e
  · exact ⟨1,by simpa using e⟩
  · exact ⟨-1,by simpa using e⟩

end Matrices
end FourteenCovers.FlagTable
