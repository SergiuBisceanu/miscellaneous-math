import FourteenCovers.FlagTable

/-! The integer certificate of FlagTable, extended to every word. -/
namespace FourteenCovers.FlagTable
open Voltage

theorem left_add (b : Bool) (x y : Quad) : left b (x+y) = left b x + left b y := by
  cases b <;> ext <;> simp [left,gold] <;> ring

theorem left_smul (b : Bool) (z : ℤ) (x : Quad) : left b (z • x) = z • left b x := by
  cases b <;> ext <;> simp [left,gold] <;> ring

theorem lin_add (i : Flag) (v w : Axis → ℤ) : lin i (v+w) = lin i v + lin i w := by
  simp only [lin,Pi.add_apply,add_smul]
  abel

theorem shift_step (b : Bool) (i : Flag) (v : Axis → ℤ) :
    left b (shift i v) + (5 : ℤ) • diff b (row i).base =
      sign b i • shift (nextFlag b i) (v + cost b i) := by
  have h : left b (lin i v) = sign b i • lin (nextFlag b i) v := by
    simp only [lin,left_add,left_smul,column_step,smul_add,smul_comm (sign b i)]
  rw [shift, left_add, add_right_comm, offset_step, h]
  simp only [shift,lin_add,smul_add]
  abel

def aMove (b : Bool) : Vertices.Action := if b then Vertices.half else Vertices.fifth

set_option maxHeartbeats 6000000 in
theorem position_step : ∀ b i a,
    position (nextFlag b i) a = Vertices.act (aMove b) (position i a) := by decide +kernel

theorem end_step : ∀ b j, endPoint (nextFlag b j) = Vertices.act (aMove b) (endPoint j) := by
  decide +kernel

theorem step_cost {b i a j} (h : endPoint j = position i a) :
    (step b).add j = cost b i a := by
  unfold cost
  rw [position_step,← h,← end_step]
  cases b <;> rfl

theorem start_end : ∀ a : Axis, endPoint (rep a) = position 0 a := by decide +kernel

def initial : Quad := ((1,0),0,0,0)
theorem start_base : (row 0).base = initial := rfl
theorem start_shift : shift 0 0 = 0 := by
  have e : (row 0).shift = 0 := rfl
  simp [shift,lin,e]

abbrev Word := List Bool

def flagOf : Word → Flag
  | [] => 0
  | b::w => nextFlag b (flagOf w)

def increments : Word → Axis → ℤ
  | [] => 0
  | b::w => increments w + cost b (flagOf w)

def orientation : Word → ℤ
  | [] => 1
  | b::w => orientation w * sign b (flagOf w)

theorem orientation_pm (w : Word) : orientation w = 1 ∨ orientation w = -1 := by
  induction w with
  | nil => exact .inl rfl
  | cons b w ih =>
    rw [orientation,sign]
    rcases ih with h|h <;> rw [h] <;> split <;> simp

variable (p : ℕ)

def perm : Word → Equiv.Perm (Sheet p)
  | [] => 1
  | b::w => (if b then R p else T p) * perm w

theorem perm_mem (w : Word) : perm p w ∈ monodromy p := by
  induction w with
  | nil => exact (monodromy p).one_mem
  | cons b w ih =>
    rw [perm]
    exact (monodromy p).mul_mem (Subgroup.subset_closure (by cases b <;> simp)) ih

theorem act_cons (b : Bool) (w : Word) (z : Sheet p) :
    perm p (b::w) z = (nextFlag b (perm p w z).1,
      (perm p w z).2 + ((step b).add (perm p w z).1 : ZMod p)) := by
  cases b <;> rfl

theorem at_origin (w : Word) : (perm p w (0,0)).1 = flagOf w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [act_cons,flagOf,ih]

theorem track (w : Word) (a : Axis) :
    endPoint (perm p w (rep a,0)).1 = position (flagOf w) a ∧
    (perm p w (rep a,0)).2 = (increments w a : ZMod p) := by
  induction w with
  | nil => exact ⟨start_end a,by simp [perm,increments]⟩
  | cons b w ih =>
    rw [act_cons,flagOf,increments]
    exact ⟨by rw [end_step,position_step,ih.1],by rw [step_cost ih.1, ih.2,Pi.add_apply,Int.cast_add]⟩

variable {p} [Fact p.Prime]

theorem trivial_iff (hp : 5 < p) (w : Word) :
    perm p w = 1 ↔ flagOf w = 0 ∧ ∀ a, (increments w a : ZMod p) = 0 := by
  constructor
  · intro h
    refine ⟨by rw [← at_origin p w,h]; rfl,fun a => ?_⟩
    rw [← (track p w a).2,h]
    rfl
  · rintro ⟨hi,h⟩
    obtain ⟨v,e,_⟩ := (kernel_iff hp (perm p w)).mp ⟨perm_mem p w,(at_origin p w).trans hi⟩
    have z : v = 0 := by
      funext a
      have hh := (track p w a).2
      simpa only [e,translation_apply,zero_add,h] using hh
    rw [e,z]
    ext ⟨i,u⟩ <;> simp [translation]

end FourteenCovers.FlagTable
