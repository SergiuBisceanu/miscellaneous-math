import FourteenCovers.SpheresCount
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod

/-!
## A signed permutation model for the degree 60p map

A flag is one of the sixty rotations in the twelve-vertex table.
The sheet over a flag has one extra coordinate modulo p. A left step
by a rotation with translation vector v adds the value of v on the
image of the pole under the new flag. Values at opposite ends differ
by sign. We check the finite identities over the integers first.
-/

namespace FourteenCovers.Voltage

abbrev Flag := Fin 60
abbrev Sheet (p : ℕ) := Flag × ZMod p

/-- Flag numbering is exactly that of Vertices.rotations. -/
def flag (i : Flag) : Vertices.Action := Vertices.rotations[i.val]?.getD []

private def lookup (xs : List ℕ) (i : Flag) : Flag :=
  ⟨xs[i.val]?.getD 0 % 60, Nat.mod_lt _ (by decide)⟩

def half : Flag → Flag := lookup
  [5,6,7,8,9,0,1,2,3,4,29,25,26,27,28,52,53,54,50,51,48,49,45,46,47,11,12,13,14,10,
   35,36,37,38,39,30,31,32,33,34,59,55,56,57,58,22,23,24,20,21,18,19,15,16,17,41,42,43,44,40]

def fifth : Flag → Flag := lookup
  [1,2,3,4,0,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,5,6,7,8,9,
   34,30,31,32,33,55,56,57,58,59,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54]

def third (i : Flag) : Flag := half (fifth (fifth (fifth (fifth i))))

set_option maxHeartbeats 3000000 in
theorem rotation_steps : ∀ i : Flag,
    flag (half i) = Vertices.mul Vertices.half (flag i) ∧
    flag (third i) = Vertices.mul Vertices.third (flag i) ∧
    flag (fifth i) = Vertices.mul Vertices.fifth (flag i) := by
  decide +kernel

/-- Antisymmetric extension of six integral coordinates to twelve ends. -/
def signed (v : List ℤ) (i : Flag) : ℤ :=
  let pole := Vertices.act (flag i) 0
  if pole < 6 then v[pole]?.getD 0 else -(v[pole-6]?.getD 0)

structure Step where
  go : Flag → Flag
  add : Flag → ℤ

def r : Step := ⟨half, fun i => signed [0,0,1,0,-1,-1] (half i)⟩
def s : Step := ⟨third, fun i => signed [0,-1,1,0,-1,-1] (third i)⟩
def t : Step := ⟨fifth, fun i => signed [1,0,0,0,0,0] (fifth i)⟩

def Step.trace (a : Step) : ℕ → Flag → Flag × ℤ
  | 0, i => (i, 0)
  | n+1, i => let prev := a.trace n i
              (a.go prev.1, prev.2 + a.add prev.1)

def poleStep (i : Flag) : ℤ := if i.val < 5 then 5 else
  if 30 ≤ i.val ∧ i.val < 35 then -5 else 0

set_option maxHeartbeats 5000000 in
theorem returns : ∀ i : Flag,
    r.trace 2 i = (i,0) ∧ s.trace 3 i = (i,0) ∧ t.trace 5 i = (i,poleStep i) ∧
    r.go i ≠ i ∧ s.go i ≠ i ∧ t.go i ≠ i := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem relation : ∀ i : Flag,
    r.go (s.go (t.go i)) = i ∧ t.add i + s.add (t.go i) + r.add (s.go (t.go i)) = 0 := by
  decide +kernel

/-- A spanning tree, with paths encoded by the bits after the leading
one. The outermost step is read from the least significant bit. -/
def path (i : Flag) : ℕ :=
  [1,3,7,15,31,2,6,14,30,21,5,13,29,61,43,11,27,59,123,87,23,55,119,247,90,26,58,122,86,10,
   1467,733,366,374,886,955,1399,183,187,443,477,699,91,93,221,238,349,45,46,110,
   246,174,22,54,118,1398,182,186,375,887][i.val]?.getD 0

def walk : ℕ → ℕ → Flag
  | 0, _ => 0
  | n+1, a => if a ≤ 1 then 0 else
      (if a % 2 = 0 then r.go else t.go) (walk n (a / 2))

set_option maxHeartbeats 3000000 in
theorem spanning : ∀ i : Flag, walk 10 (path i) = i := by decide +kernel

namespace Step

variable (a : Step)

theorem trace_base (n : ℕ) (i : Flag) : (a.trace n i).1 = a.go^[n] i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [trace, Function.iterate_succ_apply']; exact congrArg a.go ih

def base (n : ℕ) (h : ∀ i, (a.trace (n+1) i).1 = i) : Equiv.Perm Flag where
  toFun := a.go
  invFun := a.go^[n]
  left_inv := fun i => by simpa only [trace_base, Function.iterate_succ_apply] using h i
  right_inv := fun i => by simpa only [trace_base, Function.iterate_succ_apply'] using h i

def lift (p : ℕ) (n : ℕ) (h : ∀ i, (a.trace (n+1) i).1 = i) : Equiv.Perm (Sheet p) :=
  let e := a.base n h
  { toFun := fun x => (e x.1, x.2 + (a.add x.1 : ZMod p))
    invFun := fun y => (e.symm y.1, y.2 - (a.add (e.symm y.1) : ZMod p))
    left_inv := by intro x; simp
    right_inv := by intro y; simp }

theorem lift_apply (p : ℕ) (k : ℕ) (ha : ∀ i, (a.trace (k+1) i).1 = i) (i : Flag) (z : ZMod p) :
    a.lift p k ha (i,z) = (a.go i, z + (a.add i : ZMod p)) := rfl

theorem lift_power (p : ℕ) (k : ℕ) (ha : ∀ i, (a.trace (k+1) i).1 = i) (n : ℕ) (i : Flag) (z : ZMod p) :
    (a.lift p k ha ^ n) (i,z) = ((a.trace n i).1, z + ((a.trace n i).2 : ZMod p)) := by
  induction n with
  | zero => simp [trace]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, lift_apply, trace]
    simp only [Int.cast_add, add_assoc]

end Step

def R (p : ℕ) := r.lift p 1 (fun i => congrArg Prod.fst (returns i).1)
def S (p : ℕ) := s.lift p 2 (fun i => congrArg Prod.fst (returns i).2.1)
def T (p : ℕ) := t.lift p 4 (fun i => congrArg Prod.fst (returns i).2.2.1)

theorem product_one (p : ℕ) : R p * S p * T p = 1 := by
  apply Equiv.ext
  rintro ⟨i,z⟩
  apply Prod.ext
  · exact (relation i).1
  · change z + (t.add i : ZMod p) + (s.add (t.go i) : ZMod p) +
      (r.add (s.go (t.go i)) : ZMod p) = z
    have hh := congrArg (Int.cast : ℤ → ZMod p) (relation i).2
    rw [Int.cast_add, Int.cast_add, Int.cast_zero] at hh
    rw [add_assoc, add_assoc, ← add_assoc ((t.add i : ZMod p)), hh, add_zero]

theorem square (p : ℕ) : R p ^ 2 = 1 := by
  apply Equiv.ext
  rintro ⟨i,z⟩
  rw [R, Step.lift_power, (returns i).1]
  simp

theorem cube (p : ℕ) : S p ^ 3 = 1 := by
  apply Equiv.ext
  rintro ⟨i,z⟩
  rw [S, Step.lift_power, (returns i).2.1]
  simp

theorem fifth_power (p : ℕ) (i : Flag) (z : ZMod p) :
    (T p ^ 5) (i,z) = (i, z + (poleStep i : ZMod p)) := by
  rw [T, Step.lift_power, (returns i).2.2.1]

end FourteenCovers.Voltage
