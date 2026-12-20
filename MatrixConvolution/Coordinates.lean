import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! Nonempty grids, paths and their partial products. Multiplication is
constrained only on matching pairs. The array interchange theorem follows
from the two-by-two law without a filling assumption. -/
namespace MatrixConvolution
abbrev Line (n : ℕ) (X : Type) := Fin (n+1) → X
abbrev Grid (m n : ℕ) (X : Type) := Line m (Line n X)

structure Axis (X O : Type) where
  s : X → O
  t : X → O
  mul : X → X → X
  src : ∀ {x y}, t x = s y → s (mul x y) = s x
  tgt : ∀ {x y}, t x = s y → t (mul x y) = t y

namespace Axis
variable {X O Y P : Type} {n : ℕ} (a : Axis X O)
def Path (x : Line n X) := ∀ i : Fin n, a.t (x i.castSucc) = a.s (x i.succ)
def Fan (x : Line n X) := ∀ i, a.s (x i) = a.s (x 0)
def scan (x : Line n X) : Line n X :=
  Fin.induction (x 0) (fun i y => a.mul y (x i.succ))
@[simp] theorem scan_zero (x : Line n X) : a.scan x 0 = x 0 := by simp [scan]
@[simp] theorem scan_succ (x : Line n X) (i : Fin n) :
    a.scan x i.succ = a.mul (a.scan x i.castSucc) (x i.succ) := by simp [scan]

variable {a} {x : Line n X}
theorem tail (h : a.Path x) (i) : a.t (a.scan x i) = a.t (x i) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih => rw [scan_succ, a.tgt (ih.trans (h i))]
theorem fan (h : a.Path x) : a.Fan (a.scan x) := by
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => rw [scan_succ, a.src ((tail h _).trans (h i)), ih]

structure Over (a : Axis X O) (b : Axis Y P) (f : X → Y) : Prop where
  path : ∀ {x y}, a.t x = a.s y → b.t (f x) = b.s (f y)
  fan : ∀ {x y}, a.s x = a.s y → b.s (f x) = b.s (f y)
  mul : ∀ {x y}, a.t x = a.s y → f (a.mul x y) = b.mul (f x) (f y)

variable {b : Axis Y P} {f : X → Y}
theorem Over.mapScan (p : Over a b f) (h : a.Path x) :
    f ∘ a.scan x = b.scan (f ∘ x) := by
  funext i
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    simp only [Function.comp_apply] at ih ⊢
    rw [scan_succ, p.mul ((tail h _).trans (h i)), ih, scan_succ, Function.comp_apply]
end Axis

structure Plane (X H V O : Type) where
  h : Axis X V
  v : Axis X H
  hor : Axis H O
  ver : Axis V O
  top : h.Over hor v.s
  bot : h.Over hor v.t
  lft : v.Over ver h.s
  rgt : v.Over ver h.t
  common : ∀ x, hor.s (v.s x) = ver.s (h.s x)
  interchange : ∀ {a b c d}, h.t a = h.s b → h.t c = h.s d →
    v.t a = v.s c → v.t b = v.s d →
    h.mul (v.mul a c) (v.mul b d) = v.mul (h.mul a b) (h.mul c d)

namespace Plane
variable {X H V O : Type} {m n : ℕ} (D : Plane X H V O)
def fit (x : Grid m n X) : Prop :=
  (∀ i, D.h.Path (x i)) ∧ (∀ j, D.v.Path (fun i => x i j))
def packed (q : Grid m n X) : Prop :=
  (∀ i, D.h.Fan (q i)) ∧ (∀ j, D.v.Fan (fun i => q i j))
def mid (w : Grid m n X) : Prop :=
  (∀ i, D.h.Path (w i)) ∧ (∀ j, D.v.Fan (fun i => w i j))
def down (x : Grid m n X) : Grid m n X := fun i j => D.v.scan (fun k => x k j) i
def across (x : Grid m n X) : Grid m n X := fun i => D.h.scan (x i)
def pack (x : Grid m n X) := D.across (D.down x)
variable {D} {x : Grid m n X}

theorem down_ok (hx : D.fit x) : D.mid (D.down x) := by
  refine ⟨?_, fun j => Axis.fan (hx.2 j)⟩
  intro i j
  have E : D.h.t ∘ (fun k => x k j.castSucc) = D.h.s ∘ (fun k => x k j.succ) :=
    funext fun k => hx.1 k j
  exact congrFun ((D.rgt.mapScan (hx.2 j.castSucc)).trans
    ((congrArg D.ver.scan E).trans (D.lft.mapScan (hx.2 j.succ)).symm)) i

theorem pack_ok (hx : D.fit x) : D.packed (D.pack x) := by
  have hw := down_ok hx
  refine ⟨fun i => Axis.fan (hw.1 i), ?_⟩
  intro j i
  have E : D.v.s ∘ D.down x i = D.v.s ∘ D.down x 0 := funext fun k => hw.2 k i
  exact congrFun ((D.top.mapScan (hw.1 i)).trans
    ((congrArg D.hor.scan E).trans (D.top.mapScan (hw.1 0)).symm)) j

theorem interchange_all (hx : D.fit x) : D.pack x = D.down (D.across x) := by
  have hh := down_ok hx
  funext i j
  unfold pack across down
  induction i using Fin.induction generalizing j with
  | zero => simp
  | succ i ih =>
    induction j using Fin.induction with
    | zero => simp
    | succ j ihj =>
      rw [Axis.scan_succ D.h, ihj, Axis.scan_succ D.v, Axis.scan_succ D.v,
        Axis.scan_succ D.v, ← ih j.succ, ← ih j.castSucc, Axis.scan_succ D.h]
      dsimp only
      rw [Axis.scan_succ D.h]
      refine D.interchange ((Axis.tail (hh.1 i.castSucc) _).trans (hh.1 i.castSucc j))
        ((Axis.tail (hx.1 i.succ) _).trans (hx.1 i.succ j)) ?_
        ((Axis.tail (hx.2 j.succ) _).trans (hx.2 _ i))
      have E : D.v.t ∘ D.down x i.castSucc = D.v.s ∘ x i.succ :=
        funext fun k => (Axis.tail (hx.2 k) _).trans (hx.2 k i)
      exact congrFun ((D.bot.mapScan (hh.1 i.castSucc)).trans
        ((congrArg D.hor.scan E).trans (D.top.mapScan (hx.1 i.succ)).symm)) j.castSucc
end Plane
end MatrixConvolution
