import MatrixConvolution.Coordinates
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Choose

noncomputable section
open Classical
namespace MatrixConvolution.Plane
variable {X H V O : Type} {m n : ℕ} (D : Plane X H V O)
abbrev Rect (m n : ℕ) := {x : Grid m n X // D.fit x}
abbrev Summary (X H V : Type) (m n : ℕ) :=
  X × Line n H × Line n H × Line m V × Line m V

def record (x : D.Rect m n) : Summary X H V m n :=
  (D.pack x.val (Fin.last m) (Fin.last n), D.v.s ∘ x.val 0, D.v.t ∘ x.val (Fin.last m),
    (fun i => D.h.s (x.val i 0)), fun i => D.h.t (x.val i (Fin.last n)))

def direct (q : Grid m n X) : Summary X H V m n :=
  (q (Fin.last m) (Fin.last n), D.v.s ∘ q (Fin.last m), D.v.t ∘ q (Fin.last m),
   (fun i => D.h.s (q i (Fin.last n))), fun i => D.h.t (q i (Fin.last n)))
def sums (s : Summary X H V m n) : Summary X H V m n :=
  (s.1, D.hor.scan s.2.1, D.hor.scan s.2.2.1, D.ver.scan s.2.2.2.1, D.ver.scan s.2.2.2.2)
theorem sides (x : D.Rect m n) : D.direct (D.pack x.val) = D.sums (D.record x) := by
  have hw := down_ok x.property
  have ht : D.v.s ∘ D.down x.val (Fin.last m) = D.v.s ∘ x.val 0 := by
    funext j
    exact (hw.2 j (Fin.last m)).trans (by simp [down])
  have hb : D.v.t ∘ D.down x.val (Fin.last m) = D.v.t ∘ x.val (Fin.last m) :=
    funext fun j => Axis.tail (x.property.2 j) _
  refine Prod.ext rfl (Prod.ext ((D.top.mapScan (hw.1 _)).trans (congrArg _ ht))
    (Prod.ext ((D.bot.mapScan (hw.1 _)).trans (congrArg _ hb)) (Prod.ext ?_ ?_)))
  · funext i
    exact (((pack_ok x.property).1 i (Fin.last n)).trans
      (congrArg D.h.s (D.h.scan_zero (D.down x.val i)))).trans (congrFun (D.lft.mapScan (x.property.2 0)) i)
  · funext i
    exact (Axis.tail (hw.1 i) _).trans (congrFun (D.rgt.mapScan (x.property.2 (Fin.last n))) i)

/-- The attainable values of the composite and the four boundary paths. -/
abbrev Profiles (m n : ℕ) := ↥(Set.range (D.record (m := m) (n := n)))

end MatrixConvolution.Plane
