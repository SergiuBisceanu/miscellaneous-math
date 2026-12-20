import MatrixConvolution.Boundary
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.StdBasis

/-! Finite convolution and optimality. Index m means m + 1 rows in a Grid.
No choice of weights, or positivity, is imposed in the finite calculation. -/
noncomputable section
namespace MatrixConvolution
open Classical
section
variable {A B I J K : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J] [Field K]
def total (r : A → I) (f : A → K) (i : I) := ∑ x, if r x = i then f x else 0

/-- Substitution in any one exterior, including a zero test for a mismatched seam. -/
theorem regroup (r : A → I) (f : A → K) (test : I → K) :
    ∑ i, total r f i * test i = ∑ x, f x * test (r x) := by
  simp only [total, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- The bilinear join for all pairs of independently filled pieces.
Choose test = 0 for unequal seams and the requested output indicator otherwise. -/
theorem join (r : A → I) (s : B → J) (f : A → K) (g : B → K) (test : I → J → K) :
    ∑ i, total r f i * ∑ j, total s g j * test i j =
    ∑ x, ∑ y, f x * g y * test (r x) (s y) := by
  rw [regroup r f (fun i => ∑ j, total s g j * test i j)]
  simp_rw [regroup s g, Finset.mul_sum, mul_assoc]

omit [Fintype A] in
theorem test_rank {E : Type} [AddCommGroup E] [Module K E] [Module.Finite K E]
    (r : A → I) (onto : Function.Surjective r) (encode : A → E)
    (test : I → E →ₗ[K] K) (correct : ∀ i x, test i (encode x) = if r x = i then 1 else 0) :
    Fintype.card I ≤ Module.finrank K E := by
  choose v hv using onto
  suffices hi : LinearIndependent K (encode ∘ v) from hi.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro f h i
  have e := congrArg (test i) h
  simpa [map_sum, map_smul, correct, hv, smul_eq_mul] using e
end

namespace Plane
variable {X H V O K : Type} {m n : ℕ} (D : Plane X H V O)
abbrev Row (n : ℕ) := {r : Line n X // D.h.Path r}
abbrev Triple (X H : Type) (n : ℕ) := Line n H × X × Line n H
def triple (r : D.Row n) : Triple X H n :=
  (D.v.s ∘ r.val, D.h.scan r.val (Fin.last n), D.v.t ∘ r.val)
abbrev Arrows (n : ℕ) := ↥(Set.range (D.triple (n := n)))
def reduceRow (r : D.Row n) : D.Arrows n := Set.rangeFactorization D.triple r
def canStack (u : Line m (D.Arrows n)) :=
  ∀ i : Fin m, (u i.castSucc).val.2.2 = (u i.succ).val.1
def value (u : Line m (D.Arrows n)) := D.v.scan (fun i => (u i).val.2.1) (Fin.last m)
def asGrid (r : Line m (D.Row n)) : Grid m n X := fun i => (r i).val

theorem canStack_iff (r : Line m (D.Row n)) :
    D.canStack (D.reduceRow ∘ r) ↔ D.fit (D.asGrid r) := by
  exact ⟨fun h => ⟨fun i => (r i).property, fun j i => congrFun (h i) j⟩,
    fun h i => funext fun j => h.2 j i⟩

theorem full_composite (r : Line m (D.Row n)) (p : D.fit (D.asGrid r)) :
    D.value (D.reduceRow ∘ r) = D.pack (D.asGrid r) (Fin.last m) (Fin.last n) := by
  rw [interchange_all p]
  rfl

variable [Fintype X] [Field K]

def rowWeight (f : Grid m n (X → K)) (i : Fin (m+1)) (r : D.Row n) :=
  ∏ j, f i j (r.val j)
def brownSum (f : Grid m n (X → K)) (w : X) :=
  ∑ r : Line m (D.Row n), (∏ i, D.rowWeight f i (r i)) *
    (if D.fit (D.asGrid r) ∧ D.pack (D.asGrid r) (Fin.last m) (Fin.last n) = w then 1 else 0)
structure Units {Y Z : Type} (a : Axis Y Z) where
  id : Z → Y
  left : ∀ x, a.mul (id (a.s x)) x = x
  right : ∀ x, a.mul x (id (a.t x)) = x

variable (I : Units D.v) (J : Units D.h)

/-- Horizontal and vertical identity strips compose to the indicated
units. The four corner squares are double units. -/
def framed (s r : Summary X H V m n) : Prop :=
  r.2.1 = s.2.1 ∧ r.2.2.1 = s.2.2.1 ∧ r.2.2.2.1 = s.2.2.2.1 ∧ r.2.2.2.2 = s.2.2.2.2 ∧
  D.h.mul (D.h.mul (J.id (D.ver.scan s.2.2.2.1 (Fin.last m)))
    (D.v.mul (D.v.mul (I.id (D.hor.scan s.2.1 (Fin.last n))) r.1)
       (I.id (D.hor.scan s.2.2.1 (Fin.last n)))))
         (J.id (D.ver.scan s.2.2.2.2 (Fin.last m))) = s.1

omit [Fintype X] in
theorem frame_iff (s : Summary X H V m n) (x : D.Rect m n) :
    D.framed I J s (D.record x) ↔ D.record x = s := by
  have E := D.sides x
  have t := (congrFun (congrArg (fun q => q.2.1) E) (Fin.last n)).symm
  have b := (congrFun (congrArg (fun q => q.2.2.1) E) (Fin.last n)).symm
  have l := (congrFun (congrArg (fun q => q.2.2.2.1) E) (Fin.last m)).symm
  have r := (congrFun (congrArg (fun q => q.2.2.2.2) E) (Fin.last m)).symm
  dsimp only [sums, direct, Function.comp_apply] at t b l r
  let z := D.record x
  have u : D.framed I J z z := by
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    unfold z
    rw [t,b,l,r]
    change D.h.mul (D.h.mul (J.id (D.h.s (D.record x).1))
      (D.v.mul (D.v.mul (I.id (D.v.s (D.record x).1)) _) (I.id (D.v.t (D.record x).1))))
      (J.id (D.h.t (D.record x).1)) = _
    rw [I.left,I.right,J.left,J.right]
  constructor
  · rintro ⟨et,eb,el,er,e⟩
    rw [← et, ← eb, ← el, ← er] at e
    exact Prod.ext (u.2.2.2.2.symm.trans e)
      (Prod.ext et (Prod.ext eb (Prod.ext el er)))
  · intro h
    rw [← h]
    exact u

variable {E : Type} [AddCommGroup E] [Module K E] [Module.Finite K E]

theorem frame_rank (enc : D.Rect m n → E)
    (tests : D.Profiles m n → E →ₗ[K] K)
    (he : ∀ s x, tests s (enc x) = if D.framed I J s.val (D.record x) then 1 else 0) :
    Fintype.card (D.Profiles m n) ≤ Module.finrank K E := by
  refine test_rank (Set.rangeFactorization D.record) Set.rangeFactorization_surjective
    enc tests ?_
  intro s x
  rw [he, D.frame_iff, ← Subtype.val_inj]
  rfl

end Plane
end MatrixConvolution
