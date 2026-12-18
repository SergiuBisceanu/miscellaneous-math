import Schedules.TheoremA
import Schedules.Upper

/-!
# Ordering the names on a closed refinement

A chart can name the intervals on each axis by an arbitrary finite type.
Sort by twice the midpoint. If two disjoint intervals have equal midpoint,
both are the same collapsed interval. For each fixed enumeration the order
condition consists of weak inequalities, so its locus is closed. Refining by
these finitely many loci leaves all the original intervals and labels intact.
-/

noncomputable section
namespace Schedules
open Set

variable {n : ℕ} {A X : Type} [TopologicalSpace X]

/-- One fixed enumeration per axis, including every zero-length slot. -/
abbrev Enumeration (S : Shape n A) :=
  ∀ i, Fin (Fintype.card (S.I i)) ≃ S.I i

def InOrder {S : Shape n A} (p : Enumeration S) (e : Chart S) : Prop :=
  ∀ (i : Fin n) (j k : Fin (Fintype.card (S.I i))), j < k →
    (e.val i (p i j)).2 ≤ (e.val i (p i k)).1

private theorem order_axis {J : Type} [Fintype J] {e : J → ℝ × ℝ} (h : Axis e) :
    ∃ p : Fin (Fintype.card J) ≃ J, ∀ j k, j < k → (e (p j)).2 ≤ (e (p k)).1 := by
  let a := (Fintype.equivFin J).symm
  let v (j : Fin (Fintype.card J)) := (e (a j)).1 + (e (a j)).2
  let p := (Tuple.sort v).trans a
  refine ⟨p, ?_⟩
  intro j k hj
  have hm : (e (p j)).1 + (e (p j)).2 ≤ (e (p k)).1 + (e (p k)).2 :=
    Tuple.monotone_sort v hj.le
  rcases h.2.1 (p j) (p k) (p.injective.ne hj.ne) with h' | h'
  · exact h'
  · linarith [(h.1 (p j)).2.1, (h.1 (p k)).2.1]

theorem exists_inOrder {S : Shape n A} (e : Chart S) : ∃ p, InOrder p e := by
  choose p hp using fun i => order_axis (e.property i)
  exact ⟨p, hp⟩

theorem closed_inOrder {S : Shape n A} (p : Enumeration S) :
    IsClosed {e : Chart S | InOrder p e} := by
  have hc (i : Fin n) (j : S.I i) : Continuous (fun e : Chart S => e.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  unfold InOrder
  simp only [setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
    isClosed_iInter fun _ => isClosed_le (hc i (p i j)).snd (hc i (p i k)).fst

/-- A fixed order on every closed piece. The predicate retains extra
properties of the original lift, including agreement among the axes. -/
def OrderedLifts (U : A → Set X) (h : C(Cube n, X) → Schedule n A)
    (extra : Raw n A → Prop) : Prop :=
  ∃ (ι : Type) (F : ι → Set C(Cube n, X)), LocallyFinite F ∧ (∀ b, IsClosed (F b)) ∧
    (∀ y, ∃ b, y ∈ F b) ∧ ∀ b, ∃ (S : Shape n A) (p : Enumeration S) (R : F b → Chart S),
      Continuous R ∧ ∀ y, InOrder p (R y) ∧ q ⟨S, R y⟩ = h y.val ∧
        RawFits U y.val ⟨S, R y⟩ ∧ extra ⟨S, R y⟩

theorem refine_order {U : A → Set X} {h : C(Cube n, X) → Schedule n A}
    {extra : Raw n A → Prop} {ι : Type} {F : ι → Set C(Cube n, X)}
    (hf : LocallyFinite F) (hc : ∀ b, IsClosed (F b)) (hcov : ∀ y, ∃ b, y ∈ F b)
    (hl : ∀ b, ∃ (S : Shape n A) (R : F b → Chart S), Continuous R ∧
      ∀ y, q ⟨S, R y⟩ = h y.val ∧ RawFits U y.val ⟨S, R y⟩ ∧ extra ⟨S, R y⟩) :
    OrderedLifts U h extra := by
  classical
  choose S R hr hp using hl
  let K := Σ b, Enumeration (S b)
  let B (k : K) := (R k.1) ⁻¹' {e | InOrder k.2 e}
  let V (k : K) := Subtype.val '' B k
  have sub (k : K) : V k ⊆ F k.1 := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  refine ⟨K, V, Upper.locallyFinite_subdivide hf V sub, ?_, ?_, ?_⟩
  · intro k
    exact (hc k.1).isClosedMap_subtype_val _ ((closed_inOrder k.2).preimage (hr k.1))
  · intro y
    obtain ⟨b, hb⟩ := hcov y
    obtain ⟨p, ho⟩ := exists_inOrder (R b ⟨y,hb⟩)
    exact ⟨⟨b,p⟩, ⟨y,hb⟩, ho, rfl⟩
  · intro k
    let j : V k → F k.1 := fun y => ⟨y.val, sub k y.property⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    refine ⟨S k.1, k.2, R k.1 ∘ j, (hr _).comp hj, fun y => ⟨?_, hp _ (j y)⟩⟩
    obtain ⟨x, hx, he⟩ := y.property
    have hxy : x = j y := Subtype.ext he
    rw [Function.comp_apply, ← hxy]
    exact hx

/-- Theorem A's ordered representatives retain the original ranges on all axes. -/
theorem EqualAxisLifts.ordered {U : A → Set X} {h : C(Cube n, X) → Schedule n A}
    (hl : EqualAxisLifts U h) :
    OrderedLifts U h (fun r => ∀ i j, range (r.2.val i) = range (r.2.val j)) := by
  obtain ⟨ι, F, hf, hc, hcov, H⟩ := hl
  exact refine_order hf hc hcov H

/-- Theorem B's ordered representatives still fit every closed box. -/
theorem Upper.HasFittingCharts.ordered {h : Upper.Maps n → Upper.Binary n}
    (hl : Upper.HasFittingCharts h) : OrderedLifts Upper.binaryCover h (fun _ => True) := by
  obtain ⟨ι, F, hf, hc, hcov, H⟩ := hl
  refine refine_order hf hc hcov fun b => ?_
  obtain ⟨S, R, hr, hp⟩ := H b
  exact ⟨S, R, hr, fun y => ⟨(hp y).1, (hp y).2, trivial⟩⟩

end Schedules
