import Schedules.Ordered
import Schedules.TheoremB

/-!
# The product of simplices in §2

Recover the ordered lengths and labels, including the zero entries, on
each closed order locus. The map from the disjoint union in the paper
to the formal schedule space is a quotient map.
-/

noncomputable section
namespace Schedules.Simplex
open Set Topology Function

variable {n : ℕ} {A X : Type} {r : Fin n → ℕ}

abbrev Lengths (r : Fin n → ℕ) :=
  {w : (i : Fin n) → Fin (r i) → ℝ // ∀ i, (∀ j, 0 ≤ w i j) ∧ ∑ j, w i j = 1}

abbrev Labels (r : Fin n → ℕ) (A : Type) := ((i : Fin n) → Fin (r i)) → A

/-- S_n A. Each component has a fixed array of labels. -/
abbrev Arrays (n : ℕ) (A : Type) := Σ r : Fin n → ℕ, Σ _ : Labels r A, Lengths r

def shape (a : Labels r A) : Shape n A where
  I i := Fin (r i)
  finite _ := inferInstance
  label := a

private def coord (r : Fin n → ℕ) (i : Fin n) :
    PartitionOfUnity (Fin (r i)) (Lengths r) univ where
  toFun j := ⟨fun w => w.val i j,
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)⟩
  locallyFinite' := locallyFinite_of_finite _
  nonneg' j w := (w.property i).1 j
  sum_eq_one' w _ := (finsum_eq_sum_of_fintype _).trans (w.property i).2
  sum_le_one' w := ((finsum_eq_sum_of_fintype _).trans (w.property i).2).le

private theorem start_eq (w : Lengths r) (i : Fin n) (j : Fin (r i)) :
    start (coord r i) j w = ∑ k : Fin (r i) with k < j, w.val i k := by
  apply Finset.sum_subset (Finset.monotone_filter_left _ (Finset.subset_univ _))
  intro k hk hn
  by_contra he
  exact hn (Finset.mem_filter.mpr ⟨((coord r i).mem_finsupport w).mpr (mem_support.mpr he),
    (Finset.mem_filter.mp hk).2⟩)

/-- Restore the endpoints by partial sums. -/
def endpoints (a : Labels r A) (w : Lengths r) : Chart (shape a) :=
  ⟨fun i j => (start (coord r i) j w, start (coord r i) j w + w.val i j), by
    intro i
    let P := coord r i
    refine ⟨fun j => ⟨start_nonneg P j w, le_add_of_nonneg_right ((w.property i).1 j),
      right_le_one P j w⟩, ?_, ?_⟩
    · intro j k hj
      rcases lt_or_gt_of_ne (α := Fin (r i)) hj with h|h
      · exact Or.inl (right_le_start P w h)
      · exact Or.inr (right_le_start P w h)
    · intro t
      obtain ⟨j,hj,ht⟩ := cover_start P w t
      exact ⟨j,lt_add_of_pos_right _ hj,ht⟩⟩

theorem endpoints_continuous (a : Labels r A) : Continuous (endpoints a) := by
  apply continuous_induced_rng.mpr
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h := start_cont (coord r i) j
  exact h.prodMk (h.add (coord r i j).continuous)

/-- Delete the zero slices after placing the cuts. -/
def reduce (v : Arrays n A) : Schedule n A :=
  q ⟨shape v.2.1, endpoints v.2.1 v.2.2⟩

theorem reduce_continuous : Continuous (@reduce n A) :=
  continuous_sigma_iff.mpr fun _ => continuous_sigma_iff.mpr fun a =>
    continuous_q.comp (continuous_sigmaMk.comp (endpoints_continuous a))

variable {S : Shape n A} (p : Enumeration S)

abbrev size (S : Shape n A) (i : Fin n) := Fintype.card (S.I i)

def labels : Labels (size S) A := fun j => S.label (fun i => p i (j i))

theorem reorder (e : Chart S) (i : Fin n) : Axis (fun j => e.val i (p i j)) := by
  have h := e.property i
  refine ⟨fun j => h.1 _,fun j k hne => h.2.1 _ _ ((p i).injective.ne hne),?_⟩
  intro t
  obtain ⟨j,hj,ht⟩ := h.2.2 t
  obtain ⟨k,rfl⟩ := (p i).surjective j
  exact ⟨k,hj,ht⟩

def lengths (e : Chart S) : Lengths (size S) :=
  ⟨fun i j => (e.val i (p i j)).2 - (e.val i (p i j)).1,
    fun i => ⟨fun j => sub_nonneg.mpr ((e.property i).1 (p i j)).2.1, (reorder p e i).total⟩⟩

theorem lengths_continuous : Continuous (lengths p) := by
  apply continuous_induced_rng.mpr
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h : Continuous fun e : Chart S => e.val i (p i j) :=
    (continuous_apply _).comp ((continuous_apply i).comp continuous_subtype_val)
  exact h.snd.sub h.fst

theorem restore {e : Chart S} (ho : InOrder p e) (i : Fin n) (j : Fin (size S i)) :
    (endpoints (labels p) (lengths p e)).val i j = e.val i (p i j) := by
  have he : start (coord (size S) i) j (lengths p e) = (e.val i (p i j)).1 :=
    (start_eq _ _ _).trans ((reorder p e i).prefix (ho i) j)
  change (start (coord (size S) i) j (lengths p e),
    start (coord (size S) i) j (lengths p e) + ((e.val i (p i j)).2 - (e.val i (p i j)).1)) = _
  rw [he, add_sub_cancel]

private theorem restore_box {e : Chart S} (ho : InOrder p e)
    (j : (i : Fin n) → Fin (size S i)) :
    box ⟨shape (labels p),endpoints (labels p) (lengths p e)⟩ j =
      box ⟨S,e⟩ (fun i => p i (j i)) :=
  funext fun i => restore p ho i (j i)

theorem restore_fits {e : Chart S} (ho : InOrder p e) {U : A → Set X} {f : Cube n → X}
    (hf : RawFits U f ⟨S,e⟩) :
    RawFits U f ⟨shape (labels p),endpoints (labels p) (lengths p e)⟩ := by
  intro j x hx
  rw [restore_box p ho] at hx
  exact hf (fun i => p i (j i)) x hx

theorem restore_reduce {e : Chart S} (ho : InOrder p e) :
    reduce ⟨size S,labels p,lengths p e⟩ = q ⟨S,e⟩ := by
  apply Quotient.sound
  change boxes ⟨shape (labels p),endpoints (labels p) (lengths p e)⟩ = boxes ⟨S,e⟩
  apply Subset.antisymm
  · rintro _ ⟨j,hj,rfl⟩
    rw [restore_box p ho] at hj ⊢
    exact ⟨fun i => p i (j i),hj,rfl⟩
  · rintro _ ⟨j,hj,rfl⟩
    let k (i : Fin n) := (p i).symm (j i)
    have h : (fun i => p i (k i)) = j := funext fun _ => Equiv.apply_symm_apply _ _
    refine ⟨k,?_⟩
    rw [restore_box p ho, h]
    exact ⟨hj, Prod.ext rfl (congrArg S.label h)⟩

/-- The quotient topology is precisely the one tested by the products
of length simplices with fixed labels. -/
theorem quotient : IsQuotientMap (@reduce n A) := by
  classical
  refine isQuotientMap_iff_isClosed.mpr ⟨?_,fun C =>
    ⟨fun hc => hc.preimage reduce_continuous,fun h => ?_⟩⟩
  · intro s
    refine Quotient.inductionOn s ?_
    rintro ⟨S,e⟩
    obtain ⟨a,ha⟩ := exists_inOrder e
    exact ⟨_,restore_reduce a ha⟩
  · letI : Setoid (Raw n A) := deletion n A
    apply isQuotientMap_quotient_mk'.isClosed_preimage.mp
    apply isClosed_sigma_iff.mpr
    intro S
    let D (a : Enumeration S) : Set (Chart S) :=
      {e | InOrder a e} ∩ {e | reduce ⟨size S,labels a,lengths a e⟩ ∈ C}
    have he : {e : Chart S | q ⟨S,e⟩ ∈ C} = ⋃ a, D a := by
      ext e
      simp only [mem_setOf_eq, mem_iUnion, D, mem_inter_iff]
      constructor
      · intro hc
        obtain ⟨a,ha⟩ := exists_inOrder e
        exact ⟨a,ha,(restore_reduce a ha).symm ▸ hc⟩
      · rintro ⟨a,ha,hc⟩
        rwa [restore_reduce a ha] at hc
    change IsClosed {e : Chart S | q ⟨S,e⟩ ∈ C}
    rw [he]
    refine isClosed_iUnion_of_finite fun a => (closed_inOrder a).inter ?_
    have hc : Continuous (fun e : Chart S =>
        (⟨size S,labels a,lengths a e⟩ : Arrays n A)) :=
      continuous_sigmaMk.comp (continuous_sigmaMk.comp (lengths_continuous a))
    exact h.preimage hc

/-- The extra predicate concerns the ranges of the interval lists. It is
equality of all the ranges in A and imposes no condition in B. -/
def Lifts [TopologicalSpace X] (U : A → Set X) (h : C(Cube n, X) → Schedule n A)
    (extra : (Fin n → Set (ℝ × ℝ)) → Prop) : Prop :=
  ∃ (ι : Type) (F : ι → Set C(Cube n, X)), LocallyFinite F ∧ (∀ b, IsClosed (F b)) ∧
    (∀ y, ∃ b, y ∈ F b) ∧ ∀ b, ∃ (r : Fin n → ℕ) (a : Labels r A) (w : F b → Lengths r),
      Continuous w ∧ ∀ y, reduce ⟨r,a,w y⟩ = h y.val ∧
        RawFits U y.val ⟨shape a,endpoints a (w y)⟩ ∧
        extra (fun i => range ((endpoints a (w y)).val i))

theorem lifts [TopologicalSpace X] {U : A → Set X} {h : C(Cube n, X) → Schedule n A}
    (extra : (Fin n → Set (ℝ × ℝ)) → Prop)
    (hl : OrderedLifts U h (fun t => extra (fun i => range (t.2.val i)))) :
    Lifts U h extra := by
  obtain ⟨ι,F,hf,hc,hcov,H⟩ := hl
  refine ⟨ι,F,hf,hc,hcov,?_⟩
  intro b
  obtain ⟨S,a,R,hr,ht⟩ := H b
  refine ⟨size S,labels a,lengths a ∘ R,(lengths_continuous a).comp hr,?_⟩
  intro y
  obtain ⟨ho,hq,hu,hx⟩ := ht y
  refine ⟨(restore_reduce a ho).trans hq, restore_fits a ho hu, ?_⟩
  have he : (fun i => range ((endpoints (labels a) (lengths a (R y))).val i)) =
      (fun i => range ((R y).val i)) := by
    funext i
    apply Subset.antisymm
    · rintro _ ⟨j,rfl⟩
      exact ⟨a i j,(restore a ho i j).symm⟩
    · rintro _ ⟨j,rfl⟩
      obtain ⟨k,rfl⟩ := (a i).surjective j
      exact ⟨k,restore a ho i k⟩
  exact he.symm ▸ (show extra (fun i => range ((R y).val i)) from hx)

theorem lifts_A [TopologicalSpace X] [NeZero n] {U : A → Set X} (hu : Numerable U) :
    ∃ h : C(Cube n, X) → Schedule n A, Continuous h ∧
      (∀ f : C(Cube n, X), Fits U f (h f)) ∧ Lifts U h (fun b => ∀ i j, b i = b j) := by
  obtain ⟨h,hc,hf,hl⟩ := schedule_lifts (n := n) hu
  exact ⟨h,hc,hf,lifts _ hl.ordered⟩

open Upper
open scoped NNReal

theorem lifts_B (n : ℕ) [NeZero n] (L : ℝ≥0) :
    ∃ h : Maps n → Binary n, Continuous h ∧ (∀ f : Maps n, Fits binaryCover f (h f)) ∧
      Lifts binaryCover h (fun _ => True) ∧
      ∀ f : Maps n, LipschitzWith L f → cost (h f) ≤ (⌊(L : ℝ)⌋₊ + 1)^n := by
  obtain ⟨h,hc,hf,hl,hd⟩ := (theorem_B n L).2
  exact ⟨h,hc,hf,lifts _ hl.ordered,hd⟩

end Schedules.Simplex
