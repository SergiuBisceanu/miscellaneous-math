import Schedules.Prefix
import Schedules.Dyadic
import Schedules.Length

/-! Indexed interval lengths retain the identity of their dyadic ancestor
when they shrink to zero. The closed sets below retain all the singletons permitted by (1). -/
noncomputable section
namespace Schedules
open Set Topology Function
variable {n : ℕ} {A X : Type}

abbrev Slot (n : ℕ) (A : Type) := Σ g : Grid n A, Fin (2^g.1)

namespace Choice

/-- Put coarser grids first, choosing a single tie-break on all labellings. -/
def gridOrder (n : ℕ) (A : Type) : LinearOrder (Grid n A) := by
  classical
  letI : LinearOrder (Grid n A) := linearOrderOfSTO WellOrderingRel
  exact LinearOrder.lift' (fun g : Grid n A => toLex (g.1,g))
    (fun _ _ h => congrArg (fun z => (ofLex z).2) h)

attribute [local instance] gridOrder

theorem level_mono {g h : Grid n A} (hgh : g ≤ h) : g.1 ≤ h.1 := by
  classical
  letI : LinearOrder (Grid n A) := linearOrderOfSTO WellOrderingRel
  exact Prod.Lex.monotone_fst (toLex (g.1,g)) (toLex (h.1,h)) hgh

variable {Y : Type} [TopologicalSpace Y]
  (p : PartitionOfUnity (Grid n A) Y univ)

def lo (s : Slot n A) (y : Y) := max (start p s.1 y) (left s.2)
def hi (s : Slot n A) (y : Y) := min (start p s.1 y + p s.1 y) (right s.2)
theorem cont_lo (s : Slot n A) : Continuous (lo p s) :=
  (start_cont p _).max continuous_const
theorem cont_hi (s : Slot n A) : Continuous (hi p s) :=
  ((start_cont p _).add (p _).continuous).min continuous_const
def live (y : Y) : Set (Slot n A) := {s | lo p s y < hi p s y}

theorem weight_pos {s : Slot n A} {y : Y} (hs : s ∈ live p y) :
    0 < p s.1 y := by
  have h := (le_max_left _ _).trans_lt (show lo p s y < hi p s y from hs)
  have h' : start p s.1 y < start p s.1 y + p s.1 y := h.trans_le (min_le_left _ _)
  linarith

theorem locally_many : LocallyFinite (fun s : Slot n A => {y | s ∈ live p y}) := by
  intro y
  obtain ⟨V,hV,hfin⟩ := p.locallyFinite y
  let R (g : Grid n A) := range (fun j : Fin (2^g.1) => (⟨g,j⟩ : Slot n A))
  have hr := hfin.biUnion (t := R) fun g _ => finite_range _
  refine ⟨V,hV,hr.subset ?_⟩
  rintro s ⟨z,hz,hzV⟩
  exact mem_biUnion (show (support (p s.1) ∩ V).Nonempty from
    ⟨z,mem_support.mpr (weight_pos p hz).ne',hzV⟩) ⟨s.2,rfl⟩

def active (y : Y) : Finset (Slot n A) := ((locally_many p).point_finite y).toFinset
@[simp] theorem mem_active (s : Slot n A) (y : Y) : s ∈ active p y ↔ s ∈ live p y :=
  Set.Finite.mem_toFinset _

/-- A grid may provide a zero-length slot just when the point belongs
to its closed eligibility set. In §3 this is the inequality 2 w ≥ W. -/
structure Eligibility where
  good : Grid n A → Set Y
  closed : ∀ g, IsClosed (good g)
  lf : LocallyFinite good
  contains : ∀ g, tsupport (p g) ⊆ good g

variable (E : Eligibility p)

/-- Equation (1), with the sum written as inclusion of the positive slots.
See `piece_iff` for the equality of the two conditions. -/
def piece (B : Finset (Slot n A)) : Set Y :=
  {y | active p y ⊆ B ∧ ∀ s ∈ B, lo p s y ≤ hi p s y ∧ y ∈ E.good s.1}

theorem piece_closed (B : Finset (Slot n A)) : IsClosed (piece p E B) := by
  have he : piece p E B = {y | ∀ s ∉ B, hi p s y ≤ lo p s y} ∩
      {y | ∀ s ∈ B, lo p s y ≤ hi p s y ∧ y ∈ E.good s.1} := by
    ext y
    simp only [piece, mem_setOf_eq, mem_inter_iff]
    apply and_congr_left'
    constructor
    · exact fun h s hs => le_of_not_gt fun hlt => hs (h ((mem_active p s y).mpr hlt))
    · intro h s hs
      exact Classical.byContradiction fun hn => (h s hn).not_gt ((mem_active p s y).mp hs)
  rw [he]
  simp only [setOf_forall]
  exact (isClosed_iInter fun s => isClosed_iInter fun _ =>
    isClosed_le (cont_hi p s) (cont_lo p s)).inter
    (isClosed_iInter fun s => isClosed_iInter fun _ =>
      (isClosed_le (cont_lo p s) (cont_hi p s)).inter (E.closed _))

theorem piece_lf : LocallyFinite (piece p E) := by
  classical
  intro y
  obtain ⟨V,hV,hfin⟩ := E.lf y
  let R (g : Grid n A) := range (fun j : Fin (2^g.1) => (⟨g,j⟩ : Slot n A))
  have hr := hfin.biUnion (t := R) fun g _ => finite_range _
  refine ⟨V,hV,hr.toFinset.powerset.finite_toSet.subset ?_⟩
  rintro B ⟨z,hz,hzV⟩
  apply Finset.mem_powerset.mpr
  intro s hs
  exact hr.mem_toFinset.mpr (mem_biUnion (show (E.good s.1 ∩ V).Nonempty from
    ⟨z,(hz.2 s hs).2,hzV⟩) ⟨s.2,rfl⟩)

theorem in_piece (y : Y) : y ∈ piece p E (active p y) := by
  refine ⟨Finset.Subset.refl _,fun s hs => ?_⟩
  have h : lo p s y < hi p s y := (mem_active p s y).mp hs
  exact ⟨h.le,E.contains _ (subset_tsupport _ (mem_support.mpr (weight_pos p h).ne'))⟩

theorem ordered {s t : Slot n A} (hne : s ≠ t) {y : Y} :
    hi p s y ≤ lo p t y ∨ hi p t y ≤ lo p s y := by
  rcases lt_trichotomy s.1 t.1 with h|h|h
  · exact Or.inl ((min_le_left _ _).trans ((right_le_start p y h).trans (le_max_left _ _)))
  · rcases s with ⟨g,i⟩
    rcases t with ⟨g',j⟩
    change g = g' at h
    subst g'
    rcases lt_or_gt_of_ne (show i ≠ j from fun hh => hne (by rw [hh])) with h|h
    · exact Or.inl ((min_le_right _ _).trans ((dyadic_separated h).trans (le_max_right _ _)))
    · exact Or.inr ((min_le_right _ _).trans ((dyadic_separated h).trans (le_max_right _ _)))
  · exact Or.inr ((min_le_left _ _).trans ((right_le_start p y h).trans (le_max_left _ _)))

theorem axis {B : Finset (Slot n A)} {y : Y} (hy : y ∈ piece p E B) :
    Axis (fun s : B => (lo p s.val y, hi p s.val y)) := by
  refine ⟨?_,?_,?_⟩
  · intro s
    exact ⟨(start_nonneg p _ _).trans (le_max_left _ _), (hy.2 _ s.property).1,
      (min_le_left _ _).trans (right_le_one p _ _)⟩
  · intro a b hab
    exact ordered p (show a.val ≠ b.val from fun he => hab (Subtype.ext he))
  · intro t
    obtain ⟨g,hg,ht⟩ := cover_start p y t
    obtain ⟨j,hj,hjt⟩ := clipped_cover (start_nonneg p g y) (right_le_one p g y)
      (by linarith) g.1 ht
    let s : Slot n A := ⟨g,j⟩
    have hs := hy.1 ((mem_active p s y).mpr hj)
    exact ⟨⟨s,hs⟩,hj,hjt⟩

/-- Length of the clipped interval, zero also for an empty intersection. -/
def length (s : Slot n A) (y : Y) := max (hi p s y - lo p s y) 0

theorem length_cont (s : Slot n A) : Continuous (length p s) :=
  ((cont_hi p s).sub (cont_lo p s)).max continuous_const

theorem length_pos (s : Slot n A) (y : Y) : 0 < length p s y ↔ s ∈ active p y := by
  simp [length, live]

include E in
theorem total_length (y : Y) : ∑ s ∈ active p y, length p s y = 1 := by
  have ht := (axis p E (in_piece p E y)).total
  rw [← Finset.sum_coe_sort]
  refine Eq.trans (Finset.sum_congr rfl ?_) ht
  intro s _
  have hs : lo p s.val y < hi p s.val y := (mem_active p _ y).mp s.property
  exact max_eq_left (sub_nonneg.mpr hs.le)

include E in
theorem sum_iff (B : Finset (Slot n A)) (y : Y) :
    ∑ s ∈ B, length p s y = 1 ↔ active p y ⊆ B := by
  classical
  have zero (s : Slot n A) (hs : s ∉ active p y) : length p s y = 0 :=
    le_antisymm (not_lt.mp (mt (length_pos p s y).mp hs)) (le_max_right _ _)
  have he : ∑ s ∈ B ∪ active p y, length p s y = 1 :=
    (Finset.sum_subset Finset.subset_union_right (fun s _ hs => zero s hs)).symm.trans
      (total_length p E y)
  constructor
  · intro h s hs
    by_contra hb
    have hsub : insert s B ⊆ B ∪ active p y :=
      Finset.insert_subset (Finset.mem_union_right _ hs) Finset.subset_union_left
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => length p t y)
      hsub (fun _ _ _ => le_max_right _ _)
    rw [Finset.sum_insert hb, h, he] at hle
    exact (not_lt.mpr hle) (lt_add_of_pos_left 1 ((length_pos p s y).mpr hs))
  · intro h
    exact (Finset.sum_subset h (fun s _ hs => zero s hs)).symm.trans (total_length p E y)

/-- The three conditions of (1). The middle inequality is weak. -/
theorem piece_iff (B : Finset (Slot n A)) (y : Y) :
    y ∈ piece p E B ↔ (∑ s ∈ B, length p s y) = 1 ∧
      ∀ s ∈ B, lo p s y ≤ hi p s y ∧ y ∈ E.good s.1 := by
  rw [sum_iff p E]
  rfl

variable [NeZero n]

/-- The first grid contributing a factor of the box, as in §3. -/
def owner (v : Fin n → Slot n A) : Fin n :=
  Classical.choose (Finset.exists_min_image Finset.univ (fun i => (v i).1) Finset.univ_nonempty)

theorem owner_first (v : Fin n → Slot n A) (i : Fin n) : (v (owner v)).1 ≤ (v i).1 :=
  (Classical.choose_spec (Finset.exists_min_image Finset.univ
    (fun j => (v j).1) Finset.univ_nonempty)).2 i (Finset.mem_univ _)

theorem owner_le (v : Fin n → Slot n A) (i : Fin n) : (v (owner v)).1.1 ≤ (v i).1.1 :=
  level_mono (owner_first v i)

def parent (v : Fin n → Slot n A) (i : Fin n) : Fin (2^(v (owner v)).1.1) :=
  Classical.choose (ancestor_exists (owner_le v i) (v i).2)

def label (v : Fin n → Slot n A) : A := (v (owner v)).1.2 (parent v)

def shape (B : Finset (Slot n A)) : Shape n A where
  I _ := B
  finite _ := inferInstanceAs (Fintype B)
  label j := label (fun i => (j i).val)

def chart (B : Finset (Slot n A)) (y : piece p E B) : Chart (shape B) :=
  ⟨fun _ (s : B) => (lo p s.val y.val, hi p s.val y.val), fun _ => axis p E y.property⟩

def raw (B : Finset (Slot n A)) (y : piece p E B) : Raw n A :=
  ⟨shape B, chart p E B y⟩

theorem raw_cont (B : Finset (Slot n A)) : Continuous (raw p E B) := by
  refine continuous_sigmaMk.comp (show Continuous (chart p E B) from ?_)
  apply continuous_induced_rng.mpr
  change Continuous (fun y : piece p E B => fun (_ : Fin n) (s : B) =>
    (lo p s.val y.val, hi p s.val y.val))
  refine continuous_pi fun _ => continuous_pi fun s => ?_
  exact ((cont_lo p s.val).prodMk (cont_hi p s.val)).comp continuous_subtype_val

theorem raw_fits {U : A → Set X} {f : Y → Cube n → X}
    (hp : ∀ g y, y ∈ E.good g → Grid.Fits U g (f y))
    {B : Finset (Slot n A)} (y : piece p E B) : RawFits U (f y.val) (raw p E B y) := by
  intro j x hx
  let v : Fin n → Slot n A := fun i => (j i).val
  have hw := (y.property.2 _ (j (owner v)).property).2
  apply hp _ _ hw (parent v) x
  intro i
  apply Classical.choose_spec (ancestor_exists (owner_le v i) (v i).2)
  have he : (x i : ℝ) ∈ Icc (lo p (v i) y.val) (hi p (v i) y.val) := hx i
  exact ⟨(le_max_right _ _).trans he.1,he.2.trans (min_le_right _ _)⟩

theorem chart_cont (B : Finset (Slot n A)) : Continuous (chart p E B) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun y : piece p E B => fun (_ : Fin n) (s : B) =>
    (lo p s.val y.val, hi p s.val y.val))
  refine continuous_pi fun _ => continuous_pi fun s => ?_
  exact ((cont_lo p s.val).prodMk (cont_hi p s.val)).comp continuous_subtype_val

theorem included {B C : Finset (Slot n A)} (y : Y) (hb : y ∈ piece p E B)
    (hc : y ∈ piece p E C) :
    boxes (raw p E B ⟨y,hb⟩) ⊆ boxes (raw p E C ⟨y,hc⟩) := by
  rintro _ ⟨j,hj,rfl⟩
  let v : Fin n → Slot n A := fun i => (j i).val
  have ha (i : Fin n) : v i ∈ active p y := (mem_active p _ y).mpr (hj i)
  let k : Fin n → C := fun i => ⟨v i,hc.1 (ha i)⟩
  exact ⟨k,hj,rfl⟩

def select (y : Y) : Schedule n A := q (raw p E (active p y) ⟨y,in_piece p E y⟩)

theorem agree (B : Finset (Slot n A)) (y : piece p E B) :
    q (raw p E B y) = select p E y.val :=
  Quotient.sound (show boxes (raw p E B y) = boxes (raw p E (active p y.val)
      ⟨y.val,in_piece p E y.val⟩) from
    Subset.antisymm (included p E _ y.property (in_piece p E y.val))
      (included p E _ (in_piece p E y.val) y.property))

theorem continuous_select : Continuous (select p E) := by
  apply (piece_lf p E).continuous
  · exact iUnion_eq_univ_iff.mpr fun y => ⟨active p y,in_piece p E y⟩
  · exact piece_closed p E
  · intro B
    rw [continuousOn_iff_continuous_restrict]
    exact (continuous_q.comp (raw_cont p E B)).congr (agree p E B)

end Choice
end Schedules
