import Schedules.Prefix
import Schedules.Dyadic

/-! Indexed interval lengths retain the identity of their dyadic ancestor
when they shrink to zero. We work with the closure of each positive pattern. -/
noncomputable section
namespace Schedules
open Set Topology Function
variable {n : ℕ} {A X : Type}

abbrev Slot (n : ℕ) (A : Type) := Σ g : Grid n A, Fin (2^g.1)

namespace Choice

variable {Y : Type} [TopologicalSpace Y] [LinearOrder (Grid n A)]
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

def piece (B : Finset (Slot n A)) := closure {y | active p y = B}
theorem piece_lf : LocallyFinite (piece p) := by
  apply LocallyFinite.closure
  intro y
  obtain ⟨V,hV,hfin⟩ := locally_many p y
  classical
  refine ⟨V,hV,hfin.toFinset.powerset.finite_toSet.subset ?_⟩
  rintro B ⟨z,hz,hzV⟩
  change active p z = B at hz
  rw [← hz]
  apply Finset.mem_powerset.mpr
  intro s hs
  exact hfin.mem_toFinset.mpr ⟨z, (mem_active p s z).mp hs,hzV⟩

theorem in_piece (y : Y) : y ∈ piece p (active p y) :=
  subset_closure (show active p y = active p y from rfl)

theorem subset_piece {B : Finset (Slot n A)} {y : Y} (hy : y ∈ piece p B) :
    active p y ⊆ B := by
  intro s hs
  by_contra hb
  have hc : {x | active p x = B} ⊆ {x | hi p s x ≤ lo p s x} := by
    intro x h
    change active p x = B at h
    change hi p s x ≤ lo p s x
    apply le_of_not_gt
    intro hlt
    exact hb (h ▸ (mem_active p s x).mpr hlt)
  have hle : hi p s y ≤ lo p s y := closure_minimal hc (isClosed_le (cont_hi p s) (cont_lo p s)) hy
  exact hle.not_gt ((mem_active p s y).mp hs)

theorem retained {B : Finset (Slot n A)} {s : Slot n A} (h : s ∈ B)
    {z : Y} (hz : active p z = B) : s ∈ live p z :=
  (mem_active p s z).mp (hz.symm ▸ h)

theorem weight_support {B : Finset (Slot n A)} {s : Slot n A} (h : s ∈ B)
    {y : Y} (hy : y ∈ piece p B) : y ∈ tsupport (p s.1) :=
  closure_mono (s := {z | active p z = B})
    (fun _ hz => mem_support.mpr (weight_pos p (retained p h hz)).ne') hy

theorem ordered {s t : Slot n A} (hne : s ≠ t) {y : Y}
    (hs : s ∈ live p y) (ht : t ∈ live p y) :
    hi p s y ≤ lo p t y ∨ hi p t y ≤ lo p s y := by
  rcases lt_trichotomy s.1 t.1 with h|h|h
  · exact Or.inl ((min_le_left _ _).trans ((right_le_start p (weight_pos p hs) h).trans (le_max_left _ _)))
  · rcases s with ⟨g,i⟩
    rcases t with ⟨g',j⟩
    change g = g' at h
    subst g'
    rcases lt_or_gt_of_ne (show i ≠ j from fun hh => hne (by rw [hh])) with h|h
    · exact Or.inl ((min_le_right _ _).trans ((dyadic_separated h).trans (le_max_right _ _)))
    · exact Or.inr ((min_le_right _ _).trans ((dyadic_separated h).trans (le_max_right _ _)))
  · exact Or.inr ((min_le_left _ _).trans ((right_le_start p (weight_pos p ht) h).trans (le_max_left _ _)))

theorem axis {B : Finset (Slot n A)} {y : Y} (hy : y ∈ piece p B) :
    Axis (fun s : B => (lo p s.val y, hi p s.val y)) := by
  refine ⟨?_,?_,?_⟩
  · intro s
    refine ⟨(start_nonneg p _ _).trans (le_max_left _ _),?_,?_⟩
    · exact closure_minimal (s := {z | active p z = B})
        (fun z hz => le_of_lt (show lo p s.val z < hi p s.val z from retained p s.property hz))
        (isClosed_le (cont_lo p s.val) (cont_hi p s.val)) hy
    · exact closure_minimal (s := {z | active p z = B})
        (fun z hz => (min_le_left _ _).trans
          (right_le_one p (weight_pos p (retained p s.property hz))))
        (isClosed_le (cont_hi p s.val) (continuous_const (y := (1:ℝ)))) hy
  · intro a b hab
    have hc := (isClosed_le (cont_hi p a.val) (cont_lo p b.val)).union
      (isClosed_le (cont_hi p b.val) (cont_lo p a.val))
    exact closure_minimal (s := {z | active p z = B})
      (fun z hz => ordered p (show a.val ≠ b.val from fun he => hab (Subtype.ext he))
        (retained p a.property hz) (retained p b.property hz)) hc hy
  · intro t
    obtain ⟨g,hg,ht⟩ := cover_start p y t
    obtain ⟨j,hj,hjt⟩ := clipped_cover (start_nonneg p g y) (right_le_one p hg)
      (by linarith) g.1 ht
    let s : Slot n A := ⟨g,j⟩
    have hs := subset_piece p hy ((mem_active p s y).mpr hj)
    exact ⟨⟨s,hs⟩,hj,hjt⟩


variable [NeZero n]

/-- A fixed tie-break at the coarsest level used by the box. -/
def owner (v : Fin n → Slot n A) : Fin n :=
  Classical.choose (Finset.exists_min_image Finset.univ (fun i => (v i).1.1) Finset.univ_nonempty)

omit [LinearOrder (Grid n A)] in
theorem owner_le (v : Fin n → Slot n A) (i : Fin n) : (v (owner v)).1.1 ≤ (v i).1.1 :=
  (Classical.choose_spec (Finset.exists_min_image Finset.univ
    (fun j => (v j).1.1) Finset.univ_nonempty)).2 i (Finset.mem_univ _)

def parent (v : Fin n → Slot n A) (i : Fin n) : Fin (2^(v (owner v)).1.1) :=
  Classical.choose (ancestor_exists (owner_le v i) (v i).2)

def label (v : Fin n → Slot n A) : A := (v (owner v)).1.2 (parent v)

def shape (B : Finset (Slot n A)) : Shape n A where
  I _ := B
  finite _ := inferInstanceAs (Fintype B)
  label j := label (fun i => (j i).val)

def chart (B : Finset (Slot n A)) (y : piece p B) : Chart (shape B) :=
  ⟨fun _ (s : B) => (lo p s.val y.val, hi p s.val y.val), fun _ => axis p y.property⟩

def raw (B : Finset (Slot n A)) (y : piece p B) : Raw n A :=
  ⟨shape B, chart p B y⟩

theorem raw_cont (B : Finset (Slot n A)) : Continuous (raw p B) := by
  refine continuous_sigmaMk.comp (show Continuous (chart p B) from ?_)
  apply continuous_induced_rng.mpr
  change Continuous (fun y : piece p B => fun (_ : Fin n) (s : B) =>
    (lo p s.val y.val, hi p s.val y.val))
  refine continuous_pi fun _ => continuous_pi fun s => ?_
  exact ((cont_lo p s.val).prodMk (cont_hi p s.val)).comp continuous_subtype_val

theorem raw_fits {U : A → Set X} {f : Y → Cube n → X}
    (hp : ∀ g y, y ∈ tsupport (p g) → Grid.Fits U g (f y))
    {B : Finset (Slot n A)} (y : piece p B) : RawFits U (f y.val) (raw p B y) := by
  intro j x hx
  let v : Fin n → Slot n A := fun i => (j i).val
  have hw := weight_support p (j (owner v)).property y.property
  apply hp _ _ hw (parent v) x
  intro i
  apply Classical.choose_spec (ancestor_exists (owner_le v i) (v i).2)
  have he : (x i : ℝ) ∈ Icc (lo p (v i) y.val) (hi p (v i) y.val) := hx i
  exact ⟨(le_max_right _ _).trans he.1,he.2.trans (min_le_right _ _)⟩


theorem chart_cont (B : Finset (Slot n A)) : Continuous (chart p B) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun y : piece p B => fun (_ : Fin n) (s : B) =>
    (lo p s.val y.val, hi p s.val y.val))
  refine continuous_pi fun _ => continuous_pi fun s => ?_
  exact ((cont_lo p s.val).prodMk (cont_hi p s.val)).comp continuous_subtype_val

theorem included {B C : Finset (Slot n A)} (y : Y) (hb : y ∈ piece p B)
    (hc : y ∈ piece p C) :
    boxes (raw p B ⟨y,hb⟩) ⊆ boxes (raw p C ⟨y,hc⟩) := by
  rintro _ ⟨j,hj,rfl⟩
  let v : Fin n → Slot n A := fun i => (j i).val
  have ha (i : Fin n) : v i ∈ active p y := (mem_active p _ y).mpr (hj i)
  let k : Fin n → C := fun i => ⟨v i,subset_piece p hc (ha i)⟩
  exact ⟨k,hj,rfl⟩

def select (y : Y) : Schedule n A := q (raw p (active p y) ⟨y,in_piece p y⟩)

theorem agree (B : Finset (Slot n A)) (y : piece p B) :
    q (raw p B y) = select p y.val :=
  Quotient.sound (show boxes (raw p B y) = boxes (raw p (active p y.val)
      ⟨y.val,in_piece p y.val⟩) from
    Subset.antisymm (included p _ y.property (in_piece p y.val))
      (included p _ (in_piece p y.val) y.property))

theorem continuous_select : Continuous (select p) := by
  apply (piece_lf p).continuous
  · exact iUnion_eq_univ_iff.mpr fun y => ⟨active p y,in_piece p y⟩
  · exact fun _ => isClosed_closure
  · intro B
    rw [continuousOn_iff_continuous_restrict]
    exact (continuous_q.comp (raw_cont p B)).congr (agree p B)

end Choice
end Schedules
