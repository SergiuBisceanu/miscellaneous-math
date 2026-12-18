import Schedules.Space

/-!
# Interval operations for transverse refinement and longitudinal clipping

Work with a fixed array of candidate intervals throughout a motion. For a
disjoint pair of intervals place a zero slot at the larger left endpoint.
This point is already a wall of the common refinement. Thus the array is a
chart even when some pairs have empty intersection.
-/

noncomputable section
namespace Schedules.Upper.Motion
open Set

abbrev Segment := ℝ × ℝ

variable {J K : Type} [Fintype J] [Fintype K] {e : J → Segment} {f : K → Segment}

private theorem from_right (he : Axis e) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    ∃ j, (e j).1 ≤ x ∧ x < (e j).2 := by
  by_contra! h
  let D := fun j : {j // x < (e j).1} => Icc (e j.val).1 (e j.val).2
  have hc : IsClosed (⋃ j, D j) := isClosed_iUnion_of_finite fun j => isClosed_Icc
  have hs : Ioc x 1 ⊆ ⋃ j, D j := by
    intro y hy
    obtain ⟨j, _, hj⟩ := he.2.2 ⟨y, hx.trans hy.1.le, hy.2⟩
    have hl : x < (e j).1 := lt_of_not_ge fun hn => hy.1.not_ge (hj.2.trans (h j hn))
    exact mem_iUnion.mpr ⟨⟨j,hl⟩,hj⟩
  have hm := closure_minimal hs hc
  rw [closure_Ioc hx'.ne] at hm
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hm (left_mem_Icc.mpr hx'.le))
  exact j.property.not_ge hj.1

private theorem cover_of_right {g : J → Segment}
    (h : ∀ x : ℝ, 0 ≤ x → x < 1 → ∃ j, (g j).1 ≤ x ∧ x < (g j).2) :
    ∀ x : unitInterval, ∃ j, (g j).1 < (g j).2 ∧ (x : ℝ) ∈ Icc (g j).1 (g j).2 := by
  let D := fun j : {j // (g j).1 < (g j).2} => Icc (g j.val).1 (g j.val).2
  have hc : IsClosed (⋃ j, D j) := isClosed_iUnion_of_finite fun j => isClosed_Icc
  have hs : Ico (0 : ℝ) 1 ⊆ ⋃ j, D j := by
    intro y hy
    obtain ⟨j,hl,hr⟩ := h y hy.1 hy.2
    exact mem_iUnion.mpr ⟨⟨j,hl.trans_lt hr⟩,hl,hr.le⟩
  have hm := closure_minimal hs hc
  rw [closure_Ico zero_ne_one] at hm
  intro x
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hm x.property)
  exact ⟨j.val,j.property,hj⟩

def mask (a : unitInterval) : Option Segment → Segment
  | none => (a,1)
  | some p => ((a : ℝ) * p.1, (a : ℝ) * p.2)

omit [Fintype J] in
theorem mask_axis (he : Axis e) (a : unitInterval) : Axis (fun j : Option J => mask a (j.map e)) := by
  have h0 := a.property.1
  have h1 := a.property.2
  have htop (j : J) : (a : ℝ) * (e j).2 ≤ a :=
    mul_le_of_le_one_right h0 (he.1 j).2.2
  refine ⟨?_, ?_, ?_⟩
  · rintro (_|j)
    · exact ⟨h0,h1,le_rfl⟩
    · obtain ⟨hl, hm, _⟩ := he.1 j
      exact ⟨mul_nonneg h0 hl, mul_le_mul_of_nonneg_left hm h0, (htop j).trans h1⟩
  · rintro (_|j) (_|k) h
    · exact (h rfl).elim
    · exact .inr (htop k)
    · exact .inl (htop j)
    · exact (he.2.1 j k (fun h' => h (congrArg _ h'))).imp
        (fun hh => mul_le_mul_of_nonneg_left hh h0) (fun hh => mul_le_mul_of_nonneg_left hh h0)
  · intro x
    by_cases h : (a : ℝ) ≤ x ∧ (a : ℝ) < 1
    · exact ⟨none,h.2,h.1,x.property.2⟩
    have ha : 0 < (a : ℝ) := h0.lt_of_ne (by
      intro hzero
      apply h
      rw [← hzero]
      exact ⟨x.property.1,zero_lt_one⟩)
    have hx : (x : ℝ) ≤ a := le_of_not_gt fun h' => h ⟨h'.le, h'.trans_le x.property.2⟩
    obtain ⟨j,hj,hxj⟩ := he.2.2
      ⟨(x : ℝ) / a, div_nonneg x.property.1 h0, (div_le_one ha).mpr hx⟩
    refine ⟨some j,mul_lt_mul_of_pos_left hj ha,?_,?_⟩
    · exact (le_div_iff₀' ha).mp hxj.1
    · exact (div_le_iff₀' ha).mp hxj.2

def cross (p q : Segment) : Segment :=
  (max p.1 q.1, max (max p.1 q.1) (min p.2 q.2))

theorem cross_pos {p q : Segment} (h : (cross p q).1 < (cross p q).2) :
    max p.1 q.1 < min p.2 q.2 := (lt_max_iff.mp h).resolve_left (lt_irrefl _)

theorem cross_axis (he : Axis e) (hf : Axis f) :
    Axis (fun j : J × K => cross (e j.1) (f j.2)) := by
  refine ⟨?_, ?_, cover_of_right ?_⟩
  · rintro ⟨i,j⟩
    obtain ⟨hl,hm,hr⟩ := he.1 i
    obtain ⟨_,hm',hr'⟩ := hf.1 j
    exact ⟨hl.trans (le_max_left ..),le_max_left ..,
      max_le (max_le (hm.trans hr) (hm'.trans hr')) ((min_le_left ..).trans hr)⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ h
    have hi := eq_or_ne i i' |>.imp_right (he.2.1 i i')
    have hj := eq_or_ne j j' |>.imp_right (hf.2.1 j j')
    have h1 := (he.1 i).2.1
    have h2 := (he.1 i').2.1
    have h3 := (hf.1 j).2.1
    have h4 := (hf.1 j').2.1
    dsimp only [cross]
    grind (splits := 15)
  · intro x hx hx'
    obtain ⟨i,hi,hi'⟩ := from_right he hx hx'
    obtain ⟨j,hj,hj'⟩ := from_right hf hx hx'
    exact ⟨(i,j),max_le hi hj,(lt_min hi' hj').trans_le (le_max_right ..)⟩

def splice (t : unitInterval) : Option Segment → Option Segment → Segment
  | some p, none => (max (t : ℝ) p.1, max (t : ℝ) p.2)
  | none, some q => (min (t : ℝ) q.1, min (t : ℝ) q.2)
  | _, _ => (0,0)

theorem splice_axis (he : Axis e) (hf : Axis f) (t : unitInterval) :
    Axis (fun j : Option J × Option K => splice t (j.1.map e) (j.2.map f)) := by
  have ht := t.property
  have h0 (j : Option J × Option K) :
      let p := splice t (j.1.map e) (j.2.map f)
      0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 := by
    rcases j with ⟨_|i,_|j⟩
    · exact ⟨le_rfl, le_rfl, zero_le_one⟩
    · obtain ⟨hl,hm,hr⟩ := hf.1 j
      exact ⟨le_min ht.1 hl,min_le_min_left _ hm,(min_le_right ..).trans hr⟩
    · obtain ⟨hl,hm,hr⟩ := he.1 i
      exact ⟨hl.trans (le_max_right ..),max_le_max_left _ hm,max_le ht.2 hr⟩
    · exact ⟨le_rfl, le_rfl, zero_le_one⟩
  refine ⟨h0, ?_, cover_of_right ?_⟩
  · intro a b h
    have ha := (h0 a).1
    have hb := (h0 b).1
    rcases a with ⟨_|i,_|j⟩ <;> rcases b with ⟨_|i',_|j'⟩ <;>
      first | exact .inl hb | exact .inr ha |
        exact .inl ((min_le_left ..).trans (le_max_left ..)) |
        exact .inr ((min_le_left ..).trans (le_max_left ..)) |
        skip
    · exact (hf.2.1 j j' (by rintro rfl; exact h rfl)).imp
        (min_le_min_left _) (min_le_min_left _)
    · exact (he.2.1 i i' (by rintro rfl; exact h rfl)).imp
        (max_le_max_left _) (max_le_max_left _)
  · intro x hx hx'
    by_cases h : (t : ℝ) ≤ x
    · obtain ⟨i,hi,hi'⟩ := from_right he hx hx'
      exact ⟨(some i,none), max_le h hi, hi'.trans_le (le_max_right ..)⟩
    · obtain ⟨j,hj,hj'⟩ := from_right hf hx hx'
      exact ⟨(none,some j), (min_le_right ..).trans hj,lt_min (not_le.mp h) hj'⟩

end Schedules.Upper.Motion
