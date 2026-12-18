import Schedules.Space

/-! Dividing a parameter interval by a locally finite partition of unity. -/
noncomputable section
namespace Schedules
open Set Function Topology
variable {G Y : Type} [LinearOrder G]

private theorem hit (s : Finset G) (w : G → ℝ) (hw : ∀ i ∈ s, 0 < w i)
    (hs : s.Nonempty) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ ∑ i ∈ s, w i) :
    ∃ i ∈ s, t ∈ Icc (∑ j ∈ s with j < i, w j) ((∑ j ∈ s with j < i, w j) + w i) := by
  induction s using Finset.induction_on_max with
  | h0 => simp at hs
  | @step a s ha ih =>
    have hn : a ∉ s := fun h => (lt_irrefl a) (ha _ h)
    rw [Finset.sum_insert hn] at ht'
    by_cases h : (∑ j ∈ s, w j) ≤ t
    · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
      rw [Finset.filter_insert, if_neg (lt_irrefl a), Finset.filter_eq_self.mpr ha]
      exact ⟨h, by linarith⟩
    · have hne : s.Nonempty := by
        by_contra! h0
        simp [Finset.not_nonempty_iff_eq_empty.mp h0,ht] at h
      obtain ⟨i, hi, hh⟩ := ih (fun i hi => hw i (Finset.mem_insert_of_mem hi)) hne
        (le_of_not_ge h)
      refine ⟨i, Finset.mem_insert_of_mem hi, ?_⟩
      rw [Finset.filter_insert, if_neg (not_lt.mpr (ha _ hi).le)]
      exact hh

variable [TopologicalSpace Y] (p : PartitionOfUnity G Y univ)

def start (g : G) (y : Y) : ℝ := ∑ j ∈ p.finsupport y with j < g, p j y

theorem start_cont (g : G) : Continuous (start p g) := by
  let v : G → Y → ℝ := fun i _ => if i < g then 1 else 0
  have hc := p.continuous_finsum_smul (g := v) (fun _ _ _ => continuousAt_const)
  apply hc.congr
  intro y
  rw [← p.sum_finsupport_smul_eq_finsum v, start, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by simp [v, mul_ite]

theorem start_nonneg (g : G) (y : Y) : 0 ≤ start p g y :=
  Finset.sum_nonneg fun i _ => p.nonneg i y

theorem start_right (g : G) (y : Y) :
    start p g y + p g y =
      ∑ i ∈ p.finsupport y with i ≤ g, p i y := by
  by_cases hm : g ∈ p.finsupport y
  · have he : (p.finsupport y).filter (· ≤ g) =
        insert g ((p.finsupport y).filter (· < g)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      by_cases h : i = g
      · simp [h,hm]
      simp [h, le_iff_lt_or_eq]
    rw [he, Finset.sum_insert (by simp), add_comm]
    rfl
  have hz : p g y = 0 := by simpa [p.mem_finsupport, mem_support] using hm
  rw [hz, add_zero, start]
  apply Finset.sum_congr _ fun _ _ => rfl
  apply Finset.filter_congr
  intro i hi
  exact lt_iff_le_and_ne.trans (and_iff_left (fun h => hm (h ▸ hi)))

theorem right_le_one (g : G) (y : Y) :
    start p g y + p g y ≤ 1 := by
  rw [start_right p, ← p.sum_finsupport (mem_univ y)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun i _ _ => p.nonneg i y

theorem right_le_start {g h : G} (y : Y) (hlt : g < h) :
    start p g y + p g y ≤ start p h y := by
  rw [start_right p, start]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => p.nonneg i y)
  exact Finset.monotone_filter_right _ fun _ h => lt_of_le_of_lt h hlt

theorem cover_start (y : Y) (t : unitInterval) :
    ∃ g, 0 < p g y ∧ (t : ℝ) ∈ Icc (start p g y) (start p g y + p g y) := by
  have hp : ∀ i ∈ p.finsupport y, 0 < p i y :=
    fun i hi => lt_of_le_of_ne (p.nonneg i y) (Ne.symm ((p.mem_finsupport y).mp hi))
  have hs := p.sum_finsupport (mem_univ y)
  have hn : (p.finsupport y).Nonempty := by
    by_contra! h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hs
  obtain ⟨i, hi, h⟩ := hit _ _ hp hn t t.property.1 (hs.symm ▸ t.property.2)
  exact ⟨i, hp i hi, h⟩
end Schedules
