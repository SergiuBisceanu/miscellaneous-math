import Schedules.Space

/-! The lengths of a named axis are barycentric coordinates, even before deletion. -/
namespace Schedules
open MeasureTheory Set
open scoped Function

/-- Two closed slots can share an endpoint, which contributes no length. -/
theorem Axis.total {J : Type} [Fintype J] {e : J → ℝ × ℝ} (h : Axis e) :
    (∑ j, ((e j).2 - (e j).1)) = 1 := by
  let B (j : J) := Icc (e j).1 (e j).2
  have hd : Set.Pairwise (↑(Finset.univ : Finset J)) (AEDisjoint volume on B) := by
    intro i _ j _ hij
    change volume (B i ∩ B j) = 0
    rcases h.2.1 i j hij with hle | hle
    · refine measure_mono_null ?_ (measure_singleton (μ := volume) (e i).2)
      exact fun _ hx => mem_singleton_iff.mpr (le_antisymm hx.1.2 (hle.trans hx.2.1))
    · refine measure_mono_null ?_ (measure_singleton (μ := volume) (e j).2)
      exact fun _ hx => mem_singleton_iff.mpr (le_antisymm hx.2.2 (hle.trans hx.1.1))
  have hu : (⋃ j ∈ (Finset.univ : Finset J), B j) = Icc (0 : ℝ) 1 := by
    ext x
    simp only [mem_iUnion, Finset.mem_univ, exists_prop, true_and]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨(h.1 j).1.trans hj.1, hj.2.trans (h.1 j).2.2⟩
    · intro hx
      obtain ⟨j,_,hj⟩ := h.2.2 ⟨x,hx⟩
      exact ⟨j,hj⟩
  have hm := measureReal_biUnion_finset₀ hd
    (fun _ _ => measurableSet_Icc.nullMeasurableSet)
    (fun _ _ => isCompact_Icc.measure_lt_top.ne)
  rw [hu, Real.volume_real_Icc_of_le zero_le_one, sub_zero] at hm
  exact (Finset.sum_congr rfl fun j _ =>
    (Real.volume_real_Icc_of_le (h.1 j).2.1).symm).trans hm.symm

/-- In a fixed order, summing the earlier lengths recovers each left endpoint.
A collapsed interval gives the same partial sum on both sides. -/
theorem Axis.prefix {J : Type} [Fintype J] [LinearOrder J] {e : J → ℝ × ℝ}
    (h : Axis e) (ho : ∀ j k : J, j < k → (e j).2 ≤ (e k).1) (j : J) :
    (∑ k : J with k < j, ((e k).2 - (e k).1)) = (e j).1 := by
  have bound (s : Finset J) (a b : ℝ) (hab : a ≤ b)
      (hs : ∀ k ∈ s, a ≤ (e k).1 ∧ (e k).2 ≤ b) :
      (∑ k ∈ s, ((e k).2 - (e k).1)) ≤ b - a := by
    induction s using Finset.induction_on_max generalizing b with
    | h0 => simpa using sub_nonneg.mpr hab
    | step k s hlt ih =>
      rw [Finset.sum_insert (fun hk => (hlt k hk).false)]
      obtain ⟨hl,hr⟩ := hs k (Finset.mem_insert_self _ _)
      have hi := ih (e k).1 hl fun i hi =>
        ⟨(hs i (Finset.mem_insert_of_mem hi)).1, ho i k (hlt i hi)⟩
      linarith
  have hp := bound (Finset.univ.filter (fun k => k < j)) 0 (e j).1 (h.1 j).1
    fun k hk => ⟨(h.1 k).1, ho k j (Finset.mem_filter.mp hk).2⟩
  have hs := bound (Finset.univ.filter (fun k => ¬ k < j)) (e j).1 1
    ((h.1 j).2.1.trans (h.1 j).2.2) (by
      intro k hk
      refine ⟨?_, (h.1 k).2.2⟩
      rcases (not_lt.mp (Finset.mem_filter.mp hk).2).eq_or_lt with he | hl
      · rw [he]
      · exact (h.1 j).2.1.trans (ho j k hl))
  have ht := h.total
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun k => k < j)] at ht
  linarith

end Schedules
