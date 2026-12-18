import Schedules.MotionChart

/-!
The transverse and longitudinal motions pull back the two closed chart
covers and use their common refinement. This gives continuity for any
parameter space mapping continuously to the space of cubes.
-/
noncomputable section
namespace Schedules.Upper.Motion
open Set

variable {n : ℕ}

private theorem mix_cover {X : Type} [TopologicalSpace X] {F : X → Maps n}
    (k : Fin n) (hf : Continuous F)
    {S T : Maps n → Binary n} (hs : HasCharts S) (ht : HasCharts T)
    {a b t : X → unitInterval} (ha : Continuous a) (hb : Continuous b) (hu : Continuous t) :
    ∃ (ι : Type) (A : ι → Set X), LocallyFinite A ∧ (∀ i, IsClosed (A i)) ∧
      (∀ x, ∃ i, x ∈ A i) ∧ ∀ i, ∃ (D : Shape n Bool) (R : A i → Chart D),
        Continuous R ∧ ∀ x, q ⟨D, R x⟩ =
          mix k (a x.val) (b x.val) (t x.val) (S (F x.val)) (T (F x.val)) := by
  obtain ⟨ι, A, hA, hcA, hvA, hR⟩ := hs
  obtain ⟨κ, B, hB, hcB, hvB, hW⟩ := ht
  let C := fun p : ι × κ => F ⁻¹' (A p.1 ∩ B p.2)
  refine ⟨ι × κ, C, (locallyFinite_inter hA hB).preimage_continuous hf,
    fun p => ((hcA p.1).inter (hcB p.2)).preimage hf, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hvA (F x)
    obtain ⟨j, hj⟩ := hvB (F x)
    exact ⟨(i,j), hi, hj⟩
  intro p
  obtain ⟨D, R, hr, hq⟩ := hR p.1
  obtain ⟨E, W, hw, hq'⟩ := hW p.2
  let u : C p → A p.1 := fun x => ⟨F x.val, x.property.1⟩
  let v : C p → B p.2 := fun x => ⟨F x.val, x.property.2⟩
  have hcu : Continuous u := (hf.comp continuous_subtype_val).subtype_mk _
  have hcv : Continuous v := (hf.comp continuous_subtype_val).subtype_mk _
  refine ⟨shape k D E, fun x => chart k (a x.val) (b x.val) (t x.val) (R (u x)) (W (v x)),
    continuous_chart k (ha.comp continuous_subtype_val) (hb.comp continuous_subtype_val)
      (hu.comp continuous_subtype_val) (hr.comp hcu) (hw.comp hcv), ?_⟩
  intro x
  rw [chart_mix, hq, hq']

theorem hasCharts_mix (k : Fin n) {S T : Maps n → Binary n} (hs : HasCharts S) (ht : HasCharts T)
    {a b t : Maps n → unitInterval} (ha : Continuous a) (hb : Continuous b) (hu : Continuous t) :
    HasCharts (fun f => mix k (a f) (b f) (t f) (S f) (T f)) :=
  mix_cover k continuous_id hs ht ha hb hu

theorem continuous_mix (k : Fin n) {S T : Maps n → Binary n} (hs : HasCharts S) (ht : HasCharts T)
    {a b t : Maps n × unitInterval → unitInterval}
    (ha : Continuous a) (hb : Continuous b) (hu : Continuous t) :
    Continuous (fun z => mix k (a z) (b z) (t z) (S z.1) (T z.1)) := by
  obtain ⟨ι, A, hA, hcA, hvA, hR⟩ := mix_cover k continuous_fst hs ht ha hb hu
  apply hA.continuous (iUnion_eq_univ_iff.mpr hvA) hcA
  intro i
  obtain ⟨D, R, hr, hq⟩ := hR i
  apply continuousOn_iff_continuous_restrict.mpr
  have hc : Continuous (fun x => q ⟨D, R x⟩) := continuous_q.comp (continuous_sigmaMk.comp hr)
  rw [funext hq] at hc
  exact hc

end Schedules.Upper.Motion
