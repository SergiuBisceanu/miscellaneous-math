import Schedules.Space

/-! Affine restriction to a closed box (§3). All boxes in the array are retained,
including those for which one or more endpoints coincide. -/
noncomputable section
namespace Schedules.Chart
open Set

variable {n : ℕ} {A X : Type} [TopologicalSpace X] {S : Shape n A}
  {Y : Type*} [TopologicalSpace Y]

private lemma interpolate {a b : ℝ} (h : a ≤ b) (t : unitInterval) :
    a + (b - a) * (t : ℝ) ∈ Icc a b := by
  have hn := sub_nonneg.mpr h
  exact ⟨le_add_of_nonneg_right (mul_nonneg hn t.property.1),
    (add_le_add_left (mul_le_of_le_one_right hn t.property.2) a).trans_eq (by simp)⟩

/-- The affine parametrisation of a box in the chart. -/
def point (r : Chart S) (j : ∀ i, S.I i) (t : Cube n) : Cube n := fun i =>
  ⟨(r.val i (j i)).1 + ((r.val i (j i)).2 - (r.val i (j i)).1) * (t i : ℝ), by
    obtain ⟨h0, h, h1⟩ := (r.property i).1 (j i)
    exact Icc_subset_Icc h0 h1 (interpolate h (t i))⟩

theorem point_inside (r : Chart S) (j : ∀ i, S.I i) (t : Cube n) :
    Inside (box ⟨S, r⟩ j) (point r j t) :=
  fun i => interpolate ((r.property i).1 (j i)).2.1 (t i)

/-- The whole closed box is attained. The interval argument also applies when
its endpoints agree. -/
theorem mem_range_point_iff (r : Chart S) (j : ∀ i, S.I i) (x : Cube n) :
    x ∈ range (point r j) ↔ Inside (box ⟨S, r⟩ j) x := by
  constructor
  · rintro ⟨t, rfl⟩
    exact point_inside r j t
  intro hx
  have param (a b z : ℝ) (hz : z ∈ Icc a b) :
      ∃ t : unitInterval, a + (b - a) * (t : ℝ) = z := by
    have hc : Continuous (fun t : ℝ => a + (b - a) * t) :=
      continuous_const.add (continuous_const.mul continuous_id)
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hc.continuousOn
      (show z ∈ Icc (a + (b - a) * 0) (a + (b - a) * 1) by simpa using hz)
    exact ⟨⟨t, ht⟩, he⟩
  choose t ht using fun i => param _ _ _ (hx i)
  exact ⟨t, funext fun i => Subtype.ext (ht i)⟩

theorem continuous_point {r : Y → Chart S} {t : Y → Cube n}
    (hr : Continuous r) (ht : Continuous t) (j : ∀ i, S.I i) :
    Continuous (fun y => point (r y) j (t y)) := by
  apply continuous_pi
  intro i
  have he := (continuous_apply (j i)).comp ((continuous_apply i).comp hr.subtype_val)
  exact (he.fst.add ((he.snd.sub he.fst).mul
    ((continuous_apply i).comp ht).subtype_val)).subtype_mk _

/-- The singular cube obtained by restriction to the box indexed by `j`. -/
def subcube (r : Chart S) (j : ∀ i, S.I i) (f : C(Cube n, X)) : C(Cube n, X) :=
  ⟨fun t => f (point r j t), f.continuous.comp (continuous_point continuous_const continuous_id j)⟩

theorem continuous_subcube {r : Y → Chart S} {F : Y → C(Cube n, X)}
    (hr : Continuous r) (hf : Continuous F) (j : ∀ i, S.I i) :
    Continuous (fun y => subcube (r y) j (F y)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (hf.comp continuous_fst).eval (continuous_point (hr.comp continuous_fst) continuous_snd j)

theorem rawFits_iff {U : A → Set X} {r : Chart S} {f : C(Cube n, X)} :
    RawFits U f ⟨S, r⟩ ↔ ∀ (j : ∀ i, S.I i) t, subcube r j f t ∈ U (S.label j) := by
  constructor
  · exact fun h j t => h j _ (point_inside r j t)
  intro h j x hx
  obtain ⟨t, rfl⟩ := (mem_range_point_iff r j x).mpr hx
  exact h j t

/-- On a fitting array each subcube takes values in the indicated member of the cover. -/
def subcubeIn {U : A → Set X} {r : Chart S} {f : C(Cube n, X)}
    (h : RawFits U f ⟨S, r⟩) (j : ∀ i, S.I i) : C(Cube n, ↥(U (S.label j))) :=
  ⟨fun t => ⟨subcube r j f t, rawFits_iff.mp h j t⟩, (subcube r j f).continuous.subtype_mk _⟩

theorem continuous_subcubeIn {U : A → Set X} {r : Y → Chart S} {F : Y → C(Cube n, X)}
    (hr : Continuous r) (hf : Continuous F)
    (h : ∀ y, RawFits U (F y) ⟨S, r y⟩) (j : ∀ i, S.I i) :
    Continuous (fun y => subcubeIn (h y) j) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (((continuous_subcube hr hf j).comp continuous_fst).eval continuous_snd).subtype_mk _

/-- The subcubes on the surviving boxes determine the original cube. -/
theorem ext_subcube {r : Chart S} {f g : C(Cube n, X)}
    (h : ∀ j, Positive (box ⟨S, r⟩ j) → subcube r j f = subcube r j g) : f = g := by
  ext x
  choose j hj using fun i => (r.property i).2.2 (x i)
  obtain ⟨t, rfl⟩ := (mem_range_point_iff r j x).mpr (fun i => (hj i).2)
  exact DFunLike.congr_fun (h j (fun i => (hj i).1)) t

end Schedules.Chart
