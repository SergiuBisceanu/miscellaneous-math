import Schedules.RouteBase

noncomputable section
namespace Schedules.Upper
open Set Topology
open scoped unitInterval

/-! ## Moving cuts

Sort all candidate walls (including both outer walls) independently on
each axis. The ordered values are continuous even where the order changes.
We close up each of the finitely many possible label patterns. Labels on
a surviving box are forced by evaluation at an interior point.
-/

namespace Moving

variable {k n : ℕ} {ι : Type}

def ordered (f : Fin k → I) := f ∘ Tuple.sort f

theorem ordered_mono (f : Fin k → I) : Monotone (ordered f) :=
  Tuple.monotone_sort f

theorem ordered_continuous : Continuous (@ordered k) := by
  let piece (p : Equiv.Perm (Fin k)) := {f : Fin k → I | Monotone (f ∘ p)}
  refine (locallyFinite_of_finite piece).continuous ?_ ?_ ?_
  · exact iUnion_eq_univ_iff.mpr fun f => ⟨Tuple.sort f, Tuple.monotone_sort f⟩
  · intro p
    have he : piece p = ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {f : Fin k → I | f (p i) ≤ f (p j)} := by
      ext f
      simp only [piece, mem_setOf_eq, mem_iInter, Monotone, Function.comp_apply]
    rw [he]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le (continuous_apply _) (continuous_apply _)
  · intro p
    have h : Continuous (fun f : Fin k → I => f ∘ p) :=
      continuous_pi fun i => continuous_apply (p i)
    exact h.continuousOn.congr fun _ hf => (Tuple.comp_sort_eq_comp_iff_monotone.mpr hf).symm

theorem ordered_range (f : Fin k → I) : range (ordered f) = range f :=
  (Tuple.sort f).surjective.range_comp f

private theorem first_cross (P : Fin (k + 1) → Prop)
    (h0 : ¬ P 0) (h1 : P (Fin.last k)) : ∃ j : Fin k, ¬ P j.castSucc ∧ P j.succ := by
  classical
  let s := Finset.univ.filter P
  have hn : s.Nonempty := ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
  have hp := (Finset.mem_filter.mp (s.min'_mem hn)).2
  have hz : s.min' hn ≠ 0 := fun h => h0 (h ▸ hp)
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hz
  refine ⟨j, fun h => ?_, hj.symm ▸ hp⟩
  have hle : s.min' hn ≤ j.castSucc :=
    s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  exact (Fin.castSucc_lt_succ j).not_ge (hj.trans_le hle)

theorem covered (f : Fin (k + 1) → I) (h0 : f 0 = 0) (h1 : f (Fin.last k) = 1)
    (t : I) : ∃ j : Fin k, f j.castSucc < f j.succ ∧ t ∈ Icc (f j.castSucc) (f j.succ) := by
  rcases lt_or_eq_of_le (show t ≤ 1 from t.property.2) with ht | ht
  · obtain ⟨j, hj, hj'⟩ := first_cross (fun j => t < f j)
      (by dsimp only; rw [h0]; exact not_lt.mpr t.property.1) (by dsimp only; rwa [h1])
    exact ⟨j, lt_of_le_of_lt (not_lt.mp hj) hj', not_lt.mp hj, hj'.le⟩
  · subst t
    obtain ⟨j, hj, hj'⟩ := first_cross (fun j => 1 ≤ f j)
      (by dsimp only; rw [h0]; exact not_le.mpr zero_lt_one) (by dsimp only; rw [h1])
    exact ⟨j, lt_of_lt_of_le (not_le.mp hj) hj', (not_le.mp hj).le, hj'⟩

theorem axis (f : Fin (k + 1) → I) (hf : Monotone f) (h0 : f 0 = 0)
    (h1 : f (Fin.last k) = 1) :
    Axis (fun j : Fin k => ((f j.castSucc : ℝ), (f j.succ : ℝ))) := by
  refine ⟨fun j => ⟨(f _).property.1, hf (Fin.castSucc_lt_succ j).le, (f _).property.2⟩, ?_, ?_⟩
  · intro j l h
    rcases lt_or_gt_of_ne h with h | h
    · exact Or.inl (hf (show j.succ ≤ l.castSucc from h))
    · exact Or.inr (hf (show l.succ ≤ j.castSucc from h))
  · intro t
    obtain ⟨j, hj, hx⟩ := covered f h0 h1 t
    exact ⟨j, hj, hx⟩

variable (T : Finset (Test n ι))

/-- Include a dummy zero on each unrelated axis so the number of slots
is independent of the axis. Repeated walls simply give zero lengths. -/
def unsorted (i : Fin n) (z : DataCube ι) : Fin (T.card + 2) → I :=
  Fin.cons (α := fun _ => I) 0 (Fin.cons (α := fun _ => I) 1 fun j =>
    let a := (T.equivFin.symm j).val
    if a.1 = i then a.2 z else 0)

def walls (i : Fin n) (z : DataCube ι) := ordered (unsorted T i z)

theorem walls_mono (i : Fin n) (z : DataCube ι) : Monotone (walls T i z) :=
  ordered_mono _

theorem walls_cont (i : Fin n) (j : Fin (T.card + 2)) :
    Continuous (fun z => walls T i z j) := by
  refine (continuous_apply j).comp (ordered_continuous.comp ?_)
  apply continuous_pi
  intro l
  refine Fin.cases ?_ (fun u => ?_) l
  · simp [unsorted, continuous_const]
  refine Fin.cases ?_ (fun v => ?_) u
  · simp [unsorted, continuous_const]
  simp only [unsorted, Fin.cons_succ]
  split
  · exact ContinuousMap.continuous _
  · exact continuous_const

theorem walls_zero (i : Fin n) (z : DataCube ι) : walls T i z 0 = 0 := by
  have hr : (0 : I) ∈ range (walls T i z) := by
    rw [walls, ordered_range]
    exact ⟨0, by simp [unsorted]⟩
  obtain ⟨j, hj⟩ := hr
  exact le_antisymm ((walls_mono T i z (Fin.zero_le j)).trans_eq hj) (walls T i z 0).property.1

theorem walls_one (i : Fin n) (z : DataCube ι) :
    walls T i z (Fin.last (T.card + 1)) = 1 := by
  have hr : (1 : I) ∈ range (walls T i z) := by
    rw [walls, ordered_range]
    exact ⟨Fin.succ 0, by simp [unsorted]⟩
  obtain ⟨j, hj⟩ := hr
  exact le_antisymm (walls T i z _).property.2 (hj.symm.trans_le (walls_mono T i z (Fin.le_last j)))

theorem test_wall {a : Test n ι} (ha : a ∈ T) (z : DataCube ι) :
    a.2 z ∈ range (walls T a.1 z) := by
  rw [walls, ordered_range]
  exact ⟨(T.equivFin ⟨a, ha⟩).succ.succ, by simp [unsorted]⟩

theorem wall_test (i : Fin n) (z : DataCube ι) (j : Fin (T.card + 2))
    (h0 : 0 < walls T i z j) (h1 : walls T i z j < 1) :
    ∃ a ∈ ActiveTests T z, a.1 = i ∧ a.2 z = walls T i z j := by
  generalize hw : walls T i z j = x at *
  have hr : x ∈ range (unsorted T i z) := by
    rw [← ordered_range]
    exact ⟨j, hw⟩
  obtain ⟨l, hl⟩ := hr
  revert hl
  refine Fin.cases ?_ (fun u => ?_) l
  · simp [unsorted, h0.ne]
  refine Fin.cases ?_ (fun v => ?_) u
  · simp [unsorted, h1.ne']
  simp only [unsorted, Fin.cons_succ]
  let a := T.equivFin.symm v
  by_cases ha : a.val.1 = i
  · rw [if_pos ha]
    intro hx
    exact ⟨a.val, ⟨a.property, hx.symm ▸ h0, hx.symm ▸ h1⟩, ha, hx⟩
  · rw [if_neg ha]
    exact fun hx => (h0.ne hx).elim

abbrev Slots := Fin n → Fin (T.card + 1)

def shape (L : Slots T → Bool) : Shape n Bool :=
  ⟨fun _ => Fin (T.card + 1), fun _ => inferInstance, L⟩

def chart (L : Slots T → Bool) (z : DataCube ι) : Chart (shape T L) :=
  ⟨fun i j => ((walls T i z j.castSucc : ℝ), (walls T i z j.succ : ℝ)),
    fun i => axis _ (walls_mono T i z) (walls_zero T i z) (walls_one T i z)⟩

theorem chart_continuous (L : Slots T → Bool) : Continuous (chart T L) := by
  unfold chart
  apply Continuous.subtype_mk
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (walls_cont T i (Fin.castSucc j)).subtype_val.prodMk
    (walls_cont T i (Fin.succ j)).subtype_val

def raw (L : Slots T → Bool) (z : DataCube ι) : Raw n Bool :=
  ⟨shape T L, chart T L z⟩

def through (z : DataCube ι) (j : Slots T) (x : Cube n) : Prop :=
  ∀ i, walls T i z (j i).castSucc < x i ∧ x i < walls T i z (j i).succ

def center (z : DataCube ι) (j : Slots T) : Cube n :=
  fun i =>
    let a := walls T i z (j i).castSucc
    let b := walls T i z (j i).succ
    ⟨((a : ℝ) + (b : ℝ)) / 2, by
      constructor <;> linarith [a.property.1, a.property.2, b.property.1, b.property.2]⟩

theorem center_continuous (j : Slots T) : Continuous (fun z => center T z j) := by
  apply continuous_pi
  intro i
  exact (((walls_cont T i (j i).castSucc).subtype_val.add
      (walls_cont T i (j i).succ).subtype_val).div_const 2).subtype_mk _

theorem center_in {z : DataCube ι} {L : Slots T → Bool}
    {j : Slots T} (hp : Schedules.Positive (box (raw T L z) j)) :
    through T z j (center T z j) := by
  intro i
  have h : (walls T i z (j i).castSucc : ℝ) < walls T i z (j i).succ := hp i
  exact ⟨left_lt_add_div_two.mpr h, add_div_two_lt_right.mpr h⟩

theorem side_or {z : DataCube ι} {j : Slots T} {a : Test n ι} (ha : a ∈ T) :
    a.2 z ≤ walls T a.1 z (j a.1).castSucc ∨ walls T a.1 z (j a.1).succ ≤ a.2 z := by
  obtain ⟨l, hl⟩ := test_wall T ha z
  rw [← hl]
  rcases lt_or_ge l (j a.1).succ with h | h
  · exact Or.inl (walls_mono T _ _ (Fin.le_castSucc_iff.mpr h))
  · exact Or.inr (walls_mono T _ _ h)

theorem avoid_of_through {z : DataCube ι} {j : Slots T} {x : Cube n}
    (hx : through T z j x) : Avoid T z x := by
  intro a ha
  rcases side_or T (j := j) (z := z) ha with h | h
  · exact (h.trans_lt (hx a.1).1).ne'
  · exact ((hx a.1).2.trans_le h).ne

theorem side_of_through {z : DataCube ι} {j : Slots T} {x y : Cube n}
    (hx : through T z j x) (hy : through T z j y) : Side T z x y := by
  intro a ha
  rcases side_or T (j := j) (z := z) ha with h | h
  · exact iff_of_false (h.trans_lt (hx a.1).1).not_gt (h.trans_lt (hy a.1).1).not_gt
  · exact iff_of_true ((hx a.1).2.trans_le h) ((hy a.1).2.trans_le h)

theorem through_of_corners (z : DataCube ι) (L : Slots T → Bool)
    (j : Slots T) (x : Cube n)
    (hx : ∀ i, (corners (box (raw T L z) j)).1 i < x i ∧
      x i < (corners (box (raw T L z) j)).2 i) : through T z j x := by
  intro i
  have h : (projIcc 0 1 zero_le_one (walls T i z (j i).castSucc) : I) < x i ∧
    x i < (projIcc 0 1 zero_le_one (walls T i z (j i).succ) : I) := hx i
  rw [projIcc_val, projIcc_val] at h
  exact h

/-- Each paid cut has an active test on that axis at the same coordinate. -/
theorem witness (z : DataCube ι) (L : Slots T → Bool) (i : Fin n)
    {t : ℝ} (ht : t ∈ cuts (q (raw T L z)) i) :
    ∃ a : ActiveTests T z, a.val.1 = i ∧ (a.val.2 z : ℝ) = t := by
  obtain ⟨ht, b, s, hb, rfl⟩ := ht
  change (b,s) ∈ boxes (raw T L z) at hb
  obtain ⟨j, hp, he⟩ := hb
  cases he
  let l : Slots T := j
  have hh : walls T i z (l i).castSucc < walls T i z (l i).succ := hp i
  obtain ⟨a, ha, hi, he⟩ := wall_test T i z (l i).castSucc ht
    (hh.trans_le (walls T i z (l i).succ).property.2)
  exact ⟨⟨a,ha⟩, hi, congrArg Subtype.val he⟩

theorem cost_le (z : DataCube ι) (L : Slots T → Bool) :
    cost (q (raw T L z)) ≤ (ActiveTests T z).ncard := by
  let u := q (raw T L z)
  let K := Σ i, cuts u i
  have hn : (ActiveTests T z).Finite :=
    T.finite_toSet.subset fun _ ha => ha.1
  letI : Finite (ActiveTests T z) := hn.to_subtype
  letI : ∀ i, Finite (cuts u i) := fun i => (cuts_finite u i).to_subtype
  have hw (x : K) : ∃ a : ActiveTests T z, (a.val.1, (a.val.2 z : ℝ)) = (x.1, x.2.val) := by
    obtain ⟨a, hi, he⟩ := witness T z L x.1 x.2.property
    exact ⟨a, Prod.ext hi he⟩
  choose f hf using hw
  have inj : Function.Injective f := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have H := (hf ⟨i,x⟩).symm.trans ((congrArg
      (fun a : ActiveTests T z => (a.val.1, (a.val.2 z : ℝ))) h).trans (hf ⟨j,y⟩))
    obtain ⟨rfl, hxy⟩ := Prod.mk.inj H
    exact congrArg (Sigma.mk i) (Subtype.ext hxy)
  have he : Nat.card K = cost u := Nat.card_sigma
  rw [show cost (q (raw T L z)) = Nat.card K from he.symm]
  exact Nat.card_le_card_of_injective f inj

variable (F : DataCube ι → Cube n → Bool)

def label (z : DataCube ι) (j : Slots T) := F z (center T z j)

def output (z : DataCube ι) := q (raw T (label T F z) z)

def piece (L : Slots T → Bool) := closure {z | label T F z = L}

theorem piece_cover (z : DataCube ι) : z ∈ piece T F (label T F z) := subset_closure rfl

theorem on_piece
    (hloc : ∀ z x, Avoid T z x → ∀ᶠ u in 𝓝 (z,x), F u.1 u.2 = F z x)
    {z : DataCube ι} {L : Slots T → Bool} (hz : z ∈ piece T F L)
    (j : Slots T) (hp : Schedules.Positive (box (raw T L z) j)) :
    L j = label T F z j := by
  have ha := avoid_of_through T (center_in T hp)
  have he : ∀ᶠ w in 𝓝 z, label T F w j = label T F z j :=
    (continuous_id.prodMk (center_continuous T j)).continuousAt.eventually (hloc _ _ ha)
  obtain ⟨w, hw, he'⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually he).exists
  exact (congrFun (show label T F w = L from hw) j).symm.trans he'

theorem equal_of_labels (z : DataCube ι) (L M : Slots T → Bool)
    (h : ∀ j : Slots T, Schedules.Positive (box (raw T L z) j) → L j = M j) :
    q (raw T L z) = q (raw T M z) := by
  apply Quotient.sound
  change boxes (raw T L z) = boxes (raw T M z)
  apply Subset.antisymm
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, hj, Prod.ext rfl (h j hj).symm⟩
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, hj, Prod.ext rfl (h j hj)⟩

theorem output_charts
    (hloc : ∀ z x, Avoid T z x → ∀ᶠ u in 𝓝 (z,x), F u.1 u.2 = F z x) :
    FiniteCharts (output T F) := by
  refine ⟨Slots T → Bool, inferInstance, piece T F, fun _ => isClosed_closure,
    fun z => ⟨_, piece_cover T F z⟩, ?_⟩
  intro L
  exact ⟨shape T L, chart T L ∘ Subtype.val, (chart_continuous T L).comp continuous_subtype_val,
    fun z => equal_of_labels T _ L _ (on_piece T F hloc z.property)⟩

theorem output_label
    (hside : ∀ z x y, Avoid T z x → Avoid T z y → Side T z x y → F z x = F z y)
    (z : DataCube ι) (b : Schedules.Box n) (s : Bool)
    (hb : (b,s) ∈ parts (output T F z)) (x : Cube n)
    (hx : ∀ i, (corners b).1 i < x i ∧ x i < (corners b).2 i) :
    Avoid T z x ∧ F z x = s := by
  change (b,s) ∈ boxes (raw T (label T F z) z) at hb
  obtain ⟨j, hp, he⟩ := hb
  cases he
  have h := through_of_corners T z _ j x hx
  have h' := center_in T hp
  have ha := avoid_of_through T h
  exact ⟨ha, hside _ _ _ ha (avoid_of_through T h') (side_of_through T h h')⟩

end Moving

/-- A finite family of moving thresholds gives a finite closed chart cover.
Tests contribute to the cost only when they lie strictly inside the cube. -/
theorem cut_grid {n : ℕ} {ι : Type} (T : Finset (Test n ι)) (F : DataCube ι → Cube n → Bool)
    (hside : ∀ z x y, Avoid T z x → Avoid T z y → Side T z x y → F z x = F z y)
    (hloc : ∀ z x, Avoid T z x → ∀ᶠ u in 𝓝 (z,x), F u.1 u.2 = F z x) :
    ∃ g : DataCube ι → Binary n, FiniteCharts g ∧
      (∀ z, cost (g z) ≤ (ActiveTests T z).ncard) ∧
      ∀ z b s, (b,s) ∈ parts (g z) → ∀ x : Cube n,
        (∀ i, (corners b).1 i < x i ∧ x i < (corners b).2 i) → Avoid T z x ∧ F z x = s :=
  ⟨Moving.output T F, Moving.output_charts T F hloc,
    fun z => Moving.cost_le T z (Moving.label T F z), Moving.output_label T F hside⟩

end Schedules.Upper
