import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Choose

/-!
# Trimming a pod

An arm is parametrized on the closed unit interval. The parameter of its
first contact with the circle exists even when the arm returns infinitely
often. Rescaling the initial segment gives another simple arc.
-/

open Set

namespace MoorePods

/-- A finite family of simple arcs with a common initial point and no other intersections. -/
structure Pod (m : ℕ) where
  hub : ℂ
  arm : Fin m → ℝ → ℂ
  cont : ∀ j, ContinuousOn (arm j) (Icc 0 1)
  inj : ∀ j, InjOn (arm j) (Icc 0 1)
  start : ∀ j, arm j 0 = hub
  meet : ∀ {i j}, i ≠ j → ∀ {s t}, s ∈ Icc 0 1 → t ∈ Icc 0 1 →
    arm i s = arm j t → arm i s = hub

namespace Pod

variable {m : ℕ} (T : Pod m) {z : ℂ} {r : ℝ}

def carrier : Set ℂ := ⋃ j, T.arm j '' Icc 0 1

theorem compact : IsCompact T.carrier :=
  isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn (T.cont j)

theorem connected (o : Fin m) : IsConnected T.carrier := by
  have common (j) : T.hub ∈ T.arm j '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, T.start j⟩
  exact ⟨⟨T.hub, mem_iUnion.mpr ⟨o, common o⟩⟩,
    isPreconnected_iUnion ⟨T.hub, mem_iInter.mpr common⟩
      (fun j => isPreconnected_Icc.image _ (T.cont j))⟩

theorem tip_ne_hub (j : Fin m) : T.arm j 1 ≠ T.hub := by
  intro h
  exact one_ne_zero (T.inj j ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    (h.trans (T.start j).symm))

theorem tips_ne {i j : Fin m} (h : i ≠ j) : T.arm i 1 ≠ T.arm j 1 :=
  fun e => T.tip_ne_hub i (T.meet h ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ e)

def Straddles (z : ℂ) (r : ℝ) : Prop :=
  dist T.hub z < r ∧ ∀ j, r < dist (T.arm j 1) z

def Spans (z : ℂ) (r : ℝ) : Prop :=
  ∀ j, dist (T.arm j 1) z = r ∧ ∀ t ∈ Ico (0 : ℝ) 1, dist (T.arm j t) z < r

theorem subset_closedBall (h : T.Spans z r) : T.carrier ⊆ Metric.closedBall z r := by
  intro x hx
  obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hx
  apply Metric.mem_closedBall.mpr
  rcases ht.2.eq_or_lt with rfl | lt
  · exact (h j).1.le
  · exact ((h j).2 t ⟨ht.1, lt⟩).le

/-- The first time an arm touches the circle. -/
theorem first_contact (h : T.Straddles z r) (j : Fin m) :
    ∃ a ∈ Ioc (0 : ℝ) 1, dist (T.arm j a) z = r ∧
      ∀ t ∈ Ico (0 : ℝ) a, dist (T.arm j t) z < r := by
  let f (t : ℝ) := dist (T.arm j t) z
  have hf : ContinuousOn f (Icc 0 1) :=
    (continuous_id.dist (continuous_const (y := z))).comp_continuousOn (T.cont j)
  have h₀ : f 0 < r := by simpa only [f, T.start] using h.1
  let S := Icc (0 : ℝ) 1 ∩ f ⁻¹' {r}
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨u, hu, eu⟩ := intermediate_value_Icc zero_le_one hf ⟨h₀.le, (h.2 j).le⟩
  obtain ⟨a, ha, least⟩ := compact.exists_isLeast ⟨u, hu, eu⟩
  have ea : f a = r := ha.2
  have pos : 0 < a := ha.1.1.lt_of_ne (fun e => h₀.ne (e.symm ▸ ea))
  refine ⟨a, ⟨pos, ha.1.2⟩, ea, ?_⟩
  intro t ht
  by_contra! hrt
  have sub := Icc_subset_Icc_right (a := (0 : ℝ)) (ht.2.le.trans ha.1.2)
  obtain ⟨s, hs, es⟩ := intermediate_value_Icc ht.1 (hf.mono sub) ⟨h₀.le, hrt⟩
  exact (least ⟨sub hs, es⟩).not_gt (hs.2.trans_lt ht.2)

/-- Cut each arm at its first contact and reparametrize it on the unit interval. -/
theorem trim (h : T.Straddles z r) : ∃ U : Pod m, U.carrier ⊆ T.carrier ∧ U.Spans z r := by
  choose a bounds hit inside using T.first_contact h
  have maps (j) : MapsTo (fun t => a j * t) (Icc 0 1) (Icc 0 1) :=
    fun _ ht => ⟨mul_nonneg (bounds j).1.le ht.1,
      (mul_le_of_le_one_right (bounds j).1.le ht.2).trans (bounds j).2⟩
  let U : Pod m :=
    { hub := T.hub
      arm := fun j t => T.arm j (a j * t)
      cont := fun j => (T.cont j).comp (continuousOn_const.mul continuousOn_id) (maps j)
      inj := fun j => (T.inj j).comp (mul_right_injective₀ (bounds j).1.ne').injOn (maps j)
      start := fun j => by rw [mul_zero, T.start]
      meet := fun {i j} hij {_ _} hs ht he => T.meet hij (maps i hs) (maps j ht) he }
  refine ⟨U, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨j, a j * t, maps j ht, rfl⟩
  · intro j
    refine ⟨by simpa only [U, mul_one] using hit j, ?_⟩
    intro t ht
    exact inside j (a j * t)
      ⟨mul_nonneg (bounds j).1.le ht.1, mul_lt_of_lt_one_right (bounds j).1 ht.2⟩

end Pod
end MoorePods
