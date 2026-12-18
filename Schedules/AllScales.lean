import Schedules.Lower

/-!
A single continuous fitting choice cannot be optimal simultaneously at
all Lipschitz scales. In fact, just below every positive integer it
already has to pay the full lower bound at that integer.
-/
noncomputable section
namespace Schedules.Upper
open Set Filter Topology
open scoped NNReal

variable {n : ℕ} {D : Shape n Bool}

/-- The surviving, noninitial intervals on one axis. -/
def cutSlots (r : Chart D) (i : Fin n) : Set (D.I i) :=
  {j | 0 < (r.val i j).1 ∧ (r.val i j).1 < (r.val i j).2}

theorem cuts_image (r : Chart D) (i : Fin n) :
    cuts (q ⟨D,r⟩) i = (fun j => (r.val i j).1) '' cutSlots r i := by
  ext x
  constructor
  · rintro ⟨hx, b, s, ⟨j, hj, he⟩, hbx⟩
    cases he
    exact ⟨j i, ⟨hbx.symm ▸ hx, hj i⟩, hbx⟩
  · rintro ⟨a, ⟨ha, ha'⟩, rfl⟩
    choose j hj _ using fun k => (r.property k).2.2 0
    let j' := Function.update j i a
    have hp : Schedules.Positive (box ⟨D, r⟩ j') := by
      intro k
      change (r.val k (j' k)).1 < (r.val k (j' k)).2
      by_cases h : k = i
      · subst k
        simpa [j'] using ha'
      · simpa [j', Function.update_of_ne h] using hj k
    exact ⟨ha, box ⟨D,r⟩ j', D.label j', ⟨j', hp, rfl⟩, by simp [box, j']⟩

theorem cuts_card (r : Chart D) (i : Fin n) :
    (cuts (q ⟨D,r⟩) i).ncard = (cutSlots r i).ncard := by
  rw [cuts_image]
  apply ncard_image_of_injOn
  intro a ha b hb he
  change (r.val i a).1 = (r.val i b).1 at he
  by_contra hab
  rcases (r.property i).2.1 a b hab with h | h
  · exact (ha.2.trans_le (h.trans he.ge)).false
  · exact (hb.2.trans_le (h.trans he.le)).false

/-- Each cut present at r persists near r, though its position may vary. -/
theorem chart_cost_eventually (r : Chart D) :
    ∀ᶠ w in 𝓝 r, cost (q ⟨D,r⟩) ≤ cost (q ⟨D,w⟩) := by
  have keep : ∀ᶠ w in 𝓝 r, ∀ i, ∀ j ∈ cutSlots r i, j ∈ cutSlots w i := by
    refine eventually_all.mpr fun i => (eventually_all_finite (toFinite _)).mpr ?_
    intro j hj
    have hc : Continuous (fun w : Chart D => w.val i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    exact (continuousAt_const.eventually_lt hc.fst.continuousAt hj.1).and
      (hc.fst.continuousAt.eventually_lt hc.snd.continuousAt hj.2)
  filter_upwards [keep] with w hw
  apply Finset.sum_le_sum
  intro i _
  rw [cuts_card, cuts_card]
  exact ncard_le_ncard (fun j => hw i j)

/-- Closed in the full quotient topology, without any lifting hypothesis. -/
theorem isClosed_cost_le (d : ℕ) : IsClosed {u : Binary n | cost u ≤ d} := by
  apply (isQuotientMap_quotient_mk' (s := deletion n Bool)).isClosed_preimage.mp
  apply isClosed_sigma_iff.mpr
  intro D
  apply isClosed_iff_frequently.mpr
  intro r h
  obtain ⟨w, hw, hr⟩ := (h.and_eventually (chart_cost_eventually r)).exists
  exact hr.trans hw

/-- Multiply only the target value by t, leaving the physical cube fixed. -/
def scale (f : Maps n) (t : unitInterval) : Maps n :=
  ⟨fun x => t * f x, continuous_induced_rng.mpr
    (continuous_const.mul (continuous_subtype_val.comp f.continuous))⟩

theorem continuous_scale (f : Maps n) : Continuous (scale f) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_induced_rng.mpr
    (continuous_fst.subtype_val.mul (f.continuous.comp continuous_snd).subtype_val))

theorem scale_one (f : Maps n) : scale f 1 = f :=
  ContinuousMap.ext fun _ => one_mul _

def amplitude (t : unitInterval) : ℝ≥0 := ⟨t.val,t.property.1⟩

theorem scale_lipschitz {L : ℝ≥0} {f : Maps n} (hf : LipschitzWith L f) (t : unitInterval) :
    LipschitzWith (amplitude t * L) (scale f t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hh := hf.dist_le_mul x y
  rw [Subtype.dist_eq, Real.dist_eq] at hh
  rw [Subtype.dist_eq, Real.dist_eq, NNReal.coe_mul]
  change |(t : ℝ) * (f x : ℝ) - (t : ℝ) * (f y : ℝ)| ≤ (t : ℝ) * (L : ℝ) * dist x y
  rw [← mul_sub, abs_mul, abs_of_nonneg t.property.1, mul_assoc]
  exact mul_le_mul_of_nonneg_left hh t.property.1

theorem scale_cost_near {h : Maps n → Binary n} (hc : Continuous h)
    (f : Maps n) {a : unitInterval} (ha : a < 1) :
    ∃ t ∈ Ioo a 1, cost (h f) ≤ cost (h (scale f t)) := by
  by_contra! hlt
  obtain ⟨s, hs⟩ := exists_between ha
  have hp : 0 < cost (h f) := Nat.zero_lt_of_lt (hlt s hs)
  have hclosed := (isClosed_cost_le (n := n) (cost (h f) - 1)).preimage
    (hc.comp (continuous_scale f))
  have hsub : closure (Ioo a 1) ⊆ (h ∘ scale f) ⁻¹' {u | cost u ≤ cost (h f) - 1} := by
    apply hclosed.closure_subset_iff.mpr
    intro t ht
    change cost (h (scale f t)) ≤ cost (h f) - 1
    have := hlt t ht
    omega
  rw [closure_Ioo ha.ne] at hsub
  have he : cost (h (scale f 1)) ≤ cost (h f) - 1 := hsub (right_mem_Icc.mpr ha.le)
  rw [scale_one] at he
  omega

/-- Arbitrarily close to m from the left, the same selector must
already spend at least (m+1)^n cuts. -/
theorem costly_below [NeZero n] {h : Maps n → Binary n} (hc : Continuous h)
    (hf : ∀ f : Maps n, Fits binaryCover f (h f))
    {m : ℕ} {a : ℝ≥0} (ha : a < m) :
    ∃ L : ℝ≥0, a < L ∧ L < m ∧ ∃ f : Maps n, LipschitzWith L f ∧ (m+1)^n ≤ cost (h f) := by
  obtain ⟨f, hl, hb⟩ := Lower.lower_bound (m : ℝ≥0) h hc hf
  rw [meshCount, NNReal.coe_natCast, Nat.floor_natCast] at hb
  have hra : (a : ℝ) < (m : ℝ) := by exact_mod_cast ha
  have hm := a.coe_nonneg.trans_lt hra
  have ht := (div_lt_one hm).mpr hra
  let s : unitInterval := ⟨(a : ℝ) / m, div_nonneg a.coe_nonneg hm.le, ht.le⟩
  obtain ⟨t, hst, hcost⟩ := scale_cost_near hc f (show s < 1 from ht)
  refine ⟨amplitude t * m, ?_, ?_, scale f t, scale_lipschitz hl t, hb.trans hcost⟩
  · rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_natCast]
    exact (div_lt_iff₀ hm).mp hst.1
  · rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_natCast]
    exact mul_lt_of_lt_one_left hm hst.2

/-- There is no common optimum for all Lipschitz constants. -/
theorem no_common_optimum [NeZero n] {h : Maps n → Binary n} (hc : Continuous h)
    (hf : ∀ f : Maps n, Fits binaryCover f (h f)) :
    ¬ ∀ (L : ℝ≥0) (f : Maps n), LipschitzWith L f → cost (h f) ≤ meshCount L ^ n := by
  intro ho
  obtain ⟨L, _, hl, f, hLf, hcost⟩ :=
    costly_below hc hf (m := 1) (a := 0) (by norm_num)
  have hfloor : ⌊(L : ℝ)⌋₊ < 1 := (Nat.floor_lt L.coe_nonneg).mpr (by exact_mod_cast hl)
  have hn : meshCount L < 1 + 1 := Nat.succ_lt_succ hfloor
  exact (Nat.pow_lt_pow_left hn (NeZero.ne n)).not_ge (hcost.trans (ho L f hLf))

end Schedules.Upper
