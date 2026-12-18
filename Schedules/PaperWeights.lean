import Schedules.Weights

/-!
# The explicit grid weights of §3

A dyadic cell contributes the values of its own label on the *closed* cell.
At a shared face the minimum sees both labels. The inequality for retaining
a grid on a closed piece is weak, even though its weight there may vanish.
-/

noncomputable section
namespace Schedules.PaperWeights
open Set Function Topology Filter

variable {n : ℕ} {A X : Type} [TopologicalSpace X]

private def box {k : ℕ} (j : Fin n → Fin (2^k)) : Set (Cube n) :=
  {x | ∀ i, (x i : ℝ) ∈ cell k (j i)}

private theorem box_compact {k : ℕ} (j : Fin n → Fin (2^k)) : IsCompact (box j) := by
  rw [show box j = ⋂ i, (fun x : Cube n => (x i : ℝ)) ⁻¹' cell k (j i) by
    ext x
    simp [box]]
  exact (isClosed_iInter fun i =>
    isClosed_Icc.preimage (continuous_subtype_val.comp (continuous_apply i))).isCompact

private theorem box_nonempty {k : ℕ} (j : Fin n → Fin (2^k)) : (box j).Nonempty := by
  refine ⟨fun i => ⟨((j i).val : ℝ) / 2^k, by
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast (j i).isLt.le⟩, fun i => ?_⟩
  exact ⟨le_rfl, div_le_div_of_nonneg_right (by simp) (by positivity)⟩

variable (u : PartitionOfUnity A X univ)

private def values (g : Grid n A) (f : C(Cube n, X)) : Set ℝ :=
  ⋃ j, (fun x => u (g.2 j) (f x)) '' box j

private theorem values_compact (g : Grid n A) (f : C(Cube n, X)) :
    IsCompact (values u g f) :=
  isCompact_iUnion fun j => (box_compact j).image ((u _).continuous.comp f.continuous)

private theorem attained (g : Grid n A) (f : C(Cube n, X)) :
    ∃ j, ∃ x ∈ box j, u (g.2 j) (f x) = sInf (values u g f) := by
  apply mem_iUnion.mp ((values_compact u g f).sInf_mem ?_)
  let j : Fin n → Fin (2^g.1) := fun _ => ⟨0, by positivity⟩
  obtain ⟨x, hx⟩ := box_nonempty j
  exact ⟨_, mem_iUnion.mpr ⟨j, x, hx, rfl⟩⟩

private theorem least (g : Grid n A) (f : C(Cube n, X)) (j) (x) (hx : x ∈ box j) :
    sInf (values u g f) ≤ u (g.2 j) (f x) :=
  csInf_le (values_compact u g f).bddBelow (mem_iUnion.mpr ⟨j, x, hx, rfl⟩)

private theorem lt_min_iff (g : Grid n A) (f : C(Cube n, X)) (b : ℝ) :
    b < sInf (values u g f) ↔ g.Fits (fun a => {x | b < u a x}) f := by
  constructor
  · exact fun h j x hx => h.trans_le (least u g f j x hx)
  · intro h
    obtain ⟨j, x, hx, he⟩ := attained u g f
    rw [← he]
    exact h j x hx

/-- The factor 2⁻ᵏ bounds every score at level k. -/
def score (g : Grid n A) (f : C(Cube n, X)) : ℝ :=
  (1 / 2 : ℝ)^g.1 * sInf (values u g f)

theorem score_continuous (g : Grid n A) : Continuous (score u g) := by
  refine continuous_const.mul (show Continuous fun f => sInf (values u g f) from ?_)
  refine continuous_iff_continuousAt.mpr fun f => tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    have ho := Weights.isOpen_fits (U := fun a => {x | b < u a x})
      (fun a => isOpen_lt continuous_const (u a).continuous) g
    filter_upwards [ho.eventually_mem ((lt_min_iff u g f b).mp hb)] with f' hf'
    exact (lt_min_iff u g f' b).mpr hf'
  · intro b hb
    obtain ⟨j, x, hx, he⟩ := attained u g f
    have hc : Continuous (fun f' : C(Cube n, X) => u (g.2 j) (f' x)) :=
      (u _).continuous.comp (continuous_eval_const x)
    filter_upwards [(isOpen_lt hc (continuous_const (y := b))).eventually_mem
      (show u (g.2 j) (f x) < b from he.trans_lt hb)] with f' hf'
    exact (least u g f' j x hx).trans_lt hf'

theorem score_le (g : Grid n A) (f : C(Cube n, X)) :
    score u g f ≤ (1 / 2 : ℝ)^g.1 := by
  obtain ⟨j, x, _, he⟩ := attained u g f
  exact mul_le_of_le_one_right (by positivity) (he ▸ u.le_one (g.2 j) (f x))

theorem score_pos_iff (g : Grid n A) (f : C(Cube n, X)) :
    0 < score u g f ↔ g.Fits (fun a => {x | 0 < u a x}) f := by
  rw [score, mul_pos_iff_of_pos_left (by positivity), lt_min_iff]

theorem exists_pos (f : C(Cube n, X)) : ∃ g, 0 < score u g f := by
  obtain ⟨g, hg⟩ := Weights.exists_grid (U := fun a => {x | 0 < u a x})
    (fun a => isOpen_lt continuous_const (u a).continuous)
    (fun x => u.exists_pos (mem_univ x)) f
  exact ⟨g, (score_pos_iff u g f).mpr hg⟩


/-- A compact image has a neighbourhood meeting just finitely many supports. -/
private theorem local_labels (f : C(Cube n, X)) :
    ∃ J : Set A, J.Finite ∧ ∃ V ∈ 𝓝 f, ∀ f' ∈ V, ∀ g, 0 < score u g f' → ∀ j, g.2 j ∈ J := by
  let J := {a | (tsupport (u a) ∩ range f).Nonempty}
  have hJ : J.Finite :=
    u.locallyFinite_tsupport.finite_nonempty_inter_compact (isCompact_range f.continuous)
  let O := (⋃ a : ↥(Jᶜ), tsupport (u a.val))ᶜ
  have ho : IsOpen O := ((u.locallyFinite_tsupport.comp_injective
    (Subtype.val_injective (p := fun a => a ∈ Jᶜ))).isClosed_iUnion
      fun _ => isClosed_tsupport _).isOpen_compl
  have hf : MapsTo f univ O := by
    intro x _ h
    obtain ⟨a, ha⟩ := mem_iUnion.mp h
    exact a.property ⟨f x, ha, mem_range_self x⟩
  refine ⟨J, hJ, _, (ContinuousMap.isOpen_setOf_mapsTo isCompact_univ ho).mem_nhds hf, ?_⟩
  intro f' hf' g hg j
  obtain ⟨x, hx⟩ := box_nonempty j
  have hpos : 0 < u (g.2 j) (f' x) := (score_pos_iff u g f').mp hg j x hx
  by_contra hn
  exact hf' (mem_univ x) (mem_iUnion.mpr
    ⟨⟨g.2 j, hn⟩, subset_closure (mem_support.mpr hpos.ne')⟩)

/-- At every positive threshold only finitely many grids qualify locally. -/
theorem threshold_lf {b : ℝ} (hb : 0 < b) :
    LocallyFinite (fun g : Grid n A => {f | b ≤ score u g f}) := by
  intro f
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hb (show (1 : ℝ) / 2 < 1 by norm_num)
  obtain ⟨J, hJ, V, hV, hlabels⟩ := local_labels u f
  letI : Finite J := hJ
  let forget : (Σ k : Fin K, ((Fin n → Fin (2^k.val)) → J)) → Grid n A :=
    fun p => ⟨p.1.val, fun j => (p.2 j).val⟩
  refine ⟨V, hV, (finite_range forget).subset ?_⟩
  rintro g ⟨f', hscore, hf'⟩
  have hlevel : g.1 < K := by
    by_contra! h
    exact (hK.not_ge (le_trans hscore ((score_le u g f').trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) h))))
  exact ⟨⟨⟨g.1, hlevel⟩, fun j => ⟨g.2 j, hlabels f' hf' g (hb.trans_le hscore) j⟩⟩, rfl⟩

/-- W in §3. -/
def peak (f : C(Cube n, X)) : ℝ := ⨆ g, score u g f

theorem score_le_peak (g : Grid n A) (f : C(Cube n, X)) : score u g f ≤ peak u f :=
  le_ciSup (f := fun g => score u g f) (by
    refine ⟨1, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact (score_le u g f).trans (pow_le_one₀ (by norm_num) (by norm_num))) g

theorem peak_pos (f : C(Cube n, X)) : 0 < peak u f := by
  obtain ⟨g, hg⟩ := exists_pos u f
  exact hg.trans_le (score_le_peak u g f)

theorem peak_continuous : Continuous (peak (n := n) u) := by
  refine continuous_iff_continuousAt.mpr fun f => ?_
  haveI : Nonempty (Grid n A) := ⟨(exists_pos u f).choose⟩
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨g, hg⟩ := exists_lt_of_lt_ciSup (f := fun g => score u g f) hb
    filter_upwards [(isOpen_lt continuous_const (score_continuous u g)).eventually_mem hg]
      with f' hf'
    exact lt_of_lt_of_le hf' (score_le_peak u g f')
  · intro b hb
    obtain ⟨c, hc, hcb⟩ := exists_between hb
    have hc' := (peak_pos u f).trans hc
    have hclosed := (threshold_lf (n := n) u hc').isClosed_iUnion
      (fun g => isClosed_le continuous_const (score_continuous u g))
    have havoid : f ∉ ⋃ g, {f' | c ≤ score u g f'} := by
      intro h
      obtain ⟨g, hg⟩ := mem_iUnion.mp h
      exact hc.not_ge (le_trans hg (score_le_peak u g f))
    filter_upwards [hclosed.isOpen_compl.eventually_mem havoid] with f' hf'
    refine lt_of_le_of_lt (ciSup_le ?_) hcb
    exact fun g => le_of_not_ge fun hg => hf' (mem_iUnion.mpr ⟨g, hg⟩)


/-- The final inequality of (1). -/
def eligible (g : Grid n A) : Set C(Cube n, X) :=
  {f | peak u f ≤ 2 * score u g f}

theorem eligible_closed (g : Grid n A) : IsClosed (eligible u g) :=
  isClosed_le (peak_continuous u) (continuous_const.mul (score_continuous u g))

theorem eligible_lf : LocallyFinite (eligible (n := n) u) := by
  intro f
  have hp := peak_pos u f
  obtain ⟨V, hV, hfin⟩ := threshold_lf u (show 0 < peak u f / 4 by positivity) f
  have ho : IsOpen {f' : C(Cube n, X) | peak u f / 2 < peak u f'} :=
    isOpen_lt continuous_const (peak_continuous u)
  refine ⟨_, inter_mem hV (ho.mem_nhds (half_lt_self hp)), hfin.subset ?_⟩
  rintro g ⟨f', hg, hf', hgt⟩
  refine ⟨f', ?_, hf'⟩
  change peak u f' ≤ 2 * score u g f' at hg
  change peak u f / 2 < peak u f' at hgt
  change peak u f / 4 ≤ score u g f'
  linarith

theorem eligible_fits {U : A → Set X} (hu : ∀ a x, 0 < u a x → x ∈ U a) :
    ∀ (g : Grid n A) f, f ∈ eligible u g → Grid.Fits U g f := by
  intro g f hf j x hx
  have hp : 0 < 2 * score u g f := lt_of_lt_of_le (peak_pos u f) hf
  have hs : 0 < score u g f := by linarith
  exact hu _ _ ((score_pos_iff u g f).mp hs j x hx)

/-- The positive part to be normalised. -/
def cutoff (g : Grid n A) (f : C(Cube n, X)) : ℝ :=
  max (2 * score u g f - peak u f) 0

theorem cutoff_continuous (g : Grid n A) : Continuous (cutoff u g) :=
  ((continuous_const.mul (score_continuous u g)).sub (peak_continuous u)).max continuous_const

theorem cutoff_support (g : Grid n A) : support (cutoff u g) ⊆ eligible u g := by
  intro f hf
  by_contra hn
  exact hf (max_eq_right (sub_nonpos.mpr (lt_of_not_ge hn).le))

private theorem cutoff_lf : LocallyFinite (fun g : Grid n A => support (cutoff u g)) :=
  (eligible_lf u).subset (cutoff_support u)

theorem sum_cutoff_pos (f : C(Cube n, X)) : 0 < ∑ᶠ g, cutoff u g f := by
  haveI : Nonempty (Grid n A) := ⟨(exists_pos u f).choose⟩
  obtain ⟨g, hg⟩ := exists_lt_of_lt_ciSup (f := fun g => score u g f)
    (half_lt_self (peak_pos u f))
  change peak u f / 2 < score u g f at hg
  have hpos : 0 < cutoff u g f := lt_max_of_lt_left (by linarith)
  have hfin : (support (fun g => cutoff u g f)).Finite := (cutoff_lf u).point_finite f
  rw [finsum_eq_sum _ hfin]
  exact Finset.sum_pos' (fun _ _ => le_max_right _ _)
    ⟨g, hfin.mem_toFinset.mpr (mem_support.mpr hpos.ne'), hpos⟩

private theorem sum_normalised (f : C(Cube n, X)) :
    ∑ᶠ g, cutoff u g f / (∑ᶠ h, cutoff u h f) = 1 := by
  simp only [div_eq_mul_inv, ← finsum_mul]
  exact mul_inv_cancel₀ (sum_cutoff_pos u f).ne'

/-- The actual pσ of §3, also when the set of labels is infinite. -/
def weights : PartitionOfUnity (Grid n A) C(Cube n, X) univ where
  toFun g := ⟨fun f => cutoff u g f / (∑ᶠ h, cutoff u h f),
    (cutoff_continuous u g).div (continuous_finsum (cutoff_continuous u) (cutoff_lf u))
      fun f => (sum_cutoff_pos u f).ne'⟩
  locallyFinite' := (cutoff_lf u).subset fun g f hf h0 =>
    hf (by change cutoff u g f / (∑ᶠ h, cutoff u h f) = 0
           rw [show cutoff u g f = 0 from h0, zero_div])
  nonneg' g f := div_nonneg (le_max_right _ _) (sum_cutoff_pos u f).le
  sum_eq_one' f _ := sum_normalised u f
  sum_le_one' f := (sum_normalised u f).le

theorem weights_support (g : Grid n A) : tsupport (weights u g) ⊆ eligible u g := by
  apply closure_minimal _ (eligible_closed u g)
  intro f h
  apply cutoff_support u g
  intro h0
  exact h (by change cutoff u g f / (∑ᶠ h, cutoff u h f) = 0
              rw [show cutoff u g f = 0 from h0, zero_div])

theorem exists_weights :
    ∃ p : PartitionOfUnity (Grid n A) C(Cube n, X) univ,
      ∀ g, tsupport (p g) ⊆ eligible u g :=
  ⟨weights u, weights_support u⟩

end Schedules.PaperWeights
