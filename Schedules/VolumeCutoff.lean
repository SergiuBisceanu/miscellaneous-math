import Schedules.Converse

/-!
# Recovering the partition in §3

On a constant cube the total volume of each label is a continuous coordinate.
Cut off the coordinates below half the largest volume before normalising.
In a neighbourhood of a given schedule, only labels already present in it
can survive this operation.
-/

noncomputable section
namespace Schedules.Converse
open Set Function Topology Filter

variable {n : ℕ} {A X : Type}

/-- Test the constant cube in a one-point space, allowing precisely the labels
of the given array. This also handles a possibly infinite ambient set A. -/
theorem finite_positive (s : Schedule n A) : {a | 0 < volumes s a}.Finite := by
  refine Quotient.inductionOn s fun r => ?_
  let U : A → Set Unit := fun a => {_x | a ∈ range r.1.label}
  have h : Fits U (fun _ => ()) (q r) :=
    RawFits.fits (r := r) fun j _ _ => mem_range_self j
  exact (finite_range r.1.label).subset fun a ha => mem_of_const h a ha

private abbrev Vector (A : Type) := lp (fun _ : A => ℝ) 1

private theorem volume_bound (v : Vector A) (a : A) : v a ≤ ⨆ b, v b := by
  refine le_ciSup (f := fun b => v b) ⟨‖v‖, ?_⟩ a
  rintro _ ⟨b, rfl⟩
  exact (le_abs_self _).trans (lp.norm_apply_le_norm one_ne_zero v b)

private theorem coord_lipschitz (a : A) : LipschitzWith 1 (fun v : Vector A => v a) :=
  LipschitzWith.mk_one fun v w => lp.norm_apply_le_norm one_ne_zero (v - w) a

private theorem sup_lipschitz [Nonempty A] :
    LipschitzWith 1 (fun v : Vector A => ⨆ a, v a) := by
  have side (v w : Vector A) : (⨆ a, v a) - (⨆ a, w a) ≤ dist v w := by
    refine sub_le_iff_le_add.mpr (ciSup_le fun a => ?_)
    have hd : dist (v a) (w a) ≤ dist v w := (coord_lipschitz a).dist_le_mul v w |>.trans
      (by simp)
    rw [Real.dist_eq] at hd
    exact (sub_le_iff_le_add.mp ((le_abs_self _).trans hd)).trans
      (add_le_add_left (volume_bound w a) _)
  refine LipschitzWith.mk_one fun v w => ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨side v w, (side w v).trans_eq (dist_comm _ _)⟩

def maxVolume (s : Schedule n A) : ℝ := ⨆ a, volumes s a

theorem maxVolume_pos (s : Schedule n A) : 0 < maxVolume s := by
  obtain ⟨a, ha⟩ := exists_positive s
  exact ha.trans_le (volume_bound (volumes s) a)

theorem maxVolume_continuous : Continuous (@maxVolume n A) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  haveI : Nonempty A := ⟨(exists_positive s).choose⟩
  exact (sup_lipschitz.continuous.comp continuous_volumes).continuousAt

def volumeCutoff (a : A) (s : Schedule n A) : ℝ :=
  max (volumes s a - maxVolume s / 2) 0

theorem volumeCutoff_continuous (a : A) : Continuous (@volumeCutoff n A a) :=
  (((coord_lipschitz a).continuous.comp continuous_volumes).sub
    (maxVolume_continuous.div_const 2)).max continuous_const

theorem volumeCutoff_support (a : A) :
    tsupport (@volumeCutoff n A a) ⊆ {s | maxVolume s / 2 ≤ volumes s a} := by
  refine closure_minimal ?_ (isClosed_le (maxVolume_continuous.div_const 2)
    ((coord_lipschitz a).continuous.comp continuous_volumes))
  intro s hs
  exact le_of_not_gt fun h => hs (max_eq_right (sub_nonpos.mpr h.le))

theorem volumeCutoff_lf : LocallyFinite (fun a : A => support (@volumeCutoff n A a)) := by
  intro s
  have hdist : Continuous fun t : Schedule n A => dist (volumes t) (volumes s) :=
    continuous_volumes.dist continuous_const
  have ho := isOpen_lt hdist (maxVolume_continuous.div_const 2)
  have hs : dist (volumes s) (volumes s) < maxVolume s / 2 := by
    rw [dist_self]
    exact half_pos (maxVolume_pos s)
  refine ⟨_, ho.mem_nhds hs, (finite_positive s).subset ?_⟩
  rintro a ⟨t, hcut, hdist'⟩
  have hm : maxVolume t / 2 ≤ volumes t a :=
    volumeCutoff_support a (subset_closure hcut)
  have hd : dist (volumes t a) (volumes s a) ≤ dist (volumes t) (volumes s) :=
    lp.norm_apply_le_norm one_ne_zero (volumes t - volumes s) a
  rw [Real.dist_eq] at hd
  change dist (volumes t) (volumes s) < maxVolume t / 2 at hdist'
  change 0 < volumes s a
  linarith [(le_abs_self _).trans hd]

theorem sum_volumeCutoff_pos (s : Schedule n A) : 0 < ∑ᶠ a, volumeCutoff a s := by
  haveI : Nonempty A := ⟨(exists_positive s).choose⟩
  obtain ⟨a, ha⟩ := exists_lt_of_lt_ciSup (f := fun a => volumes s a)
    (half_lt_self (maxVolume_pos s))
  have hpos : 0 < volumeCutoff a s := lt_max_of_lt_left (sub_pos.mpr ha)
  have hfin : (support (fun b => volumeCutoff b s)).Finite := volumeCutoff_lf.point_finite s
  rw [finsum_eq_sum _ hfin]
  exact Finset.sum_pos' (fun _ _ => le_max_right _ _)
    ⟨a, hfin.mem_toFinset.mpr (mem_support.mpr hpos.ne'), hpos⟩

private theorem sum_normalised (s : Schedule n A) :
    ∑ᶠ a, volumeCutoff a s / (∑ᶠ b, volumeCutoff b s) = 1 := by
  simp only [div_eq_mul_inv, ← finsum_mul]
  exact mul_inv_cancel₀ (sum_volumeCutoff_pos s).ne'

variable [TopologicalSpace X]

/-- Pull the normalised volumes back along a continuous family of schedules. -/
def volumePartition (k : X → Schedule n A) (hk : Continuous k) :
    PartitionOfUnity A X univ where
  toFun a := ⟨fun x => volumeCutoff a (k x) / (∑ᶠ b, volumeCutoff b (k x)),
    ((volumeCutoff_continuous a).div (continuous_finsum volumeCutoff_continuous volumeCutoff_lf)
      fun s => (sum_volumeCutoff_pos s).ne').comp hk⟩
  locallyFinite' := (volumeCutoff_lf.preimage_continuous hk).subset fun a x hx h0 =>
    hx (by change volumeCutoff a (k x) / (∑ᶠ b, volumeCutoff b (k x)) = 0
           rw [show volumeCutoff a (k x) = 0 from h0, zero_div])
  nonneg' a x := div_nonneg (le_max_right _ _) (sum_volumeCutoff_pos (k x)).le
  sum_eq_one' x _ := sum_normalised (k x)
  sum_le_one' x := (sum_normalised (k x)).le

/-- On the closed support the original coordinate is still strictly positive. -/
theorem volumePartition_support (k : X → Schedule n A) (hk : Continuous k) (a : A) :
    tsupport (volumePartition k hk a) ⊆ {x | 0 < volumes (k x) a} := by
  have hs : support (volumePartition k hk a) ⊆ k ⁻¹' support (volumeCutoff a) := by
    intro x h h0
    exact h (by change volumeCutoff a (k x) / (∑ᶠ b, volumeCutoff b (k x)) = 0
                rw [show volumeCutoff a (k x) = 0 from h0, zero_div])
  intro x hx
  have hm := hk.closure_preimage_subset _ (closure_mono hs hx)
  exact (half_pos (maxVolume_pos (k x))).trans_le (volumeCutoff_support a hm)

/-- The converse of Theorem A with the half-maximum cutoff of §3. -/
theorem necessary_cutoff {U : A → Set X} (h : C(Cube n, X) → Schedule n A)
    (hc : Continuous h) (hf : ∀ f : C(Cube n, X), Fits U f (h f)) :
    ∃ u : PartitionOfUnity A X univ, u.IsSubordinate U := by
  let k := h ∘ ContinuousMap.const (Cube n)
  have hk : Continuous k := hc.comp ContinuousMap.continuous_const'
  exact ⟨volumePartition k hk, fun a x hx =>
    mem_of_const (hf (ContinuousMap.const (Cube n) x)) a (volumePartition_support k hk a hx)⟩

end Schedules.Converse
