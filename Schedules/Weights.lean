import Schedules.Base

/-!
# Weights on all labelled dyadic grids

We use a metric factorisation of the given partition in place of the explicit
score cutoff of §3. The partition vector is a continuous map into ℓ¹(A), even
for an uncountable label set. It lands in the union of the positive coordinate
sets. On the compact-open space of cubes in that metric subspace, the sets of
maps fitting each labelled grid form an open cover, so they admit a subordinate
partition. Pullback gives the required weights without separation or
paracompactness hypotheses on X.
-/

noncomputable section

open Set Function
namespace Schedules.Weights

variable {n : ℕ} {A X : Type} [TopologicalSpace X]

/-- Every cube in an open cover fits some labelling of a uniform dyadic grid. -/
theorem exists_grid {U : A → Set X} (ho : ∀ a, IsOpen (U a))
    (hc : ∀ x, ∃ a, x ∈ U a) (f : C(Cube n, X)) :
    ∃ g : Grid n A, g.Fits U f := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ (X := Cube n)) (fun a => (ho a).preimage f.continuous)
    (fun x _ => mem_iUnion.mpr (hc (f x)))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (show (1 : ℝ) / 2 < 1 by norm_num)
  rw [div_pow, one_pow] at hk
  let corner (j : Fin n → Fin (2^k)) : Cube n := fun i =>
    ⟨((j i).val : ℝ) / 2^k, by
      refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
      exact_mod_cast (j i).isLt.le⟩
  choose label hlabel using fun j => hball (corner j) (mem_univ _)
  refine ⟨⟨k, label⟩, ?_⟩
  intro j x hx
  apply hlabel j
  refine Metric.mem_ball.mpr ((dist_pi_lt_iff hδ).mpr fun i => ?_)
  rw [Subtype.dist_eq, Real.dist_eq]
  have hi : ((j i).val : ℝ) / 2^k ≤ (x i : ℝ) ∧
      (x i : ℝ) ≤ ((j i).val + 1 : ℝ) / 2^k := hx i
  rw [add_div] at hi
  rw [abs_of_nonneg (sub_nonneg.mpr hi.1)]
  linarith only [hi.2, hk]

/-- Compact-open test for a fixed grid, including all its cell boundaries. -/
theorem isOpen_fits {U : A → Set X} (ho : ∀ a, IsOpen (U a)) (g : Grid n A) :
    IsOpen {f : C(Cube n, X) | g.Fits U f} := by
  let D (j : Fin n → Fin (2^g.1)) : Set (Cube n) :=
    ⋂ i, (fun x : Cube n => (x i : ℝ)) ⁻¹' cell g.1 (j i)
  have hc (j) : IsCompact (D j) :=
    (isClosed_iInter fun i =>
      isClosed_Icc.preimage (continuous_subtype_val.comp (continuous_apply i))).isCompact
  have heq : {f : C(Cube n, X) | g.Fits U f} =
      ⋂ j, {f : C(Cube n, X) | MapsTo f (D j) (U (g.2 j))} := by
    ext f
    simp only [Grid.Fits, mem_setOf_eq, mem_iInter, MapsTo, D, mem_preimage]
  rw [heq]
  exact isOpen_iInter_of_finite fun j => ContinuousMap.isOpen_setOf_mapsTo (hc j) (ho _)

/-- The set of vectors having some positive coordinate. -/
private abbrev Target (A : Type) :=
  {v : lp (fun _ : A => ℝ) 1 // ∃ a, 0 < v a}

private def region (a : A) : Set (Target A) := {v | 0 < v.val a}

private theorem isOpen_region (a : A) : IsOpen (region a) := by
  have h : LipschitzWith 1 (fun v : lp (fun _ : A => ℝ) 1 => v a) :=
    LipschitzWith.mk_one fun v w => lp.norm_apply_le_norm one_ne_zero (v - w) a
  exact isOpen_lt continuous_const (h.continuous.comp continuous_subtype_val)

/-- Local finiteness promotes coordinatewise continuity to continuity in norm. -/
private theorem metric_factor (u : PartitionOfUnity A X univ) :
    ∃ F : C(X, Target A), ∀ a x, F x ∈ region a → x ∈ tsupport (u a) := by
  classical
  let e (a : A) (_ : X) : lp (fun _ : A => ℝ) 1 := lp.single 1 a 1
  let v (x : X) := ∑ᶠ a, u a x • e a x
  have hv : Continuous v :=
    u.continuous_finsum_smul (g := e) fun _ _ _ => continuousAt_const
  have eval (x : X) (a : A) : v x a = u a x := by
    unfold v
    rw [← u.sum_finsupport_smul_eq_finsum e, lp.coeFn_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single a]
    · simp [e, lp.coeFn_smul, lp.coeFn_single]
    · intro b _ hba
      simp [e, lp.coeFn_smul, lp.coeFn_single, Pi.single_eq_of_ne hba.symm]
    · intro ha
      simp only [u.mem_finsupport, mem_support, not_not] at ha
      simp [ha]
  have pos (x : X) : ∃ a, 0 < v x a := by
    obtain ⟨a, ha⟩ := u.exists_pos (mem_univ x)
    exact ⟨a, (eval x a).symm ▸ ha⟩
  refine ⟨⟨fun x => ⟨v x, pos x⟩, hv.subtype_mk pos⟩, ?_⟩
  intro a x hx
  change 0 < v x a at hx
  rw [eval] at hx
  exact subset_closure (mem_support.mpr hx.ne')

private def pullback {Y B : Type} [TopologicalSpace Y]
    (p : PartitionOfUnity B Y univ) (F : C(X, Y)) : PartitionOfUnity B X univ where
  toFun i := (p i).comp F
  locallyFinite' := p.locallyFinite.preimage_continuous F.continuous
  nonneg' i x := p.nonneg i (F x)
  sum_eq_one' x _ := p.sum_eq_one (mem_univ (F x))
  sum_le_one' x := p.sum_le_one (F x)

/-- An open cover of a metric space yields weights along every continuous map
into it. The closed supports lie in the respective preimages. -/
private theorem along_map {Y : Type} [MetricSpace Y] (F : C(X, Y)) (V : A → Set Y)
    (ho : ∀ a, IsOpen (V a)) (hc : ∀ y, ∃ a, y ∈ V a) :
    ∃ p : PartitionOfUnity A X univ, ∀ a x, x ∈ tsupport (p a) → F x ∈ V a := by
  obtain ⟨p, hp⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V ho
    (fun y _ => mem_iUnion.mpr (hc y))
  refine ⟨pullback p F, fun a x hx => hp a ?_⟩
  exact F.continuous.closure_preimage_subset (support (p a)) hx

/-- The volume argument in the converse uses the same metric space. -/
theorem exists_of_lp {U : A → Set X} (v : X → lp (fun _ : A => ℝ) 1) (hv : Continuous v)
    (hpos : ∀ x, ∃ a, 0 < v x a) (hU : ∀ a x, 0 < v x a → x ∈ U a) :
    ∃ u : PartitionOfUnity A X univ, ∀ a, tsupport (u a) ⊆ U a := by
  let F : C(X, Target A) := ⟨fun x => ⟨v x, hpos x⟩, hv.subtype_mk hpos⟩
  obtain ⟨u, hu⟩ := along_map F region isOpen_region (fun y => y.property)
  exact ⟨u, fun a x hx => hU a x (hu a x hx)⟩

/-- A partition on the mapping space indexed by *all* labelled levels.
Fitting holds throughout each closed support, even when its weight vanishes. -/
theorem exists_weights {U : A → Set X} (u : PartitionOfUnity A X univ)
    (hu : ∀ a, tsupport (u a) ⊆ U a) :
    ∃ p : PartitionOfUnity (Grid n A) C(Cube n, X) univ,
      ∀ g f, f ∈ tsupport (p g) → Grid.Fits U g f := by
  obtain ⟨F, hF⟩ := metric_factor u
  let V (g : Grid n A) := {f : C(Cube n, Target A) | g.Fits region f}
  let T : C(C(Cube n, X), C(Cube n, Target A)) :=
    ⟨F.comp, ContinuousMap.continuous_postcomp F⟩
  obtain ⟨p, hp⟩ := along_map T V (isOpen_fits isOpen_region)
    (exists_grid isOpen_region (fun v => v.property))
  refine ⟨p, ?_⟩
  intro g f hf
  have hfit : g.Fits region (T f) := hp g f hf
  intro j x hx
  exact hu _ (hF _ (f x) (hfit j x hx))

end Schedules.Weights
