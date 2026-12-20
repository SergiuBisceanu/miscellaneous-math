import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
## A bounded region filled by magnetic field lines

The fields and their flows are defined on an ambient space. The conditions on
them are local to the stated sets. In applications one can extend a flow by
the identity off the exterior. Only its time-one map has to preserve volume.
-/

open Filter MeasureTheory Set Topology

namespace MagneticTorus

section Height

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {W : Set X}

/-- A continuous height which never decreases under a measure-preserving map
on a finite open region is unchanged there. No bound on the height is needed. -/
theorem height_rigidity (ho : IsOpen W) (hm : μ W ≠ ⊤)
    {u : X → ℝ} (hu : ContinuousOn u W) {T : X → X}
    (hc : ContinuousOn T W) (hs : MapsTo T W W)
    (hp : MeasurePreserving T (μ.restrict W) (μ.restrict W))
    (h : ∀ x ∈ W, u x ≤ u (T x)) :
    EqOn (u ∘ T) u W := by
  let v := Real.arctan ∘ u
  have hv : ContinuousOn v W := Real.continuous_arctan.comp_continuousOn hu
  haveI : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.mpr hm
  have hi : Integrable v (μ.restrict W) := by
    refine (integrable_const (Real.pi / 2)).mono' (hv.aestronglyMeasurable ho.measurableSet) ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact (abs_lt.mpr (Real.arctan_mem_Ioo (u x))).le
  have he : (∫ x in W, v (T x) ∂μ) = ∫ x in W, v x ∂μ := by
    rw [← integral_map hp.measurable.aemeasurable, hp.map_eq]
    rw [hp.map_eq]
    exact hi.aestronglyMeasurable
  have hnon : 0 ≤ᵐ[μ.restrict W] (v ∘ T) - v := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact sub_nonneg.mpr (Real.arctan_strictMono.monotone (h x hx))
  have hi' := hp.integrable_comp_of_integrable hi
  have hz : (v ∘ T) - v =ᵐ[μ.restrict W] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae hnon (hi'.sub hi)).mp
    exact (integral_sub hi' hi).trans (sub_eq_zero.mpr he)
  have heq : EqOn ((v ∘ T) - v) 0 W :=
    Measure.eqOn_of_ae_eq hz ((hv.comp hc hs).sub hv) continuousOn_const
      (by rw [ho.interior_eq]; exact subset_closure)
  exact fun _ hx => Real.arctan_injective (sub_eq_zero.mp (heq hx))

end Height

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    {W Ω : Set E} {B : E → E}

/-- The flow data used on the bounded region. The ODE and invariance hold
along each path. The volume hypothesis concerns a single time map. -/
structure FieldFlow (μ : Measure E) (W : Set E) (B : E → E) (Φ : ℝ → E → E) : Prop where
  start : ∀ x ∈ W, Φ 0 x = x
  stays : ∀ t, MapsTo (Φ t) W W
  velocity : ∀ x ∈ W, ∀ t, HasDerivAt (fun s => Φ s x) (B (Φ t x)) t
  continuous : ContinuousOn (Φ 1) W
  preserves : MeasurePreserving (Φ 1) (μ.restrict W) (μ.restrict W)

/-- On a finite open region, a gradient field admitting such a flow vanishes.
The squared norm is obtained by the chain rule, including at the initial time. -/
theorem gradient_flow_zero (ho : IsOpen W) (hm : μ W ≠ ⊤)
    {u : E → ℝ} (hg : ∀ x ∈ W, HasGradientAt u (B x) x)
    {Φ : ℝ → E → E} (hf : FieldFlow μ W B Φ) :
    EqOn B 0 W := by
  have hu : ContinuousOn u W :=
    fun x hx => (hg x hx).differentiableAt.continuousAt.continuousWithinAt
  have hd : ∀ x ∈ W, ∀ t, HasDerivAt (fun s => u (Φ s x)) (‖B (Φ t x)‖ ^ 2) t := by
    intro x hx t
    have hg' := (hg _ (hf.stays t hx)).hasFDerivAt
    exact (hg'.comp_hasDerivAt t (hf.velocity x hx t)).congr_deriv
      (InnerProductSpace.toDual_apply.trans (real_inner_self_eq_norm_sq _))
  have hmono : ∀ x ∈ W, Monotone (fun s => u (Φ s x)) :=
    fun x hx => monotone_of_hasDerivAt_nonneg (hd x hx) (fun _ => sq_nonneg _)
  have heq := height_rigidity ho hm hu hf.continuous (hf.stays 1) hf.preserves
    (fun x hx => by simpa only [hf.start x hx] using hmono x hx zero_le_one)
  intro x hx
  have h01 : u (Φ 0 x) = u (Φ 1 x) := by
    rw [hf.start x hx]
    exact (heq hx).symm
  have hconst : HasDerivWithinAt (fun _ => u (Φ 0 x)) (‖B (Φ 0 x)‖ ^ 2) (Icc 0 1) (0 : ℝ) :=
    (hd x hx 0).hasDerivWithinAt.congr
      (fun _ ht => ((hmono x hx).eq_of_ge_of_le h01 ht.1 ht.2).symm) rfl
  have huq := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) 0 (left_mem_Icc.mpr zero_le_one)
  have hz := (hconst.derivWithin huq).symm.trans
    ((hasDerivWithinAt_const 0 (Icc 0 1) (u (Φ 0 x))).derivWithin huq)
  rw [hf.start x hx] at hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

variable [Nontrivial E]

/-- Analytic continuation propagates the vanishing from the open region
to the whole connected exterior and then to the applied field at infinity. -/
theorem zero_limit_of_exact (hΩ : IsPreconnected Ω) (hfar : Ω ∈ Bornology.cobounded E)
    (ho : IsOpen W) (hm : μ W ≠ ⊤) (hne : W.Nonempty) (hw : W ⊆ Ω)
    (ha : AnalyticOnNhd ℝ B Ω) {b : E} (hb : Tendsto B (Bornology.cobounded E) (𝓝 b))
    {u : E → ℝ} (hg : ∀ x ∈ W, HasGradientAt u (B x) x)
    {Φ : ℝ → E → E} (hf : FieldFlow μ W B Φ) :
    b = 0 := by
  obtain ⟨x, hx⟩ := hne
  have hz := gradient_flow_zero ho hm hg hf
  have hloc : B =ᶠ[𝓝 x] 0 := (eventually_mem_set.mpr (ho.mem_nhds hx)).mono fun _ hy => hz hy
  have hall := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ (hw hx) hloc
  haveI := NormedSpace.cobounded_neBot ℝ E
  exact tendsto_nhds_unique_of_eventuallyEq hb tendsto_const_nhds
    ((eventually_mem_set.mpr hfar).mono fun _ hy => hall hy)

variable {ι H : Type*} [Fintype ι] [AddCommGroup H] [Module ℝ H]

/-- Apply the same coefficients to the fields as to the periods. -/
noncomputable def mix (fields : ι → E → E) (c : ι → ℝ) (x : E) : E :=
  ∑ i, c i • fields i x

/-- On a nonempty hidden region, independent applied fields force independent
period classes. The exactness assumption is only needed on this region. -/
theorem independent_periods (hΩ : IsPreconnected Ω) (hfar : Ω ∈ Bornology.cobounded E)
    (ho : IsOpen W) (hm : μ W ≠ ⊤) (hne : W.Nonempty) (hw : W ⊆ Ω)
    {fields : ι → E → E} {b : ι → E} {p : ι → H}
    (ha : ∀ i, AnalyticOnNhd ℝ (fields i) Ω)
    (hb : ∀ i, Tendsto (fields i) (Bornology.cobounded E) (𝓝 (b i)))
    (hli : LinearIndependent ℝ b)
    (hex : ∀ c : ι → ℝ, ∑ i, c i • p i = 0 →
      ∃ u : E → ℝ, ∀ x ∈ W, HasGradientAt u (mix fields c x) x)
    (hf : ∀ c, ∃ Φ, FieldFlow μ W (mix fields c) Φ) :
    LinearIndependent ℝ p := by
  refine Fintype.linearIndependent_iff.mpr fun c hc => Fintype.linearIndependent_iff.mp hli c ?_
  obtain ⟨u, hu⟩ := hex c hc
  obtain ⟨Φ, hΦ⟩ := hf c
  have han : AnalyticOnNhd ℝ (mix fields c) Ω :=
    Finset.analyticOnNhd_fun_sum (f := fun i x => c i • fields i x) Finset.univ
      fun i _ => analyticOnNhd_const.smul (ha i)
  have ht : Tendsto (mix fields c) (Bornology.cobounded E) (𝓝 (∑ i, c i • b i)) :=
    tendsto_finset_sum (f := fun i x => c i • fields i x) Finset.univ
      fun i _ => (hb i).const_smul (c i)
  exact zero_limit_of_exact hΩ hfar ho hm hne hw han ht hu hΦ

/-- Take the period space to be the image of the restriction in cohomology.
Its dimension bounds the number of independent shared responses. -/
theorem period_rank [Module.Finite ℝ H]
    (hΩ : IsPreconnected Ω) (hfar : Ω ∈ Bornology.cobounded E)
    (ho : IsOpen W) (hm : μ W ≠ ⊤) (hne : W.Nonempty) (hw : W ⊆ Ω)
    {fields : ι → E → E} {b : ι → E} {p : ι → H}
    (ha : ∀ i, AnalyticOnNhd ℝ (fields i) Ω)
    (hb : ∀ i, Tendsto (fields i) (Bornology.cobounded E) (𝓝 (b i)))
    (hli : LinearIndependent ℝ b)
    (hex : ∀ c : ι → ℝ, ∑ i, c i • p i = 0 →
      ∃ u : E → ℝ, ∀ x ∈ W, HasGradientAt u (mix fields c x) x)
    (hf : ∀ c, ∃ Φ, FieldFlow μ W (mix fields c) Φ) :
    Fintype.card ι ≤ Module.finrank ℝ H :=
  (independent_periods hΩ hfar ho hm hne hw ha hb hli hex hf).fintype_card_le_finrank

/-- Two independent limits and just one scalar period leave no nonempty
finite open invariant region. This includes the case of two zero periods. -/
theorem two_field_rigidity (hΩ : IsPreconnected Ω) (hfar : Ω ∈ Bornology.cobounded E)
    (ho : IsOpen W) (hm : μ W ≠ ⊤) (hw : W ⊆ Ω)
    {fields : Fin 2 → E → E} {b : Fin 2 → E} {p : Fin 2 → ℝ}
    (ha : ∀ i, AnalyticOnNhd ℝ (fields i) Ω)
    (hb : ∀ i, Tendsto (fields i) (Bornology.cobounded E) (𝓝 (b i)))
    (hli : LinearIndependent ℝ b)
    (hex : ∀ c : Fin 2 → ℝ, ∑ i, c i • p i = 0 →
      ∃ u : E → ℝ, ∀ x ∈ W, HasGradientAt u (mix fields c x) x)
    (hf : ∀ c, ∃ Φ, FieldFlow μ W (mix fields c) Φ) :
    W = ∅ := by
  by_contra hW
  have h := period_rank hΩ hfar ho hm (nonempty_iff_ne_empty.mpr hW) hw ha hb hli hex hf
  simp at h

section Comparison

variable {Ω' G : Set E} {C : E → E} {Φ Ψ : ℝ → E → E}

omit [OpensMeasurableSpace E] [μ.IsOpenPosMeasure] [Nontrivial E] in
/-- Compare the two integral curves from a common point. While they coincide
in the shared open set, local ODE uniqueness keeps them together. At any
limit time their common value is still in both exteriors. Relative closedness
then puts it back in the shared set. -/
theorem shared_orbits (ho : IsOpen G) (hsub : G ⊆ Ω ∩ Ω')
    (hrel : closure G ∩ (Ω ∩ Ω') ⊆ G)
    (ha : AnalyticOnNhd ℝ B Ω) (he : EqOn B C G)
    (hf : FieldFlow μ Ω B Φ) (hg : FieldFlow μ Ω' C Ψ)
    {x : E} (hx : x ∈ G) (t : ℝ) :
    Φ t x = Ψ t x ∧ Φ t x ∈ G := by
  let f : ℝ → E := fun s => Φ s x
  let g : ℝ → E := fun s => Ψ s x
  have hdf : ∀ s, HasDerivAt f (B (f s)) s := hf.velocity x (hsub hx).1
  have hdg : ∀ s, HasDerivAt g (C (g s)) s := hg.velocity x (hsub hx).2
  have hcf := continuous_iff_continuousAt.mpr fun s => (hdf s).continuousAt
  have hcg := continuous_iff_continuousAt.mpr fun s => (hdg s).continuousAt
  let S := {s | f s = g s ∧ f s ∈ G}
  have hclosed : IsClosed S := by
    apply isClosed_of_closure_subset
    intro s hs
    have e : f s = g s :=
      closure_minimal (s := S) (fun _ hy => hy.1) (isClosed_eq hcf hcg) hs
    have fΩ : f s ∈ Ω := hf.stays s (hsub hx).1
    have gΩ : g s ∈ Ω' := hg.stays s (hsub hx).2
    exact ⟨e, hrel ⟨map_mem_closure hcf hs (fun _ hy => hy.2), fΩ, e.symm ▸ gΩ⟩⟩
  have hopen : IsOpen S := by
    refine isOpen_iff_eventually.mpr fun s hs => ?_
    have heq : f s = g s := hs.1
    have hG : f s ∈ G := hs.2
    obtain ⟨K, U, hU, hK⟩ :=
      (ha (f s) (hsub hG).1).contDiffAt.exists_lipschitzOnWith
    have hgG : ∀ᶠ y in 𝓝 s, g y ∈ G := hcg.continuousAt.eventually (ho.eventually_mem (heq ▸ hG))
    have hgU : ∀ᶠ y in 𝓝 s, g y ∈ U :=
      hcg.continuousAt.eventually (eventually_mem_set.mpr (heq ▸ hU))
    have hfU : ∀ᶠ y in 𝓝 s, f y ∈ U := hcf.continuousAt.eventually (eventually_mem_set.mpr hU)
    have hlocal : f =ᶠ[𝓝 s] g := by
      refine ODE_solution_unique_of_eventually (v := fun _ => B) (s := fun _ => U)
        (Eventually.of_forall fun _ => hK) (hfU.mono fun y hy => ⟨hdf y, hy⟩) ?_ heq
      exact (hgU.and hgG).mono fun y hy => ⟨(hdg y).congr_deriv (he hy.2).symm, hy.1⟩
    exact (hlocal.and hgG).mono fun _ hy => ⟨hy.1, hy.1.symm ▸ hy.2⟩
  have hz : (0 : ℝ) ∈ S := by
    change Φ 0 x = Ψ 0 x ∧ Φ 0 x ∈ G
    rw [hf.start x (hsub hx).1, hg.start x (hsub hx).2]
    exact ⟨rfl, hx⟩
  have hall : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hz⟩
  exact show t ∈ S from hall.symm ▸ mem_univ t

omit [CompleteSpace E] [μ.IsOpenPosMeasure] [Nontrivial E] in
/-- Restricting the exterior flow to the uncovered open region requires
no regularity of that region's boundary. -/
theorem restrict_flow (hΩ : IsOpen Ω) (hsub : G ⊆ Ω)
    (hf : FieldFlow μ Ω B Φ) (hc : ∀ t, ContinuousOn (Φ t) Ω)
    (hinv : ∀ t x, x ∈ Ω → Φ (-t) (Φ t x) = x)
    (hg : ∀ t, MapsTo (Φ t) G G) :
    FieldFlow μ (Ω \ closure G) B Φ := by
  let U := Ω \ closure G
  have hU : U ⊆ Ω := diff_subset
  have ho : IsOpen U := hΩ.sdiff isClosed_closure
  have hcl : ∀ t x, x ∈ Ω → x ∈ closure G → Φ t x ∈ closure G :=
    fun t x hx hx' => closure_mono (hg t).image_subset
      (((hc t x hx).mono hsub).mem_closure_image hx')
  have hs : ∀ t, MapsTo (Φ t) U U := by
    intro t x hx
    refine ⟨hf.stays t hx.1, fun h => hx.2 ?_⟩
    rw [← hinv t x hx.1]
    exact hcl _ _ (hf.stays t hx.1) h
  refine ⟨fun x hx => hf.start x hx.1, hs, fun x hx => hf.velocity x hx.1,
    hf.continuous.mono hU, ?_⟩
  have hpre : (Φ 1 ⁻¹' U) ∩ Ω = U := by
    ext x
    exact ⟨fun hx => ⟨hx.2, fun hy => hx.1.2 (hcl 1 _ hx.2 hy)⟩, fun hx => ⟨hs 1 hx, hU hx⟩⟩
  have hp := hf.preserves.restrict_preimage ho.measurableSet
  rw [Measure.restrict_restrict' hΩ.measurableSet, hpre,
      Measure.restrict_restrict_of_subset hU] at hp
  exact hp

end Comparison

/-- Analytic, topological and dynamical inputs for a single candidate.

The regular-open condition holds for the exterior of a solid with smooth
boundary. For a solid torus, the exactness input uses one real period per
field. The full flow hypothesis is imposed separately on each exterior.
It makes no assumption on a common exterior or on any difference of sets. -/
structure ExteriorData (μ : Measure E) (Ω : Set E) (fields : ι → E → E)
    (b : ι → E) (p : ι → H) : Prop where
  regular : interior (closure Ω) = Ω
  connected : IsPreconnected Ω
  far : Ω ∈ Bornology.cobounded E
  analytic : ∀ i, AnalyticOnNhd ℝ (fields i) Ω
  limit : ∀ i, Tendsto (fields i) (Bornology.cobounded E) (𝓝 (b i))
  exact_of_period_zero : ∀ c : ι → ℝ, ∑ i, c i • p i = 0 →
    ∃ u : E → ℝ, ∀ x ∈ Ω, HasGradientAt u (mix fields c x) x
  flow : ∀ c, ∃ Φ, FieldFlow μ Ω (mix fields c) Φ ∧
    (∀ t, ContinuousOn (Φ t) Ω) ∧ (∀ t x, x ∈ Ω → Φ (-t) (Φ t x) = x)

variable [ProperSpace E] [IsFiniteMeasureOnCompacts μ]
    {Ω' : Set E} {fields fields' : ι → E → E} {b : ι → E} {p p' : ι → H}

/-- One-sided inclusion. In the proof, G consists of all common points
where the fields agree on a neighbourhood. Analytic continuation on balls
makes this open set also relatively closed in the intersection. -/
theorem exterior_subset [Module.Finite ℝ H] (hdim : Module.finrank ℝ H < Fintype.card ι)
    (h : ExteriorData μ Ω fields b p) (h' : ExteriorData μ Ω' fields' b p')
    (hli : LinearIndependent ℝ b)
    (he : ∀ i, fields i =ᶠ[Bornology.cobounded E] fields' i) :
    Ω ⊆ Ω' := by
  let S := {x | x ∈ Ω ∩ Ω' ∧ ∀ i, fields i x = fields' i x}
  let G := interior S
  have ho : IsOpen Ω := h.regular ▸ isOpen_interior
  have ho' : IsOpen Ω' := h'.regular ▸ isOpen_interior
  have hsub : G ⊆ Ω ∩ Ω' := fun _ hx => (interior_subset hx : _ ∈ S).1
  have heq : ∀ i, EqOn (fields i) (fields' i) G :=
    fun i _ hx => (interior_subset hx : _ ∈ S).2 i
  have hrel : closure G ∩ (Ω ∩ Ω') ⊆ G := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (ho.inter ho') x hx.2
    obtain ⟨y, hy, hyG⟩ := mem_closure_iff.mp hx.1 _ Metric.isOpen_ball (Metric.mem_ball_self hr)
    refine interior_maximal (s := S) (t := Metric.ball x r) ?_ Metric.isOpen_ball
      (Metric.mem_ball_self hr)
    intro z hz
    refine ⟨hball hz, fun i => ?_⟩
    have han := (h.analytic i).mono (hball.trans inter_subset_left)
    have han' := (h'.analytic i).mono (hball.trans inter_subset_right)
    have hloc : fields i =ᶠ[𝓝 y] fields' i :=
      (isOpen_interior.eventually_mem hyG).mono fun _ hu => heq i hu
    exact han.eqOn_of_preconnected_of_eventuallyEq han' (convex_ball x r).isPreconnected hy hloc hz
  have hS : S ∈ Bornology.cobounded E :=
    inter_mem (inter_mem h.far h'.far) (eventually_all.mpr he)
  have hsmall : Bornology.IsBounded Gᶜ := by
    rw [show Gᶜ = closure Sᶜ from closure_compl.symm]
    exact (show Bornology.IsBounded Sᶜ by rwa [Bornology.isBounded_def, compl_compl]).closure
  let U := Ω \ closure G
  have hfinite : μ U ≠ ⊤ :=
    (hsmall.subset (show U ⊆ Gᶜ from fun _ hx hG => hx.2 (subset_closure hG))).measure_lt_top.ne
  have hflow : ∀ c, ∃ Φ, FieldFlow μ U (mix fields c) Φ := by
    intro c
    obtain ⟨Φ, hf, hc, hinv⟩ := h.flow c
    obtain ⟨Ψ, hg, _⟩ := h'.flow c
    have han : AnalyticOnNhd ℝ (mix fields c) Ω :=
      Finset.analyticOnNhd_fun_sum (f := fun i x => c i • fields i x) Finset.univ
        fun i _ => analyticOnNhd_const.smul (h.analytic i)
    have hs : EqOn (mix fields c) (mix fields' c) G := by
      intro x hx
      unfold mix
      exact Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (heq i hx)
    exact ⟨Φ, restrict_flow ho (hsub.trans inter_subset_left) hf hc hinv fun t _ hx =>
      (shared_orbits isOpen_interior hsub hrel han hs hf hg hx t).2⟩
  have hempty : U = ∅ := by
    by_contra hn
    refine hdim.not_ge (period_rank (p := p) h.connected h.far (ho.sdiff isClosed_closure)
      hfinite (nonempty_iff_ne_empty.mpr hn) diff_subset h.analytic h.limit hli ?_ hflow)
    intro c hc
    obtain ⟨u, hu⟩ := h.exact_of_period_zero c hc
    exact ⟨u, fun x hx => hu x hx.1⟩
  have hcl := (Set.diff_eq_empty.mp hempty).trans (closure_mono (hsub.trans inter_subset_right))
  exact (interior_maximal hcl ho).trans h'.regular.subset

/-- Two scalar-period exterior systems with independent applied fields
have the same exterior if the two vector responses agree off a bounded set.
No equality between their respective periods is required. -/
theorem two_field_uniqueness {F F' : Fin 2 → E → E} {a : Fin 2 → E} {q q' : Fin 2 → ℝ}
    (h : ExteriorData μ Ω F a q) (h' : ExteriorData μ Ω' F' a q')
    (hli : LinearIndependent ℝ a)
    (he : ∀ i, F i =ᶠ[Bornology.cobounded E] F' i) :
    Ω = Ω' := by
  have hdim : Module.finrank ℝ ℝ < Fintype.card (Fin 2) := by simp
  exact Subset.antisymm (exterior_subset hdim h h' hli he)
    (exterior_subset hdim h' h hli (fun i => (he i).symm))

end MagneticTorus
