import Mathlib.Algebra.Group.Subgroup.Finite
import TriangularFiniteness.Layers
import TriangularFiniteness.Tangent
import TriangularFiniteness.Retained
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Fixed words at a fixed set of places

For a compact family of parameters w, write f w x for the commutator with x.
We use an ultrafilter to freeze all finite congruence images at once. The limit
of the stabilizers need not have divergent index. The single-depth index
result is used on the approximating subgroups themselves.
-/

namespace TriangularFiniteness.FixedPlace
open MeasureTheory Filter Layers Module
open scoped Topology ENNReal

variable {G W C V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace W] [CompactSpace W]

section Compactness

variable (F : Filtration G C)

/-- At any fixed depth, a compact group has only finitely many subgroup images. -/
theorem freeze (normal : ∀ k, (F.K k).Normal)
    (H : ℕ → Subgroup G) (l : Ultrafilter ℕ) (k : ℕ) :
    ∃ B : Subgroup G, ∀ᶠ n in (l : Filter ℕ), H n ⊔ F.K k = B := by
  letI := normal k
  letI := (F.K k).quotient_finite_of_isOpen (F.isOpen k)
  letI : Finite (Subgroup (G ⧸ F.K k)) := Finite.of_injective
    (fun P : Subgroup (G ⧸ F.K k) => (P : Set (G ⧸ F.K k))) SetLike.coe_injective
  let q := QuotientGroup.mk' (F.K k)
  have ex : ∀ᶠ n in (l : Filter ℕ), ∃ B : Subgroup (G ⧸ F.K k), (H n).map q = B :=
    Eventually.of_forall fun _ => ⟨_,rfl⟩
  obtain ⟨B,hB⟩ := Ultrafilter.eventually_exists_iff.mp ex
  refine ⟨B.comap q, hB.mono fun n hn => ?_⟩
  rw [← hn, Subgroup.comap_map_eq, QuotientGroup.ker_mk']

omit [CompactSpace W] in
/-- The tube lemma makes congruence of the commutators uniform in x. -/
theorem uniform_congruence (f : W → G → G) (hf : Continuous (Function.uncurry f))
    (w : W) (k : ℕ) :
    ∀ᶠ v in 𝓝 w, ∀ x, (f v x)⁻¹ * f w x ∈ F.K k := by
  let d : W × G → G := fun p => (f p.1 p.2)⁻¹ * f w p.2
  have hc : Continuous d := hf.inv.mul (hf.comp (continuous_const.prodMk continuous_snd))
  have sub : ({w} : Set W) ×ˢ (Set.univ : Set G) ⊆ d ⁻¹' (F.K k : Set G) := by
    rintro ⟨v,x⟩ ⟨(rfl : v = w),_⟩
    simp [d]
  obtain ⟨U,T,ho,_,hw,ht,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    ((F.isOpen k).preimage hc) sub
  filter_upwards [ho.mem_nhds (hw (Set.mem_singleton w))] with v hv x
  exact h (show (v,x) ∈ U ×ˢ T from ⟨hv,ht (Set.mem_univ _)⟩)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]

/-- Compactness of the conjugate parameter and eventual constancy of the
finite images yield a closed limit J and retain the positive mass. -/
theorem compact_limit (normal : ∀ k, (F.K k).Normal)
    (f : W → G → G) (hf : Continuous (Function.uncurry f))
    (H : ℕ → Subgroup G) (w : ℕ → W) (l : Ultrafilter ℕ)
    {δ : ℝ≥0∞} (mass : ∀ n, δ ≤ μ {x | f (w n) x ∈ H n}) :
    ∃ (J : Subgroup G) (v : W), IsClosed (J : Set G) ∧ δ ≤ μ {x | f v x ∈ J} ∧
      ∀ k, ∀ᶠ n in (l : Filter ℕ), F.Approximates (H n) J k := by
  classical
  obtain ⟨v,_,hv⟩ := isCompact_univ.ultrafilter_le_nhds (l.map w) (by simp)
  have tend : Tendsto w (l : Filter ℕ) (𝓝 v) := hv
  choose B hB using freeze F normal H l
  let J := ⨅ k, B k
  have lower (k) : F.K k ≤ B k := by
    obtain ⟨n,hn⟩ := (hB k).exists
    rw [← hn]; exact le_sup_right
  have op (k) : IsOpen (B k : Set G) := Subgroup.isOpen_mono (lower k) (F.isOpen k)
  have cl : IsClosed (J : Set G) := by
    rw [show (J : Set G) = ⋂ k, (B k : Set G) by ext; simp [J]]
    exact isClosed_iInter fun k => (B k).isClosed_of_isOpen (op k)
  refine ⟨J,v,cl,?_,?_⟩
  · let A := fun k => {x | f v x ∈ B k}
    have ant : Antitone A := by
      intro i j hij x hx
      obtain ⟨n,hi,hj⟩ := ((hB i).and (hB j)).exists
      have h : B j ≤ B i := by
        rw [← hi,← hj]
        exact sup_le_sup_left (antitone_nat_of_succ_le F.descend hij) _
      exact h hx
    have hc : Continuous (f v) := hf.comp (continuous_const.prodMk continuous_id)
    have hm (k) : NullMeasurableSet (A k) μ := ((op k).preimage hc).nullMeasurableSet
    have hm' (k) : δ ≤ μ (A k) := by
      obtain ⟨n,hn,hu⟩ := ((hB k).and (tend.eventually (uniform_congruence F f hf v k))).exists
      refine (mass n).trans (measure_mono ?_)
      intro x hx
      have hh : f (w n) x ∈ B k := by rw [← hn]; exact Subgroup.mem_sup_left hx
      change f v x ∈ B k
      simpa using (B k).mul_mem hh (lower k (hu x))
    rw [show {x | f v x ∈ J} = ⋂ k, A k by ext; simp [A,J,Subgroup.mem_iInf]]
    exact ge_of_tendsto (tendsto_measure_iInter_atTop hm ant ⟨0,measure_ne_top μ _⟩)
      (Eventually.of_forall hm')
  · intro k
    letI := normal k
    let q := QuotientGroup.mk' (F.K k)
    filter_upwards [hB k] with n hn x hx
    have h : x ∈ B k := (iInf_le B k : J ≤ B k) hx
    have eq : ((H n).map q).comap q = B k := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', hn]
    rw [← eq] at h
    obtain ⟨y,hy,hy'⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp h)
    refine ⟨y,hy,?_⟩
    have hh : q (y⁻¹ * x) = 1 := by rw [map_mul,map_inv,hy',inv_mul_cancel]
    exact (QuotientGroup.eq_one_iff _).mp hh

end Compactness

section Model

variable [TopologicalSpace V] {K R U Z κ ι : Type*}
  [Field K] [Ring R] [Algebra K R] [TopologicalSpace R]
  [AddCommGroup U] [Module K U] [AddCommGroup Z] [Module K Z]
  {F : Filtration G C} {A : Coefficients F V} {f : W → G → G}

/-- Local matrix and representation data. V is the integral matrix lattice,
R the ambient matrix algebra over a splitting field K, and U the scalar
extension of the rational tangent space. The scalar condition expresses approximation of
an integral scalar by natural numbers after clearing one denominator.
Neither span equality for J nor an index estimate is assumed. -/
structure Model (A : Coefficients F V) (f : W → G → G)
    (K R U Z κ ι : Type*) [Field K] [Ring R] [Algebra K R] [TopologicalSpace R]
    [AddCommGroup U] [Module K U] [AddCommGroup Z] [Module K Z] where
  normal : ∀ k, (F.K k).Normal
  joint : Continuous (Function.uncurry f)
  M : G →* Rˣ
  cont : Continuous (fun x => (M x : R))
  word : W → Rˣ
  comm : ∀ w x, M (f w x) = M x * word w * (M x)⁻¹ * (word w)⁻¹
  faithfulM : Function.Injective M
  preserves : ∀ k u, u ∈ F.K k → ∀ w, f w u ∈ F.K k
  scale : ℕ → K
  inc : V → R
  inc_cont : Continuous inc
  read : ∀ k x, x ∈ F.K k → inc (A.v k x) = scale k • ((M x : R) - 1)
  L : U →ₗ[K] R
  inside : ∀ z ∈ A.limits ⊤, ∃ y, L y = inc z
  b : Basis κ K U
  integral : ∀ i, ∃ z ∈ A.limits ⊤, inc z = L (b i)
  faithful : Function.Injective inc
  scale_inc : ∀ z, inc (A.scale z) = F.p • inc z
  -- In each fixed precision the powering congruence preserves a coefficient
  -- at all sufficiently deep levels.
  digits : ∀ z (O : Set R), IsOpen O → inc z ∈ O → ∃ U ∈ 𝓝 (inc z), U ⊆ O ∧
    ∃ k : ℕ, ∀ m ≥ k, ∀ g ∈ F.K m, inc (A.v m g) ∈ U → inc (A.v (m+1) (g^F.p)) ∈ U
  -- A rational-linear retraction after splitting, e.g. coefficientwise
  -- projection to the ground field in a basis starting with 1.
  proj : R →+ R
  fixes : ∀ z, proj (inc z) = inc z
  scalar : ∀ (c : K) z, ∃ d : ℕ, (F.p ^ d) • proj (c • inc z) ∈
    closure (Set.range fun n : ℕ => n • inc z)
  ρ : G →* (U ≃ₗ[K] U)
  T : W → G → U →ₗ[K] U
  adj : ∀ w x y, let t := M x * word w * (M x)⁻¹
                 L (T w x y) = (t : R) * L y * (↑t⁻¹ : R)
  inj : Function.Injective L
  conj : ∀ g y, L (ρ g y) = (M g : R) * L y * (↑(M g)⁻¹ : R)
  π : ι → U →ₗ[K] Z
  separate : ∀ y, (∀ i, π i y = 0) → y = 0
  σ : ι → G → Z →ₗ[K] Z
  equiv : ∀ i g y, π i (ρ g y) = σ i g (π i y)
  irr : ∀ H : Subgroup G, IsOpen (H : Set G) → ∀ i (D : Submodule K Z),
    (∀ g ∈ H, ∀ z ∈ D, σ i g z ∈ D) → D = ⊥ ∨ D = ⊤
  τ : W → ι → G → Z →ₗ[K] Z
  inter : ∀ w i x y, π i (T w x y) = τ w i x (π i y)
  moves : ∀ w i x, ∃ z, τ w i x z ≠ z

namespace Model

variable (P : Model A f K R U Z κ ι)

omit [CompactSpace G] [CompactSpace W] [IsTopologicalGroup G] in
/-- Each basis vector is realized along actual group elements approaching one. -/
theorem approximants (i : κ) :
    ∃ (m : ℕ → ℕ) (u : ℕ → G), Tendsto m atTop atTop ∧ Tendsto u atTop (𝓝 1) ∧
      (∀ᶠ n in atTop, u n ∈ F.K (m n)) ∧
      Tendsto (fun n => P.scale (m n) • ((P.M (u n) : R) - 1)) atTop (𝓝 (P.L (P.b i))) := by
  classical
  obtain ⟨z,⟨m,y,hm,hy,good⟩,hz⟩ := P.integral i
  have pick (n : ℕ) : ∃ g : G, (∃ h ∈ (⊤ : Subgroup G), h ∈ F.K (m n) ∧
      A.v (m n) h = y n) → g ∈ F.K (m n) ∧ A.v (m n) g = y n := by
    by_cases h : ∃ h ∈ (⊤ : Subgroup G), h ∈ F.K (m n) ∧ A.v (m n) h = y n
    · obtain ⟨g,_,hg⟩ := h
      exact ⟨g,fun _ => hg⟩
    exact ⟨1,fun hh => (h hh).elim⟩
  choose u hu using pick
  have hg := good.mono fun n hn => hu n hn
  refine ⟨m,u,hm,?_,hg.mono (fun _ h => h.1),?_⟩
  · rw [tendsto_def]
    intro S hS
    obtain ⟨k,hk⟩ := F.small S hS
    filter_upwards [hg,hm.eventually (eventually_ge_atTop k)] with n hn h
    exact hk (antitone_nat_of_succ_le F.descend h hn.1)
  · rw [← hz]
    apply ((P.inc_cont.tendsto z).comp hy).congr'
    filter_upwards [hg] with n hn
    rw [Function.comp_apply,← hn.2,P.read _ _ hn.1]

omit [CompactSpace G] [CompactSpace W] [IsTopologicalGroup G] in
theorem comm_eq (w : W) (x u : G) :
    let t := P.M x * P.word w * (P.M x)⁻¹
    P.M (f w (u*x) * (f w x)⁻¹) = P.M u * t * (P.M u)⁻¹ * t⁻¹ := by
  simp [map_mul,P.comm,mul_assoc]

omit [CompactSpace G] [CompactSpace W] [IsTopologicalGroup G] in
theorem cov (w : W) (g x : G) (y : U) : P.T w (g*x) (P.ρ g y) = P.ρ g (P.T w x y) := by
  apply P.inj
  simp [P.adj,P.conj,map_mul,mul_assoc]

include P in
omit [CompactSpace G] [CompactSpace W] [IsTopologicalGroup G] in
/-- The cocycle formula and normality keep the translated commutator in
the original congruence layer. -/
theorem depth (k : ℕ) (u : G) (hu : u ∈ F.K k) (w : W) (x : G) :
    f w (u*x) * (f w x)⁻¹ ∈ F.K k := by
  have eq : f w (u*x) = u * f w x * u⁻¹ * f w u := by
    apply P.faithfulM
    simp [P.comm,mul_assoc]
  rw [eq,mul_assoc,mul_assoc,mul_assoc,← mul_assoc u⁻¹,← mul_assoc (f w x)]
  exact (F.K k).mul_mem hu ((P.normal k).conj_mem _
    ((F.K k).mul_mem ((F.K k).inv_mem hu) (P.preserves k u hu w)) _)

variable [T2Space R] [IsTopologicalRing R] [SeqCompactSpace V]

omit [CompactSpace G] [CompactSpace W] in
/-- Differentiate the two commutator conditions on a common subsequence.
Compactness of the integral lattice puts the result in the set of actual limits. -/
theorem differentiate (w : W) (x : G) (J : Subgroup G) (hx : f w x ∈ J)
    (i : κ) (m : ℕ → ℕ) (u : ℕ → G) (hm : Tendsto m atTop atTop)
    (hu : Tendsto u atTop (𝓝 1)) (deep : ∀ᶠ n in atTop, u n ∈ F.K (m n))
    (lim : Tendsto (fun n => P.scale (m n) • ((P.M (u n) : R) - 1))
      atTop (𝓝 (P.L (P.b i)))) (good : ∀ n, f w (u n * x) ∈ J) :
    P.L (P.b i - P.T w x (P.b i)) ∈ P.inc '' A.limits J := by
  let v := fun n => f w (u n * x) * (f w x)⁻¹
  have hj (n) : v n ∈ J := J.mul_mem (good n) (J.inv_mem hx)
  have hd : ∀ᶠ n in atTop, v n ∈ F.K (m n) :=
    deep.mono fun n hn => P.depth _ _ hn w x
  let t := P.M x * P.word w * (P.M x)⁻¹
  have hi : Tendsto (fun n => (Units.coeHom R) (P.M (u n))⁻¹) atTop (𝓝 1) := by
    have hh := (P.cont.tendsto 1).comp (show Tendsto (fun n => (u n)⁻¹) atTop (𝓝 1)
      from by simpa using hu.inv)
    simpa [Function.comp_def] using hh
  have h := Tangent.derivative (Units.coeHom R) (P.scale ∘ m) (P.M ∘ u) t (P.L (P.b i)) hi lim
  have hv : Tendsto (fun n => P.inc (A.v (m n) (v n))) atTop
      (𝓝 (P.L (P.b i - P.T w x (P.b i)))) := by
    rw [map_sub,P.adj]
    apply h.congr'
    filter_upwards [hd] with n hn
    rw [P.read _ _ hn]
    simp only [v,P.comm_eq]
    rfl
  obtain ⟨z,φ,hφ,hz⟩ := SeqCompactSpace.tendsto_subseq (fun n => A.v (m n) (v n))
  refine ⟨z,⟨m ∘ φ,_,hm.comp hφ.tendsto_atTop,hz,?_⟩,
    tendsto_nhds_unique ((P.inc_cont.tendsto z).comp hz) (hv.comp hφ.tendsto_atTop)⟩
  filter_upwards [hφ.tendsto_atTop.eventually hd] with n hn
  exact ⟨v (φ n),hj _,hn,rfl⟩

section Lattice

variable [FirstCountableTopology R]

omit [CompactSpace G] [CompactSpace W] [IsTopologicalGroup G] [T2Space R]
    [IsTopologicalRing R] [SeqCompactSpace V] [FirstCountableTopology R] in
/-- In a prescribed neighborhood, every sufficiently deep coefficient set
meets the neighborhood. Powering bridges the gaps in the realizing sequence. -/
theorem late {J : Subgroup G} {x : R} (hx : x ∈ P.inc '' A.limits J)
    {O : Set R} (ho : IsOpen O) (ho' : x ∈ O) :
    ∀ᶠ l in atTop, ∃ g ∈ J, g ∈ F.K l ∧ P.inc (A.v l g) ∈ O := by
  obtain ⟨z,⟨m,y,hm,hy,hg⟩,rfl⟩ := hx
  obtain ⟨U,hU,hsub,k,hk⟩ := P.digits z O ho ho'
  obtain ⟨i,⟨g,hJ,hd,he⟩,hi,hu⟩ := (hg.and ((hm.eventually (eventually_ge_atTop k)).and
    (((P.inc_cont.tendsto z).comp hy).eventually hU))).exists
  have h : P.inc (A.v (m i) g) ∈ U := by rw [he]; exact hu
  filter_upwards [eventually_ge_atTop (m i)] with l hl
  have step : ∃ t ∈ J, t ∈ F.K l ∧ P.inc (A.v l t) ∈ U := by
    induction l,hl using Nat.le_induction with
    | base => exact ⟨g,hJ,hd,h⟩
    | succ l hl ih =>
      obtain ⟨t,ht,ht',ht''⟩ := ih
      exact ⟨_,J.pow_mem ht F.p,(F.power l t ht').1,hk l (hi.trans hl) t ht' ht''⟩
  obtain ⟨t,ht,ht',ht''⟩ := step
  exact ⟨t,ht,ht',hsub ht''⟩

omit [CompactSpace G] [CompactSpace W] [IsTopologicalGroup G] [IsTopologicalRing R]
    [FirstCountableTopology R] in
theorem limit_mem {J : Subgroup G} {m : ℕ → ℕ} {u : ℕ → G} {x : R}
    (hm : Tendsto m atTop atTop) (hu : ∀ i, u i ∈ J) (hd : ∀ i, u i ∈ F.K (m i))
    (lim : Tendsto (fun i => P.inc (A.v (m i) (u i))) atTop (𝓝 x)) :
    x ∈ P.inc '' A.limits J := by
  obtain ⟨z,φ,hφ,hz⟩ := SeqCompactSpace.tendsto_subseq (fun i => A.v (m i) (u i))
  refine ⟨z,⟨m ∘ φ,_,hm.comp hφ.tendsto_atTop,hz,?_⟩,
    tendsto_nhds_unique ((P.inc_cont.tendsto z).comp hz) (lim.comp hφ.tendsto_atTop)⟩
  exact Eventually.of_forall fun i => ⟨u (φ i),hu _,hd _,rfl⟩

omit [CompactSpace G] [CompactSpace W] [IsTopologicalGroup G] [IsTopologicalRing R] in
theorem limits_closed (J : Subgroup G) : IsClosed (P.inc '' A.limits J) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨O,hO⟩ := (𝓝 x).exists_antitone_basis
  have pick (i : ℕ) : ∃ m ≥ i, ∃ g ∈ J, g ∈ F.K m ∧ P.inc (A.v m g) ∈ O i := by
    obtain ⟨D,hD,ho,hxD⟩ := mem_nhds_iff.mp (hO.mem i)
    obtain ⟨y,hy,h⟩ := mem_closure_iff.mp hx D ho hxD
    obtain ⟨m,hm,g,hg,hd,he⟩ := ((eventually_ge_atTop i).and (P.late h ho hy)).exists
    exact ⟨m,hm,g,hg,hd,hD he⟩
  choose m hm u hu hd ho using pick
  exact P.limit_mem (tendsto_atTop_mono hm tendsto_id) hu hd (hO.tendsto ho)

omit [CompactSpace G] [CompactSpace W] [IsTopologicalGroup G]
    [FirstCountableTopology R] [IsTopologicalRing R] in
theorem limits_zero (J : Subgroup G) : (0 : R) ∈ P.inc '' A.limits J := by
  apply P.limit_mem (m := id) (u := fun _ => 1) tendsto_id
    (fun _ => J.one_mem) (fun _ => Subgroup.one_mem _)
  simp [P.read]

omit [CompactSpace G] [CompactSpace W] [IsTopologicalGroup G] in
/-- Synchronize two limits and multiply their representatives. -/
theorem limits_add {J : Subgroup G} {x y : R}
    (hx : x ∈ P.inc '' A.limits J) (hy : y ∈ P.inc '' A.limits J) :
    x + y ∈ P.inc '' A.limits J := by
  obtain ⟨O,hO⟩ := (𝓝 x).exists_antitone_basis
  obtain ⟨D,hD⟩ := (𝓝 y).exists_antitone_basis
  have pick (i : ℕ) : ∃ m ≥ i, ∃ g ∈ J, ∃ h ∈ J, g ∈ F.K m ∧ h ∈ F.K m ∧
      P.inc (A.v m g) ∈ O i ∧ P.inc (A.v m h) ∈ D i := by
    obtain ⟨U,hu,ho,hU⟩ := mem_nhds_iff.mp (hO.mem i)
    obtain ⟨V,hv,hp,hV⟩ := mem_nhds_iff.mp (hD.mem i)
    obtain ⟨m,hm,⟨g,hg,hg',hg''⟩,h,hh,hh',hh''⟩ := ((eventually_ge_atTop i).and
      ((P.late hx ho hU).and (P.late hy hp hV))).exists
    exact ⟨m,hm,g,hg,h,hh,hg',hh',hu hg'',hv hh''⟩
  choose m hm g hg h hh dg dh ag ah using pick
  have tm : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have th : Tendsto h atTop (𝓝 1) := by
    rw [tendsto_def]
    intro S hS
    obtain ⟨k,hk⟩ := F.small S hS
    filter_upwards [tm.eventually (eventually_ge_atTop k)] with i hi
    exact hk (antitone_nat_of_succ_le F.descend hi (dh i))
  have hl := ((hO.tendsto ag).mul ((P.cont.tendsto 1).comp th)).add (hD.tendsto ah)
  simp only [map_one,Units.val_one,mul_one] at hl
  apply P.limit_mem (u := fun i => g i * h i) tm (fun i => J.mul_mem (hg i) (hh i))
    (fun i => (F.K _).mul_mem (dg i) (dh i))
  apply hl.congr'
  exact Eventually.of_forall fun i => by
    simp only [Function.comp_apply, P.read _ _ (dg i), P.read _ _ (dh i),
      P.read _ _ ((F.K _).mul_mem (dg i) (dh i)),map_mul,Units.val_mul,
      Algebra.smul_mul_assoc,← smul_add,sub_mul,one_mul,sub_add_sub_cancel]

omit [CompactSpace G] [CompactSpace W] [IsTopologicalGroup G] in
/-- Clear one scalar at a time after projection to the ground field, then
clear the sum with one exponent. No span-to-lattice assertion is an input. -/
theorem denominator (J : Subgroup G) (z : V)
    (hz : P.inc z ∈ Submodule.span K (P.inc '' A.limits J)) :
    ∃ d : ℕ, A.scale^[d] z ∈ A.limits J := by
  have ns (x : R) (hx : x ∈ P.inc '' A.limits J) (n : ℕ) :
      n • x ∈ P.inc '' A.limits J := by
    induction n with
    | zero => rw [zero_smul]; exact P.limits_zero J
    | succ n ih => rw [succ_nsmul]; exact P.limits_add ih hx
  have clear (x : R) (h : x ∈ Submodule.span K (P.inc '' A.limits J)) :
      ∃ d : ℕ, (F.p^d) • P.proj x ∈ P.inc '' A.limits J := by
    induction h using Submodule.closure_induction with
    | zero => exact ⟨0,by simp [P.limits_zero J]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      refine ⟨a+b, ?_⟩
      rw [map_add,smul_add]
      apply P.limits_add
      · rw [add_comm,pow_add,mul_smul]; exact ns _ ha _
      · rw [pow_add,mul_smul]; exact ns _ hb _
    | smul_mem c x hx =>
      obtain ⟨v,hv,rfl⟩ := hx
      obtain ⟨d,hd⟩ := P.scalar c v
      refine ⟨d,closure_minimal ?_ (P.limits_closed J) hd⟩
      rintro _ ⟨n,rfl⟩
      exact ns _ ⟨v,hv,rfl⟩ n
  obtain ⟨d,hd⟩ := clear _ hz
  have hs (i : ℕ) : P.inc (A.scale^[i] z) = (F.p^i) • P.inc z := by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply',P.scale_inc,ih,pow_succ',mul_smul]
  rw [P.fixes,← hs] at hd
  obtain ⟨v,hv,eq⟩ := hd
  exact ⟨d,P.faithful eq ▸ hv⟩

end Lattice

variable [FirstCountableTopology R] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] [Fintype ι] [Finite κ]
  [FiniteDimensional K U]

include P
omit [CompactSpace W] in
/-- A positive-measure commutator condition implies equality of the rational
spans in the form needed by saturation. -/
theorem clear (w : W) (J : Subgroup G) (closed : IsClosed (J : Set G))
    (mass : 0 < μ {x | f w x ∈ J}) :
    ∀ z ∈ A.limits ⊤, ∃ d : ℕ, A.scale^[d] z ∈ A.limits J := by
  classical
  let D := (Submodule.span K (P.inc '' A.limits J)).comap P.L
  have hc : Continuous (f w) := P.joint.comp (continuous_const.prodMk continuous_id)
  have meas : MeasurableSet {x | f w x ∈ J} := (closed.preimage hc).measurableSet
  choose m u hm hu hd hl using P.approximants
  have top : D = ⊤ := by
    refine Tangent.tangent_full_of_sequences μ P.ρ (P.T w) (P.cov w) meas mass
      P.π P.separate P.σ P.equiv P.irr (P.τ w) (P.inter w) (fun i x _ => P.moves w i x)
      D P.b u hu ?_
    intro x hx i φ hφ hh
    exact Submodule.subset_span (P.differentiate w x J hx i (m i ∘ φ) (u i ∘ φ)
      ((hm i).comp hφ.tendsto_atTop) ((hu i).comp hφ.tendsto_atTop)
      (hφ.tendsto_atTop.eventually (hd i)) ((hl i).comp hφ.tendsto_atTop) hh)
  intro z hz
  obtain ⟨y,hy⟩ := P.inside z hz
  apply P.denominator J z
  rw [← hy]
  exact (show y ∈ D by rw [top]; exact Submodule.mem_top)

variable [Finite C]

/-- Word decay, uniform over the compact family of parameters and all closed
stabilizers of sufficiently large index. This is the use of uniform_index
that rules out large approximating subgroups, even if the limit is open. -/
theorem decay {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ H : Subgroup G, IsClosed (H : Set G) → D ≤ H.index →
      ∀ w, μ {x | f w x ∈ H} < δ := by
  classical
  by_contra! h
  choose H hc hn w hw using h
  let l := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨J,v,hJ,mass,approx⟩ := compact_limit F μ P.normal f P.joint H w l hw
  obtain ⟨k,hk⟩ := A.uniform_index J (P.clear μ v J hJ (hδ.trans_le mass))
  have hg : ∀ᶠ n in (l : Filter ℕ), (F.K k).index < n :=
    (eventually_gt_atTop _).filter_mono (Ultrafilter.of_le _)
  obtain ⟨n,ha,hgt⟩ := ((approx (k+1)).and hg).exists
  exact hgt.not_ge ((hn n).trans (hk _ (hc n) ha).2)

end Model
end Model

section Actions

open Finset
variable {n : ℕ}

omit [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] in
/-- Stabilizer in one rational-prime group. -/
def stab (a : G →* Equiv.Perm (Fin n)) (x : Fin n) : Subgroup G where
  carrier := {g | a g x = x}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change a g x = x at hg
    change a h x = x at hh
    change a (g*h) x = x
    rw [map_mul,Equiv.Perm.mul_apply,hh,hg]
  inv_mem' := by
    intro g hg
    change a g x = x at hg
    change a g⁻¹ x = x
    rw [map_inv,Equiv.Perm.inv_eq_iff_eq,hg]

/-- On each factor a fixed marked word induces the indicated commutator.
The test for x is whether g⁻¹x is fixed. -/
structure Action (f : W → G → G) (t : Equiv.Perm (Fin n)) where
  a : G →* Equiv.Perm (Fin n)
  loc : ∀ x y, IsOpen {g | a g x = y}
  w : W
  comm : ∀ g x, a (f w g) (t x) = a g (t (a g⁻¹ x))

variable {f : W → G → G} {t : Equiv.Perm (Fin n)} (a : Action f t)
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

def event (x : Fin n) : Set G := {g | t (a.a g⁻¹ x) = a.a g⁻¹ x}

omit [TopologicalSpace W] [MeasurableSpace G] [BorelSpace G] [CompactSpace W] [CompactSpace G] in
theorem event_open (x : Fin n) : IsOpen (event a x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  have h := (a.loc x (a.a g⁻¹ x)).preimage continuous_inv
  filter_upwards [h.mem_nhds (show g ∈ (fun v : G => v⁻¹) ⁻¹'
    {v | a.a v x = a.a g⁻¹ x} from rfl)] with v hv
  change a.a v⁻¹ x = a.a g⁻¹ x at hv
  change t (a.a v⁻¹ x) = a.a v⁻¹ x
  rw [hv]
  exact hg

omit [TopologicalSpace W] [CompactSpace W] [CompactSpace G] [μ.IsHaarMeasure] in
/-- Summing over all origins gives the exact number of fixed letters. -/
theorem sum_events :
    (∑ x, μ (event a x)) = (#{x | t x = x} : ℝ≥0∞) := by
  have hm (x) := (event_open a x).measurableSet
  have count (g : G) : (∑ x, (event a x).indicator (1 : G → ℝ≥0∞) g) =
      (#{x | t x = x} : ℝ≥0∞) := by
    calc
      _ = ∑ x, if t (a.a g⁻¹ x) = a.a g⁻¹ x then (1 : ℝ≥0∞) else 0 := by
        classical
        exact sum_congr rfl fun x _ => by simp [Set.indicator,event]
      _ = ∑ x, if t x = x then (1 : ℝ≥0∞) else 0 :=
        Equiv.sum_comp (a.a g⁻¹) (fun x => if t x = x then (1 : ℝ≥0∞) else 0)
      _ = _ := sum_boole _ _
  calc
    _ = ∫⁻ g, ∑ x, (event a x).indicator (1 : G → ℝ≥0∞) g ∂μ := by
      rw [lintegral_finset_sum _ (fun x _ => measurable_one.indicator (hm x))]
      exact sum_congr rfl fun x _ => (lintegral_indicator_one (hm x)).symm
    _ = _ := by simp [count]

omit [TopologicalSpace W] [CompactSpace W] [CompactSpace G] [IsProbabilityMeasure μ] in
/-- Move a fixed letter to the origin by a left translation of Haar measure. -/
theorem event_bound (x : Fin n) {δ : ℝ≥0∞} (hδ : 0 < δ)
    (test : ∀ y, μ {g | f a.w g ∈ stab a.a y} < δ) : μ (event a x) < δ := by
  by_cases he : (event a x).Nonempty
  · obtain ⟨g,hg⟩ := he
    let y := a.a g⁻¹ x
    have hy : t y = y := hg
    rw [← measure_preimage_mul μ g (event a x)]
    refine lt_of_le_of_lt (measure_mono ?_) (test y)
    intro u hu
    change t (a.a (g*u)⁻¹ x) = a.a (g*u)⁻¹ x at hu
    rw [mul_inv_rev,map_mul,Equiv.Perm.mul_apply] at hu
    change a.a (f a.w u) y = y
    have hh := a.comm u y
    rw [hy,hu,← Equiv.Perm.mul_apply (a.a u) (a.a u⁻¹),← map_mul,mul_inv_cancel,map_one] at hh
    exact hh
  · rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty]
    exact hδ

omit [TopologicalSpace W] [CompactSpace W] [CompactSpace G] in
theorem letter_bound {ε : ℝ} (he : 0 < ε)
    (test : ∀ y, μ {g | f a.w g ∈ stab a.a y} < ENNReal.ofReal ε) :
    (#{x | t x = x} : ℝ) ≤ n * ε := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) he.le)).mp
  rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul' he.le]
  rw [← sum_events a μ]
  calc
    _ ≤ ∑ _x : Fin n, ENNReal.ofReal ε := sum_le_sum fun x _ =>
      (event_bound a μ x (ENNReal.ofReal_pos.mpr he) test).le
    _ = _ := by simp

end Actions

/-- A single prime factor at a fixed set of places. Its parameters are kept
inside the constructor so different primes may use different coefficient fields. -/
inductive Certified (G W : Type) [Group G] [TopologicalSpace G] (f : W → G → G) : Prop
  | model [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
      [MeasurableSpace G] [BorelSpace G] [TopologicalSpace W] [CompactSpace W]
      (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] [IsProbabilityMeasure μ]
      {V C K R U Z κ ι : Type}
      [Finite C] [TopologicalSpace V] [SeqCompactSpace V]
      [Field K] [Ring R] [Algebra K R] [TopologicalSpace R] [FirstCountableTopology R] [T2Space R] [IsTopologicalRing R]
      [AddCommGroup U] [Module K U] [FiniteDimensional K U] [AddCommGroup Z] [Module K Z]
      [Finite κ] [Fintype ι] {F : Filtration G C} {A : Coefficients F V}
      (P : Model A f K R U Z κ ι) : Certified G W f

/-- Components carry their compact groups, word maps and local matrix data. -/
structure Place where
  G : Type
  [grp : Group G]
  [top : TopologicalSpace G]
  W : Type
  f : W → G → G
  data : Certified G W f

attribute [local instance] Place.grp Place.top

namespace Place
open Finset
variable (P : Place)

theorem index_finite {n : ℕ} {t : Equiv.Perm (Fin n)}
    (a : Action P.f t) (x : Fin n) : Finite (P.G ⧸ stab a.a x) := by
  cases P.data with
  | model μ M =>
    exact (stab a.a x).quotient_finite_of_isOpen (a.loc x x)

/-- A bound for the actual permutation, independent of its degree and the
chosen compact parameter. -/
theorem rare (ε : ℝ) (he : 0 < ε) :
    ∃ D : ℕ, ∀ {n : ℕ} {t : Equiv.Perm (Fin n)} (a : Action P.f t),
      (∀ y, D ≤ (stab a.a y).index) → (#{x | t x = x} : ℝ) ≤ n * ε := by
  cases P.data with
  | model μ M =>
    obtain ⟨D,hD⟩ := M.decay μ (ENNReal.ofReal_pos.mpr he)
    refine ⟨D,fun a h => letter_bound a μ he fun y => ?_⟩
    exact hD (stab a.a y) ((stab a.a y).isClosed_of_isOpen (a.loc y y)) (h y) a.w

end Place

section Product

open Finset
variable {k N n : ℕ} {P : Fin k → Place} {t : Equiv.Perm (Fin n)}

/-- Actions of the product of the rational-prime groups. There are at most
N orbits, with representatives allowed to repeat. The transport of each
factor's orbits comes from normality and transitivity of the ambient action. -/
structure ProductAction (P : Fin k → Place) (N : ℕ) (t : Equiv.Perm (Fin n)) where
  action : ((i : Fin k) → (P i).G) →* Equiv.Perm (Fin n)
  part : ∀ i, Action (P i).f t
  restrict : ∀ i g, action (Pi.mulSingle i g) = (part i).a g
  rep : Fin N → Fin n
  cover : ∀ x, ∃ r g, action g (rep r) = x
  transport : ∀ i x y, ∃ (e : Equiv.Perm (Fin n)), e x = y ∧
    ∀ g, ∃ h, e ((part i).a g x) = (part i).a h y

/-- The compact closure at the fixed places. H is the ambient group,
the image of ι has the displayed finite right-coset cover, and each
rational-prime component is normal. The marked word stays fixed while
the finite transitive actions vary. -/
structure Ambient (P : Fin k → Place) (N : ℕ) (H : Type) [Group H] where
  ι : ((i : Fin k) → (P i).G) →* H
  normal : ∀ i, (ι.comp (MonoidHom.mulSingle (fun j => (P j).G) i)).range.Normal
  reps : Fin N → H
  cover : ∀ h, ∃ r g, ι g * reps r = h
  word : H
  w : ∀ i, (P i).W
  comm : ∀ i g, ι (Pi.mulSingle i ((P i).f (w i) g)) =
    ι (Pi.mulSingle i g) * word * (ι (Pi.mulSingle i g))⁻¹ * word⁻¹

/-- A finite continuous action realizing the given word. -/
structure Realization {H : Type} [Group H] (B : Ambient P N H) (t : Equiv.Perm (Fin n)) where
  a : H →* Equiv.Perm (Fin n)
  origin : Fin n
  trans : ∀ x y, ∃ h, a h x = y
  loc : ∀ i x y, IsOpen {g : (P i).G | a (B.ι (Pi.mulSingle i g)) x = y}
  marked : a B.word = t

/-- Derive the component actions, the number of orbits and the orbit
transports from the ambient group. -/
def Realization.product {H : Type} [Group H] {B : Ambient P N H}
    (T : Realization B t) : ProductAction P N t where
  action := T.a.comp B.ι
  part i := {
    a := (T.a.comp B.ι).comp (MonoidHom.mulSingle (fun j => (P j).G) i)
    loc := T.loc i
    w := B.w i
    comm := by
      intro g x
      change T.a (B.ι (Pi.mulSingle i ((P i).f (B.w i) g))) (t x) =
        T.a (B.ι (Pi.mulSingle i g)) (t (T.a (B.ι (Pi.mulSingle i g⁻¹)) x))
      rw [B.comm]
      have inv : Pi.mulSingle i g⁻¹ = (Pi.mulSingle i g : ∀ j, (P j).G)⁻¹ :=
        map_inv (MonoidHom.mulSingle (fun j => (P j).G) i) g
      simp [inv,Equiv.Perm.mul_apply,T.marked]
  }
  restrict _ _ := rfl
  rep r := T.a (B.reps r) T.origin
  cover x := by
    obtain ⟨h,hh⟩ := T.trans T.origin x
    obtain ⟨r,g,hg⟩ := B.cover h
    exact ⟨r,g,by rw [← hh,← hg,map_mul,Equiv.Perm.mul_apply]; rfl⟩
  transport i x y := by
    obtain ⟨h,hh⟩ := T.trans x y
    refine ⟨T.a h,hh,fun g => ?_⟩
    let j := B.ι.comp (MonoidHom.mulSingle (fun l => (P l).G) i)
    obtain ⟨u,hu⟩ := (B.normal i).conj_mem (j g) (show j g ∈ j.range from ⟨g,rfl⟩) h
    refine ⟨u,?_⟩
    change T.a h (T.a (j g) x) = T.a (j u) y
    change j u = h * j g * h⁻¹ at hu
    rw [hu,← hh,← Equiv.Perm.mul_apply,← map_mul,
      ← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel_right]

namespace ProductAction

variable (B : ProductAction P N t)

theorem move_index (i : Fin k) (x y : Fin n) :
    (stab (B.part i).a x).index ≤ (stab (B.part i).a y).index := by
  let a := (B.part i).a
  letI : MulAction (P i).G (Fin n) := MulAction.compHom (Fin n) a
  change (MulAction.stabilizer (P i).G x).index ≤ (MulAction.stabilizer (P i).G y).index
  rw [MulAction.index_stabilizer,MulAction.index_stabilizer]
  obtain ⟨e,_,h⟩ := B.transport i x y
  have maps : Set.MapsTo e (MulAction.orbit (P i).G x) (MulAction.orbit (P i).G y) := by
    rintro z ⟨g,rfl⟩
    obtain ⟨u,hu⟩ := h g
    exact ⟨u,hu.symm⟩
  exact Set.ncard_le_ncard_of_injOn e maps e.injective.injOn

/-- Map a product of possibly nonnormal coset spaces onto the letters.
No independence between the stabilizers at different primes is assumed. -/
theorem degree :
    n ≤ ∑ r : Fin N, ∏ i : Fin k, (stab (B.part i).a (B.rep r)).index := by
  classical
  let X := fun r i => (P i).G ⧸ stab (B.part i).a (B.rep r)
  haveI : ∀ r i, Finite (X r i) := fun r i => (P i).index_finite (B.part i) (B.rep r)
  let Y := Σ r : Fin N, ∀ i, X r i
  let lift := fun z : Y => fun i => Quotient.out (z.2 i)
  let image := fun z : Y => B.action (lift z) (B.rep z.1)
  have sur : Function.Surjective image := by
    intro x
    obtain ⟨r,g,rfl⟩ := B.cover x
    let z : Y := ⟨r, fun i => (g i : X r i)⟩
    have hh : g⁻¹ * lift z ∈ stab B.action (B.rep r) := by
      apply Subgroup.pi_mem_of_mulSingle_mem
      intro i
      change B.action (Pi.mulSingle i ((g i)⁻¹ * lift z i)) (B.rep r) = B.rep r
      rw [B.restrict]
      have h : (g i : X r i) = (lift z i : X r i) := (Quotient.out_eq (z.2 i)).symm
      exact QuotientGroup.eq.mp h
    change B.action (g⁻¹ * lift z) (B.rep r) = B.rep r at hh
    rw [map_mul,Equiv.Perm.mul_apply,map_inv,Equiv.Perm.inv_eq_iff_eq] at hh
    exact ⟨z,hh⟩
  have h := Nat.card_le_card_of_surjective image sur
  rwa [Nat.card_fin,show Nat.card Y = ∑ r, ∏ i, (stab (B.part i).a (B.rep r)).index by
    unfold Y
    rw [Nat.card_sigma]
    exact sum_congr rfl fun r _ => Nat.card_pi] at h

end ProductAction

/-- The product index bound forces one rational-prime factor to suffice.
The empty product is allowed and gives only bounded degree. -/
theorem product_decay (P : Fin k → Place) (N : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ d : ℕ, ∀ {n : ℕ} {t : Equiv.Perm (Fin n)}, ProductAction P N t → d ≤ n →
      (#{x | t x = x} : ℝ) ≤ n * ε := by
  classical
  choose D hD using fun i => (P i).rare ε he
  refine ⟨N * (∏ i, D i) + 1, ?_⟩
  intro n t a hn
  have large : ∃ i, ∀ y, D i ≤ (stab (a.part i).a y).index := by
    by_contra! h
    have le : n ≤ N * ∏ i, D i := by
      calc
        _ ≤ _ := a.degree
        _ ≤ ∑ _r : Fin N, ∏ i, D i := by
          apply sum_le_sum
          intro r _
          apply prod_le_prod'
          intro i _
          obtain ⟨x,hx⟩ := h i
          exact (a.move_index i _ x).trans hx.le
        _ = _ := by simp
    omega
  obtain ⟨i,hi⟩ := large
  exact hD i (a.part i) hi

end Product

/-- A fixed list of places and a bound on the index of the product of the
principal groups in the compact closure. -/
structure Profile where
  primes : ℕ
  places : Fin primes → Place
  orbits : ℕ
  H : Type
  [group : Group H]
  closure : Ambient places orbits H

attribute [local instance] Profile.group

open Retained

/-- For fixed cutoff, signature and proper word, there are finitely many
compact presentations after bounded-degree exceptions. The data concern the
ambient actions and the available local groups, with no fixed-letter bound. -/
def Presentations {I : Type*} (q : I → ℕ) (C : I → Cover) : Prop :=
  ∀ Q : ℕ, ∀ s : Fin 3 → ℕ, ∀ i : Fin 3, ∀ a : ℕ, 0 < a → a < s i →
    ∃ d m : ℕ, ∃ models : Fin m → Profile, ∀ j, q j ≤ Q → (C j).s = s → d ≤ (C j).n →
      ∃ r : Fin m, Nonempty (Realization (models r).closure ((C j).t i ^ a))

variable {I : Type*} {q : I → ℕ} {C₀ : I → Cover}

/-- The fixed-word hypothesis in Retained.Inputs follows from the presentations. -/
theorem fixed (p : Presentations q C₀)
    (Q : ℕ) (s : Fin 3 → ℕ) (i : Fin 3) (a : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ d : ℕ, ∀ j, q j ≤ Q → (C₀ j).s = s → d ≤ (C₀ j).n → Rare (C₀ j) ε i a := by
  classical
  by_cases hw : 0 < a ∧ a < s i
  · obtain ⟨d,m,M,hM⟩ := p Q s i a hw.1 hw.2
    choose N hN using fun r => product_decay (M r).places (M r).orbits ε he
    refine ⟨max d (Finset.univ.sup N),fun j hj hs hn _ _ => ?_⟩
    obtain ⟨r,⟨B⟩⟩ := hM j hj hs ((le_max_left _ _).trans hn)
    have hNr : N r ≤ (C₀ j).n :=
      (Finset.le_sup (f := N) (Finset.mem_univ r)).trans ((le_max_right _ _).trans hn)
    rw [fixedCount, Finset.sum_boole]
    exact hN r B.product hNr
  refine ⟨0,fun j _ hs _ ha hb => ?_⟩
  exact (hw ⟨ha,hs ▸ hb⟩).elim

/-- An interface for Theorem A with moving blocks, signature reduction and
the geometric presentations as its three inputs. -/
noncomputable def inputs (q : I → ℕ)
    (moving : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ j, Q < q j → ∀ i a, Rare (C₀ j) ε i a)
    (reduction : ∀ Q : ℕ, ∃ d k : ℕ, ∀ j, q j ≤ Q → d ≤ (C₀ j).n → ∀ i, (C₀ j).s i ≤ k)
    (p : Presentations q C₀) : Inputs I C₀ :=
  ⟨q,moving,reduction,fixed p⟩

end TriangularFiniteness.FixedPlace
