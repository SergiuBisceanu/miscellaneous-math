import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# The positive-measure tangent argument

In the application U is the tangent space L after extending scalars, T x is
the adjoint action of x T x⁻¹, and the coordinate maps come from embeddings
of the local fields. We minimize over compact positive-measure subsets.
-/

namespace TriangularFiniteness
namespace Tangent

open MeasureTheory Filter Module
open scoped Topology Pointwise

variable {G K U Z : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup Z] [Module K Z]

/-- Sum of the images of 1 − T x on E. -/
noncomputable def directions (T : G → U →ₗ[K] U) (E : Set G) : Submodule K U :=
  ⨆ x ∈ E, LinearMap.range (LinearMap.id - T x)

theorem directions_le (T : G → U →ₗ[K] U) (E : Set G) (W : Submodule K U) :
    directions T E ≤ W ↔ ∀ x ∈ E, ∀ y, y - T x y ∈ W := by
  simp only [directions, iSup_le_iff]
  constructor
  · intro h x hx y
    exact h x hx ⟨y, rfl⟩
  · rintro h x hx _ ⟨y,rfl⟩
    exact h x hx y

theorem in_directions (T : G → U →ₗ[K] U) {E : Set G} {x : G} (hx : x ∈ E) (y : U) :
    y - T x y ∈ directions T E :=
  (directions_le T E _).mp le_rfl _ hx y

variable [Group G]

section Haar

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [μ.InnerRegularCompactLTTop]

/-- Every sufficiently small left translate overlaps E in positive measure. -/
theorem overlap {E : Set G} (hc : IsCompact E) (hp : 0 < μ E) :
    ∀ᶠ g in 𝓝 (1 : G), 0 < μ ((g • E) ∩ E) := by
  filter_upwards [eventually_nhds_one_measure_smul_diff_lt hc hc.isClosed hp.ne'
    (μ := μ)] with g hg
  rw [pos_iff_ne_zero]
  intro h
  have he := measure_inter_add_diff (μ := μ) (g • E) hc.measurableSet
  rw [h, zero_add, measure_smul] at he
  exact hg.ne he

variable [FiniteDimensional K U]

/-- Minimize the dimension, and use overlap to get invariance near the identity. -/
theorem minimal_invariant (ρ : G → U ≃ₗ[K] U) (T : G → U →ₗ[K] U)
    (cov : ∀ g x y, T (g*x) (ρ g y) = ρ g (T x y))
    {A : Set G} (meas : MeasurableSet A) (pos : 0 < μ A) :
    ∃ E ⊆ A, IsCompact E ∧ 0 < μ E ∧
      ∀ᶠ g in 𝓝 (1 : G), (directions T E).map (ρ g).toLinearMap = directions T E := by
  classical
  let P := fun n : ℕ => ∃ E ⊆ A, IsCompact E ∧ 0 < μ E ∧ finrank K (directions T E) = n
  have ex : ∃ n, P n := by
    obtain ⟨D,hD,hc,hp⟩ := meas.exists_lt_isCompact_of_ne_top (measure_ne_top μ A) pos
    exact ⟨_,D,hD,hc,hp,rfl⟩
  obtain ⟨E,hE,hc,hp,hd⟩ := Nat.find_spec ex
  refine ⟨E,hE,hc,hp,?_⟩
  filter_upwards [overlap μ hc hp] with g hg
  let D := (g • E) ∩ E
  have hc' : IsCompact (g • E) := hc.image (continuous_mul_left g)
  have hDE : D ⊆ E := Set.inter_subset_right
  have hmin : finrank K (directions T E) ≤ finrank K (directions T D) := by
    rw [hd]
    exact Nat.find_min' ex ⟨D,hDE.trans hE,hc'.inter hc,hg,rfl⟩
  have hsub : directions T D ≤ directions T E :=
    (directions_le T D _).mpr fun _ hx => in_directions T (hDE hx)
  have hmap : directions T D ≤ (directions T E).map (ρ g).toLinearMap := by
    apply (directions_le T D _).mpr
    rintro x ⟨⟨u,hu,rfl⟩,_⟩ y
    obtain ⟨z,rfl⟩ := (ρ g).surjective y
    exact ⟨_, in_directions T hu z, by
      change ρ g (z - T u z) = ρ g z - T (g * u) (ρ g z)
      rw [map_sub, cov]⟩
  have heq := Submodule.eq_of_le_of_finrank_le hsub hmin
  have hdim := (ρ g).finrank_map_eq (directions T E)
  exact (Submodule.eq_of_le_of_finrank_le hmap (hdim.le.trans hmin)).symm.trans heq

end Haar

/-- The subspace stabilizer is an open subgroup. Continuity of ρ is not needed. -/
theorem open_stabilizer [TopologicalSpace G] [ContinuousMul G]
    (ρ : G →* (U ≃ₗ[K] U)) (W : Submodule K U)
    (h : ∀ᶠ g in 𝓝 (1 : G), W.map (ρ g).toLinearMap = W) :
    ∃ V : Subgroup G, IsOpen (V : Set G) ∧ ∀ g ∈ V, ∀ y ∈ W, ρ g y ∈ W := by
  let V : Subgroup G := {
    carrier := {g | ∀ y, ρ g y ∈ W ↔ y ∈ W}
    one_mem' := by intro y; simp
    mul_mem' := by
      intro a b ha hb y
      rw [map_mul, LinearEquiv.mul_apply]
      exact (ha _).trans (hb _)
    inv_mem' := by
      intro a ha y
      have hh := (ha (ρ a⁻¹ y)).symm
      rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one] at hh
      exact hh
  }
  refine ⟨V,V.isOpen_of_mem_nhds (g := 1) ?_,fun _ hg y hy => (hg y).mpr hy⟩
  filter_upwards [h] with g hg
  intro y
  calc
    ρ g y ∈ W ↔ ρ g y ∈ W.map (ρ g).toLinearMap := by rw [hg]
    _ ↔ y ∈ W := by
      constructor
      · rintro ⟨z,hz,hzy⟩
        exact (ρ g).injective hzy ▸ hz
      · exact fun hy => ⟨y,hy,rfl⟩

variable {ι : Type*}

/-- Vectors supported on S under the given family of projections. -/
def supported (π : ι → U →ₗ[K] Z) (S : Finset ι) : Submodule K U where
  carrier := {y | ∀ i ∉ S, π i y = 0}
  zero_mem' := by intro i _; exact map_zero _
  add_mem' := by intro a b ha hb i hi; rw [map_add,ha i hi,hb i hi,add_zero]
  smul_mem' := by intro c a ha i hi; rw [map_smul,ha i hi,smul_zero]

/-- A direct proof with no semisimplicity assumption on the subgroup acting on U.
On a restricted set of coordinates, each projection of W is either zero or full.
In the zero case, 1−T forces the corresponding projection of the ambient space
to be zero too. In the full case we eliminate that coordinate using W. -/
theorem coordinate_elimination [Fintype ι] (V : Subgroup G) (ρ : G → U ≃ₗ[K] U)
    (π : ι → U →ₗ[K] Z) (separate : ∀ y, (∀ i, π i y = 0) → y = 0)
    (σ : ι → G → Z →ₗ[K] Z)
    (equiv : ∀ i g y, π i (ρ g y) = σ i g (π i y))
    (irr : ∀ i (D : Submodule K Z), (∀ g ∈ V, ∀ z ∈ D, σ i g z ∈ D) → D = ⊥ ∨ D = ⊤)
    (T : U →ₗ[K] U) (τ : ι → Z →ₗ[K] Z)
    (inter : ∀ i y, π i (T y) = τ i (π i y))
    (moves : ∀ i, ∃ z, τ i z ≠ z)
    (W : Submodule K U) (stable : ∀ g ∈ V, ∀ y ∈ W, ρ g y ∈ W)
    (dif : ∀ y, y - T y ∈ W) : W = ⊤ := by
  classical
  have reduce (S : Finset ι) : supported π S ≤ W := by
    induction S using Finset.induction_on with
    | empty =>
      intro y hy
      rw [separate y (fun i => hy i (by simp))]
      exact W.zero_mem
    | @insert i S hi ih =>
      let D := supported π (insert i S)
      have hd : ∀ g ∈ V, ∀ y ∈ D, ρ g y ∈ D := by
        intro g _ y hy j hj
        rw [equiv, hy j hj, map_zero]
      have hdif (y) (hy : y ∈ D) : y - T y ∈ D ⊓ W := by
        refine ⟨D.sub_mem hy ?_, dif y⟩
        intro j hj
        rw [inter, hy j hj, map_zero]
      have proj (A : Submodule K U) (ha : ∀ g ∈ V, ∀ y ∈ A, ρ g y ∈ A) :
          A.map (π i) = ⊥ ∨ A.map (π i) = ⊤ := by
        apply irr i
        rintro g hg _ ⟨y,hy,rfl⟩
        exact ⟨ρ g y,ha g hg y hy,equiv i g y⟩
      have match_coord (y) (hy : y ∈ D) : π i y ∈ (D ⊓ W).map (π i) := by
        rcases proj (D ⊓ W) (fun g hg z hz => ⟨hd g hg z hz.1,stable g hg z hz.2⟩)
          with hzero | htop
        · rcases proj D hd with hd0 | hd1
          · have hh : π i y ∈ D.map (π i) := ⟨y,hy,rfl⟩
            rwa [hzero, ← hd0]
          obtain ⟨z,hz⟩ := moves i
          have hz' : z ∈ D.map (π i) := hd1.symm ▸ Submodule.mem_top
          obtain ⟨u,hu,rfl⟩ := hz'
          have h : π i (u - T u) ∈ (D ⊓ W).map (π i) := ⟨_,hdif u hu,rfl⟩
          rw [hzero, Submodule.mem_bot, map_sub, inter, sub_eq_zero] at h
          exact (hz h.symm).elim
        · rw [htop]; exact Submodule.mem_top
      intro y hy
      obtain ⟨w,hw,heq⟩ := match_coord y hy
      have hrest : y - w ∈ supported π S := by
        intro j hj
        rw [map_sub, sub_eq_zero]
        by_cases h : j = i
        · exact h.symm ▸ heq.symm
        · have hj' : j ∉ insert i S := by simp [h,hj]
          rw [hy j hj',hw.1 j hj']
      simpa using W.add_mem (ih hrest) hw.2
  apply top_unique
  intro y _
  exact reduce Finset.univ (show y ∈ supported π Finset.univ from fun _ hi => (hi
    (Finset.mem_univ _)).elim)

section Fullness

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [μ.InnerRegularCompactLTTop] [FiniteDimensional K U] [Fintype ι]

/-- At fixed places, the derived directions on a positive-measure set generate U.
The coordinate actions must be irreducible on open subgroups, and T must act
nontrivially in every coordinate. The coordinate projections need only separate. -/
theorem tangent_full (ρ : G →* (U ≃ₗ[K] U)) (T : G → U →ₗ[K] U)
    (cov : ∀ g x y, T (g*x) (ρ g y) = ρ g (T x y))
    {A : Set G} (meas : MeasurableSet A) (pos : 0 < μ A)
    (π : ι → U →ₗ[K] Z) (separate : ∀ y, (∀ i, π i y = 0) → y = 0)
    (σ : ι → G → Z →ₗ[K] Z) (equiv : ∀ i g y, π i (ρ g y) = σ i g (π i y))
    (irr : ∀ V : Subgroup G, IsOpen (V : Set G) → ∀ i (D : Submodule K Z),
      (∀ g ∈ V, ∀ z ∈ D, σ i g z ∈ D) → D = ⊥ ∨ D = ⊤)
    (τ : ι → G → Z →ₗ[K] Z) (inter : ∀ i x y, π i (T x y) = τ i x (π i y))
    (moves : ∀ i, ∀ x ∈ A, ∃ z, τ i x z ≠ z)
    (J : Submodule K U) (dif : ∀ x ∈ A, ∀ y, y - T x y ∈ J) : J = ⊤ := by
  obtain ⟨E,hE,_,hp,hinv⟩ := minimal_invariant μ ρ T cov meas pos
  obtain ⟨V,hV,stable⟩ := open_stabilizer ρ (directions T E) hinv
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hp.ne'
  have all := coordinate_elimination V ρ π separate σ equiv (irr V hV)
    (T x) (fun i => τ i x) (fun i => inter i x) (fun i => moves i x (hE hx))
    (directions T E) stable (in_directions T hx)
  apply top_unique
  rw [← all]
  exact (directions_le T E J).mpr fun x hx => dif x (hE hx)

end Fullness

section Thinning

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [μ.InnerRegularCompactLTTop]

/-- Simultaneous thinning for a finite set of directions. All translates along
one common subsequence land in A on a single measurable set of positive measure. -/
theorem thin [Finite ι] {A : Set G} (meas : MeasurableSet A) (pos : 0 < μ A)
    (u : ι → ℕ → G) (tends : ∀ i, Tendsto (u i) atTop (𝓝 1)) :
    ∃ (φ : ℕ → ℕ) (E : Set G), StrictMono φ ∧ E ⊆ A ∧ MeasurableSet E ∧
      0 < μ E ∧ ∀ x ∈ E, ∀ i n, u i (φ n) * x ∈ A := by
  classical
  obtain ⟨D,hD,hc,hp⟩ := meas.exists_lt_isCompact_of_ne_top (measure_ne_top μ A) pos
  obtain ⟨ε,hε,sum⟩ := ENNReal.exists_pos_sum_of_countable' hp.ne' (ι × ℕ)
  let loss : G → Set G := fun g => (g * ·) ⁻¹' ((g • D) \ D)
  have mloss (g : G) : MeasurableSet (loss g) := by
    have hc' : IsCompact (g • D) := hc.image (continuous_mul_left g)
    exact (hc'.measurableSet.diff hc.measurableSet).preimage (continuous_mul_left g).measurable
  have bound (n : ℕ) : ∀ᶠ m in atTop, ∀ i, μ (loss (u i m)) < ε (i,n) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [(tends i).eventually (eventually_nhds_one_measure_smul_diff_lt hc hc.isClosed
      (hε (i,n)).ne' (μ := μ))] with m hm
    simpa only [loss, measure_preimage_mul] using hm
  choose N hN using fun n => eventually_atTop.1 (bound n)
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun n y => max (N (n+1)) (y+1))
  have mono : StrictMono φ := strictMono_nat_of_lt_succ fun n =>
    lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (le_max_right _ _)
  have large (n) : N n ≤ φ n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  let B : ι × ℕ → Set G := fun p => loss (u p.1 (φ p.2))
  have small : μ (⋃ p, B p) < μ D :=
    lt_of_le_of_lt (measure_iUnion_le B) (lt_of_le_of_lt
      (ENNReal.tsum_le_tsum (fun p => (hN p.2 _ (large p.2) p.1).le)) sum)
  refine ⟨φ, D \ ⋃ p, B p, mono, fun _ hx => hD hx.1,
    hc.measurableSet.diff (MeasurableSet.iUnion fun _ => mloss _),
    (tsub_pos_iff_lt.mpr small).trans_le le_measure_diff, ?_⟩
  intro x hx i n
  apply hD
  by_contra hn
  exact hx.2 (Set.mem_iUnion.mpr ⟨(i,n),⟨⟨x,hx.1,rfl⟩,hn⟩⟩)

end Thinning

section Derivative

variable {R : Type*} [Ring R] [Algebra K R] (m : G →* R)

/-- An exact rescaled commutator identity in the matrix algebra. Here c can be
p raised to the negative depth. -/
theorem rescale (c : K) (u t : G) :
    c • (m (u*t*u⁻¹*t⁻¹) - 1) =
    ((c • (m u - 1)) * m t - m t * (c • (m u - 1))) * m u⁻¹ * m t⁻¹ := by
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub,
    Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, sub_mul (m u) 1, mul_sub, one_mul, mul_one,
    sub_sub_sub_cancel_right, sub_mul, sub_mul, mul_assoc (m t) (m u) (m u⁻¹),
    ← map_mul m u u⁻¹, mul_inv_cancel, map_one, mul_one,
    ← map_mul m t t⁻¹, mul_inv_cancel, map_one, map_mul, map_mul, map_mul]

/-- Passing to the limit requires only convergence of the rescaled coefficients
and of the inverse matrices. -/
theorem derivative [TopologicalSpace R] [IsTopologicalRing R]
    (c : ℕ → K) (u : ℕ → G) (t : G) (X : R)
    (hu : Tendsto (fun n => m (u n)⁻¹) atTop (𝓝 1))
    (hx : Tendsto (fun n => c n • (m (u n) - 1)) atTop (𝓝 X)) :
    Tendsto (fun n => c n • (m (u n*t*(u n)⁻¹*t⁻¹) - 1))
      atTop (𝓝 (X - m t * X * m t⁻¹)) := by
  simp_rw [rescale m]
  have h := (((hx.mul (tendsto_const_nhds (x := m t))).sub
    ((tendsto_const_nhds (x := m t)).mul hx)).mul hu).mul (tendsto_const_nhds (x := m t⁻¹))
  rw [mul_one, sub_mul, mul_assoc X, ← map_mul, mul_inv_cancel, map_one, mul_one] at h
  exact h

/-- The fixed-coset condition for x and u*x puts the differentiated
commutator in H. No normality of H is required. -/
theorem translated_commutator (H : Subgroup G) (t x u : G)
    (hx : x*t*x⁻¹*t⁻¹ ∈ H) (hux : (u*x)*t*(u*x)⁻¹*t⁻¹ ∈ H) :
    u*(x*t*x⁻¹)*u⁻¹*(x*t*x⁻¹)⁻¹ ∈ H := by
  simpa [mul_assoc] using H.mul_mem hux (H.inv_mem hx)

/-- Along any common subsequence of good translates the derivative belongs to
the set of rescaled limits of elements of H. The ambient group can contain the
translating group as a proper subgroup, as it does at the fixed places. -/
theorem realized_derivative [TopologicalSpace R] [IsTopologicalRing R]
    (H : Subgroup G) (c : ℕ → K) (u : ℕ → G) (t x : G) (X : R)
    (hu : Tendsto (fun n => m (u n)⁻¹) atTop (𝓝 1))
    (hX : Tendsto (fun n => c n • (m (u n) - 1)) atTop (𝓝 X))
    (hx : x*t*x⁻¹*t⁻¹ ∈ H)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hux : ∀ n, (u (φ n)*x)*t*(u (φ n)*x)⁻¹*t⁻¹ ∈ H) :
    ∃ v : ℕ → G, (∀ n, v n ∈ H) ∧ Tendsto (fun n => c (φ n) • (m (v n) - 1)) atTop
      (𝓝 (X - m (x*t*x⁻¹) * X * m (x*t*x⁻¹)⁻¹)) :=
  ⟨fun n => u (φ n)*(x*t*x⁻¹)*(u (φ n))⁻¹*(x*t*x⁻¹)⁻¹,
    fun n => translated_commutator H t x _ hx (hux n),
    (derivative m c u (x*t*x⁻¹) X hu hX).comp hφ.tendsto_atTop⟩

end Derivative

section Spanning

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [μ.InnerRegularCompactLTTop] [FiniteDimensional K U] [Fintype ι]

/-- Version starting with approximations to a basis. The input about J is
needed only on individual basis directions realized along suitable subsequences. -/
theorem tangent_full_of_sequences {κ : Type*} [Finite κ]
    (ρ : G →* (U ≃ₗ[K] U)) (T : G → U →ₗ[K] U)
    (cov : ∀ g x y, T (g*x) (ρ g y) = ρ g (T x y))
    {A : Set G} (meas : MeasurableSet A) (pos : 0 < μ A)
    (π : ι → U →ₗ[K] Z) (separate : ∀ y, (∀ i, π i y = 0) → y = 0)
    (σ : ι → G → Z →ₗ[K] Z) (equiv : ∀ i g y, π i (ρ g y) = σ i g (π i y))
    (irr : ∀ V : Subgroup G, IsOpen (V : Set G) → ∀ i (D : Submodule K Z),
      (∀ g ∈ V, ∀ z ∈ D, σ i g z ∈ D) → D = ⊥ ∨ D = ⊤)
    (τ : ι → G → Z →ₗ[K] Z) (inter : ∀ i x y, π i (T x y) = τ i x (π i y))
    (moves : ∀ i, ∀ x ∈ A, ∃ z, τ i x z ≠ z)
    (J : Submodule K U) (b : Basis κ K U) (u : κ → ℕ → G)
    (tends : ∀ i, Tendsto (u i) atTop (𝓝 1))
    (realized : ∀ x ∈ A, ∀ i (φ : ℕ → ℕ), StrictMono φ → (∀ n, u i (φ n) * x ∈ A) →
      b i - T x (b i) ∈ J) : J = ⊤ := by
  classical
  letI : Fintype κ := Fintype.ofFinite κ
  obtain ⟨φ,E,hφ,hE,hm,hp,hgood⟩ := thin μ meas pos u tends
  apply tangent_full μ ρ T cov hm hp π separate σ equiv irr τ inter
    (fun i x hx => moves i x (hE hx)) J
  intro x hx y
  rw [← b.sum_repr y, map_sum, ← Finset.sum_sub_distrib]
  exact J.sum_mem fun i _ => by
    rw [map_smul, ← smul_sub]
    exact J.smul_mem _ (realized x (hE hx) i φ hφ (hgood x hx i))

end Spanning

end Tangent
end TriangularFiniteness
