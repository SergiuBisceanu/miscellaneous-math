import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Sequences
import Mathlib.Algebra.Module.Basic

/-!
# Propagation through the congruence layers in §12

Index the filtration starting at any depth where powering preserves
the leading coefficient. In the application, K m = Γ ∩ (1 + p^(m+2) R)
and c m sends 1 + p^(m+2) X to X modulo p. This indexing works at two.
No approximating subgroup needs to be normal.
-/

open Filter
open scoped Topology

namespace TriangularFiniteness.Layers

/-- Only the values of the coefficient function on K m are used. -/
structure Filtration (G C : Type*) [Group G] [TopologicalSpace G] where
  K : ℕ → Subgroup G
  c : ℕ → G → C
  p : ℕ
  descend : ∀ m, K (m + 1) ≤ K m
  isOpen : ∀ m, IsOpen (K m : Set G)
  small : ∀ U ∈ 𝓝 (1 : G), ∃ m, (K m : Set G) ⊆ U
  coeff : ∀ m x y, x ∈ K m → y ∈ K m →
    (c m x = c m y ↔ x⁻¹ * y ∈ K (m+1))
  power : ∀ m x, x ∈ K m → x ^ p ∈ K (m+1) ∧ c (m+1) (x ^ p) = c m x

namespace Filtration

variable {G C : Type*} [Group G] [TopologicalSpace G] (F : Filtration G C)

/-- The leading coefficients of B at depth m. -/
def layer (B : Subgroup G) (m : ℕ) : Set C :=
  {z | ∃ x ∈ B, x ∈ F.K m ∧ F.c m x = z}

/-- The subgroup H realizes the image of J modulo K m. Only the inclusion
    from J to H is needed, even if the finite images actually agree. -/
def Approximates (H J : Subgroup G) (m : ℕ) : Prop :=
  ∀ x ∈ J, ∃ y ∈ H, y⁻¹ * x ∈ F.K m

theorem layer_mono (B : Subgroup G) : Monotone (F.layer B) := by
  apply monotone_nat_of_le_succ
  rintro m _ ⟨x, hx, h, rfl⟩
  exact ⟨x ^ F.p, B.pow_mem hx _, F.power m x h⟩

theorem layer_le_top (B : Subgroup G) (m : ℕ) : F.layer B m ⊆ F.layer ⊤ m := by
  rintro _ ⟨x, _, h, rfl⟩
  exact ⟨x, Subgroup.mem_top x, h, rfl⟩

/-- Every coefficient that ever appears persists. Finiteness of the
    coefficient space then gives simultaneous stabilization. -/
theorem stabilize [Finite C] (B : Subgroup G) :
    ∀ᶠ m in atTop, F.layer B m = ⋃ i, F.layer B i := by
  have he (z : C) : ∀ᶠ m in atTop, z ∈ (⋃ i, F.layer B i) → z ∈ F.layer B m := by
    by_cases hz : z ∈ ⋃ i, F.layer B i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      filter_upwards [eventually_ge_atTop i] with m hm
      exact fun _ => F.layer_mono B hm hi
    exact Eventually.of_forall fun _ h => (hz h).elim
  filter_upwards [eventually_all.mpr he] with m hm
  exact Set.Subset.antisymm (Set.subset_iUnion (F.layer B) m) (fun z hz => hm z hz)

/-- Comparing images modulo one step deeper compares the leading coefficients. -/
theorem layer_of_approx {J H : Subgroup G} {m : ℕ}
    (h : F.Approximates H J (m+1)) : F.layer J m ⊆ F.layer H m := by
  rintro _ ⟨x, hx, hxm, rfl⟩
  obtain ⟨y, hy, hyx⟩ := h x hx
  have hym : y ∈ F.K m := by
    simpa using (F.K m).mul_mem hxm ((F.K m).inv_mem (F.descend m hyx))
  exact ⟨y, hy, hym, (F.coeff m y x hym hxm).mpr hyx⟩

/-- At one depth k, equality propagates to all later depths because the
    ambient coefficients have stopped increasing. -/
theorem propagate {H : Subgroup G} {k : ℕ}
    (stable : ∀ m ≥ k, F.layer ⊤ m = F.layer ⊤ k)
    (start : F.layer H k = F.layer ⊤ k) :
    ∀ m ≥ k, F.layer H m = F.layer ⊤ m := by
  intro m hm
  refine Set.Subset.antisymm (F.layer_le_top _ _) ?_
  rw [stable m hm, ← start]
  exact F.layer_mono H hm

/-- Successively multiply corrections on the right, matching one coefficient
    at a time. This gives an approximation modulo every deeper subgroup. -/
theorem approximate_deeper {H : Subgroup G} {k : ℕ}
    (full : ∀ m ≥ k, F.layer H m = F.layer ⊤ m) :
    ∀ m ≥ k, F.Approximates H (F.K k) m := by
  intro m hm x hx
  induction m, hm using Nat.le_induction with
  | base => exact ⟨1, H.one_mem, by simpa using hx⟩
  | succ m hm ih =>
    obtain ⟨y, hy, hr⟩ := ih
    have hc : F.c m (y⁻¹ * x) ∈ F.layer H m := by
      rw [full m hm]
      exact ⟨_, Subgroup.mem_top _, hr, rfl⟩
    obtain ⟨z, hz, hzm, he⟩ := hc
    exact ⟨y * z, H.mul_mem hy hz, by
      rw [mul_inv_rev, mul_assoc]
      exact (F.coeff m z _ hzm hr).mp he⟩

variable [ContinuousMul G]

/-- Passing to the limit requires closedness, with no need to choose
    a coherent system of representatives. -/
theorem contains_of_approx {H J : Subgroup G}
    (closed : IsClosed (H : Set G)) (h : ∀ᶠ m in atTop, F.Approximates H J m) :
    J ≤ H := by
  intro x hx
  by_contra hn
  have hu : (fun y => x * y) ⁻¹' (H : Set G)ᶜ ∈ 𝓝 (1 : G) :=
    ((continuous_mul_left x).isOpen_preimage _ closed.isOpen_compl).mem_nhds
      (by simpa using hn)
  obtain ⟨k, hk⟩ := F.small _ hu
  obtain ⟨m, hm, ha⟩ := ((eventually_ge_atTop k).and h).exists
  obtain ⟨y, hy, hyx⟩ := ha x hx
  have anti : Antitone F.K := antitone_nat_of_succ_le F.descend
  have hinv := hk ((F.K k).inv_mem (anti hm hyx))
  change x * (y⁻¹ * x)⁻¹ ∉ H at hinv
  exact hinv (by simpa using hy)

/-- Equality at a *single* stabilized layer already forces containment. -/
theorem contains_of_one_layer {H : Subgroup G} {k : ℕ}
    (closed : IsClosed (H : Set G))
    (stable : ∀ m ≥ k, F.layer ⊤ m = F.layer ⊤ k)
    (start : F.layer H k = F.layer ⊤ k) : F.K k ≤ H :=
  F.contains_of_approx closed <| (eventually_ge_atTop k).mono
    fun m hm => F.approximate_deeper (F.propagate stable start) m hm

end Filtration
end TriangularFiniteness.Layers

namespace TriangularFiniteness.Layers.Filtration

variable {G C : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  (F : Filtration G C)

/-- Once J and Γ have the same stable coefficients, a single finite
    quotient of Γ suffices for *every* closed subgroup H. -/
theorem one_level [Finite C] {J : Subgroup G}
    (same : (⋃ i, F.layer J i) = ⋃ i, F.layer ⊤ i) :
    ∃ k : ℕ, ∀ H : Subgroup G, IsClosed (H : Set G) →
      F.Approximates H J (k+1) → F.K k ≤ H := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp ((F.stabilize J).and (F.stabilize ⊤))
  refine ⟨k, fun H hc ha => F.contains_of_one_layer hc ?_ ?_⟩
  · intro m hm
    exact (hk m hm).2.trans (hk k le_rfl).2.symm
  have he : F.layer J k = F.layer ⊤ k :=
    (hk k le_rfl).1.trans (same.trans (hk k le_rfl).2.symm)
  refine Set.Subset.antisymm (F.layer_le_top H k) ?_
  rw [← he]
  exact F.layer_of_approx ha

variable [CompactSpace G]

theorem finite_index (k : ℕ) : (F.K k).FiniteIndex := by
  letI := (F.K k).quotient_finite_of_isOpen (F.isOpen k)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- The order of the finite congruence quotient bounds the indices, including
    for a nonnormal approximating subgroup. -/
theorem uniform_index [Finite C] {J : Subgroup G}
    (same : (⋃ i, F.layer J i) = ⋃ i, F.layer ⊤ i) :
    ∃ k : ℕ, ∀ H : Subgroup G, IsClosed (H : Set G) →
      F.Approximates H J (k+1) → H.FiniteIndex ∧ H.index ≤ (F.K k).index := by
  obtain ⟨k, hk⟩ := F.one_level same
  letI := F.finite_index k
  exact ⟨k, fun H hc ha =>
    ⟨Subgroup.finiteIndex_of_le (hk H hc ha), Subgroup.index_antitone (hk H hc ha)⟩⟩

/-- The last contradiction in §12, for an arbitrary sequence of closed
    subgroups realizing the images of J at each fixed depth. -/
theorem not_tendsto_index [Finite C] {J : Subgroup G} (H : ℕ → Subgroup G)
    (same : (⋃ i, F.layer J i) = ⋃ i, F.layer ⊤ i)
    (closed : ∀ n, IsClosed (H n : Set G))
    (conv : ∀ m, ∀ᶠ n in atTop, F.Approximates (H n) J m) :
    ¬ Tendsto (fun n => (H n).index) atTop atTop := by
  intro hi
  obtain ⟨k, hk⟩ := F.uniform_index same
  obtain ⟨n, hn, hgt⟩ :=
    ((conv (k+1)).and (hi.eventually (eventually_gt_atTop (F.K k).index))).exists
  exact hgt.not_ge (hk _ (closed n) hn).2

end TriangularFiniteness.Layers.Filtration

namespace TriangularFiniteness.Layers

variable {G C V : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace V]

/-- Lift the leading coefficients to integral matrices. In the application,
    v m g is (g−1)/p^(m+2) when g ∈ K m, and scale is multiplication by p.
    The shift law is exact division of a coefficient divisible by p. -/
structure Coefficients (F : Filtration G C) (V : Type*) [TopologicalSpace V] where
  v : ℕ → G → V
  red : V → C
  locally_constant : ∀ a, IsOpen {z | red z = a}
  compatible : ∀ m g, g ∈ F.K m → red (v m g) = F.c m g
  scale : V → V
  inj : Function.Injective scale
  isOpenMap : IsOpenMap scale
  shift : ∀ m g z, g ∈ F.K m → v m g = scale z → g ∈ F.K (m+1) ∧ v (m+1) g = z

namespace Coefficients

variable {F : Filtration G C} (A : Coefficients F V)

/-- The set D(B) of limits of normalized coefficients at unbounded depth. -/
def limits (B : Subgroup G) : Set V :=
  {z | ∃ (m : ℕ → ℕ) (u : ℕ → V), Tendsto m atTop atTop ∧ Tendsto u atTop (𝓝 z) ∧
    ∀ᶠ i in atTop, ∃ g ∈ B, g ∈ F.K (m i) ∧ A.v (m i) g = u i}

theorem saturated (B : Subgroup G) (z : V) :
    A.scale z ∈ A.limits B → z ∈ A.limits B := by
  rintro ⟨m, u, hm, hu, h⟩
  letI : Nonempty V := ⟨z⟩
  have inv : Function.LeftInverse (Function.invFun A.scale) A.scale :=
    Function.leftInverse_invFun A.inj
  refine ⟨fun i => m i + 1, Function.invFun A.scale ∘ u,
    tendsto_atTop_mono (fun _ => Nat.le_succ _) hm, ?_, ?_⟩
  · rw [tendsto_def]
    intro s hs
    obtain ⟨U, hU, ho, hz⟩ := mem_nhds_iff.mp hs
    have hu' := hu ((A.isOpenMap U ho).mem_nhds (Set.mem_image_of_mem A.scale hz))
    filter_upwards [hu'] with i hi
    obtain ⟨x, hx, he⟩ := hi
    change Function.invFun A.scale (u i) ∈ s
    rw [← he, inv x]
    exact hU hx
  · have hopen : IsOpen (Set.range A.scale) := A.isOpenMap.isOpen_range
    have hr := hu (hopen.mem_nhds (Set.mem_range_self z))
    filter_upwards [h, hr] with i hi hi'
    obtain ⟨g, hg, hg', he⟩ := hi
    obtain ⟨x, hx⟩ := hi'
    change ∃ g ∈ B, g ∈ F.K (m i + 1) ∧ A.v (m i + 1) g = Function.invFun A.scale (u i)
    rw [← hx, inv x]
    exact ⟨g, hg, A.shift _ _ _ hg' (he.trans hx.symm)⟩

theorem clear_denominator (B : Subgroup G) (z : V) (d : ℕ) :
    A.scale^[d] z ∈ A.limits B → z ∈ A.limits B := by
  induction d with
  | zero => exact id
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact fun h => ih (A.saturated _ _ h)

/-- Reducing the limit set gives precisely the stable leading coefficients.
    One inclusion uses local constancy and the other sequential compactness. -/
theorem stable_image [SeqCompactSpace V] (B : Subgroup G) :
    A.red '' A.limits B = ⋃ i, F.layer B i := by
  ext a
  constructor
  · rintro ⟨z, ⟨m, u, _, hu, h⟩, rfl⟩
    have ho := (A.locally_constant (A.red z)).mem_nhds (show A.red z = A.red z from rfl)
    obtain ⟨i, ⟨g, hg, hg', he⟩, hi⟩ := (h.and (hu.eventually ho)).exists
    exact Set.mem_iUnion.mpr ⟨m i, g, hg, hg', by
      rw [← A.compatible _ _ hg', he]
      exact hi⟩
  · intro ha
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
    have h (i : ℕ) : a ∈ F.layer B (k+i) := F.layer_mono B (Nat.le_add_right k i) hk
    choose g hB hg hc using h
    obtain ⟨z, φ, hφ, hz⟩ := SeqCompactSpace.tendsto_subseq (fun i => A.v (k+i) (g i))
    have ho := (A.locally_constant (A.red z)).mem_nhds (show A.red z = A.red z from rfl)
    obtain ⟨i, hi⟩ := (hz.eventually ho).exists
    change A.red (A.v (k + φ i) (g (φ i))) = A.red z at hi
    rw [A.compatible _ _ (hg _), hc] at hi
    exact ⟨z, ⟨fun i => k + φ i, _, tendsto_atTop_mono (fun _ => Nat.le_add_left _ _)
      hφ.tendsto_atTop, hz, Eventually.of_forall (fun n => ⟨g (φ n), hB _, hg _, rfl⟩)⟩, hi.symm⟩

end Coefficients
end TriangularFiniteness.Layers

namespace TriangularFiniteness.Layers.Coefficients

variable {G C V : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace V]
  {F : Filtration G C} (A : Coefficients F V)

/-- The rational span input is expressed by clearing a power of p for
    each direction of Γ. Saturation removes the denominator. -/
theorem equal_limits (J : Subgroup G)
    (span : ∀ z ∈ A.limits ⊤, ∃ d : ℕ, A.scale^[d] z ∈ A.limits J) :
    A.limits J = A.limits ⊤ := by
  apply Set.Subset.antisymm
  · rintro z ⟨m, u, hm, hu, h⟩
    refine ⟨m, u, hm, hu, h.mono ?_⟩
    rintro i ⟨g, _, h₁, h₂⟩
    exact ⟨g, Subgroup.mem_top g, h₁, h₂⟩
  intro z hz
  obtain ⟨d, hd⟩ := span z hz
  exact A.clear_denominator J z d hd

variable [SeqCompactSpace V] [Finite C] [ContinuousMul G] [CompactSpace G]

theorem uniform_index (J : Subgroup G)
    (span : ∀ z ∈ A.limits ⊤, ∃ d : ℕ, A.scale^[d] z ∈ A.limits J) :
    ∃ k : ℕ, ∀ H : Subgroup G, IsClosed (H : Set G) →
      F.Approximates H J (k+1) → H.FiniteIndex ∧ H.index ≤ (F.K k).index := by
  apply F.uniform_index
  rw [← A.stable_image, ← A.stable_image, A.equal_limits J span]

theorem not_tendsto_index (J : Subgroup G) (H : ℕ → Subgroup G)
    (span : ∀ z ∈ A.limits ⊤, ∃ d : ℕ, A.scale^[d] z ∈ A.limits J)
    (closed : ∀ n, IsClosed (H n : Set G))
    (conv : ∀ m, ∀ᶠ n in atTop, F.Approximates (H n) J m) :
    ¬ Tendsto (fun n => (H n).index) atTop atTop := by
  apply F.not_tendsto_index H _ closed conv
  rw [← A.stable_image, ← A.stable_image, A.equal_limits J span]

end TriangularFiniteness.Layers.Coefficients

namespace TriangularFiniteness.Layers

variable {R : Type*} [Ring R]

private theorem linear_term (X : R) (n : ℕ) :
    ∃ Y : R, (1 + X) ^ n = 1 + n • X + X ^ 2 * Y := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨Y, hY⟩ := ih
    refine ⟨n • (1 : R) + Y * (1 + X), ?_⟩
    rw [pow_succ, hY, add_mul, add_mul, one_mul, mul_add (n • X),
      mul_one, smul_mul_assoc, add_smul, one_smul,
      mul_add (X ^ 2), mul_smul_comm, mul_one, pow_two, mul_assoc (X * X)]
    simp only [add_assoc, add_comm, add_left_comm]

/-- The powering congruence in an arbitrary associative ring, including
    matrices in residue characteristic two. No commutativity or cancellation
    of p is required. With k ≥ 1 the correction is a multiple of p. -/
theorem power_coeff (X : R) (p k : ℕ) :
    ∃ Y : R, (1 + (p ^ (k + 1)) • X) ^ p =
      1 + (p ^ (k + 2)) • (X + (p ^ k) • Y) := by
  obtain ⟨Z, hZ⟩ := linear_term ((p ^ (k + 1)) • X) p
  refine ⟨X ^ 2 * Z, ?_⟩
  rw [hZ, pow_two, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    smul_mul_assoc, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, pow_two,
    ← pow_add, ← pow_add, ← pow_succ', show k + 1 + (k + 1) = k + 2 + k by omega,
    add_assoc]

/-- At each depth used by the filtration the normalized coefficient is
    unchanged modulo p after taking the p-th power. -/
theorem power_layer (X : R) (p m : ℕ) :
    ∃ Y : R, (1 + (p ^ (m + 2)) • X) ^ p =
      1 + (p ^ (m + 3)) • (X + p • Y) := by
  obtain ⟨Y, h⟩ := power_coeff X p (m+1)
  exact ⟨(p ^ m) • Y, by rw [← mul_smul, ← pow_succ']; exact h⟩

end TriangularFiniteness.Layers

namespace TriangularFiniteness.Layers

variable {G R C : Type*} [Group G] [TopologicalSpace G] [Ring R]

/-- Concrete data for a congruence filtration. The monoid homomorphism
    sends g to its integral matrix. The only required arithmetic with the
    digits is unique division at a given depth and reduction modulo p. -/
structure Congruence (G R C : Type*) [Group G] [TopologicalSpace G] [Ring R] where
  M : G →* R
  p : ℕ
  K : ℕ → Subgroup G
  v : ℕ → G → R
  red : R → C
  read : ∀ m g, g ∈ K m → M g = 1 + (p ^ (m+2)) • (v m g)
  unique : ∀ m g X, M g = 1 + (p ^ (m+2)) • X → g ∈ K m ∧ v m g = X
  residue : ∀ X Y, red X = red Y ↔ ∃ Z, Y = X + p • Z
  isOpen : ∀ m, IsOpen (K m : Set G)
  small : ∀ U ∈ 𝓝 (1 : G), ∃ m, (K m : Set G) ⊆ U

namespace Congruence

variable (A : Congruence G R C)

theorem coefficient (m : ℕ) (g h : G) (hg : g ∈ A.K m) (hh : h ∈ A.K m) :
    A.red (A.v m g) = A.red (A.v m h) ↔ g⁻¹ * h ∈ A.K (m+1) := by
  rw [A.residue]
  constructor
  · rintro ⟨Z, hZ⟩
    refine (A.unique (m+1) (g⁻¹ * h) (A.M g⁻¹ * Z) ?_).1
    rw [map_mul, A.read m h hh, hZ, smul_add, ← add_assoc, ← A.read m g hg,
      mul_add, ← map_mul, inv_mul_cancel, map_one, mul_smul_comm, mul_smul_comm,
      ← mul_smul, ← pow_succ]
  · intro hn
    let W := A.v (m+1) (g⁻¹ * h)
    refine ⟨A.M g * W, (A.unique m h _ ?_).2⟩
    calc
      A.M h = A.M g * A.M (g⁻¹ * h) := by rw [← map_mul, mul_inv_cancel_left]
      _ = A.M g + (A.p ^ (m+3)) • (A.M g * W) := by
        rw [A.read _ _ hn, mul_add, mul_one, mul_smul_comm]
      _ = _ := by
        rw [smul_add, ← add_assoc, ← A.read _ _ hg, ← mul_smul, ← pow_succ]

/-- Matrix coefficients supply the powering and congruence tests required
    for propagation. -/
def filtration : Filtration G C where
  K := A.K
  c m g := A.red (A.v m g)
  p := A.p
  descend := by
    intro m g hg
    refine (A.unique m g (A.p • A.v (m+1) g) ?_).1
    rw [← mul_smul, ← pow_succ]
    exact A.read _ _ hg
  isOpen := A.isOpen
  small := A.small
  coeff := A.coefficient
  power := by
    intro m g hg
    obtain ⟨Y, hY⟩ := power_layer (A.v m g) A.p m
    have hm : A.M (g ^ A.p) = 1 + (A.p ^ (m+3)) • (A.v m g + A.p • Y) := by
      rw [map_pow, A.read _ _ hg, hY]
    obtain ⟨h, he⟩ := A.unique (m+1) (g ^ A.p) _ hm
    exact ⟨h, ((A.residue _ _).mpr ⟨Y, he⟩).symm⟩

/-- On the integral lattice the shift of a divisible coefficient follows
    from the same uniqueness of division. -/
def coefficients [TopologicalSpace R]
    (loc : ∀ a, IsOpen {z | A.red z = a})
    (inj : Function.Injective (fun z : R => A.p • z))
    (op : IsOpenMap (fun z : R => A.p • z)) :
    Coefficients A.filtration R where
  v := A.v
  red := A.red
  locally_constant := loc
  compatible := fun _ _ _ => rfl
  scale z := A.p • z
  inj := inj
  isOpenMap := op
  shift := by
    intro m g z hg hz
    apply A.unique
    change A.v m g = A.p • z at hz
    rw [A.read _ _ hg, hz, ← mul_smul, ← pow_succ]

end Congruence
end TriangularFiniteness.Layers
