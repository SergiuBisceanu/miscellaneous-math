import MoorePods.Sectors
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected

/-!
# The two segments in the first-visit proof

Lean numbers the dense sequence from zero, so the point with index n in
Lean is the point numbered n + 1 in the paper. All visit numbers below
are one-based. The sectors need only form an open partition off the pod.
-/

open Set TopologicalSpace
open scoped unitInterval

namespace MoorePods

variable {z : ℂ} {r : ℝ}

/-- The line segment between two points of the closed disk, with parameter in [0,1]. -/
noncomputable def chord (x y : Disk z r) : Path x y := by
  have inside (t : I) : Path.segment x.val y.val t ∈ Metric.closedBall z r := by
    apply (convex_closedBall z r).segment_subset x.property y.property
    rw [← Path.range_segment]
    exact mem_range_self t
  exact {
    toFun := fun t => ⟨Path.segment x.val y.val t, inside t⟩
    continuous_toFun := (Path.segment x.val y.val).continuous.subtype_mk inside
    source' := Subtype.ext (Path.segment x.val y.val).source
    target' := Subtype.ext (Path.segment x.val y.val).target }

namespace Question

variable {m : ℕ} {X : Type*} [TopologicalSpace X] (Q : Question m X) {p : ℕ → X}

/-- Number written in sector j at its first visit. -/
noncomputable def firstVisit (hp : DenseRange p) (j : Fin m) : ℕ := by
  classical
  exact Nat.find (hp.exists_mem_open (Q.isOpen j) (Q.nonempty j)) + 1

/-- The shortest complete prefix ends at the largest first visit. -/
theorem last_eq_max_firstVisit (hp : DenseRange p) :
    Q.last hp = Finset.univ.sup (Q.firstVisit hp) := by
  classical
  apply le_antisymm
  · apply Nat.find_min' (Q.eventually_complete hp)
    intro j
    have H := hp.exists_mem_open (Q.isOpen j) (Q.nonempty j)
    exact ⟨Nat.find H, Finset.le_sup (f := Q.firstVisit hp) (Finset.mem_univ j), Nat.find_spec H⟩
  · apply Finset.sup_le
    intro j _
    obtain ⟨i, hi, h⟩ := (Q.last_spec hp).1 j
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.find_min'
      (hp.exists_mem_open (Q.isOpen j) (Q.nonempty j)) h) hi)

/-- At the last visit exactly the other m − 1 sectors have already been met. -/
theorem last_sector (hm : 3 ≤ m) (hp : DenseRange p) {n : ℕ} (hk : Q.last hp = n + 1) :
    ∃ a, p n ∈ Q.sector a ∧ ∀ j, (∃ i < n, p i ∈ Q.sector j) ↔ j ≠ a := by
  classical
  letI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (Q.firstVisit hp)
  have H := hp.exists_mem_open (Q.isOpen a) (Q.nonempty a)
  have hn : n = Nat.find H := Nat.succ.inj
    (hk.symm.trans ((Q.last_eq_max_firstVisit hp).trans ha))
  have mem : p n ∈ Q.sector a := hn.symm ▸ Nat.find_spec H
  have spec := Q.last_spec hp
  rw [hk] at spec
  refine ⟨a, mem, fun j => ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi, hij⟩ rfl
    exact Q.first_in_sector spec.1 (spec.2 n n.lt_succ_self) mem i hi hij
  · intro neq
    obtain ⟨i, hi, hij⟩ := spec.1 j
    exact ⟨i, (Nat.le_of_lt_succ hi).lt_of_ne (fun e => neq (Q.unique (e ▸ hij) mem)), hij⟩

/-- A connected set disjoint from the pod stays in any sector it meets. -/
theorem stays_in_sector {K : Set X} (conn : IsPreconnected K) (avoids : Disjoint K Q.wall)
    {a : Fin m} (meets : (K ∩ Q.sector a).Nonempty) : K ⊆ Q.sector a := by
  let rest := ⋃ j ∈ ({a} : Set (Fin m))ᶜ, Q.sector j
  have op : IsOpen rest := isOpen_biUnion (fun j _ => Q.isOpen j)
  apply conn.subset_left_of_subset_union (Q.isOpen a) op _ _ meets
  · refine disjoint_left.mpr ?_
    intro x xa hx
    obtain ⟨j, hj, xj⟩ := mem_iUnion₂.mp hx
    exact hj (Q.unique xj xa)
  · intro x xK
    obtain ⟨j, hj⟩ := (Q.covers x).mp (disjoint_left.mp avoids xK)
    by_cases h : j = a
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, h, hj⟩)

/-- The first hit exists by compactness, including a possible hit at time zero. -/
theorem first_hit {x y : X} (γ : Path x y) (hits : ∃ t, γ t ∈ Q.wall) :
    ∃ t : I, IsLeast (γ ⁻¹' Q.wall) t := by
  have closed : IsClosed Q.wall := by
    apply isOpen_compl_iff.mp
    have eq : Q.wallᶜ = ⋃ j, Q.sector j := by
      ext w
      exact (Q.covers w).trans mem_iUnion.symm
    rw [eq]
    exact isOpen_iUnion Q.isOpen
  exact (closed.preimage γ.continuous).isCompact.exists_isLeast hits

/-- A path from the new sector to an earlier point must meet the pod. -/
theorem must_hit {a : Fin m} {x y : X} (γ : Path x y)
    (hx : x ∈ Q.sector a) (hy : y ∉ Q.sector a) : ∃ t, γ t ∈ Q.wall := by
  by_contra miss
  have avoids : Disjoint (range γ) Q.wall := by
    apply disjoint_left.mpr
    rintro _ ⟨t, rfl⟩ hit
    exact miss ⟨t, hit⟩
  exact hy (Q.stays_in_sector (isPreconnected_range γ.continuous) avoids
    ⟨x, ⟨0, γ.source⟩, hx⟩ ⟨1, γ.target⟩)

/-- Before the first contact, membership in each sector is constant. -/
theorem same_sector_before {x y : X} (γ : Path x y) {s t : I}
    (ht : IsLeast (γ ⁻¹' Q.wall) t) (lt : s < t) (a : Fin m) :
    x ∈ Q.sector a ↔ γ s ∈ Q.sector a := by
  have miss : Disjoint (γ '' Iic s) Q.wall := by
    apply disjoint_left.mpr
    rintro _ ⟨u, hu, rfl⟩ hit
    exact (hu.trans_lt lt).not_ge (ht.2 hit)
  have part := Q.stays_in_sector (isPreconnected_Iic.image γ γ.continuous.continuousOn)
    miss (a := a)
  have start : x ∈ γ '' Iic s := ⟨0, unitInterval.nonneg s, γ.source⟩
  have stop : γ s ∈ γ '' Iic s := ⟨s, mem_Iic.mpr le_rfl, rfl⟩
  exact ⟨fun h => part ⟨x, start, h⟩ stop, fun h => part ⟨γ s, stop, h⟩ start⟩

/-- If the segment meets T before U, that first contact and hence all of T
lie in the sector of U where the segment starts. -/
theorem inside_at_first (T U : Question m X) (h : Disjoint T.wall U.wall)
    {x y : X} (γ : Path x y) {a : Fin m} (hx : x ∈ U.sector a)
    {s t : I} (hs : IsLeast (γ ⁻¹' T.wall) s) (ht : IsLeast (γ ⁻¹' U.wall) t)
    (lt : s < t) : T.wall ⊆ U.sector a := by
  exact U.stays_in_sector T.connected.isPreconnected h
    ⟨γ s, hs.1, (U.same_sector_before γ ht lt a).mp hx⟩

/-- Left panel. The segment to the first point has first contacts with both pods.
The order of these contacts puts one pod inside the new sector of the other. -/
theorem first_segment (T U : Question m (Disk z r)) (h : Disjoint T.wall U.wall)
    {x y : Disk z r} {a b : Fin m} (xa : x ∈ T.sector a) (xb : x ∈ U.sector b)
    (ya : y ∉ T.sector a) (yb : y ∉ U.sector b) :
    T.wall ⊆ U.sector b ∨ U.wall ⊆ T.sector a := by
  let γ := chord x y
  obtain ⟨s, hs⟩ := T.first_hit γ (T.must_hit γ xa ya)
  obtain ⟨t, ht⟩ := U.first_hit γ (U.must_hit γ xb yb)
  rcases lt_trichotomy s t with lt | eq | gt
  · exact Or.inl (inside_at_first T U h γ xb hs ht lt)
  · subst t
    exact (disjoint_left.mp h hs.1 ht.1).elim
  · exact Or.inr (inside_at_first U T h.symm γ xa ht hs gt)

/-- Right panel. Start outside S and stop upon first reaching U.
The stopped segment misses T, even when it has length zero. -/
theorem return_segment (T U : Question m (Disk z r)) (h : Disjoint T.wall U.wall)
    {a : Fin m} (inside : T.wall ⊆ U.sector a)
    {x y : Disk z r} (hx : x ∉ U.sector a) (hy : y ∈ U.wall) :
    ∃ t : I, IsLeast (chord x y ⁻¹' U.wall) t ∧ Disjoint (chord x y '' Iic t) T.wall := by
  let γ := chord x y
  obtain ⟨t, ht⟩ := U.first_hit γ ⟨1, γ.target.symm ▸ hy⟩
  refine ⟨t, ht, disjoint_left.mpr ?_⟩
  rintro _ ⟨s, hs, rfl⟩ hit
  rcases (mem_Iic.mp hs).eq_or_lt with eq | lt
  · subst s
    exact disjoint_left.mp h hit ht.1
  exact hx ((U.same_sector_before γ ht lt a).mpr (inside hit))

/-- Adjoining the stopped segments to U puts all earlier points in one sector
of T. The index set may include points on U. -/
theorem earlier_together (T U : Question m (Disk z r)) (h : Disjoint T.wall U.wall)
    {a : Fin m} (inside : T.wall ⊆ U.sector a)
    {q : ℕ → Disk z r} {n : ℕ} (miss : ∀ i < n, q i ∉ U.sector a) :
    ∃ b, ∀ i < n, q i ∈ T.sector b := by
  obtain ⟨y, hy⟩ := U.connected.nonempty
  obtain ⟨b, hb⟩ := (T.covers y).mp (disjoint_left.mp h.symm hy)
  refine ⟨b, ?_⟩
  intro i hi
  let γ := chord (q i) y
  obtain ⟨t, hit, avoids⟩ := return_segment T U h inside (miss i hi) hy
  have conn : IsPreconnected (U.wall ∪ γ '' Iic t) :=
    U.connected.isPreconnected.union (γ t) hit.1 ⟨t, mem_Iic.mpr le_rfl, rfl⟩
      (isPreconnected_Iic.image γ γ.continuous.continuousOn)
  exact T.stays_in_sector conn (disjoint_union_left.mpr ⟨h.symm, avoids⟩)
    ⟨y, Or.inl hy, hb⟩ (Or.inr ⟨0, unitInterval.nonneg t, γ.source⟩)

/-- At least two sectors must already have been visited. -/
theorem earlier_two (hm : 3 ≤ m) (hp : DenseRange p) {n : ℕ} (hk : Q.last hp = n + 1) :
    ∃ b c, b ≠ c ∧ (∃ i < n, p i ∈ Q.sector b) ∧ (∃ i < n, p i ∈ Q.sector c) := by
  obtain ⟨a, _, visits⟩ := Q.last_sector hm hp hk
  have two : 1 < (Finset.univ.erase a).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨b, c, hb, hc, hbc⟩ := Finset.one_lt_card_iff.mp two
  exact ⟨b, c, hbc, (visits b).mpr (Finset.mem_erase.mp hb).1,
    (visits c).mpr (Finset.mem_erase.mp hc).1⟩

private theorem contradiction_of_inside (T U : Question m (Disk z r)) (hm : 3 ≤ m)
    {q : ℕ → Disk z r} (hp : DenseRange q) {n : ℕ} (hk : T.last hp = n + 1)
    (h : Disjoint T.wall U.wall) {a : Fin m} (inside : T.wall ⊆ U.sector a)
    (miss : ∀ i < n, q i ∉ U.sector a) : False := by
  obtain ⟨d, all⟩ := earlier_together T U h inside miss
  obtain ⟨b, c, ne, ⟨i, hi, ib⟩, ⟨j, hj, jc⟩⟩ := T.earlier_two hm hp hk
  exact ne ((T.unique ib (all i hi)).trans (T.unique jc (all j hj)).symm)

/-- The geometric proof that two disjoint pods have different final visits. -/
theorem last_ne_by_segments (T U : Question m (Disk z r)) (hm : 3 ≤ m)
    {q : ℕ → Disk z r} (hp : DenseRange q) (h : Disjoint T.wall U.wall) :
    T.last hp ≠ U.last hp := by
  intro eq
  cases hk : T.last hp with
  | zero =>
    have done := (T.last_spec hp).1
    rw [hk] at done
    obtain ⟨i, hi, _⟩ := done ⟨0, by omega⟩
    exact Nat.not_lt_zero _ hi
  | succ n =>
    have hk' := eq.symm.trans hk
    obtain ⟨a, ha, va⟩ := T.last_sector hm hp hk
    obtain ⟨b, hb, vb⟩ := U.last_sector hm hp hk'
    have missT (i) (hi : i < n) (mem : q i ∈ T.sector a) : False :=
      (va a).mp ⟨i, hi, mem⟩ rfl
    have missU (i) (hi : i < n) (mem : q i ∈ U.sector b) : False :=
      (vb b).mp ⟨i, hi, mem⟩ rfl
    obtain ⟨_, _, _, ⟨i, hi, _⟩, _⟩ := T.earlier_two hm hp hk
    have pos := Nat.zero_lt_of_lt hi
    -- In the paper q n is p_k and q 0 is p_1.
    rcases first_segment T U h ha hb (missT 0 pos) (missU 0 pos) with hT | hU
    · exact contradiction_of_inside T U hm hp hk h hT missU
    · exact contradiction_of_inside U T hm hp hk' h.symm hU missT

end Question
end MoorePods
