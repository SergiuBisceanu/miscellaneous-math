import Schedules.Upper
import Schedules.Harfe.apply_cubical_sperner

/-!
# The dimension obstruction and the family of Lipschitz tests

We use the distances to the images of the lower faces. Instead of dividing by
a second distance, we fill an open rectangle whose side lengths are the
positive minima on the upper faces. Hausdorff dimension then gives the
obstruction even for countably many arrays and arbitrary subsets of charts.
-/

open Set Metric
open scoped NNReal ENNReal unitInterval Topology

noncomputable section
namespace Schedules.Lower

abbrev Cube (ι : Type*) := ι → I

variable {ι : Type*} [Fintype ι] {Y : Type*} [MetricSpace Y]

/-- Transfer harfe's fixed point theorem to a cube with an arbitrary finite index type. -/
theorem fixedPoint (f : Cube ι → Cube ι) (hf : Continuous f) : ∃ z, f z = z := by
  let e := Fintype.equivFin ι
  let a : @Harfe.unit_cube (Fintype.card ι) → Cube ι :=
    fun x i => ⟨x.1 (e i), x.2.1 (e i), x.2.2 (e i)⟩
  let b : Cube ι → @Harfe.unit_cube (Fintype.card ι) :=
    fun z => ⟨fun i => (z (e.symm i)).1, fun i => (z (e.symm i)).2.1,
      fun i => (z (e.symm i)).2.2⟩
  have ha : Continuous a :=
    continuous_pi fun i => ((continuous_apply (e i)).comp continuous_subtype_val).subtype_mk _
  have hb : Continuous b :=
    (continuous_pi fun i => (continuous_apply (e.symm i)).subtype_val).subtype_mk _
  obtain ⟨x, hx⟩ := Harfe.fixed_point_unit_cube ⟨b ∘ f ∘ a, hb.comp (hf.comp ha)⟩
  change b (f (a x)) = x at hx
  refine ⟨a x, ?_⟩
  have hab : ∀ z, a (b z) = z := by
    intro z
    ext i
    simp [a, b]
  exact (hab _).symm.trans (congrArg a hx)

/-- A form of the Poincaré–Miranda theorem with strict boundary inequalities. -/
theorem hits (f : Cube ι → ι → ℝ) (hf : Continuous f) (w : ι → ℝ)
    (lo : ∀ z i, z i = 0 → f z i < w i)
    (hi : ∀ z i, z i = 1 → w i < f z i) : w ∈ range f := by
  let T : Cube ι → Cube ι := fun z i =>
    projIcc 0 1 zero_le_one ((z i : ℝ) + w i - f z i)
  have hc : Continuous T := by
    apply continuous_pi
    intro i
    exact continuous_projIcc.comp (((continuous_apply i).subtype_val.add
      continuous_const).sub ((continuous_apply i).comp hf))
  obtain ⟨z, hz⟩ := fixedPoint T hc
  refine ⟨z, funext fun i => ?_⟩
  have H := congrFun hz i
  simp only [T] at H
  have H' := congrArg Subtype.val H
  rw [coe_projIcc] at H'
  rcases le_total ((z i : ℝ) + w i - f z i) 0 with h | h
  · have h0 := lo z i (H.symm.trans (projIcc_eq_zero.mpr h))
    linarith [(z i).2.1]
  rcases le_total 1 ((z i : ℝ) + w i - f z i) with h' | h'
  · have h1 := hi z i (H.symm.trans (projIcc_eq_one.mpr h'))
    linarith [(z i).2.2]
  rw [min_eq_right h', max_eq_right h] at H'
  linarith

/-- Separation only asks that the images of each pair of opposite faces be disjoint.
The witness `g` need not embed the cube. -/
def Separates (g : Cube ι → Y) : Prop :=
  ∀ (i : ι) (z z' : Cube ι), z i = 0 → z' i = 1 → g z ≠ g z'

omit [Fintype ι] in
private theorem gap (f : Cube ι → ι → ℝ) (hf : Continuous f)
    (hi : ∀ z i, z i = 1 → 0 < f z i) (i : ι) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : Cube ι, z i = 1 → r ≤ f z i := by
  have hc : IsCompact {z : Cube ι | z i = 1} :=
    (isClosed_eq (continuous_apply i) continuous_const).isCompact
  obtain ⟨z, hz, hm⟩ := hc.exists_isMinOn ⟨(fun _ => 1), rfl⟩
    (((continuous_apply i).comp hf).continuousOn)
  exact ⟨f z i, hi z i hz, fun x hx => hm hx⟩

/-- Kinneberg's cube argument. Distance to the zero-face image is enough
because we only need an open rectangle in the projected image. -/
theorem dimH_lower (g : Cube ι → Y) (hg : Continuous g) (hs : Separates g) :
    (Fintype.card ι : ℝ≥0∞) ≤ dimH (range g) := by
  let A (i : ι) := g '' {z : Cube ι | z i = 0}
  let P (y : Y) (i : ι) := infDist y (A i)
  have hP : LipschitzWith 1 P := by
    refine LipschitzWith.of_dist_le_mul fun x y => (dist_pi_le_iff (by positivity)).mpr ?_
    exact fun i => (lipschitz_infDist_pt (A i)).dist_le_mul x y
  let f := P ∘ g
  have hf : Continuous f := hP.continuous.comp hg
  have lo : ∀ (z : Cube ι) (i : ι), z i = 0 → f z i = 0 :=
    fun z i h => infDist_zero_of_mem (s := A i) ⟨z, h, rfl⟩
  have hi : ∀ (z : Cube ι) (i : ι), z i = 1 → 0 < f z i := by
    intro z i h
    have hc : IsClosed (A i) :=
      ((isClosed_eq (continuous_apply i) continuous_const).isCompact.image hg).isClosed
    have ne : (A i).Nonempty := ⟨g (fun _ => 0), (fun _ => 0), rfl, rfl⟩
    apply (hc.notMem_iff_infDist_pos ne).mp
    rintro ⟨z', hz', he⟩
    exact hs i z' z hz' h he
  choose r hr hgap using gap f hf hi
  let U : Set (ι → ℝ) := ⋂ i, {w | 0 < w i ∧ w i < r i}
  have ho : IsOpen U := isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)
  have ne : U.Nonempty := by
    refine ⟨fun i => r i / 2, mem_iInter.mpr fun i => ?_⟩
    exact ⟨half_pos (hr i), half_lt_self (hr i)⟩
  have sub : U ⊆ range f := by
    intro w hw
    have hw' : ∀ i, 0 < w i ∧ w i < r i := mem_iInter.mp hw
    exact hits f hf w (fun z i hz => (lo z i hz).trans_lt (hw' i).1)
      (fun z i hz => (hw' i).2.trans_le (hgap i z hz))
  have hd := Real.dimH_of_nonempty_interior (s := U) (by rwa [ho.interior_eq])
  rw [Module.finrank_pi] at hd
  rw [← hd]
  refine (dimH_mono sub).trans ?_
  rw [show range f = P '' range g by exact (range_comp P g)]
  exact hP.dimH_image_le _

/-- A fixed array may have weak inequalities among its cut positions.
No extension of its readout to the whole Euclidean space is needed. -/
structure Chart (Y : Type*) [MetricSpace Y] where
  cuts : ℕ
  domain : Set (Fin cuts → ℝ)
  readout : (Fin cuts → ℝ) → Y
  K : ℝ≥0
  lip : LipschitzOnWith K readout domain

def Chart.region (c : Chart Y) := c.readout '' c.domain

theorem Chart.bound (c : Chart Y) : dimH c.region ≤ c.cuts := by
  refine c.lip.dimH_image_le.trans ?_
  exact (dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_pi_fin _)

/-- Low-dimensional arrays cannot cover the separated image. -/
theorem chart_obstruction {J : Type*} [Countable J] (g : Cube ι → Y)
    (hg : Continuous g) (hs : Separates g) (c : J → Chart Y) {d : ℕ}
    (hd : ∀ j, (c j).cuts ≤ d) (cover : range g ⊆ ⋃ j, (c j).region) :
    Fintype.card ι ≤ d := by
  apply (Nat.cast_le (α := ℝ≥0∞)).mp
  refine (dimH_lower g hg hs).trans ((dimH_mono cover).trans ?_)
  rw [dimH_iUnion]
  exact iSup_le fun j => (c j).bound.trans (Nat.cast_le.mpr (hd j))

variable {S J : Type*} [Countable J]

/-- Every reduced schedule has a chart for its readout with at most as many
parameters as the schedule has cuts. -/
def Models (c : J → Chart Y) (G : S → Y) (cost : S → ℕ) : Prop :=
  ∀ s, ∃ j, (c j).cuts ≤ cost s ∧ G s ∈ (c j).region

theorem some_cost_ge (c : J → Chart Y) (G : S → Y) (cost : S → ℕ)
    (hc : Models c G cost) (h : Cube ι → S) (hg : Continuous (G ∘ h))
    (hs : Separates (G ∘ h)) : ∃ z, Fintype.card ι ≤ cost (h z) := by
  by_contra! hsmall
  let d := Fintype.card ι - 1
  let J' := {j : J // (c j).cuts ≤ d}
  have cover : range (G ∘ h) ⊆ ⋃ j : J', (c j.val).region := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨j, hj, hj'⟩ := hc (h z)
    exact mem_iUnion.mpr ⟨⟨j, hj.trans (Nat.le_sub_one_of_lt (hsmall z))⟩, hj'⟩
  have hm := chart_obstruction _ hg hs (fun j : J' => c j.val) (d := d)
    (fun j => j.property) cover
  have h0 := hsmall (fun _ => 0)
  unfold d at hm
  omega

/-- The same argument restricted to any facet, or even to an internal slice. -/
theorem some_cost_ge_on_slice (c : J → Chart Y) (G : S → Y) (cost : S → ℕ)
    (hc : Models c G cost) (h : Cube ι → S) (hg : Continuous (G ∘ h))
    (hs : Separates (G ∘ h)) (i : ι) (t : I) :
    ∃ z, z i = t ∧ Fintype.card ι - 1 ≤ cost (h z) := by
  classical
  let R := {j : ι // j ≠ i}
  let ins : Cube R → Cube ι := fun z j => if hj : j ≠ i then z ⟨j, hj⟩ else t
  have hins : Continuous ins := by
    refine continuous_pi fun j => ?_
    by_cases hj : j ≠ i
    · simpa only [ins, dif_pos hj] using
        (continuous_apply (A := fun _ : R => I) (⟨j, hj⟩ : R))
    · simp [ins, not_not.mp hj]; exact continuous_const
  have sep : Separates (G ∘ h ∘ ins) := by
    intro j z w hz hw
    exact hs j.val (ins z) (ins w)
      (by simpa only [ins, dif_pos j.property] using hz)
      (by simpa only [ins, dif_pos j.property] using hw)
  obtain ⟨z, hz⟩ := some_cost_ge c G cost hc (h ∘ ins) (hg.comp hins) sep
  have card : Fintype.card R = Fintype.card ι - 1 := by
    simp [R, Ne, Fintype.card_subtype_compl]
  rw [card] at hz
  exact ⟨ins z, by simp [ins], hz⟩

section Interpolation

variable {X : Type*} [MetricSpace X] [Nonempty ι]

/-- The untruncated envelope of cones. -/
def envelope (L : ℝ≥0) (v : ι → X) (z : Cube ι) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => (z i : ℝ) - L * dist x (v i)

theorem lip_envelope (L : ℝ≥0) (v : ι → X) (z : Cube ι) :
    LipschitzWith L (envelope L v z) := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  unfold envelope
  apply Finset.sup'_le
  intro i hi
  have h := Finset.le_sup' (s := Finset.univ)
    (fun j => (z j : ℝ) - L * dist y (v j)) hi
  have h' := mul_le_mul_of_nonneg_left (dist_triangle_left y (v i) x) L.coe_nonneg
  linarith

/-- McShane interpolation clipped to the target interval. -/
def testMap (L : ℝ≥0) (v : ι → X) (z : Cube ι) : C(X, I) :=
  ⟨projIcc 0 1 zero_le_one ∘ envelope L v z,
   continuous_projIcc.comp (lip_envelope L v z).continuous⟩

theorem lip_testMap (L : ℝ≥0) (v : ι → X) (z : Cube ι) :
    LipschitzWith L (testMap L v z) := by
  simpa only [one_mul] using
    (LipschitzWith.projIcc (zero_le_one : (0 : ℝ) ≤ 1)).comp (lip_envelope L v z)

/-- Continuity for the compact-open topology on maps. -/
theorem continuous_testMap (L : ℝ≥0) (v : ι → X) : Continuous (testMap L v) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let F (i : ι) (p : Cube ι × X) := (p.1 i : ℝ) - L * dist p.2 (v i)
  have hc : ∀ i ∈ Finset.univ, Continuous (F i) := by
    intro i _
    exact (((continuous_apply i).comp continuous_fst).subtype_val).sub
      (continuous_const.mul (continuous_snd.dist continuous_const))
  exact (continuous_projIcc (h := zero_le_one)).comp (Continuous.finset_sup'_apply Finset.univ_nonempty hc)

theorem testMap_sample (L : ℝ≥0) (v : ι → X)
    (hv : ∀ i j, i ≠ j → 1 ≤ (L : ℝ) * dist (v i) (v j)) (z : Cube ι) (i : ι) :
    testMap L v z (v i) = z i := by
  have he : envelope L v z (v i) = z i := by
    unfold envelope
    apply le_antisymm
    · apply Finset.sup'_le
      intro j _
      by_cases h : i = j
      · simp [h]
      have h' := hv i j h
      linarith [(z j).2.2, (z i).2.1]
    · have h := Finset.le_sup' (s := Finset.univ)
        (fun j => (z j : ℝ) - L * dist (v i) (v j)) (Finset.mem_univ i)
      simpa only [dist_self, mul_zero, sub_zero] using h
  change projIcc 0 1 zero_le_one (envelope L v z (v i)) = z i
  rw [he, projIcc_val]

end Interpolation

/-- `q + 1` grid coordinates, with the singleton grid placed at zero if `q = 0`. -/
def gridPoint (q : ℕ) (j : Fin (q + 1)) : I :=
  ⟨j.val / (q : ℝ), unitInterval.div_mem (by positivity) (by positivity)
    (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt)⟩

private theorem gridPoint_step (q : ℕ) (j k : Fin (q + 1)) (h : j < k) :
    1 ≤ (q : ℝ) * dist (gridPoint q j) (gridPoint q k) := by
  have h₁ : j.val + 1 ≤ k.val := h
  have h₂ : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h₁
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [dist_comm, Subtype.dist_eq, Real.dist_eq]
  change 1 ≤ (q : ℝ) * |k.val / (q : ℝ) - j.val / (q : ℝ)|
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hq.le)
  rw [← sub_div, mul_div_cancel₀ _ hq.ne']
  linarith

/-- A grid in the maximum metric. -/
def grid {n : ℕ} (q : ℕ) (j : Fin n → Fin (q + 1)) : Cube (Fin n) :=
  fun i => gridPoint q (j i)

theorem grid_spacing {n : ℕ} (L : ℝ≥0)
    (j k : Fin n → Fin (⌊(L : ℝ)⌋₊ + 1)) (h : j ≠ k) :
    1 ≤ (L : ℝ) * dist (grid _ j) (grid _ k) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  let q := ⌊(L : ℝ)⌋₊
  have hs : 1 ≤ (q : ℝ) * dist (grid q j i) (grid q k i) := by
    rcases lt_or_gt_of_ne hi with h' | h'
    · exact gridPoint_step q _ _ h'
    · rw [dist_comm]
      exact gridPoint_step q _ _ h'
  exact hs.trans (mul_le_mul (Nat.floor_le L.coe_nonneg)
    (dist_le_pi_dist _ _ i) dist_nonneg L.coe_nonneg)

/-- The lower bound for any charted readout capable of distinguishing a
zero and a one at the same sample point. -/
theorem quantitative {n : ℕ} (L : ℝ≥0)
    (c : J → Chart Y) (G : S → Y) (cost : S → ℕ) (hc : Models c G cost)
    (h : C(Cube (Fin n), I) → S) (hg : Continuous (G ∘ h))
    (hs : ∀ (f g : C(Cube (Fin n), I)) x, f x = 0 → g x = 1 → G (h f) ≠ G (h g)) :
    ∃ f : C(Cube (Fin n), I), LipschitzWith L f ∧ (⌊(L : ℝ)⌋₊ + 1)^n ≤ cost (h f) := by
  let v := @grid n ⌊(L : ℝ)⌋₊
  have H := testMap_sample L v (grid_spacing L)
  have sep : Separates (G ∘ h ∘ testMap L v) :=
    fun i z w hz hw => hs _ _ (v i) ((H z i).trans hz) ((H w i).trans hw)
  obtain ⟨z, hz⟩ := some_cost_ge c G cost hc (h ∘ testMap L v)
    (hg.comp (continuous_testMap L v)) sep
  exact ⟨testMap L v z, lip_testMap L v z, by simpa using hz⟩

/-! ## A metric readout of binary schedules

In endpoint space put all nonpositive boxes into a fixed closed set.
Add the surviving plus boxes. Distances to this union, probed at pairs of
cube corners, remember exactly the positive plus boxes. A collapsing box
has no effect at the instant of deletion. This avoids any choice of
representative for an indicator on a boundary of measure zero.
-/

section Readout

variable {n : ℕ} [NeZero n]

private def collapsed (n : ℕ) : Set (Box n) := {b | ¬Positive b}

private theorem collapsed_ne : (collapsed n).Nonempty :=
  ⟨0, fun h => (lt_irrefl (0 : ℝ)) (h (0 : Fin n))⟩

omit [NeZero n] in
private theorem collapsed_closed : IsClosed (collapsed n) := by
  have he : collapsed n = (⋂ i : Fin n, {b : Box n | (b i).1 < (b i).2})ᶜ := by
    ext b
    simp [collapsed, Positive]
  rw [he]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt
    (continuous_apply i).fst (continuous_apply i).snd).isClosed_compl

private def probe (c : Upper.Box n) : Box n := fun i => ((c.1 i : ℝ), (c.2 i : ℝ))

private def distances (s : Set (Box n)) : C(Upper.Box n, ℝ) :=
  ⟨fun c => infDist (probe c) (collapsed n ∪ s),
    (continuous_infDist_pt _).comp (by unfold probe; fun_prop)⟩

private theorem distances_le {K : Type*} (F G : K → Box n)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ j, dist (F j) (G j) ≤ r) (c : Upper.Box n) :
    distances (range F) c ≤ distances (range G) c + r := by
  change infDist (probe c) (collapsed n ∪ range F) ≤
    infDist (probe c) (collapsed n ∪ range G) + r
  by_contra! hlt
  have ne : (collapsed n ∪ range G).Nonempty := collapsed_ne.mono subset_union_left
  obtain ⟨b, hb, hd⟩ := (infDist_lt_iff ne).mp (lt_sub_iff_add_lt.mpr hlt)
  rcases hb with hb | ⟨j, rfl⟩
  · have hs : infDist (probe c) (collapsed n ∪ range F) ≤ dist (probe c) b :=
      infDist_le_dist_of_mem (Or.inl hb)
    linarith
  · have hs : infDist (probe c) (collapsed n ∪ range F) ≤ dist (probe c) (F j) :=
      infDist_le_dist_of_mem (Or.inr (mem_range_self j))
    linarith [dist_triangle_right (probe c) (F j) (G j), h j]

private theorem lip_distances {K Z : Type*} [MetricSpace Z]
    (F : Z → K → Box n) (h : ∀ j, LipschitzWith 1 (fun z => F z j)) :
    LipschitzWith 1 (fun z => distances (range (F z))) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  apply (ContinuousMap.dist_le dist_nonneg).mpr
  intro c
  rw [Real.dist_eq, abs_le]
  have hxy (j : K) : dist (F x j) (F y j) ≤ dist x y := by
    simpa using (h j).dist_le_mul x y
  have hyx (j : K) : dist (F y j) (F x j) ≤ dist x y := (dist_comm _ _).trans_le (hxy j)
  constructor <;> linarith [distances_le _ _ dist_nonneg hxy c, distances_le _ _ dist_nonneg hyx c]

private def plus (u : Upper.Binary n) : Set (Box n) := {b | (b,true) ∈ parts u}

def readout (u : Upper.Binary n) : C(Upper.Box n, ℝ) := distances (plus u)

private abbrev PlusIndex (S : Shape n Bool) := {j : ∀ i, S.I i // S.label j = true}

omit [NeZero n] in
private theorem readout_q (r : Raw n Bool) :
    readout (q r) = distances (range fun j : PlusIndex r.1 => box r j.val) := by
  have he : collapsed n ∪ plus (q r) =
      collapsed n ∪ range (fun j : PlusIndex r.1 => box r j.val) := by
    ext b
    constructor
    · rintro (hb | ⟨j, _, hj⟩)
      · exact Or.inl hb
      · exact Or.inr ⟨⟨j, (Prod.mk.inj hj).2⟩, (Prod.mk.inj hj).1⟩
    · rintro (hb | ⟨j, rfl⟩)
      · exact Or.inl hb
      by_cases hp : Positive (box r j.val)
      · exact Or.inr ⟨j.val, hp, Prod.ext rfl j.property⟩
      · exact Or.inl hp
  ext c
  change infDist (probe c) (collapsed n ∪ plus (q r)) = _
  rw [he]
  rfl

theorem continuous_readout : Continuous (@readout n) := by
  letI : Setoid (Raw n Bool) := deletion n Bool
  refine isQuotientMap_quotient_mk'.continuous_iff.mpr ?_
  change Continuous fun r : Raw n Bool => readout (q r)
  simp_rw [readout_q]
  refine continuous_sigma_iff.mpr fun S => ?_
  refine (lip_distances (fun e : Schedules.Chart S =>
    fun j : PlusIndex S => box ⟨S, e⟩ j.val) ?_).continuous
  intro j
  apply LipschitzWith.of_dist_le_mul
  intro e f
  rw [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  exact (dist_le_pi_dist (e.val i) (f.val i) (j.val i)).trans
    (dist_le_pi_dist e.val f.val i)

omit [NeZero n] in
private theorem plus_finite (u : Upper.Binary n) : (plus u).Finite := by
  induction u using Quotient.inductionOn with
  | _ r =>
    apply (finite_range (box r)).subset
    rintro b ⟨j, _, hj⟩
    exact ⟨j, (Prod.mk.inj hj).1⟩

omit [NeZero n] in
private theorem part_data {u : Upper.Binary n} {b : Box n} {a : Bool}
    (hb : (b,a) ∈ parts u) :
    Positive b ∧ ∀ i, (b i).1 ∈ I ∧ (b i).2 ∈ I := by
  induction u using Quotient.inductionOn with
  | _ r =>
    obtain ⟨j, hp, he⟩ := hb
    cases he
    exact ⟨hp, Upper.chart_bounds r j⟩

/-- A positive plus box is recovered from the zero set of the readout.
The test box is itself one of the available probes. -/
theorem recover_plus {u v : Upper.Binary n} (he : readout u = readout v)
    {b : Box n} (hb : (b,true) ∈ parts u) : (b,true) ∈ parts v := by
  obtain ⟨hp, hbound⟩ := part_data hb
  let c : Upper.Box n := (fun i => ⟨(b i).1, (hbound i).1⟩, fun i => ⟨(b i).2, (hbound i).2⟩)
  have hc : IsClosed (collapsed n ∪ plus v) := collapsed_closed.union (plus_finite v).isClosed
  have hn : (collapsed n ∪ plus v).Nonempty := collapsed_ne.mono subset_union_left
  have hz : readout v c = 0 := by
    rw [← he]
    exact infDist_zero_of_mem (s := collapsed n ∪ plus u) (x := b) (Or.inr hb)
  have hmem : b ∈ collapsed n ∪ plus v := (hc.mem_iff_infDist_zero hn).mpr hz
  exact hmem.resolve_left (fun h => h hp)

omit [NeZero n] in
private theorem incident (u : Upper.Binary n) (x : Schedules.Cube n) :
    ∃ b a, (b,a) ∈ parts u ∧ Inside b x := by
  induction u using Quotient.inductionOn with
  | _ r =>
    choose j hj hk using fun i => (r.2.property i).2.2 (x i)
    exact ⟨box r j, r.1.label j, ⟨j, hj, rfl⟩, hk⟩

theorem separates_endpoints {f g : Upper.Maps n} {u v : Upper.Binary n}
    (hf : Fits Upper.binaryCover f u) (hg : Fits Upper.binaryCover g v)
    (x : Schedules.Cube n) (hx : f x = 0) (hy : g x = 1) : readout u ≠ readout v := by
  intro he
  obtain ⟨b, a, hb, hi⟩ := incident v x
  cases a with
  | false =>
    have H := hg _ _ hb x hi
    simp [Upper.binaryCover, hy] at H
  | true =>
    have H := hf _ _ (recover_plus he.symm hb) x hi
    simp [Upper.binaryCover, hx] at H

/-! Each surviving box has its endpoints among the outer walls and the
interior cuts. To check the right endpoint, use closedness of the union
of the finitely many intervals to its right. -/

private theorem next_interval {K : Type} [Finite K] {e : K → ℝ × ℝ}
    (axis : Axis e) (j : K) (hr : (e j).2 < 1) :
    ∃ k, (e k).1 < (e k).2 ∧ (e k).1 = (e j).2 := by
  let t := (e j).2
  let R := {k : K | (e k).1 < (e k).2 ∧ t ≤ (e k).1}
  let U := ⋃ k ∈ R, Icc (e k).1 (e k).2
  have hc : IsClosed U := (Set.toFinite R).isClosed_biUnion (fun _ _ => isClosed_Icc)
  have sub : Ioo t 1 ⊆ U := by
    intro x hx
    have ht : 0 ≤ t := (axis.1 j).1.trans (axis.1 j).2.1
    obtain ⟨k, hk, hkx⟩ := axis.2.2 ⟨x, ht.trans hx.1.le, hx.2.le⟩
    have ht' : (e j).2 < (e k).2 := hx.1.trans_le hkx.2
    have hne : j ≠ k := fun he => ht'.ne (by rw [he])
    have hle : t ≤ (e k).1 :=
      (axis.2.1 j k hne).resolve_right ((axis.1 j).2.1.trans_lt ht').not_ge
    exact mem_iUnion₂.mpr ⟨k, ⟨hk, hle⟩, hkx⟩
  have ht : t ∈ closure (Ioo t 1) := by
    rw [closure_Ioo hr.ne]
    exact ⟨le_rfl, hr.le⟩
  obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.mp (hc.closure_subset (closure_mono sub ht))
  exact ⟨k, hk.1, le_antisymm hk'.1 hk.2⟩

omit [NeZero n] in
theorem right_endpoint {u : Upper.Binary n} {b : Box n} {a : Bool}
    (hb : (b,a) ∈ parts u) (i : Fin n) (hr : (b i).2 < 1) :
    (b i).2 ∈ Upper.cuts u i := by
  have hpos := ((part_data hb).2 i).1.1.trans_lt ((part_data hb).1 i)
  refine ⟨hpos, ?_⟩
  induction u using Quotient.inductionOn with
  | _ r =>
    obtain ⟨j, hj, he⟩ := hb
    cases he
    obtain ⟨k, hk, he⟩ := next_interval (r.2.property i) (j i) hr
    let l := Function.update j i k
    have hp : Positive (box r l) := by
      intro t
      by_cases h : t = i
      · subst t
        simpa [box, l] using hk
      · simpa [box, l, h] using hj t
    exact ⟨box r l, r.1.label l, ⟨l, hp, rfl⟩, by simpa [box, l] using he⟩

private abbrev Wall (d : ℕ) := Fin d ⊕ Bool
private abbrev Pattern (n d : ℕ) := Fin n → Wall d × Wall d

private def wall {d : ℕ} (p : Fin d → ℝ) : Wall d → ℝ
  | .inl k => p k
  | .inr false => 0
  | .inr true => 1

private def realize {d : ℕ} (p : Fin d → ℝ) (b : Pattern n d) : Box n :=
  fun i => (wall p (b i).1, wall p (b i).2)

omit [NeZero n] in
private theorem lip_realize {d : ℕ} (b : Pattern n d) :
    LipschitzWith 1 (fun p => realize p b) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [NNReal.coe_one, one_mul]
  have hw (w : Wall d) : dist (wall p w) (wall q w) ≤ dist p q := by
    rcases w with j | a
    · exact dist_le_pi_dist p q j
    · cases a <;> simp [wall, dist_nonneg]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  rw [Prod.dist_eq]
  exact max_le (hw _) (hw _)

omit [NeZero n] in
/-- Enumerate each cut once per axis. The endpoints of all plus boxes
are obtainable simultaneously from these `cost u` coordinates. -/
private theorem parameters (u : Upper.Binary n) :
    ∃ p : Fin (Upper.cost u) → ℝ, plus u ⊆ range (realize p) := by
  classical
  letI : ∀ i, Fintype (Upper.cuts u i) := fun i => (Upper.cuts_finite u i).fintype
  let T := Σ i, Upper.cuts u i
  have he : Fintype.card T = Upper.cost u := by
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ => (Nat.card_eq_fintype_card (α := Upper.cuts u i)).symm
  let e := Fintype.equivFinOfCardEq he
  let p := fun k => (e.symm k).2.val
  refine ⟨p, ?_⟩
  intro b hb
  have hp : (b,true) ∈ parts u := hb
  have hw (i : Fin n) (x : ℝ) (h : x ∈ Upper.cuts u i) :
      ∃ w, wall p w = x := by
    exact ⟨.inl (e ⟨i, x, h⟩), congrArg (fun t : T => t.2.val) (e.symm_apply_apply _)⟩
  have hl (i : Fin n) : ∃ w, wall p w = (b i).1 := by
    rcases ((part_data hp).2 i).1.1.eq_or_lt with h | h
    · exact ⟨.inr false, h⟩
    · exact hw _ _ ⟨h, b, true, hp, rfl⟩
  have hr (i : Fin n) : ∃ w, wall p w = (b i).2 := by
    rcases ((part_data hp).2 i).2.2.eq_or_lt with h | h
    · exact ⟨.inr true, h.symm⟩
    · exact hw _ _ (right_endpoint hp i h)
  choose l hl' using hl
  choose r hr' using hr
  exact ⟨fun i => (l i, r i), funext fun i => Prod.ext (hl' i) (hr' i)⟩

private abbrev Arrays (n : ℕ) := Σ d : ℕ, Set (Pattern n d)

private def arrayChart (a : Arrays n) : Chart C(Upper.Box n, ℝ) where
  cuts := a.1
  domain := univ
  readout := fun p => distances (range fun b : a.2 => realize p b.val)
  K := 1
  lip := (lip_distances (fun p b => realize p (b : a.2).val)
    (fun b => lip_realize b.val)).lipschitzOnWith

private theorem models : Models (@arrayChart n _) readout Upper.cost := by
  intro u
  obtain ⟨p, hp⟩ := parameters u
  let B := {b : Pattern n (Upper.cost u) | realize p b ∈ plus u}
  have he : range (fun b : B => realize p b.val) = plus u := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      exact b.property
    · intro hx
      obtain ⟨b, rfl⟩ := hp hx
      exact ⟨⟨b, hx⟩, rfl⟩
  exact ⟨⟨Upper.cost u, B⟩, le_rfl, p, mem_univ _, congrArg distances he⟩

/-- Theorem B, lower bound. No lifting hypothesis is required. -/
theorem lower_bound (L : ℝ≥0) (h : Upper.Maps n → Upper.Binary n)
    (hc : Continuous h) (hf : ∀ f : Upper.Maps n, Fits Upper.binaryCover f (h f)) :
    ∃ f : Upper.Maps n, LipschitzWith L f ∧ Upper.meshCount L ^ n ≤ Upper.cost (h f) :=
  quantitative L arrayChart readout Upper.cost models h (continuous_readout.comp hc)
    (fun f g => separates_endpoints (hf f) (hf g))


/-- The lower bound still holds for a selector defined only on the ball. -/
theorem lower_on_ball (L : ℝ≥0)
    (h : {f : Upper.Maps n // LipschitzWith L f} → Upper.Binary n)
    (hc : Continuous h) (hf : ∀ f, Fits Upper.binaryCover f.val (h f)) :
    ∃ f, Upper.meshCount L ^ n ≤ Upper.cost (h f) := by
  let v := @grid n ⌊(L : ℝ)⌋₊
  let t (z : Cube (Fin n → Fin (⌊(L : ℝ)⌋₊ + 1))) :
      {f : Upper.Maps n // LipschitzWith L f} := ⟨testMap L v z, lip_testMap L v z⟩
  have ht : Continuous t := (continuous_testMap L v).subtype_mk _
  have H := testMap_sample L v (grid_spacing L)
  have sep : Separates (readout ∘ (h ∘ t)) :=
    fun i z w hz hw => separates_endpoints (hf (t z)) (hf (t w)) (v i)
      ((H z i).trans hz) ((H w i).trans hw)
  obtain ⟨z,hz⟩ := some_cost_ge arrayChart readout Upper.cost models (h ∘ t)
    (continuous_readout.comp (hc.comp ht)) sep
  exact ⟨t z, by simpa [Upper.meshCount] using hz⟩

/-! ## Prescribed signs

Only positivity of the target rectangles is needed for the two lower
bounds. The selector is specified on the signed cube of the paper. -/

abbrev Signs (ι : Type*) := ι → Icc (-1 : ℝ) 1

def Prescribes (D : ι → Upper.Box n) (z : Signs ι) (u : Upper.Binary n) : Prop :=
  ∀ b a, (b,a) ∈ parts u → ∀ i, Upper.Overlap (Upper.corners b) (D i) →
    ((z i : ℝ) = -1 → a = false) ∧ ((z i : ℝ) = 1 → a = true)

omit [NeZero n] in
private theorem overlapping (u : Upper.Binary n) (D : Upper.Box n) (hd : Upper.Positive D) :
    ∃ b a, (b,a) ∈ parts u ∧ Upper.Overlap (Upper.corners b) D := by
  choose x hx hx' using fun i => exists_between (hd i)
  obtain ⟨b, a, hb, hi⟩ := incident u x
  have hh := (Upper.part_corners hb).2 x hi
  exact ⟨b, a, hb, fun i => ⟨(hh.1 i).trans_lt (hx' i), (hx i).trans_le (hh.2 i)⟩⟩

omit [Fintype ι] in
theorem separates_signs {D : ι → Upper.Box n} (hd : ∀ i, Upper.Positive (D i))
    {z w : Signs ι} {u v : Upper.Binary n}
    (hu : Prescribes D z u) (hv : Prescribes D w v)
    (i : ι) (hz : (z i : ℝ) = -1) (hw : (w i : ℝ) = 1) :
    readout u ≠ readout v := by
  intro he
  obtain ⟨b, a, hb, hi⟩ := overlapping v _ (hd i)
  have ha := (hv b a hb i hi).2 hw
  subst a
  cases ((hu b true (recover_plus he.symm hb) i hi).1 hz)

private def sign (x : I) : Icc (-1 : ℝ) 1 :=
  ⟨2 * (x : ℝ) - 1, by constructor <;> linarith [x.2.1, x.2.2]⟩

private def signed (z : Cube ι) : Signs ι := fun i => sign (z i)

omit [Fintype ι] in
private theorem continuous_signed : Continuous (@signed ι) := by
  unfold signed sign
  fun_prop

/-- Sharpness in §7 for the full cube and each of its facets. The stronger
slice statement uses an arbitrary prescribed parameter in [-1,1]. -/
theorem prescribed_lower (D : ι → Upper.Box n) (hd : ∀ i, Upper.Positive (D i))
    (h : Signs ι → Upper.Binary n) (hc : Continuous h) (hf : ∀ z, Prescribes D z (h z)) :
    (∃ z, Fintype.card ι ≤ Upper.cost (h z)) ∧
    ∀ (i : ι) (t : Icc (-1 : ℝ) 1), ∃ z, z i = t ∧ Fintype.card ι - 1 ≤ Upper.cost (h z) := by
  have hcont : Continuous (readout ∘ h ∘ signed) :=
    continuous_readout.comp (hc.comp continuous_signed)
  have hs : Separates (readout ∘ h ∘ signed) := by
    intro i z w hz hw
    exact separates_signs hd (hf _) (hf _) i (by simp [signed, sign, hz])
      (by norm_num [signed, sign, hw])
  constructor
  · obtain ⟨z, hz⟩ := some_cost_ge arrayChart readout Upper.cost models
      (h ∘ signed) hcont hs
    exact ⟨signed z, hz⟩
  · intro i t
    let x : I := ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
    obtain ⟨z, hz, hm⟩ := some_cost_ge_on_slice arrayChart readout Upper.cost models
      (h ∘ signed) hcont hs i x
    refine ⟨signed z, ?_, hm⟩
    apply Subtype.ext
    change 2 * (z i : ℝ) - 1 = t
    rw [hz]
    dsimp [x]
    ring

/-- Specialization to the equal mesh used in the upper-bound construction. -/
theorem mesh_prescribed_lower {m : ℕ} [NeZero m]
    (h : Upper.Parameters n m → Upper.Binary n) (hc : Continuous h)
    (hf : ∀ z, Upper.Prescribed z (h z)) :
    (∃ z, m^n ≤ Upper.cost (h z)) ∧
    ∀ (i : Upper.Index n m) (t : Icc (-1 : ℝ) 1), ∃ z, z i = t ∧ m^n - 1 ≤ Upper.cost (h z) := by
  rw [← Upper.card_index]
  exact prescribed_lower Upper.tile Upper.tile_positive h hc hf

end Readout

end Schedules.Lower
