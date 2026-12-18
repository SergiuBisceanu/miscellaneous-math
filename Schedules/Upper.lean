import Schedules.TheoremA

/-!
Quantitative fitting for the binary cover. Here `false` means minus and
`true` means plus. The grid used to prescribe signs has mesh 1/m. The
positive boxes being tested may come from an entirely different grid.
-/
noncomputable section
namespace Schedules.Upper
open Set
open scoped NNReal

abbrev Index (n m : ℕ) := Fin n → Fin m
abbrev Box (n : ℕ) := Cube n × Cube n
abbrev Maps (n : ℕ) := C(Cube n, unitInterval)

variable {n m : ℕ}

/-- Relative to physical coordinates, strict on every axis. -/
def Positive (B : Box n) : Prop := ∀ i, B.1 i < B.2 i

/-- Two positive rectangles intersect in positive volume exactly when
their one-dimensional open intervals overlap on every axis. -/
def Overlap (B D : Box n) : Prop := ∀ i, B.1 i < D.2 i ∧ D.1 i < B.2 i

theorem overlap_iff {B D : Box n} (hB : Positive B) (hD : Positive D) :
    Overlap B D ↔ ∀ i, max (B.1 i) (D.1 i) < min (B.2 i) (D.2 i) := by
  constructor
  · intro h i
    exact max_lt (lt_min (hB i) (h i).1) (lt_min (h i).2 (hD i))
  · intro h i
    exact ⟨lt_of_le_of_lt (le_max_left ..) ((h i).trans_le (min_le_right ..)),
      lt_of_le_of_lt (le_max_right ..) ((h i).trans_le (min_le_left ..))⟩

theorem card_index : Fintype.card (Index n m) = m ^ n := by
  simp [Index]

variable [NeZero m]

private theorem mesh_pos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)

omit [NeZero m] in
private theorem wall_bound (k : Fin m) : (k.val : ℝ) + 1 ≤ m := by
  exact_mod_cast k.isLt

def leftWall (k : Fin m) : unitInterval :=
  ⟨k.val / (m : ℝ), div_nonneg (by positivity) mesh_pos.le,
    (div_le_one mesh_pos).2 (by linarith [wall_bound k])⟩

def rightWall (k : Fin m) : unitInterval :=
  ⟨(k.val + 1) / (m : ℝ), div_nonneg (by positivity) mesh_pos.le,
    (div_le_one mesh_pos).2 (wall_bound k)⟩

def tile (j : Index n m) : Box n :=
  (fun i => leftWall (j i), fun i => rightWall (j i))

theorem tile_positive (j : Index n m) : Positive (tile j) := by
  intro i
  exact div_lt_div_of_pos_right (lt_add_one ((j i).val : ℝ)) mesh_pos

theorem tile_nonempty (j : Index n m) : (Icc (tile j).1 (tile j).2).Nonempty :=
  nonempty_Icc.mpr fun i => (tile_positive j i).le

private theorem floor_tile {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    ∃ k : Fin m, (leftWall k : ℝ) ≤ x ∧ x < rightWall k := by
  have hm := mesh_pos (m := m)
  have he : 0 ≤ x * m := mul_nonneg hx hm.le
  let k : Fin m := ⟨⌊x * m⌋₊, (Nat.floor_lt he).mpr (by nlinarith)⟩
  exact ⟨k, (div_le_iff₀ hm).mpr (Nat.floor_le he),
    (lt_div_iff₀ hm).mpr (Nat.lt_floor_add_one _)⟩

/-- At the right endpoint of an output interval we take a left-hand
mesh interval, by reflection. Elsewhere we take the right-hand one. -/
theorem incident_interval {u v x : unitInterval} (huv : u < v) (hx : x ∈ Icc u v) :
    ∃ k : Fin m, x ∈ Icc (leftWall k) (rightWall k) ∧ u < rightWall k ∧ leftWall k < v := by
  rcases hx.2.eq_or_lt with h | h
  · have hx' : 0 < (x : ℝ) := lt_of_le_of_lt u.property.1 (show (u : ℝ) < x from h.symm ▸ huv)
    obtain ⟨k, hk, hk'⟩ := floor_tile (m := m) (sub_nonneg.mpr x.property.2)
      (show 1 - (x : ℝ) < 1 by linarith)
    have hrev : (k.rev.val : ℝ) + (k.val + 1) = m := by
      exact_mod_cast (show k.rev.val + (k.val + 1) = m by rw [Fin.val_rev]; omega)
    have hm := mesh_pos (m := m)
    have lo : leftWall k.rev < x := by
      apply (div_lt_iff₀ hm).mpr
      have hh := (lt_div_iff₀ hm).mp hk'
      linarith
    have hi : x ≤ rightWall k.rev := by
      apply (le_div_iff₀ hm).mpr
      have hh := (div_le_iff₀ hm).mp hk
      linarith
    exact ⟨k.rev, ⟨lo.le, hi⟩, huv.trans_le (h ▸ hi), lo.trans_le hx.2⟩
  · obtain ⟨k, hk, hk'⟩ := floor_tile (m := m) x.property.1
      (lt_of_lt_of_le (show (x : ℝ) < v from h) v.property.2)
    exact ⟨k, ⟨hk, le_of_lt hk'⟩, lt_of_le_of_lt hx.1 hk', lt_of_le_of_lt hk h⟩

/-- A direct proof of the closed-box coverage used in §8. The cells
meeting only along walls are unnecessary, even at grid vertices. -/
theorem incident_tile {B : Box n} (hB : Positive B) {x : Cube n} (hx : x ∈ Icc B.1 B.2) :
    ∃ j : Index n m, x ∈ Icc (tile j).1 (tile j).2 ∧ Overlap B (tile j) := by
  choose j h hj using fun i =>
    incident_interval (m := m) (hB i) (show x i ∈ Icc (B.1 i) (B.2 i) from ⟨hx.1 i, hx.2 i⟩)
  exact ⟨j, ⟨fun i => (h i).1, fun i => (h i).2⟩, hj⟩

theorem tile_dist {j : Index n m} {x y : Cube n}
    (hx : x ∈ Icc (tile j).1 (tile j).2) (hy : y ∈ Icc (tile j).1 (tile j).2) :
    dist x y ≤ 1 / (m : ℝ) := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  have h : (rightWall (j i) : ℝ) - leftWall (j i) = 1 / (m : ℝ) := by
    change ((j i).val + 1 : ℝ) / m - (j i).val / (m : ℝ) = _
    rw [← sub_div]
    ring
  have h₁ : (leftWall (j i) : ℝ) ≤ x i := hx.1 i
  have h₂ : (x i : ℝ) ≤ rightWall (j i) := hx.2 i
  have h₃ : (leftWall (j i) : ℝ) ≤ y i := hy.1 i
  have h₄ : (y i : ℝ) ≤ rightWall (j i) := hy.2 i
  constructor <;> linarith

/-! ## The continuous oscillation test -/

def values (j : Index n m) (f : Maps n) : Set ℝ :=
  (fun x => (f x : ℝ)) '' Icc (tile j).1 (tile j).2

theorem values_compact (j : Index n m) (f : Maps n) : IsCompact (values j f) :=
  isCompact_Icc.image (continuous_subtype_val.comp f.continuous)

theorem values_nonempty (j : Index n m) (f : Maps n) : (values j f).Nonempty :=
  (tile_nonempty j).image _

def low (j : Index n m) (f : Maps n) := sInf (values j f)
def high (j : Index n m) (f : Maps n) := sSup (values j f)

theorem low_le {j : Index n m} {x : Cube n} (hx : x ∈ Icc (tile j).1 (tile j).2)
    (f : Maps n) : low j f ≤ f x :=
  csInf_le (values_compact j f).bddBelow (mem_image_of_mem _ hx)

theorem le_high {j : Index n m} {x : Cube n} (hx : x ∈ Icc (tile j).1 (tile j).2)
    (f : Maps n) : (f x : ℝ) ≤ high j f :=
  le_csSup (values_compact j f).bddAbove (mem_image_of_mem _ hx)

theorem continuous_low (j : Index n m) : Continuous (low j) :=
  isCompact_Icc.continuous_sInf (f := fun (f : Maps n) x => (f x : ℝ))
    (continuous_subtype_val.comp continuous_eval)

theorem continuous_high (j : Index n m) : Continuous (high j) :=
  isCompact_Icc.continuous_sSup (f := fun (f : Maps n) x => (f x : ℝ))
    (continuous_subtype_val.comp continuous_eval)

def osc (m : ℕ) [NeZero m] (f : Maps n) :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Index n m => high j f - low j f)

theorem continuous_osc : Continuous (osc (n := n) m) :=
  Continuous.finset_sup'_apply (f := fun j : Index n m => fun f => high j f - low j f)
    Finset.univ_nonempty (fun j _ => (continuous_high j).sub (continuous_low j))

theorem le_osc (j : Index n m) (f : Maps n) : high j f - low j f ≤ osc m f :=
  Finset.le_sup' (fun k : Index n m => high k f - low k f) (Finset.mem_univ j)

theorem osc_bound {f : Maps n} {L : ℝ≥0} (hf : LipschitzWith L f) :
    osc m f ≤ (L : ℝ) / m := by
  apply Finset.sup'_le
  intro j _
  obtain ⟨x, hx, ex⟩ := (values_compact j f).sSup_mem (values_nonempty j f)
  obtain ⟨y, hy, ey⟩ := (values_compact j f).sInf_mem (values_nonempty j f)
  change (f x : ℝ) = high j f at ex
  change (f y : ℝ) = low j f at ey
  rw [← ex, ← ey]
  calc
    _ ≤ dist (f x) (f y) := by rw [Subtype.dist_eq, Real.dist_eq]; exact le_abs_self _
    _ ≤ (L : ℝ) * dist x y := hf.dist_le_mul x y
    _ ≤ (L : ℝ) * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left (tile_dist hx hy) L.coe_nonneg
    _ = _ := by ring

def meshCount (L : ℝ≥0) : ℕ := ⌊(L : ℝ)⌋₊ + 1

instance (L : ℝ≥0) : NeZero (meshCount L) := ⟨Nat.succ_ne_zero _⟩

theorem mesh_ratio (L : ℝ≥0) : (L : ℝ) / meshCount L < 1 := by
  apply (div_lt_one mesh_pos).mpr
  simpa [meshCount] using Nat.lt_floor_add_one (L : ℝ)

theorem osc_lt_one {f : Maps n} {L : ℝ≥0} (hf : LipschitzWith L f) :
    osc (meshCount L) f < 1 :=
  (osc_bound hf).trans_lt (mesh_ratio L)

/-! ## The signed parameter cube -/

abbrev Parameters (n m : ℕ) := Index n m → Icc (-1 : ℝ) 1

def margin (m : ℕ) [NeZero m] (f : Maps n) := (1 - osc m f) / 3

theorem continuous_margin : Continuous (margin (n := n) m) :=
  (continuous_const.sub continuous_osc).div_const _

def negScore (j : Index n m) (f : Maps n) := max (1 - high j f - margin m f) 0
def posScore (j : Index n m) (f : Maps n) := max (low j f - margin m f) 0

theorem continuous_negScore (j : Index n m) : Continuous (negScore j) :=
  ((continuous_const.sub (continuous_high j)).sub continuous_margin).max continuous_const

theorem continuous_posScore (j : Index n m) : Continuous (posScore j) :=
  ((continuous_low j).sub continuous_margin).max continuous_const

theorem denominator_bound (j : Index n m) (f : Maps n) :
    margin m f ≤ negScore j f + posScore j f := by
  unfold negScore posScore margin
  linarith [le_osc j f,
    le_max_left (1 - high j f - (1 - osc m f) / 3) 0,
    le_max_left (low j f - (1 - osc m f) / 3) 0]

/-- Keep the denominator bounded away from zero outside the region
where the schedule will be used. This does not change z on that region. -/
def denominator (d : ℝ) (j : Index n m) (f : Maps n) :=
  max d (negScore j f + posScore j f)

theorem denominator_pos {d : ℝ} (hd : 0 < d) (j : Index n m) (f : Maps n) :
    0 < denominator d j f := hd.trans_le (le_max_left ..)

theorem denominator_eq {d : ℝ} {f : Maps n} (hd : d ≤ margin m f) (j : Index n m) :
    denominator d j f = negScore j f + posScore j f :=
  max_eq_right (hd.trans (denominator_bound j f))

def parameters (m : ℕ) [NeZero m] {d : ℝ} (hd : 0 < d) (f : Maps n) : Parameters n m :=
  fun j => ⟨(posScore j f - negScore j f) / denominator d j f, by
    have ha : 0 ≤ negScore j f := le_max_right ..
    have hb : 0 ≤ posScore j f := le_max_right ..
    have hc : negScore j f + posScore j f ≤ denominator d j f := le_max_right ..
    constructor
    · apply (le_div_iff₀ (denominator_pos hd j f)).mpr
      linarith
    · apply (div_le_one (denominator_pos hd j f)).mpr
      linarith⟩

theorem continuous_parameters {d : ℝ} (hd : 0 < d) :
    Continuous (parameters (n := n) m hd) := by
  apply continuous_pi
  intro j
  apply Continuous.subtype_mk
  exact ((continuous_posScore j).sub (continuous_negScore j)).div
    (continuous_const.max ((continuous_negScore j).add (continuous_posScore j)))
    (fun f => (denominator_pos hd j f).ne')

def Respects (z : Parameters n m) (B : Box n) (s : Bool) : Prop :=
  ∀ j, Overlap B (tile j) →
    ((z j : ℝ) = -1 → s = false) ∧ ((z j : ℝ) = 1 → s = true)

def clearance (s : Bool) (x : unitInterval) : ℝ := if s then (x : ℝ) else 1 - x

/-- Extrema and signs control every point of the *closed* output box. -/
theorem prescribed_margin {f : Maps n} {B : Box n} {s : Bool}
    {d : ℝ} (hd : 0 < d) (huse : d ≤ margin m f) (hB : Positive B)
    (hs : Respects (parameters m hd f) B s) {x : Cube n} (hx : x ∈ Icc B.1 B.2) :
    margin m f < clearance s (f x) := by
  obtain ⟨j, hj, hBj⟩ := incident_tile (m := m) hB hx
  have hc := hs j hBj
  have hsum : 0 < negScore j f + posScore j f :=
    (hd.trans_le huse).trans_le (denominator_bound j f)
  cases s
  · have ha : 0 < 1 - high j f - margin m f := by
      by_contra! h
      have hzero : negScore j f = 0 := max_eq_right h
      have hz : (parameters m hd f j : ℝ) = 1 := by
        change (posScore j f - negScore j f) / denominator d j f = _
        rw [denominator_eq huse, div_eq_iff hsum.ne']
        linarith
      exact Bool.false_ne_true (hc.2 hz)
    change margin m f < 1 - (f x : ℝ)
    linarith [le_high hj f]
  · have hb : 0 < low j f - margin m f := by
      by_contra! h
      have hzero : posScore j f = 0 := max_eq_right h
      have hz : (parameters m hd f j : ℝ) = -1 := by
        change (posScore j f - negScore j f) / denominator d j f = _
        rw [denominator_eq huse, div_eq_iff hsum.ne']
        linarith
      exact Bool.false_ne_true (hc.1 hz).symm
    change margin m f < (f x : ℝ)
    linarith [low_le hj f]

/-- Every sign choice meeting the prescriptions fits with a uniform
strict margin on the entire Lipschitz ball. -/
theorem lipschitz_margin {f : Maps n} {L : ℝ≥0} (hf : LipschitzWith L f)
    {B : Box n} {s : Bool} (hB : Positive B)
    {d : ℝ} (hd : 0 < d) (hsmall : d ≤ (1 - (L : ℝ) / meshCount L) / 3)
    (hs : Respects (parameters (meshCount L) hd f) B s)
    {x : Cube n} (hx : x ∈ Icc B.1 B.2) :
    (1 - (L : ℝ) / meshCount L) / 3 < clearance s (f x) := by
  have hle : (1 - (L : ℝ) / meshCount L) / 3 ≤ margin (meshCount L) f := by
    unfold margin
    linarith [osc_bound (m := meshCount L) hf]
  exact hle.trans_lt (prescribed_margin hd (hsmall.trans hle) hB hs hx)

/-! ## The schedule quotient -/

abbrev Binary (n : ℕ) := Schedule n Bool

/-- Conversion from the real intervals of a chart to cube corners. -/
def corners (b : Schedules.Box n) : Box n :=
  (fun i => projIcc 0 1 zero_le_one (b i).1, fun i => projIcc 0 1 zero_le_one (b i).2)

theorem chart_bounds (r : Raw n Bool) (j : ∀ i, r.1.I i) (i : Fin n) :
    (box r j i).1 ∈ unitInterval ∧ (box r j i).2 ∈ unitInterval := by
  obtain ⟨hl, hm, hr⟩ := (r.2.property i).1 (j i)
  exact ⟨⟨hl, hm.trans hr⟩, ⟨hl.trans hm, hr⟩⟩

theorem part_corners {u : Binary n} {b : Schedules.Box n} {s : Bool}
    (hb : (b,s) ∈ parts u) :
    Positive (corners b) ∧ ∀ x : Cube n, Inside b x → x ∈ Icc (corners b).1 (corners b).2 := by
  induction u using Quotient.inductionOn with
  | _ r =>
    change (b,s) ∈ boxes r at hb
    obtain ⟨j, hpos, he⟩ := hb
    cases he
    have hl (i : Fin n) : ((corners (box r j)).1 i : ℝ) = (box r j i).1 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one (chart_bounds r j i).1)
    have hr (i : Fin n) : ((corners (box r j)).2 i : ℝ) = (box r j i).2 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one (chart_bounds r j i).2)
    constructor
    · intro i
      rw [← Subtype.coe_lt_coe, hl, hr]
      exact hpos i
    · intro x hx
      constructor
      · intro i
        rw [← Subtype.coe_le_coe, hl]
        exact (hx i).1
      · intro i
        rw [← Subtype.coe_le_coe, hr]
        exact (hx i).2

def binaryCover (s : Bool) : Set unitInterval :=
  if s then {x | (0 : ℝ) < x} else {x | (x : ℝ) < 1}

theorem mem_cover {x : unitInterval} {s : Bool} :
    x ∈ binaryCover s ↔ 0 < clearance s x := by
  cases s <;> simp [binaryCover, clearance, sub_pos]

def Safe (f : Maps n) (u : Binary n) (d : ℝ) : Prop :=
  ∀ b s, (b,s) ∈ parts u → ∀ x, Inside b x → d ≤ clearance s (f x)

theorem Safe.fits {f : Maps n} {u : Binary n} {d : ℝ} (h : Safe f u d) (hd : 0 < d) :
    Fits binaryCover f u := by
  intro b s hb x hx
  exact mem_cover.mpr (hd.trans_le (h b s hb x hx))

def Prescribed (z : Parameters n m) (u : Binary n) : Prop :=
  ∀ b s, (b,s) ∈ parts u → Respects z (corners b) s

theorem safe_of_prescribed {d : ℝ} (hd : 0 < d) {f : Maps n} (huse : d ≤ margin m f)
    {u : Binary n} (h : Prescribed (parameters m hd f) u) : Safe f u (margin m f) := by
  intro b s hb x hx
  obtain ⟨hp, hin⟩ := part_corners hb
  exact (prescribed_margin hd huse hp (h b s hb) (hin x hx)).le

/-- Left endpoints, counted once, with the outer wall removed.
Only positive boxes survive in `parts`. -/
def cuts (u : Binary n) (i : Fin n) : Set ℝ :=
  {x | 0 < x ∧ ∃ b s, (b,s) ∈ parts u ∧ (b i).1 = x}

def cost (u : Binary n) := ∑ i, (cuts u i).ncard

theorem cuts_finite (u : Binary n) (i : Fin n) : (cuts u i).Finite := by
  induction u using Quotient.inductionOn with
  | _ r =>
    apply (finite_range (fun j : ∀ i, r.1.I i => (box r j i).1)).subset
    rintro x ⟨_, b, s, hb, rfl⟩
    change (b,s) ∈ boxes r at hb
    obtain ⟨j, _, he⟩ := hb
    cases he
    exact ⟨j, rfl⟩

/-! ## Extending to the full mapping space

The geometric input is the transverse refinement and clipping of §8.
We ask for their continuity only along the two families being joined.
There is no assumption about the topology of a product of quotients.
The transition laws below specify the two ends of each motion *after*
deleting zero intervals. -/

def Refines (v u : Binary n) : Prop :=
  ∀ b s, (b,s) ∈ parts v → ∃ p, (p,s) ∈ parts u ∧
    ∀ i, (p i).1 ≤ (b i).1 ∧ (b i).2 ≤ (p i).2

def Clipped (k : Fin n) (t : unitInterval) (v u w : Binary n) : Prop :=
  ∀ b s, (b,s) ∈ parts v → ∃ p,
    (∀ i, i ≠ k → (p i).1 ≤ (b i).1 ∧ (b i).2 ≤ (p i).2) ∧
    (((p,s) ∈ parts w ∧ b k = ((p k).1, min (p k).2 (t : ℝ))) ∨
     ((p,s) ∈ parts u ∧ b k = (max (p k).1 (t : ℝ), (p k).2)))

theorem Refines.inside {v u : Binary n} (h : Refines v u)
    {b : Schedules.Box n} {s : Bool} (hb : (b,s) ∈ parts v) :
    ∃ p, (p,s) ∈ parts u ∧ ∀ x, Inside b x → Inside p x := by
  obtain ⟨p, hp, he⟩ := h b s hb
  exact ⟨p, hp, fun _ hx i => ⟨(he i).1.trans (hx i).1, (hx i).2.trans (he i).2⟩⟩

theorem Clipped.inside {v u w : Binary n} {k : Fin n} {t : unitInterval}
    (h : Clipped k t v u w) {b : Schedules.Box n} {s : Bool} (hb : (b,s) ∈ parts v) :
    ∃ p, ((p,s) ∈ parts u ∨ (p,s) ∈ parts w) ∧ ∀ x, Inside b x → Inside p x := by
  obtain ⟨p, ht, he⟩ := h b s hb
  refine ⟨p, he.elim (fun h => .inr h.1) (fun h => .inl h.1), ?_⟩
  intro x hx i
  by_cases hi : i = k
  · subst i
    have hh := hx k
    rcases he with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] at hh
    · exact ⟨hh.1, hh.2.trans (min_le_left ..)⟩
    · exact ⟨(le_max_left ..).trans hh.1, hh.2⟩
  · exact ⟨(ht i hi).1.trans (hx i).1, (hx i).2.trans (ht i hi).2⟩

structure Motions (k : Fin n) (S T : Maps n → Binary n) where
  start : Maps n × unitInterval → Binary n
  middle : Maps n × unitInterval → Binary n
  finish : Maps n × unitInterval → Binary n
  continuous_start : Continuous start
  continuous_middle : Continuous middle
  continuous_finish : Continuous finish
  at_start : ∀ f, start (f, 0) = S f
  at_first : ∀ f, start (f, 1) = middle (f, 0)
  at_second : ∀ f, middle (f, 1) = finish (f, 1)
  at_finish : ∀ f, finish (f, 0) = T f
  start_source : ∀ f t, Refines (start (f,t)) (S f)
  middle_source : ∀ f t, Clipped k t (middle (f,t)) (S f) (T f)
  finish_source : ∀ f t, Refines (finish (f,t)) (T f)

def phase {d : ℝ} (_ : 0 < d) (x : ℝ) : unitInterval :=
  projIcc 0 1 zero_le_one (x / d)

theorem continuous_phase {d : ℝ} (hd : 0 < d) : Continuous (phase hd) :=
  continuous_projIcc.comp (continuous_id.div_const d)

theorem phase_zero {d : ℝ} (hd : 0 < d) {x : ℝ} (hx : x ≤ 0) : phase hd x = 0 :=
  projIcc_of_le_left zero_le_one (div_nonpos_of_nonpos_of_nonneg hx hd.le)

theorem phase_one {d : ℝ} (hd : 0 < d) : phase hd d = 1 :=
  projIcc_of_right_le zero_le_one (div_self hd.ne').ge

namespace Motions
variable {k : Fin n} {S T : Maps n → Binary n} (H : Motions k S T)
  {d : ℝ} (hd : 0 < d)

/-- As the margin falls from 4d to d, each stage uses a third of that
interval. The last transverse refinement runs backwards. -/
def extend (m : ℕ) [NeZero m] (f : Maps n) : Binary n :=
  if 3*d ≤ margin m f then H.start (f, phase hd (4*d - margin m f))
  else if 2*d ≤ margin m f then H.middle (f, phase hd (3*d - margin m f))
  else H.finish (f, phase hd (margin m f - d))

theorem continuous_extend : Continuous (H.extend hd m) := by
  have hc : Continuous (margin (n := n) m) := continuous_margin
  have ha := H.continuous_start.comp (continuous_id.prodMk
    ((continuous_phase hd).comp (continuous_const.sub hc : Continuous (fun f => 4*d - margin m f))))
  have hb := H.continuous_middle.comp (continuous_id.prodMk
    ((continuous_phase hd).comp (continuous_const.sub hc : Continuous (fun f => 3*d - margin m f))))
  have he := H.continuous_finish.comp (continuous_id.prodMk
    ((continuous_phase hd).comp (hc.sub continuous_const : Continuous (fun f => margin m f - d))))
  refine Continuous.if_le ha ?_ continuous_const hc ?_
  · apply Continuous.if_le hb he continuous_const hc
    intro f h
    simp only [Function.comp_apply, id_eq]
    rw [← h, show 3*d - 2*d = d by ring, show 2*d - d = d by ring, phase_one]
    exact H.at_second f
  · intro f h
    rw [if_pos (show 2*d ≤ margin m f by linarith), ← h,
      show 4*d - 3*d = d by ring, phase_one, sub_self, phase_zero hd le_rfl]
    exact H.at_first f

theorem extend_eq_start {f : Maps n} (h : 4*d ≤ margin m f) : H.extend hd m f = S f := by
  unfold extend
  rw [if_pos (show 3*d ≤ margin m f by linarith), phase_zero hd (sub_nonpos.mpr h)]
  exact H.at_start f

theorem extend_eq_end {f : Maps n} (h : margin m f ≤ d) : H.extend hd m f = T f := by
  unfold extend
  rw [if_neg (show ¬ 3*d ≤ margin m f by linarith), if_neg (show ¬ 2*d ≤ margin m f by linarith),
    phase_zero hd (sub_nonpos.mpr h)]
  exact H.at_finish f

theorem extend_safe {f : Maps n} {e : ℝ}
    (hS : d ≤ margin m f → Safe f (S f) (margin m f)) (hT : Safe f (T f) e) :
    Safe f (H.extend hd m f) (min d e) := by
  intro b s hb x hx
  unfold extend at hb
  split_ifs at hb with ha hb'
  · obtain ⟨p, hp, he⟩ := (H.start_source f _).inside hb
    exact (min_le_left ..).trans ((show d ≤ margin m f by linarith).trans
      (hS (by linarith) p s hp x (he x hx)))
  · obtain ⟨p, hp, he⟩ := (H.middle_source f _).inside hb
    rcases hp with hp | hp
    · exact (min_le_left ..).trans ((show d ≤ margin m f by linarith).trans
        (hS (by linarith) p s hp x (he x hx)))
    · exact (min_le_right ..).trans (hT p s hp x (he x hx))
  · obtain ⟨p, hp, he⟩ := (H.finish_source f _).inside hb
    exact (min_le_right ..).trans (hT p s hp x (he x hx))

end Motions

/-! ## Fitting lifts at collapsed boxes -/

variable {X : Type*} [TopologicalSpace X] {S : Shape n Bool}

/-- Clamp to the closed box. This is continuous even at a collapsed
interval. Its image is the whole box. -/
def clamp (r : Chart S) (j : ∀ i, S.I i) (x : Cube n) : Cube n :=
  fun i => projIcc 0 1 zero_le_one (max (r.val i (j i)).1 (min (r.val i (j i)).2 (x i : ℝ)))

theorem clamp_inside (r : Chart S) (j : ∀ i, S.I i) (x : Cube n) :
    Inside (box ⟨S, r⟩ j) (clamp r j x) := by
  intro i
  obtain ⟨h0, hh, h1⟩ := (r.property i).1 (j i)
  have hlo := le_max_left (r.val i (j i)).1 (min (r.val i (j i)).2 (x i : ℝ))
  have hhi := max_le hh (min_le_left (r.val i (j i)).2 (x i : ℝ))
  unfold clamp
  rw [projIcc_of_mem zero_le_one (show _ ∈ unitInterval from ⟨h0.trans hlo, hhi.trans h1⟩)]
  exact ⟨hlo, hhi⟩

theorem clamp_eq {r : Chart S} {j : ∀ i, S.I i} {x : Cube n}
    (hx : Inside (box ⟨S, r⟩ j) x) : clamp r j x = x := by
  funext i
  have hh : (x i : ℝ) ∈ Icc (r.val i (j i)).1 (r.val i (j i)).2 := hx i
  unfold clamp
  rw [min_eq_right hh.2, max_eq_right hh.1, projIcc_of_mem zero_le_one (x i).property]

theorem continuous_clamp {r : X → Chart S} {x : X → Cube n}
    (hr : Continuous r) (hx : Continuous x) (j : ∀ i, S.I i) :
    Continuous (fun y => clamp (r y) j (x y)) := by
  apply continuous_pi
  intro i
  have ha := (continuous_apply (j i)).comp ((continuous_apply i).comp hr.subtype_val)
  exact continuous_projIcc.comp
    (ha.fst.max (ha.snd.min ((continuous_apply i).comp hx).subtype_val))

theorem continuous_clearance (s : Bool) : Continuous (clearance s) := by
  cases s
  · exact continuous_const.sub continuous_subtype_val
  · exact continuous_subtype_val

theorem chart_margin {r : X → Chart S} {F : X → Maps n}
    (hr : Continuous r) (hf : Continuous F)
    (hfit : ∀ y, RawFits binaryCover (F y) ⟨S, r y⟩) :
    ∃ e : X → ℝ, Continuous e ∧ (∀ y, 0 < e y) ∧
      ∀ y, Safe (F y) (q ⟨S, r y⟩) (e y) := by
  classical
  let V := fun (j : ∀ i, S.I i) (y : X) (x : Cube n) =>
    clearance (S.label j) (F y (clamp (r y) j x))
  have hV (j : ∀ i, S.I i) : Continuous (Function.uncurry (V j)) :=
    (continuous_clearance _).comp ((hf.comp continuous_fst).eval
      (continuous_clamp (hr.comp continuous_fst) continuous_snd j))
  have hk (j : ∀ i, S.I i) (y : X) : IsCompact (V j y '' univ) :=
    isCompact_univ.image ((hV j).comp (continuous_const.prodMk continuous_id))
  have aux (J : Finset (∀ i, S.I i)) :
      ∃ e : X → ℝ, Continuous e ∧ (∀ y, 0 < e y) ∧
        ∀ y j, j ∈ J → ∀ x, e y ≤ V j y x := by
    induction J using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, continuous_const, fun _ => zero_lt_one, by simp⟩
    | @insert j J _ ih =>
      obtain ⟨e, he, hp, hb⟩ := ih
      refine ⟨fun y => min (e y) (sInf (V j y '' univ)),
        he.min (isCompact_univ.continuous_sInf (f := V j) (hV j)), ?_, ?_⟩
      · intro y
        apply lt_min (hp y)
        obtain ⟨x, _, hh⟩ := (hk j y).sInf_mem (univ_nonempty.image _)
        rw [← hh]
        exact mem_cover.mp (hfit y j _ (clamp_inside (r y) j x))
      · intro y l hl x
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact (min_le_right ..).trans (csInf_le (hk _ y).bddBelow (mem_image_of_mem _ (mem_univ x)))
        · exact (min_le_left ..).trans (hb y l hl x)
  obtain ⟨e, he, hp, hb⟩ := aux Finset.univ
  refine ⟨e, he, hp, ?_⟩
  intro y b s h x hx
  obtain ⟨j, _, hj⟩ := h
  cases hj
  have h' := hb y j (Finset.mem_univ _) x
  unfold V at h'
  rw [clamp_eq hx] at h'
  exact h'

def HasCharts (U : Maps n → Binary n) : Prop :=
  ∃ (ι : Type) (A : ι → Set (Maps n)), LocallyFinite A ∧ (∀ i, IsClosed (A i)) ∧
    (∀ f, ∃ i, f ∈ A i) ∧ ∀ i, ∃ (S : Shape n Bool) (R : A i → Chart S),
      Continuous R ∧ ∀ f, q ⟨S, R f⟩ = U f.val

def HasFittingCharts (U : Maps n → Binary n) : Prop :=
  ∃ (ι : Type) (A : ι → Set (Maps n)), LocallyFinite A ∧ (∀ i, IsClosed (A i)) ∧
    (∀ f, ∃ i, f ∈ A i) ∧ ∀ i, ∃ (S : Shape n Bool) (R : A i → Chart S),
      Continuous R ∧ ∀ f, q ⟨S, R f⟩ = U f.val ∧ RawFits binaryCover f.val ⟨S, R f⟩

/-- A pattern records the indices of the positive intervals, separately
on each axis. A single chart has only finitely many patterns. -/
abbrev Pattern (S : Shape n Bool) := ∀ i, Set (S.I i)

def active (r : Chart S) : Pattern S :=
  fun i => {a | (r.val i a).1 < (r.val i a).2}

def keep (J : Pattern S) : Shape n Bool where
  I i := J i
  finite _ := Fintype.ofFinite _
  label j := S.label (fun i => (j i).val)

/-- Discard intervals outside J, provided they all have length zero. -/
def restrictChart (J : Pattern S) (r : Chart S) (h : active r ≤ J) : Chart (keep J) :=
  ⟨fun i a => r.val i a.val, by
    intro i
    refine ⟨fun a => (r.property i).1 a.val, ?_, ?_⟩
    · intro a b hab
      exact (r.property i).2.1 a.val b.val (fun he => hab (Subtype.ext he))
    · intro t
      obtain ⟨a, ha, ht⟩ := (r.property i).2.2 t
      exact ⟨⟨a, h i ha⟩, ha, ht⟩⟩

theorem q_restrictChart (J : Pattern S) (r : Chart S) (h : active r ≤ J) :
    q ⟨keep J, restrictChart J r h⟩ = q ⟨S, r⟩ := by
  apply Quotient.sound
  change boxes ⟨keep J, restrictChart J r h⟩ = boxes ⟨S, r⟩
  ext p
  constructor
  · rintro ⟨j, hj, he⟩
    exact ⟨fun i => (j i).val, hj, he⟩
  · rintro ⟨j, hj, he⟩
    exact ⟨fun i => ⟨j i, h i (hj i)⟩, hj, he⟩

def stratum (r : X → Chart S) (J : Pattern S) := {y | active (r y) = J}

theorem strata_cover (r : X → Chart S) :
    (⋃ J : Pattern S, closure (stratum r J)) = univ :=
  iUnion_eq_univ_iff.mpr fun y => ⟨active (r y), subset_closure (show y ∈ _ from rfl)⟩

theorem active_subset_closure {r : X → Chart S} (hr : Continuous r) (J : Pattern S)
    {y : X} (hy : y ∈ closure (stratum r J)) : active (r y) ≤ J := by
  intro i a ha
  by_contra h
  have hc := (continuous_apply a).comp ((continuous_apply i).comp hr.subtype_val)
  have he : ∀ z ∈ stratum r J, ((r z).val i a).2 ≤ ((r z).val i a).1 := by
    intro z hz
    apply le_of_not_gt
    intro hg
    have hm : a ∈ active (r z) i := hg
    rw [show active (r z) = J from hz] at hm
    exact h hm
  exact not_lt_of_ge (le_on_closure he hc.snd.continuousOn hc.fst.continuousOn hy) ha

/-- Collapse is harmless on the closure of a fixed pattern. The clamp
allows the estimate to be closed pointwise, without moving witnesses. -/
theorem closure_lift {r : X → Chart S} {F : X → Maps n} {e : X → ℝ}
    (hr : Continuous r) (hf : Continuous F)
    (he : Continuous e) (hp : ∀ y, 0 < e y) (hs : ∀ y, Safe (F y) (q ⟨S, r y⟩) (e y))
    (J : Pattern S) :
    ∃ R : closure (stratum r J) → Chart (keep J), Continuous R ∧
      ∀ y, q ⟨keep J, R y⟩ = q ⟨S, r y.val⟩ ∧ RawFits binaryCover (F y.val) ⟨keep J, R y⟩ := by
  refine ⟨fun y => restrictChart J (r y.val) (active_subset_closure hr J y.property), ?_, ?_⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply continuous_pi
    intro a
    exact (continuous_apply a.val).comp ((continuous_apply i).comp
      (hr.subtype_val.comp continuous_subtype_val))
  intro y
  refine ⟨q_restrictChart J _ _, ?_⟩
  intro j x hx
  let k : ∀ i, S.I i := fun i => (j i).val
  have hc : Continuous (fun z => clearance (S.label k) (F z (clamp (r z) k x))) :=
    (continuous_clearance _).comp (hf.eval (continuous_clamp hr continuous_const k))
  have hb (z : X) (hz : z ∈ stratum r J) :
      e z ≤ clearance (S.label k) (F z (clamp (r z) k x)) := by
    have hpos : Schedules.Positive (box ⟨S, r z⟩ k) := by
      intro i
      change k i ∈ active (r z) i
      rw [show active (r z) = J from hz]
      exact (j i).property
    exact hs z _ _ ⟨k, hpos, rfl⟩ _ (clamp_inside (r z) k x)
  have hclosed := le_on_closure hb he.continuousOn hc.continuousOn y.property
  have hx' : Inside (box ⟨S, r y.val⟩ k) x := hx
  rw [clamp_eq hx'] at hclosed
  exact mem_cover.mpr ((hp _).trans_le hclosed)

/-! ## Locally finite chart operations -/

theorem HasCharts.continuous {U : Maps n → Binary n} (h : HasCharts U) : Continuous U := by
  obtain ⟨ι, A, ha, hc, hcov, hu⟩ := h
  apply ha.continuous (iUnion_eq_univ_iff.mpr hcov) hc
  intro i
  obtain ⟨S, R, hr, hq⟩ := hu i
  apply continuousOn_iff_continuous_restrict.mpr
  rw [show (A i).restrict U = (fun f => q ⟨S, R f⟩) from funext fun f => (hq f).symm]
  exact continuous_q.comp (continuous_sigmaMk.comp hr)

theorem locallyFinite_inter {ι κ : Type} {A : ι → Set X} {B : κ → Set X}
    (ha : LocallyFinite A) (hb : LocallyFinite B) :
    LocallyFinite (fun p : ι × κ => A p.1 ∩ B p.2) := by
  intro x
  obtain ⟨s, hs, hsa⟩ := ha x
  obtain ⟨t, ht, htb⟩ := hb x
  refine ⟨s ∩ t, Filter.inter_mem hs ht, (hsa.prod htb).subset ?_⟩
  rintro ⟨i, j⟩ ⟨y, ⟨hi, hj⟩, hys, hyt⟩
  exact ⟨⟨y, hi, hys⟩, ⟨y, hj, hyt⟩⟩

theorem locallyFinite_subdivide {ι : Type} {κ : ι → Type} [∀ i, Finite (κ i)]
    {A : ι → Set X} (ha : LocallyFinite A) (B : (Σ i, κ i) → Set X)
    (hb : ∀ p, B p ⊆ A p.1) : LocallyFinite B := by
  intro x
  obtain ⟨s, hs, hsa⟩ := ha x
  refine ⟨s, hs, (hsa.biUnion (t := fun i => range (Sigma.mk (β := κ) i))
    (fun _ _ => finite_range _)).subset ?_⟩
  rintro ⟨i, j⟩ ⟨y, hy, hys⟩
  exact mem_biUnion (show i ∈ _ from ⟨y, hb ⟨i, j⟩ hy, hys⟩) ⟨j, rfl⟩

def HasMargins (U : Maps n → Binary n) : Prop :=
  ∃ (ι : Type) (A : ι → Set (Maps n)), LocallyFinite A ∧ (∀ i, IsClosed (A i)) ∧
    (∀ f, ∃ i, f ∈ A i) ∧ ∀ i, ∃ e : A i → ℝ,
      Continuous e ∧ (∀ f, 0 < e f) ∧ ∀ f, Safe f.val (U f.val) (e f)

theorem HasFittingCharts.charts {U : Maps n → Binary n} (h : HasFittingCharts U) :
    HasCharts U := by
  obtain ⟨ι, A, ha, hc, hcov, hu⟩ := h
  refine ⟨ι, A, ha, hc, hcov, ?_⟩
  intro i
  obtain ⟨S, R, hr, hq⟩ := hu i
  exact ⟨S, R, hr, fun f => (hq f).1⟩

theorem HasFittingCharts.margins {U : Maps n → Binary n} (h : HasFittingCharts U) :
    HasMargins U := by
  obtain ⟨ι, A, ha, hc, hcov, hu⟩ := h
  refine ⟨ι, A, ha, hc, hcov, ?_⟩
  intro i
  obtain ⟨S, R, hr, hq⟩ := hu i
  obtain ⟨e, he, hp, hs⟩ := chart_margin hr continuous_subtype_val (fun f => (hq f).2)
  exact ⟨e, he, hp, fun f => (hq f).1 ▸ hs f⟩

theorem HasMargins.fits {U : Maps n → Binary n} (h : HasMargins U) (f : Maps n) :
    Fits binaryCover f (U f) := by
  obtain ⟨ι, A, _, _, hcov, hu⟩ := h
  obtain ⟨i, hi⟩ := hcov f
  obtain ⟨e, _, hp, hs⟩ := hu i
  exact (hs ⟨f, hi⟩).fits (hp _)

/-- Subdivide the chart cover by the margin cover, then by patterns
on each resulting piece. The new closed cover is locally finite. -/
theorem HasCharts.fitting {U : Maps n → Binary n} (h : HasCharts U) (hm : HasMargins U) :
    HasFittingCharts U := by
  classical
  obtain ⟨ι, A, ha, hca, hcova, hu⟩ := h
  obtain ⟨κ, B, hb, hcb, hcovb, hv⟩ := hm
  choose D R hr hq using hu
  choose e he hp hs using hv
  let C := fun p : ι × κ => A p.1 ∩ B p.2
  have hc : LocallyFinite C := locallyFinite_inter ha hb
  have hcc (p : ι × κ) : IsClosed (C p) := (hca _).inter (hcb _)
  let a := fun (p : ι × κ) (f : C p) => (⟨f.val, f.property.1⟩ : A p.1)
  let b := fun (p : ι × κ) (f : C p) => (⟨f.val, f.property.2⟩ : B p.2)
  let r := fun p : ι × κ => R p.1 ∘ a p
  have hcr (p : ι × κ) : Continuous (r p) :=
    (hr _).comp (continuous_subtype_val.subtype_mk _)
  let K := Σ p : ι × κ, Pattern (D p.1)
  let E := fun k : K => closure (stratum (r k.1) k.2)
  let V := fun k : K => Subtype.val '' E k
  refine ⟨K, V, locallyFinite_subdivide hc V ?_, ?_, ?_, ?_⟩
  · rintro k _ ⟨f, _, rfl⟩
    exact f.property
  · intro k
    exact (hcc k.1).isClosedMap_subtype_val _ isClosed_closure
  · intro f
    obtain ⟨i, hi⟩ := hcova f
    obtain ⟨j, hj⟩ := hcovb f
    let y : C (i,j) := ⟨f, hi, hj⟩
    obtain ⟨J, hJ⟩ := iUnion_eq_univ_iff.mp (strata_cover (r (i,j))) y
    exact ⟨⟨(i,j), J⟩, y, hJ, rfl⟩
  · intro k
    let p := k.1
    have hc' : Continuous (e p.2 ∘ b p) := (he _).comp (continuous_subtype_val.subtype_mk _)
    have hsafe (f : C p) : Safe f.val (q ⟨D p.1, r p f⟩) (e p.2 (b p f)) := by
      rw [show q ⟨D p.1, r p f⟩ = U f.val from hq p.1 (a p f)]
      exact hs _ (b p f)
    obtain ⟨P, hP, hfit⟩ := closure_lift (hcr p) continuous_subtype_val hc'
      (fun f => hp _ _) hsafe k.2
    have hsub (f : V k) : f.val ∈ C p := by
      obtain ⟨y, _, ey⟩ := f.property
      rw [← ey]
      exact y.property
    have hsub' (f : V k) : (⟨f.val, hsub f⟩ : C p) ∈ E k := by
      obtain ⟨y, hy, ey⟩ := f.property
      exact (show y = (⟨f.val, hsub f⟩ : C p) from Subtype.ext ey) ▸ hy
    let g : V k → E k := fun f => ⟨⟨f.val, hsub f⟩, hsub' f⟩
    have hg : Continuous g := (continuous_subtype_val.subtype_mk hsub).subtype_mk hsub'
    refine ⟨keep k.2, P ∘ g, hP.comp hg, ?_⟩
    intro f
    exact ⟨(hfit (g f)).1.trans (hq _ (a p (g f).val)), (hfit (g f)).2⟩

/-! ## The quantitative upper bound from prescriptions -/

theorem binary_fallback [NeZero n] : ∃ U : Maps n → Binary n, HasFittingCharts U := by
  have hn : Numerable binaryCover := by
    apply PartitionOfUnity.exists_isSubordinate isClosed_univ
    · intro s
      simp only [show binaryCover s = {x | 0 < clearance s x} from
        Set.ext (fun _ => mem_cover)]
      exact isOpen_lt continuous_const (continuous_clearance s)
    · intro x _
      apply mem_iUnion.mpr
      by_cases h : (0 : ℝ) < x
      · exact ⟨true, h⟩
      · exact ⟨false, lt_of_le_of_lt (not_lt.mp h) zero_lt_one⟩
  obtain ⟨U, _, _, ι, A, ha, hc, hcov, hu⟩ := schedule_lifts (n := n) hn
  refine ⟨U, ι, A, ha, hc, hcov, ?_⟩
  intro i
  obtain ⟨D, r, hr, hq⟩ := hu i
  exact ⟨D, r, hr, fun y => ⟨(hq y).1, (hq y).2.1⟩⟩

def FiniteCharts (U : X → Binary n) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (A : ι → Set X), (∀ i, IsClosed (A i)) ∧
    (∀ x, ∃ i, x ∈ A i) ∧ ∀ i, ∃ (D : Shape n Bool) (R : A i → Chart D),
      Continuous R ∧ ∀ x, q ⟨D, R x⟩ = U x.val

theorem FiniteCharts.comp {Y : Type*} [TopologicalSpace Y] {U : X → Binary n}
    (hu : FiniteCharts U) {F : Y → X} (hf : Continuous F) : FiniteCharts (U ∘ F) := by
  obtain ⟨ι, hi, A, hc, hcov, hR⟩ := hu
  refine ⟨ι, hi, fun i => F ⁻¹' A i, fun i => (hc i).preimage hf, fun y => hcov (F y), ?_⟩
  intro i
  obtain ⟨D, R, hr, hq⟩ := hR i
  let g : (F ⁻¹' A i) → A i := fun y => ⟨F y.val, y.property⟩
  exact ⟨D, R ∘ g, hr.comp ((hf.comp continuous_subtype_val).subtype_mk _), fun y => hq (g y)⟩

theorem FiniteCharts.charts {U : Maps n → Binary n} (hu : FiniteCharts U) :
    HasCharts U := by
  obtain ⟨ι, hi, A, hc, hcov, hR⟩ := hu
  exact ⟨ι, A, fun _ => ⟨univ, Filter.univ_mem, (finite_univ (α := ι)).subset (subset_univ _)⟩,
    hc, hcov, hR⟩

/-- Only the whole-cube cost is needed from the prescription lemma. -/
def SignChoice (n m : ℕ) [NeZero m] : Prop :=
  ∃ U : Parameters n m → Binary n, FiniteCharts U ∧
    ∀ z, Prescribed z (U z) ∧ cost (U z) ≤ m ^ n

def CanMove (k : Fin n) : Prop :=
  ∀ S T : Maps n → Binary n, HasCharts S → HasCharts T →
    ∃ H : Motions k S T, ∀ {d : ℝ} (hd : 0 < d) (m : ℕ) [NeZero m], HasCharts (H.extend hd m)

/-- The upper-bound conclusion, including locally finite fitting lifts. -/
def UpperBound (n : ℕ) (L : ℝ≥0) : Prop :=
  ∃ V : Maps n → Binary n, Continuous V ∧ (∀ f : Maps n, Fits binaryCover f (V f)) ∧
    HasFittingCharts V ∧ ∀ f : Maps n, LipschitzWith L f → cost (V f) ≤ (⌊(L : ℝ)⌋₊ + 1)^n

theorem upper_of_signs [NeZero n] (L : ℝ≥0) (k : Fin n) (move : CanMove k)
    (signs : SignChoice n (meshCount L)) : UpperBound n L := by
  let m := meshCount L
  let d := (1 - (L : ℝ) / m) / 12
  have hd : 0 < d := div_pos (sub_pos.mpr (mesh_ratio L)) (by norm_num)
  obtain ⟨P, hp, hz⟩ := signs
  let S := P ∘ parameters m hd
  obtain ⟨T, ht⟩ := binary_fallback (n := n)
  obtain ⟨H, hH⟩ := move S T (hp.comp (continuous_parameters hd)).charts ht.charts
  have hs (f : Maps n) : d ≤ margin m f → Safe f (S f) (margin m f) :=
    fun h => safe_of_prescribed hd h (hz _).1
  have hmargin : HasMargins (H.extend hd m) := by
    obtain ⟨ι, A, ha, hc, hcov, he⟩ := ht.margins
    refine ⟨ι, A, ha, hc, hcov, ?_⟩
    intro i
    obtain ⟨e, he', hpos, hsafe⟩ := he i
    exact ⟨fun f => min d (e f), continuous_const.min he', fun f => lt_min hd (hpos _),
      fun f => H.extend_safe hd (hs f.val) (hsafe f)⟩
  refine ⟨H.extend hd m, H.continuous_extend hd, hmargin.fits,
    (hH hd m).fitting hmargin, ?_⟩
  intro f hf
  have h : 4*d ≤ margin m f := by
    unfold d margin
    linarith [osc_bound (m := m) hf]
  rw [H.extend_eq_start hd h]
  exact (hz _).2

end Schedules.Upper
