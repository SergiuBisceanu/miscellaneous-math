import MarkovTraces.Space

/-! Quadratic gaps for the sharpness construction. The assumptions on the
centres are explicit neighbourhoods of the parameters at w = 1. -/

noncomputable section
namespace MarkovTraces.Gaps

variable {ι : Type} [Fintype ι] [Nonempty ι]

abbrev Q : Subfield ℝ := (Rat.castHom ℝ).fieldRange

private theorem two_mem : (2:ℝ) ∈ Q := by
  simp

private theorem quarter_mem : (1/4:ℝ) ∈ Q := by
  simp

/-- The exit weights may be nonuniform. The construction in the paper
uses constant v and separates the centres by a geometric progression. -/
structure Grid (ι : Type) [Fintype ι] where
  x : ι → ℝ
  y : ι → ℝ
  v : ι → ℝ
  z : ι × ι → ℝ
  hx : ∀ i, 19/20 ≤ x i ∧ x i ≤ 21/20
  hy : ∀ j, 19/20 ≤ y j ∧ y j ≤ 21/20
  hv : ∀ j, 0 < v j
  vz : ∑ j, v j = 1
  uz : ∑ j, y j * v j = 1
  hz : ∀ p, 12/25 ≤ z p ∧ z p ≤ 13/25
  square : ∀ i j, z (i,j)^2 = x i * y j / 4
  apart : Function.Injective z
  rx : ∀ i, x i ∈ Q
  ry : ∀ j, y j ∈ Q
  rv : ∀ j, v j ∈ Q
  rz : ∀ p, z p ∈ Q

namespace Grid

variable (g : Grid ι) {ε : ℝ}

def weight (ε : ℝ) (i j : ι) : ℝ :=
  g.v j * ((g.x i + g.y j - 2*g.z (i,j) - ε) / (1 - 1/4))

def c (ε : ℝ) (i : ι) : ℝ := (∑ j, g.weight ε i j)⁻¹

def data (ε : ℝ) : Data ι where
  T i j := g.c ε i * g.weight ε i j
  c := g.c ε
  f i := g.x i * g.c ε i
  u j := g.y j * g.v j
  v := g.v
  a := 1/4
  b := 1/4

private theorem c_pos (he : ε < 1/100) (i : ι) : 0 < g.c ε i := by
  apply inv_pos.mpr
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro j _
  apply mul_pos (g.hv j)
  exact div_pos (by linarith [(g.hx i).1, (g.hy j).1, (g.hz (i,j)).2]) (by norm_num)

/-- Choosing c by row normalization gives two strictly positive input blocks. -/
theorem positive_inputs (he : ε < 1/100) :
    Normalized (g.data ε) ∧
    (∀ i, 0 < (g.data ε).c i ∧ 0 < (g.data ε).f i ∧
      0 < (g.data ε).u i ∧ 0 < (g.data ε).v i) ∧
    (∀ i j, (g.data ε).c i * (g.data ε).u j < (g.data ε).T i j ∧
      (g.data ε).f i * (g.data ε).v j < (g.data ε).T i j) := by
  refine ⟨⟨fun i => ?_, g.uz, g.vz⟩, fun i => ?_, fun i j => ?_⟩
  · have h := inv_pos.mp (g.c_pos he i)
    simp only [data, ← Finset.mul_sum, c]
    exact inv_mul_cancel₀ h.ne'
  · exact ⟨g.c_pos he i, mul_pos (by linarith [(g.hx i).1] : 0 < g.x i) (g.c_pos he i),
      mul_pos (by linarith [(g.hy i).1] : 0 < g.y i) (g.hv i), g.hv i⟩
  · simp only [data, weight]
    rw [mul_comm (g.y j), mul_comm (g.x i), mul_assoc, mul_comm (g.x i) (g.v j)]
    constructor <;> apply (mul_lt_mul_iff_right₀ (g.c_pos he i)).mpr <;>
      apply (mul_lt_mul_iff_right₀ (g.hv j)).mpr <;>
      apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 1-1/4)).mpr <;>
      linarith [(g.hx i).1, (g.hy j).1, (g.hz (i,j)).2]

omit [Nonempty ι] in
theorem factor (ε r : ℝ) (i j : ι) :
    quadratic (g.data ε) (1/4) r i j =
      g.c ε i * g.v j * ((r - g.z (i,j))^2 - ε*r) := by
  simp only [quadratic, data, weight]
  linear_combination -(g.c ε i * g.v j) * g.square i j

/-- The allowed parameter interval contains [2/5,3/5] in its interior. -/
theorem wide (he : ε < 1/100) :
    ∃ R S, Rectangle (g.data ε) R S ∧ 3/4 ≤ R ∧ 3/4 ≤ S ∧ R ≤ 1 := by
  obtain ⟨_, h, _⟩ := g.positive_inputs he
  have box := rectangle_of_ratios (d := g.data ε)
    (fun j => (h j).2.2.1.le) (fun j => (h j).2.2.2.le)
    (fun i => (h i).1.le) (fun i => (h i).2.1.le)
  refine ⟨_, _, box, (box.hor _).mpr ⟨by norm_num, fun j => ?_, fun i => ?_⟩,
    (box.ver _).mpr ⟨by norm_num, fun j => ?_, fun i => ?_⟩, ((box.hor _).mp le_rfl).1⟩
  · exact mul_le_mul_of_nonneg_right (by linarith [(g.hy j).1] : (3:ℝ)/4 ≤ g.y j) (g.hv j).le
  · exact mul_le_mul_of_nonneg_right (by linarith [(g.hx i).1] : (3:ℝ)/4 ≤ g.x i) (g.c_pos he i).le
  · simp only [data, ← mul_assoc]
    exact mul_le_of_le_one_left (g.hv j).le (by linarith [(g.hy j).2])
  · simp only [data, ← mul_assoc]
    exact mul_le_of_le_one_left (g.c_pos he i).le (by linarith [(g.hx i).2])

/-- A common radius smaller than one third of every centre spacing. -/
theorem radius : ∃ δ : ℝ, 0 < δ ∧ δ < 1/20 ∧
    ∀ p q, p ≠ q → 3*δ ≤ |g.z p - g.z q| := by
  classical
  let dist : (ι × ι) × (ι × ι) → ℝ :=
    fun p => if p.1 = p.2 then 1 else |g.z p.1 - g.z p.2|
  obtain ⟨p, _, hp⟩ := Finset.univ.exists_min_image dist Finset.univ_nonempty
  have hd : 0 < dist p := by
    unfold dist
    split
    · norm_num
    · exact abs_pos.mpr (sub_ne_zero.mpr (g.apart.ne ‹_›))
  refine ⟨min (dist p / 3) (1/25), lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro i j hij
  have h := hp (i,j) (Finset.mem_univ _)
  have he : dist (i,j) = |g.z i - g.z j| := if_neg hij
  rw [he] at h
  linarith [min_le_left (dist p / 3) ((1:ℝ)/25)]

private theorem arc (he : ε < 1/100) {r : ℝ} (hr : 2/5 ≤ r) (hr' : r ≤ 3/5) :
    Feasible (g.data ε) r (1/4/r) ↔ ∀ p, ε*r ≤ (r - g.z p)^2 := by
  obtain ⟨R, S, box, hR, hS, _⟩ := g.wide he
  have hp : 0 < r := by linarith
  have hs : (1:ℝ)/4/r ≤ S := (div_le_iff₀ hp).mpr (by nlinarith)
  have eq := mul_div_cancel₀ ((1:ℝ)/4) hp.ne'
  have test (i j : ι) : 0 ≤ margin (g.data ε) r (1/4/r) i j ↔
      ε*r ≤ (r - g.z (i,j))^2 := by
    have h : r * margin (g.data ε) r (1/4/r) i j =
        quadratic (g.data ε) (1/4) r i j := by
      unfold margin quadratic
      rw [eq]
      field_simp
      ring
    rw [← mul_nonneg_iff_of_pos_left hp, h, g.factor,
      mul_nonneg_iff_of_pos_left (mul_pos (g.c_pos he i) (g.hv j)), sub_nonneg]
  have hm : (1:ℝ)/4 = min (g.data ε).a (g.data ε).b := by simp [data]
  rw [feasible_rectangle box hm (by norm_num)]
  exact ⟨fun h ⟨i,j⟩ => (test i j).mp (h.2.2.2.2.2 i j),
    fun h => ⟨hp.le, by linarith, by positivity, hs, eq.le, fun i j => (test i j).mpr (h (i,j))⟩⟩

private theorem forbidden (he : 0 < ε) (he' : ε < 1/100) (p : ι × ι) (s : ℝ) :
    ¬ Feasible (g.data ε) (g.z p) s := by
  intro h
  obtain ⟨R, S, box, _, hS, _⟩ := g.wide he'
  have hm : (1:ℝ)/4 = min (g.data ε).a (g.data ε).b := by simp [data]
  obtain ⟨_, hz, _, _, hcap, _⟩ := (feasible_rectangle box hm (by norm_num)).mp h
  obtain ⟨lo, hi⟩ := g.hz p
  have hp : 0 < g.z p := by linarith
  have h₁ : s ≤ 1/4/g.z p := (le_div_iff₀ hp).mpr (by rwa [mul_comm])
  have h₂ : (1:ℝ)/4/g.z p ≤ S := (div_le_iff₀ hp).mpr (by nlinarith)
  have bad := feasible_mono box hm (by norm_num) h le_rfl h₁ hz h₂
    (mul_div_cancel₀ _ hp.ne').le
  have q := (g.arc he' (by linarith : 2/5 ≤ g.z p) (by linarith)).mp bad p
  exact (mul_pos he hp).not_ge (by simpa using q)

/-- For a sufficiently small rational perturbation, choose one feasible point
before the first gap and one just beyond each centre. Every two witnesses
are separated by a vertical line missing the entire feasible region. -/
theorem witnesses :
    ∃ ε : ℚ, 0 < (ε : ℝ) ∧ (ε : ℝ) < 1/100 ∧
    ∃ w : Option (ι × ι) → ℝ × ℝ,
      (∀ i, Feasible (g.data ε) (w i).1 (w i).2) ∧
      ∀ i j, i ≠ j → ∃ t, (∀ s, ¬ Feasible (g.data ε) t s) ∧
        ((w i).1 < t ∧ t < (w j).1 ∨ (w j).1 < t ∧ t < (w i).1) := by
  obtain ⟨δ, hd, hd', sep⟩ := g.radius
  obtain ⟨ε, he, heδ⟩ := exists_rat_btwn (show (0:ℝ) < δ^2 by positivity)
  have he' : (ε : ℝ) < 1/100 := by nlinarith
  let r : Option (ι × ι) → ℝ
    | none => 2/5
    | some p => g.z p + δ
  refine ⟨ε, he, he', fun i => (r i, 1/4/r i), ?_, ?_⟩
  · intro i
    have hr : 2/5 ≤ r i ∧ r i ≤ 3/5 := by
      cases i with
      | none => norm_num [r]
      | some p =>
        dsimp only [r]
        constructor <;> linarith [(g.hz p).1, (g.hz p).2]
    apply (g.arc he' hr.1 hr.2).mpr
    intro p
    have far : δ ≤ |r i - g.z p| := by
      cases i with
      | none =>
        dsimp only [r]
        linarith [neg_le_abs ((2:ℝ)/5 - g.z p), (g.hz p).1]
      | some q =>
        dsimp only [r]
        by_cases h : q = p
        · rw [h, add_sub_cancel_left, abs_of_pos hd]
        · have tri := abs_sub_le (g.z q) (g.z q + δ) (g.z p)
          rw [show g.z q - (g.z q + δ) = -δ by ring, abs_neg, abs_of_pos hd] at tri
          linarith [sep q p h]
    exact (mul_le_of_le_one_right he.le (by linarith [hr.2] : r i ≤ 1)).trans
      (heδ.le.trans (by simpa using pow_le_pow_left₀ hd.le far 2))
  · intro i j hij
    change ∃ t, (∀ s, ¬ Feasible (g.data ε) t s) ∧
      (r i < t ∧ t < r j ∨ r j < t ∧ t < r i)
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some p =>
        exact ⟨g.z p, g.forbidden he he' p, Or.inl
          ⟨by dsimp only [r]; linarith [(g.hz p).1], by dsimp only [r]; linarith⟩⟩
    | some p =>
      cases j with
      | none =>
        exact ⟨g.z p, g.forbidden he he' p, Or.inr
          ⟨by dsimp only [r]; linarith [(g.hz p).1], by dsimp only [r]; linarith⟩⟩
      | some q =>
        have h := sep p q (fun e => hij (congrArg some e))
        dsimp only [r]
        rcases le_total (g.z q) (g.z p) with hl | hl
        · rw [abs_of_nonneg (sub_nonneg.mpr hl)] at h
          exact ⟨g.z p, g.forbidden he he' p, Or.inr ⟨by linarith, by linarith⟩⟩
        · rw [abs_of_nonpos (sub_nonpos.mpr hl)] at h
          exact ⟨g.z q, g.forbidden he he' q, Or.inl ⟨by linarith, by linarith⟩⟩

/-- A rational base sufficiently close to one keeps every power in range. -/
private theorem small_base (N : ℕ) :
    ∃ w : ℚ, 1 < (w : ℝ) ∧ ∀ n ≤ N, (w : ℝ)^n ≤ 51/50 := by
  have hc : ContinuousAt (fun x : ℝ => x^N) 1 := by fun_prop
  obtain ⟨δ, hd, hh⟩ := Metric.continuousAt_iff.mp hc (1/50) (by norm_num)
  obtain ⟨w, hw, hw'⟩ := exists_rat_btwn (show (1:ℝ) < 1+δ by linarith)
  have he := hh (x := (w:ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  simp only [one_pow, Real.dist_eq, abs_lt] at he
  refine ⟨w, hw, fun n hn => (pow_le_pow_right₀ hw.le hn).trans ?_⟩
  linarith [he.2]

/-- Row and column exponents enumerate the k² different powers. -/
theorem geometric (k : ℕ) [NeZero k] : Nonempty (Grid (Fin k)) := by
  obtain ⟨w, hw, bound⟩ := small_base (k*k*2)
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  let a := fun j : Fin k => (w : ℝ)^(j.val*2)
  let d := (∑ j, a j) / k
  have ha (j : Fin k) : 1 ≤ a j ∧ a j ≤ 51/50 := by
    refine ⟨one_le_pow₀ hw.le, bound _ (Nat.mul_le_mul_right _ ?_)⟩
    exact j.isLt.le.trans (Nat.le_mul_of_pos_right _ (NeZero.pos k))
  have hd : 1 ≤ d := by
    apply (one_le_div hk).mpr
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (ha j).1)
  have hd' : d ≤ 51/50 := by
    apply (div_le_iff₀ hk).mpr
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (ha j).2)
  have hp : 0 < d := by linarith
  have rw' := SubfieldClass.ratCast_mem Q w
  have rk : (k : ℝ) ∈ Q := by simp
  have ra (j : Fin k) : a j ∈ Q := Q.pow_mem rw' _
  have rd : d ∈ Q := Q.div_mem (Q.sum_mem fun j _ => ra j) rk
  refine ⟨{
    x := fun i => d * (w:ℝ)^(k*i.val*2)
    y := fun j => a j / d
    v := fun _ => 1/k
    z := fun p => (w:ℝ)^(finProdFinEquiv p).val / 2
    hx := ?_, hy := ?_, hv := fun _ => by positivity, vz := ?_, uz := ?_,
    hz := ?_, square := ?_, apart := ?_
    rx := fun _ => Q.mul_mem rd (Q.pow_mem rw' _)
    ry := fun j => Q.div_mem (ra j) rd
    rv := fun _ => Q.div_mem Q.one_mem rk
    rz := fun _ => Q.div_mem (Q.pow_mem rw' _) two_mem }⟩
  · intro i
    have low : 1 ≤ (w:ℝ)^(k*i.val*2) := one_le_pow₀ hw.le
    have high := bound _ (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left k i.isLt.le))
    constructor
    · exact le_trans (by norm_num) (one_le_mul_of_one_le_of_one_le hd low)
    · exact (mul_le_mul hd' high (by linarith) (by norm_num)).trans (by norm_num)
  · intro j
    rw [le_div_iff₀ hp, div_le_iff₀ hp]
    constructor <;> linarith [(ha j).1, (ha j).2]
  · simp [hk.ne']
  · have eq : ∑ j, a j = d * k := (div_mul_cancel₀ _ hk.ne').symm
    rw [← Finset.sum_mul, ← Finset.sum_div, eq]
    field_simp
  · intro p
    have h := (finProdFinEquiv p).isLt.le
    have high := bound _ (h.trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)))
    have low : 1 ≤ (w:ℝ)^(finProdFinEquiv p).val := one_le_pow₀ hw.le
    constructor <;> linarith
  · intro i j
    unfold a
    rw [finProdFinEquiv_apply_val, pow_add, pow_mul _ _ 2, pow_mul _ _ 2]
    field_simp
    norm_num
  · intro p q he
    apply finProdFinEquiv.injective
    apply Fin.ext
    apply (pow_right_strictMono₀ hw).injective
    linarith

omit [Nonempty ι] in
private theorem rational (ε : ℚ) :
    (∀ i j, (g.data ε).T i j ∈ Q) ∧ (∀ i, (g.data ε).c i ∈ Q) ∧
    (∀ i, (g.data ε).f i ∈ Q) ∧ (∀ i, (g.data ε).u i ∈ Q) ∧
    (∀ i, (g.data ε).v i ∈ Q) := by
  have hw (i j : ι) : g.weight ε i j ∈ Q :=
    Q.mul_mem (g.rv j) (Q.div_mem (Q.sub_mem (Q.sub_mem (Q.add_mem (g.rx i) (g.ry j))
      (Q.mul_mem two_mem (g.rz (i,j)))) (SubfieldClass.ratCast_mem Q ε))
      (Q.sub_mem Q.one_mem quarter_mem))
  have hc (i : ι) : g.c ε i ∈ Q := Q.inv_mem (Q.sum_mem fun j _ => hw i j)
  exact ⟨fun i j => Q.mul_mem (hc i) (hw i j), hc, fun i => Q.mul_mem (g.rx i) (hc i),
    fun j => Q.mul_mem (g.ry j) (g.rv j), g.rv⟩

end Grid

/-- The extra label none is the one private state of the input chain. -/
def chain (T : ι → ι → ℝ) (c u : ι → ℝ) (a : ℝ) : Option ι → Option ι → ℝ
  | none, none => a
  | none, some j => (1-a)*u j
  | some i, none => c i
  | some i, some j => T i j - c i * u j

def PositiveRational (P : Option ι → Option ι → ℝ) : Prop :=
  (∀ i, ∑ j, P i j = 1) ∧ (∀ i j, 0 < P i j) ∧ ∀ i j, ∃ q : ℚ, (q : ℝ) = P i j

omit [Nonempty ι] in
private theorem good_chain {T : ι → ι → ℝ} {c u : ι → ℝ}
    (ht : ∀ i, ∑ j, T i j = 1) (hu : ∑ j, u j = 1) (hc : ∀ i, 0 < c i)
    (hp : ∀ j, 0 < u j) (h : ∀ i j, c i * u j < T i j)
    (rt : ∀ i j, T i j ∈ Q) (rc : ∀ i, c i ∈ Q) (ru : ∀ j, u j ∈ Q) :
    PositiveRational (chain T c u (1/4)) := by
  refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [Fintype.sum_option]
    cases i <;> simp only [chain, Finset.sum_sub_distrib, ← Finset.mul_sum, ht, hu] <;> ring
  · cases i <;> cases j
    · norm_num [chain]
    · exact mul_pos (by norm_num : (0:ℝ) < 1-1/4) (hp _)
    · exact hc _
    · exact sub_pos.mpr (h _ _)
  · suffices chain T c u (1/4) i j ∈ Q from RingHom.mem_fieldRange.mp this
    cases i <;> cases j
    · exact quarter_mem
    · exact Q.mul_mem (Q.sub_mem Q.one_mem quarter_mem) (ru _)
    · exact rc _
    · exact Q.sub_mem (rt _ _) (Q.mul_mem (rc _) (ru _))

/-- The upper bound on the number of components of the switching-parameter
region is attained for positive rational stochastic inputs in every size. -/
theorem sharp (k : ℕ) [NeZero k] :
    ∃ d : Data (Fin k), d.a = 1/4 ∧ d.b = 1/4 ∧ Normalized d ∧
      PositiveRational (chain d.T d.c d.u d.a) ∧ PositiveRational (chain d.T d.f d.v d.b) ∧
      (connectedComponentIn (region d) '' region d).encard = ((k^2+1 : ℕ) : ℕ∞) := by
  obtain ⟨g⟩ := Grid.geometric k
  obtain ⟨ε, _, he, w, hw, hs⟩ := g.witnesses
  obtain ⟨hn, hp, h⟩ := g.positive_inputs he
  obtain ⟨rt, rc, rf, ru, rv⟩ := g.rational ε
  obtain ⟨R, S, box, _⟩ := g.wide he
  refine ⟨g.data ε, rfl, rfl, hn, ?_, ?_, le_antisymm ?_ ?_⟩
  · exact good_chain hn.1 hn.2.1 (fun i => (hp i).1) (fun j => (hp j).2.2.1)
      (fun i j => (h i j).1) rt rc ru
  · exact good_chain hn.1 hn.2.2 (fun i => (hp i).2.1) (fun j => (hp j).2.2.2)
      (fun i j => (h i j).2) rt rf rv
  · have hm : (1:ℝ)/4 = min (g.data ε).a (g.data ε).b := by simp [Grid.data]
    simpa using component_bound box hm (by norm_num) (fun i => (hp i).1.le)
      (fun i => (hp i).2.2.2.le)
  · simpa only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, pow_two] using
      separated_bound (d := g.data ε) w hw hs

/-- For every positive k, strictly positive rational stochastic inputs
on k + 1 states attain the bound in the space of joint matrices. -/
theorem completion_sharp (k : ℕ) [NeZero k] :
    ∃ d : Data (Fin k), d.a = 1/4 ∧ d.b = 1/4 ∧ Normalized d ∧
      PositiveRational (chain d.T d.c d.u d.a) ∧ PositiveRational (chain d.T d.f d.v d.b) ∧
      (connectedComponentIn (completions d) '' completions d).encard = ((k^2+1 : ℕ) : ℕ∞) := by
  obtain ⟨d, ha, hb, hd, hK, hL, he⟩ := sharp k
  exact ⟨d, ha, hb, hd, hK, hL,
    (component_count_eq hd (by rw [ha]; norm_num) (by rw [hb]; norm_num)).trans he⟩

end MarkovTraces.Gaps
