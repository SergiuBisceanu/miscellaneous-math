import MarkovTraces.Base

/-! A test on the upper boundary of the region of switching probabilities. -/
noncomputable section
namespace MarkovTraces

variable {ι : Type} {d : Data ι} {r s x y R S m : ℝ}

/-- The separate linear constraints on each coordinate give a rectangle. -/
structure Rectangle (d : Data ι) (R S : ℝ) : Prop where
  hor : ∀ t, t ≤ R ↔ t ≤ 1 ∧ (∀ j, t * d.v j ≤ d.u j) ∧ (∀ i, t * d.c i ≤ d.f i)
  ver : ∀ t, t ≤ S ↔ t ≤ 1 ∧ (∀ j, t * d.u j ≤ d.v j) ∧ (∀ i, t * d.f i ≤ d.c i)

private def ratioBound (a b : ℝ) := if 0 < a then min 1 (b/a) else 1

private theorem ratio_le {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    t ≤ ratioBound a b ↔ t ≤ 1 ∧ t*a ≤ b := by
  rcases ha.eq_or_lt with he | hp
  · subst a
    simp [ratioBound, hb]
  · simp [ratioBound, hp, le_div_iff₀ hp]

/-- Minimize the two lists of upper bounds, ignoring vanishing denominators. -/
def side [Fintype ι] [Nonempty ι] (a b c f : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => min (ratioBound (a i) (b i))
    (ratioBound (c i) (f i)))

private theorem side_le [Fintype ι] [Nonempty ι] {a b c f : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) (hf : ∀ i, 0 ≤ f i)
    (t : ℝ) : t ≤ side a b c f ↔ t ≤ 1 ∧ (∀ j, t*a j ≤ b j) ∧ (∀ i, t*c i ≤ f i) := by
  simp only [side, Finset.le_inf'_iff, Finset.mem_univ, forall_const, le_min_iff,
    ratio_le (ha _) (hb _), ratio_le (hc _) (hf _)]
  constructor
  · intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨(h i).1.1, fun j => (h j).1.2, fun j => (h j).2.2⟩
  · rintro ⟨h, p, q⟩ i
    exact ⟨⟨h, p i⟩, h, q i⟩

theorem rectangle_of_ratios [Fintype ι] [Nonempty ι]
    (hu : ∀ i, 0 ≤ d.u i) (hv : ∀ i, 0 ≤ d.v i) (hc : ∀ i, 0 ≤ d.c i) (hf : ∀ i, 0 ≤ d.f i) :
    Rectangle d (side d.v d.u d.c d.f) (side d.u d.v d.f d.c) :=
  ⟨side_le hv hu hc hf, side_le hu hv hf hc⟩

/-- Numerator of an entry of the direct block. -/
def margin (d : Data ι) (r s : ℝ) (i j : ι) : ℝ :=
  (1-r*s)*d.T i j - (d.c i - s*d.f i)*d.u j - (d.f i - r*d.c i)*d.v j

theorem feasible_rectangle (box : Rectangle d R S) (hm : m = min d.a d.b) (hm' : m < 1) :
    Feasible d r s ↔ 0 ≤ r ∧ r ≤ R ∧ 0 ≤ s ∧ s ≤ S ∧ r*s ≤ m ∧
      ∀ i j, 0 ≤ margin d r s i j := by
  have eq (h : r*s ≤ m) (i j : ι) : 0 ≤ direct d r s i j ↔ 0 ≤ margin d r s i j := by
    have hd := sub_pos.mpr (h.trans_lt hm')
    rw [← mul_nonneg_iff_of_pos_left hd]
    have he : (1-r*s)*direct d r s i j = margin d r s i j := by
      unfold direct enterX enterY margin
      field_simp
    rw [he]
  rw [box.hor, box.ver]
  constructor
  · rintro ⟨hr, hr', hs, hs', h₁, h₂, hu, hv, hc, hf, hD⟩
    have h : r*s ≤ m := hm.symm ▸ le_min h₁ h₂
    exact ⟨hr, ⟨hr', hu, hc⟩, hs, ⟨hs', hv, hf⟩, h, fun i j => (eq h i j).mp (hD i j)⟩
  · rintro ⟨hr, ⟨hr', hu, hc⟩, hs, ⟨hs', hv, hf⟩, h, hD⟩
    obtain ⟨h₁, h₂⟩ := le_min_iff.mp (h.trans_eq hm)
    exact ⟨hr, hr', hs, hs', h₁, h₂, hu, hv, hc, hf, fun i j => (eq h i j).mpr (hD i j)⟩

/-- The direct block increases in both coordinates inside the permitted region. -/
theorem feasible_mono (box : Rectangle d R S) (hm : m = min d.a d.b) (hm' : m < 1)
    (h : Feasible d r s) (hr : r ≤ x) (hs : s ≤ y)
    (hx : x ≤ R) (hy : y ≤ S) (hxy : x*y ≤ m) : Feasible d x y := by
  obtain ⟨hr₀, _, hs₀, hs', hrs, hD⟩ := (feasible_rectangle box hm hm').mp h
  refine (feasible_rectangle box hm hm').mpr
    ⟨hr₀.trans hr, hx, hs₀.trans hs, hy, hxy, fun i j => ?_⟩
  obtain ⟨_, hv, hf⟩ := (box.ver s).mp hs'
  obtain ⟨_, hu, hc⟩ := (box.hor x).mp hx
  have h₀ := sub_pos.mpr (hrs.trans_lt hm')
  have h₁ := sub_pos.mpr ((mul_le_mul_of_nonneg_left hs (hr₀.trans hr)).trans_lt (hxy.trans_lt hm'))
  have h₂ := sub_pos.mpr (hxy.trans_lt hm')
  have hp : 0 ≤ margin d x s i j := by
    apply nonneg_of_mul_nonneg_right _ h₀
    have he : (1-r*s)*margin d x s i j = (1-x*s)*margin d r s i j +
        (x-r)*(d.c i-s*d.f i)*(d.v j-s*d.u j) := by unfold margin; ring
    rw [he]
    exact add_nonneg (mul_nonneg h₁.le (hD i j))
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (hf i))) (sub_nonneg.mpr (hv j)))
  apply nonneg_of_mul_nonneg_right _ h₁
  have he : (1-x*s)*margin d x y i j = (1-x*y)*margin d x s i j +
      (y-s)*(d.f i-x*d.c i)*(d.u j-x*d.v j) := by unfold margin; ring
  rw [he]
  exact add_nonneg (mul_nonneg h₂.le hp)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (hc i))) (sub_nonneg.mpr (hu j)))

/-- Test the corner, the two axis endpoints, or the arc cut out by the product cap. -/
def OnFrontier (R S m r s : ℝ) : Prop :=
  if R*S ≤ m then r = R ∧ s = S
  else if m = 0 then (r = R ∧ s = 0) ∨ (r = 0 ∧ s = S)
  else r*s = m

theorem frontier_dominates (box : Rectangle d R S) (hm : m = min d.a d.b) (hm' : m < 1)
    (h : Feasible d r s) :
    ∃ x y, Feasible d x y ∧ OnFrontier R S m x y ∧ r ≤ x ∧ s ≤ y := by
  obtain ⟨hr, hr', hs, hs', cap, _⟩ := (feasible_rectangle box hm hm').mp h
  have hm₀ := (mul_nonneg hr hs).trans cap
  unfold OnFrontier
  split_ifs with hc hz
  · exact ⟨R, S, feasible_mono box hm hm' h hr' hs' le_rfl le_rfl hc, ⟨rfl, rfl⟩, hr', hs'⟩
  · have eq := le_antisymm (cap.trans_eq hz) (mul_nonneg hr hs)
    rcases mul_eq_zero.mp eq with he | he
    · subst r
      exact ⟨0, S, feasible_mono box hm hm' h le_rfl hs' hr' le_rfl (by simpa using hm₀),
        Or.inr ⟨rfl, rfl⟩, le_rfl, hs'⟩
    · subst s
      exact ⟨R, 0, feasible_mono box hm hm' h hr' le_rfl le_rfl hs' (by simpa using hm₀),
        Or.inl ⟨rfl, rfl⟩, hr', le_rfl⟩
  · by_cases hf : R*s ≤ m
    · have hR : 0 < R := lt_of_le_of_ne (hr.trans hr') (by
        intro he
        exact hc (by simpa [← he] using hm₀))
      have low : s ≤ m/R := (le_div_iff₀ hR).mpr (by rwa [mul_comm])
      have high : m/R ≤ S := (div_le_iff₀ hR).mpr (by rw [mul_comm]; exact le_of_not_ge hc)
      have eq := mul_div_cancel₀ m hR.ne'
      exact ⟨R, m/R, feasible_mono box hm hm' h hr' low le_rfl high eq.le, eq, hr', low⟩
    · have hsp : 0 < s := lt_of_le_of_ne hs (by
        intro he
        exact hf (by simpa [← he] using hm₀))
      have low := (le_div_iff₀ hsp).mpr cap
      have high := (div_le_iff₀ hsp).mpr (le_of_not_ge hf)
      have eq := div_mul_cancel₀ m hsp.ne'
      exact ⟨m/s, s, feasible_mono box hm hm' h low le_rfl high hs' eq.le, eq, low, le_rfl⟩

/-- Each direct entry contributes one quadratic inequality along the hyperbola. -/
def quadratic (d : Data ι) (m r : ℝ) (i j : ι) : ℝ :=
  d.c i * d.v j * r^2 + ((1-m)*d.T i j - d.c i*d.u j - d.f i*d.v j)*r + m*d.f i*d.u j

theorem hyperbola_test (box : Rectangle d R S) (hm : m = min d.a d.b) (hm' : m < 1)
    (hm₀ : 0 < m) (hS : 0 < S) (hc : m < R*S) :
    (∃ r s, Feasible d r s) ↔ ∃ r, m/S ≤ r ∧ r ≤ R ∧ ∀ i j, 0 ≤ quadratic d m r i j := by
  have test (r s : ℝ) (hr : 0 < r) (he : r*s = m) (i j : ι) :
      0 ≤ margin d r s i j ↔ 0 ≤ quadratic d m r i j := by
    rw [← mul_nonneg_iff_of_pos_left hr]
    have eq : r * margin d r s i j = quadratic d m r i j := by
      rw [← he]
      unfold margin quadratic
      ring
    rw [eq]
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨r, s, hp, he, _, _⟩ := frontier_dominates box hm hm' h
    simp only [OnFrontier, if_neg hc.not_ge, if_neg hm₀.ne'] at he
    obtain ⟨hr, hr', _, hs', _, hd⟩ := (feasible_rectangle box hm hm').mp hp
    have low := (div_le_iff₀ hS).mpr (he.symm.le.trans (mul_le_mul_of_nonneg_left hs' hr))
    exact ⟨r, low, hr', fun i j => (test r s ((div_pos hm₀ hS).trans_le low) he i j).mp (hd i j)⟩
  · rintro ⟨r, low, hr', hq⟩
    have hr := (div_pos hm₀ hS).trans_le low
    have hs : m/r ≤ S := (div_le_iff₀ hr).mpr (by rw [mul_comm]; exact (div_le_iff₀ hS).mp low)
    have he := mul_div_cancel₀ m hr.ne'
    exact ⟨r, m/r, (feasible_rectangle box hm hm').mpr ⟨hr.le, hr', (div_pos hm₀ hr).le,
      hs, he.le, fun i j => (test r (m/r) hr he i j).mpr (hq i j)⟩⟩

/-- If just one boundary point survives, it suffices to test its two coordinate
segments. The margin constraints on either segment are affine. -/
theorem uniqueness_test (box : Rectangle d R S) (hm : m = min d.a d.b) (hm' : m < 1)
    (h : Feasible d r s) :
    (∀ x y, Feasible d x y → x = r ∧ y = s) ↔
      (∀ x y, Feasible d x y → OnFrontier R S m x y → x = r ∧ y = s) ∧
      (∀ x, x < r → ¬Feasible d x s) ∧ (∀ y, y < s → ¬Feasible d r y) := by
  constructor
  · intro hu
    exact ⟨fun x y hp _ => hu x y hp, fun x hx hp => hx.ne (hu x s hp).1,
      fun y hy hp => hy.ne (hu r y hp).2⟩
  · rintro ⟨hu, h₁, h₂⟩ x y hp
    obtain ⟨a, b, hab, hf, hxa, hyb⟩ := frontier_dominates box hm hm' hp
    obtain ⟨rfl, rfl⟩ := hu a b hab hf
    obtain ⟨hr, hr', hs, hs', cap, _⟩ := (feasible_rectangle box hm hm').mp h
    constructor
    · exact hxa.eq_or_lt.resolve_right fun hx => h₁ x hx
        (feasible_mono box hm hm' hp le_rfl hyb (hxa.trans hr') hs'
          ((mul_le_mul_of_nonneg_right hxa hs).trans cap))
    · exact hyb.eq_or_lt.resolve_right fun hy => h₂ y hy
        (feasible_mono box hm hm' hp hxa le_rfl hr' (hyb.trans hs')
          ((mul_le_mul_of_nonneg_left hyb hr).trans cap))

/-- For a finite shared set, test only the lower endpoint and roots of the
nonzero quadratics. The least feasible horizontal coordinate is such a point. -/
theorem finite_test [Finite ι] (box : Rectangle d R S) (hm : m = min d.a d.b) (hm' : m < 1)
    (hm₀ : 0 < m) (hS : 0 < S) (hc : m < R*S) :
    (∃ r s, Feasible d r s) ↔ ∃ r, m/S ≤ r ∧ r ≤ R ∧ (∀ i j, 0 ≤ quadratic d m r i j) ∧
      (r = m/S ∨ ∃ i j, quadratic d m r i j = 0 ∧ ∃ t, quadratic d m t i j ≠ 0) := by
  rw [hyperbola_test box hm hm' hm₀ hS hc]
  refine ⟨?_, fun ⟨r, hr, hr', hq, _⟩ => ⟨r, hr, hr', hq⟩⟩
  rintro ⟨x, hx, hx', hq⟩
  have cont (i j : ι) : Continuous (fun t => quadratic d m t i j) := by
    unfold quadratic
    fun_prop
  let K := ⋂ i, ⋂ j, {t | 0 ≤ quadratic d m t i j}
  have closed : IsClosed K := isClosed_iInter fun i =>
    isClosed_iInter fun j => isClosed_le continuous_const (cont i j)
  have compact : IsCompact (Set.Icc (m/S) R ∩ K) := isCompact_Icc.inter_right closed
  obtain ⟨r, ⟨⟨⟨hr, hr'⟩, hK⟩, least⟩⟩ := compact.exists_isLeast
    ⟨x, ⟨hx, hx'⟩, Set.mem_iInter₂.mpr hq⟩
  have good : ∀ i j, 0 ≤ quadratic d m r i j := Set.mem_iInter₂.mp hK
  refine ⟨r, hr, hr', good, ?_⟩
  rcases hr.eq_or_lt with he | hlt
  · exact Or.inl he.symm
  right
  by_contra hn
  let U := ⋂ i, ⋂ j, {t | 0 < quadratic d m t i j ∨ ∀ z, quadratic d m z i j = 0}
  have ho : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    by_cases hz : ∀ z, quadratic d m z i j = 0
    · simp [hz]
    · simp only [hz, or_false]
      exact isOpen_lt continuous_const (cont i j)
  have hu : r ∈ U := by
    apply Set.mem_iInter₂.mpr
    intro i j
    rcases (good i j).eq_or_lt with he | hp
    · exact Or.inr fun z => Classical.byContradiction fun hz => hn ⟨i, j, he.symm, z, hz⟩
    · exact Or.inl hp
  obtain ⟨a, ⟨ha, ha'⟩, sub⟩ := exists_Ioc_subset_of_mem_nhds' (ho.mem_nhds hu) hlt
  obtain ⟨t, ht, ht'⟩ := exists_between ha'
  have htU := sub (show t ∈ Set.Ioc a r from ⟨ht, ht'.le⟩)
  apply ht'.not_ge
  apply least
  refine ⟨⟨ha.trans ht.le, ht'.le.trans hr'⟩, Set.mem_iInter₂.mpr fun i j => ?_⟩
  rcases Set.mem_iInter₂.mp htU i j with hp | hz
  · exact hp.le
  · exact (hz t).symm.le

end MarkovTraces
