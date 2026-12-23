import MarkovTraces.Frontier

/-! Counting connected components of the switching-parameter region. -/
noncomputable section
namespace MarkovTraces

variable {ι : Type} {d : Data ι} {r s x y R S m : ℝ}

def region (d : Data ι) : Set (ℝ × ℝ) := {p | Feasible d p.1 p.2}

private def piece (d : Data ι) (r s : ℝ) := connectedComponentIn (region d) (r, s)

/-- Comparable feasible points are connected by the segment between them. -/
theorem segment_connected (box : Rectangle d R S) (hm : m = min d.a d.b) (hm' : m < 1)
    (h : Feasible d r s) (h' : Feasible d x y) (hr : r ≤ x) (hs : s ≤ y) :
    connectedComponentIn (region d) (r,s) = connectedComponentIn (region d) (x,y) := by
  obtain ⟨hx, hx', hy, hy', cap, _⟩ := (feasible_rectangle box hm hm').mp h'
  let f : ℝ → ℝ × ℝ := fun t => (r+t*(x-r), s+t*(y-s))
  have con := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image f (by unfold f; fun_prop)
  have sub : f '' Set.Icc (0 : ℝ) 1 ⊆ region d := by
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    have low : r ≤ r+t*(x-r) := by nlinarith
    have low' : s ≤ s+t*(y-s) := by nlinarith
    have up : r+t*(x-r) ≤ x := by nlinarith
    have up' : s+t*(y-s) ≤ y := by nlinarith
    exact feasible_mono box hm hm' h low low' (up.trans hx') (up'.trans hy')
      ((mul_le_mul up up' (h.2.2.1.trans low') hx).trans cap)
  apply connectedComponentIn_eq
  exact con.subset_connectedComponentIn ⟨0, by simp, by simp [f]⟩ sub ⟨1, by simp, by simp [f]⟩

private theorem arc_test (box : Rectangle d R S) (hm : m = min d.a d.b) (hm' : m < 1)
    (hr : 0 < r) (hs : 0 ≤ s) (he : r*s = m) (hr' : r ≤ R) (hs' : s ≤ S) :
    Feasible d r s ↔ ∀ i j, 0 ≤ quadratic d m r i j := by
  have eq (i j : ι) : r * margin d r s i j = quadratic d m r i j := by
    rw [← he]
    unfold margin quadratic
    ring
  rw [feasible_rectangle box hm hm']
  constructor
  · rintro ⟨_, _, _, _, _, hd⟩ i j
    rw [← eq]
    exact mul_nonneg hr.le (hd i j)
  · intro h
    exact ⟨hr.le, hr', hs, hs', he.le,
      fun i j => nonneg_of_mul_nonneg_right ((eq i j).symm ▸ h i j) hr⟩

variable [Fintype ι]

/-- Count a forbidden interval once it has been encountered. -/
private def passed (d : Data ι) (m r : ℝ) : Finset (ι × ι) := by
  classical
  exact Finset.univ.filter fun p => ∃ t, t < r ∧ quadratic d m t p.1 p.2 < 0

private theorem arc_survives {t : ℝ} (hc : ∀ i, 0 ≤ d.c i) (hv : ∀ i, 0 ≤ d.v i)
    (hr : ∀ i j, 0 ≤ quadratic d m r i j) (hx : ∀ i j, 0 ≤ quadratic d m x i j)
    (he : (passed d m r).card = (passed d m x).card) (ht : t ∈ Set.Icc r x) :
    ∀ i j, 0 ≤ quadratic d m t i j := by
  classical
  have sub : passed d m r ⊆ passed d m x := by
    intro p hp
    obtain ⟨_, z, hz, hz'⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz.trans_le (ht.1.trans ht.2), hz'⟩
  have eq := Finset.eq_of_subset_of_card_le sub he.ge
  intro i j
  by_contra! h
  have hrt : r < t := ht.1.lt_of_ne (by intro e; exact h.not_ge (e ▸ hr i j))
  have htx : t < x := ht.2.lt_of_ne (by intro e; exact h.not_ge (e.symm ▸ hx i j))
  have hit : (i,j) ∈ passed d m x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, htx, h⟩
  rw [← eq] at hit
  obtain ⟨_, z, hz, hz'⟩ := Finset.mem_filter.mp hit
  have bad := add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hrt) hz')
    (mul_neg_of_pos_of_neg (sub_pos.mpr hz) h)
  have good := add_nonneg (mul_nonneg (sub_nonneg.mpr (hz.trans hrt).le) (hr i j))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hc i) (hv j)) (sub_nonneg.mpr hrt.le))
      (sub_nonneg.mpr hz.le)) (sub_nonneg.mpr (hz.trans hrt).le))
  dsimp only [quadratic] at bad good
  linarith only [bad, good]

private theorem arc_connected (box : Rectangle d R S) (hm : m = min d.a d.b) (hm' : m < 1)
    (hc : ∀ i, 0 ≤ d.c i) (hv : ∀ i, 0 ≤ d.v i) (hm₀ : 0 < m)
    (h : Feasible d r s) (h' : Feasible d x y) (hrs : r*s = m) (hxy : x*y = m)
    (he : (passed d m r).card = (passed d m x).card) (hrx : r ≤ x) :
    piece d r s = piece d x y := by
  obtain ⟨hr, hr', hs, hs', _, _⟩ := (feasible_rectangle box hm hm').mp h
  obtain ⟨_, hx', hy, hy', _, _⟩ := (feasible_rectangle box hm hm').mp h'
  have hr₀ : 0 < r := pos_of_mul_pos_left (hrs.symm ▸ hm₀) hs
  have hx₀ := hr₀.trans_le hrx
  have valid {t} (ht : t ∈ Set.Icc r x) := arc_survives hc hv ((arc_test box hm hm' hr₀ hs hrs hr' hs').mp h)
    ((arc_test box hm hm' hx₀ hy hxy hx' hy').mp h') he ht
  let f : ℝ → ℝ × ℝ := fun t => (t, m/t)
  have cont : ContinuousOn f (Set.Icc r x) :=
    continuousOn_id.prodMk (continuousOn_const.div continuousOn_id
      fun t ht => (hr₀.trans_le ht.1).ne')
  have sub : f '' Set.Icc r x ⊆ region d := by
    rintro _ ⟨t, ht, rfl⟩
    have ht₀ := hr₀.trans_le ht.1
    have ht' : m/t ≤ S := by
      rw [div_le_iff₀ ht₀, mul_comm, ← hrs]
      exact mul_le_mul ht.1 hs' hs ht₀.le
    exact (arc_test box hm hm' ht₀ (div_pos hm₀ ht₀).le (mul_div_cancel₀ _ ht₀.ne')
      (ht.2.trans hx') ht').mpr (valid ht)
  apply connectedComponentIn_eq
  have hs₁ : m/r = s := (div_eq_iff hr₀.ne').mpr (by rw [mul_comm, hrs])
  have hy₁ : m/x = y := (div_eq_iff hx₀.ne').mpr (by rw [mul_comm, hxy])
  exact (isPreconnected_Icc.image f cont).subset_connectedComponentIn
    ⟨r, ⟨le_rfl, hrx⟩, by simp [f, hs₁]⟩ sub ⟨x, ⟨hrx, le_rfl⟩, by simp [f, hy₁]⟩

private def tag (d : Data ι) (m r : ℝ) : ℕ :=
  if m = 0 then if r = 0 then 0 else 1 else (passed d m r).card

private theorem same_piece (box : Rectangle d R S) (hm : m = min d.a d.b) (hm' : m < 1)
    (hc : ∀ i, 0 ≤ d.c i) (hv : ∀ i, 0 ≤ d.v i)
    (h : Feasible d r s) (h' : Feasible d x y)
    (hf : OnFrontier R S m r s) (hf' : OnFrontier R S m x y)
    (he : tag d m r = tag d m x) : piece d r s = piece d x y := by
  unfold OnFrontier at hf hf'
  unfold tag at he
  by_cases hcap : R*S ≤ m
  · rw [if_pos hcap] at hf hf'
    rw [hf.1, hf.2, hf'.1, hf'.2]
  rw [if_neg hcap] at hf hf'
  by_cases hz : m = 0
  · have hR : R ≠ 0 := by intro e; exact hcap (by simp [hz, e])
    simp only [if_pos hz] at hf hf' he
    rcases hf with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;> rcases hf' with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      subst r <;> subst s <;> subst x <;> subst y
    · rfl
    · simp [hR] at he
    · simp [hR] at he
    · rfl
  simp only [if_neg hz] at hf hf' he
  have hm₀ : 0 < m := lt_of_le_of_ne (hf ▸ mul_nonneg h.1 h.2.2.1) (Ne.symm hz)
  rcases le_total r x with hle | hle
  · exact arc_connected box hm hm' hc hv hm₀ h h' hf hf' he hle
  · exact (arc_connected box hm hm' hc hv hm₀ h' h hf' hf he.symm hle).symm

/-- The parameter set has at most one more connected component than there
are direct entries. This includes the corner and the two-axis cases. -/
theorem component_bound [Nonempty ι] (box : Rectangle d R S)
    (hm : m = min d.a d.b) (hm' : m < 1) (hc : ∀ i, 0 ≤ d.c i) (hv : ∀ i, 0 ≤ d.v i) :
    (connectedComponentIn (region d) '' region d).encard ≤
      ((Fintype.card ι ^ 2 + 1 : ℕ) : ℕ∞) := by
  let F (n : ℕ) := ⋃ p ∈ {p : ℝ × ℝ | Feasible d p.1 p.2 ∧ OnFrontier R S m p.1 p.2 ∧
    tag d m p.1 = n}, piece d p.1 p.2
  rw [← Set.Nat.encard_range]
  apply le_trans _ (Set.encard_image_le F _)
  apply Set.encard_mono
  rintro _ ⟨⟨r,s⟩, h, rfl⟩
  change Feasible d r s at h
  obtain ⟨x, y, hxy, hf, hr, hs⟩ := frontier_dominates box hm hm' h
  refine ⟨tag d m x, ?_, ?_⟩
  · change tag d m x < Fintype.card ι ^ 2 + 1
    have hc₁ : 0 < Fintype.card ι ^ 2 := pow_pos Fintype.card_pos _
    have hc₂ := (passed d m x).card_le_univ
    rw [Fintype.card_prod, ← pow_two] at hc₂
    unfold tag
    split_ifs <;> omega
  · rw [segment_connected box hm hm' h hxy hr hs]
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨⟨u,v⟩, ⟨hp, hfp, ht⟩, hz'⟩ := Set.mem_iUnion₂.mp hz
      change z ∈ piece d x y
      rw [← same_piece box hm hm' hc hv hp hxy hfp hf ht]
      exact hz'
    · intro z hz
      exact Set.mem_iUnion₂.mpr ⟨(x,y), ⟨hxy, hf, rfl⟩, hz⟩

omit [Fintype ι] in
/-- Vertical lines outside the feasible set separate components. -/
theorem separated_bound {κ : Type} [Fintype κ] (w : κ → ℝ × ℝ)
    (hw : ∀ i, w i ∈ region d)
    (hs : ∀ i j, i ≠ j → ∃ t, (∀ s, ¬ Feasible d t s) ∧
      ((w i).1 < t ∧ t < (w j).1 ∨ (w j).1 < t ∧ t < (w i).1)) :
    (Fintype.card κ : ℕ∞) ≤ (connectedComponentIn (region d) '' region d).encard := by
  let f (i : κ) := connectedComponentIn (region d) (w i)
  have incl : Set.MapsTo f Set.univ (connectedComponentIn (region d) '' region d) :=
    fun i _ => ⟨w i, hw i, rfl⟩
  have inj : Function.Injective f := by
    intro i j he
    by_contra hn
    obtain ⟨t, no, gap⟩ := hs i j hn
    have hi : w i ∈ f i := mem_connectedComponentIn (hw i)
    have hj : w j ∈ f i := he.symm ▸ (show w j ∈ f j from mem_connectedComponentIn (hw j))
    have con : IsPreconnected (f i) := isPreconnected_connectedComponentIn
    have ht : t ∈ Prod.fst '' f i := by
      rcases gap with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact con.intermediate_value hi hj continuous_fst.continuousOn ⟨h₁.le, h₂.le⟩
      · exact con.intermediate_value hj hi continuous_fst.continuousOn ⟨h₁.le, h₂.le⟩
    obtain ⟨⟨a,b⟩, hp, rfl⟩ := ht
    exact no b (show (a,b) ∈ region d from connectedComponentIn_subset (region d) (w i) hp)
  simpa using Set.encard_le_encard_of_injOn incl inj.injOn

end MarkovTraces
