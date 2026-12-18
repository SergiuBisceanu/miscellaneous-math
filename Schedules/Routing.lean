import Schedules.Tree
import Schedules.RouteBase

/-! A binary decision tree with one continuous cut per internal vertex.
Only branches with sufficiently large parameter norm can be reached.
All hyperplanes are kept, even for vertices on unused branches. -/
noncomputable section
namespace Schedules.Upper
open Set Topology Filter
open scoped Classical
variable {n : ℕ} {ι : Type}

def Strong (J : Finset ι) (d : ℝ) (z : DataCube ι) : Prop :=
  ∃ j ∈ J, d ≤ |(z j : ℝ)|

def amp (J : Finset ι) (h : J.Nonempty) (z : DataCube ι) :=
  J.sup' h (fun j => |(z j : ℝ)|)

theorem amp_cont (J : Finset ι) (h : J.Nonempty) : Continuous (amp J h) := by
  have hc : Continuous (J.sup' h (fun (j : ι) (z : DataCube ι) => |(z j : ℝ)|)) :=
    Continuous.finset_sup' _ (fun j _ => (continuous_subtype_val.comp (continuous_apply j)).abs)
  exact hc.congr (fun z => Finset.sup'_apply h _ z)

/-- The cutoff is zero below half the threshold and one above the threshold. -/
def gate (J : Finset ι) (h : J.Nonempty) (d : ℝ) :
    C(DataCube ι, unitInterval) :=
  ⟨fun z => projIcc 0 1 zero_le_one (2 * amp J h z / d - 1),
    continuous_projIcc.comp (((continuous_const.mul (amp_cont J h)).div_const _).sub continuous_const)⟩

theorem gate_one {J : Finset ι} (h : J.Nonempty) {d : ℝ} (hd : 0 < d)
    {z : DataCube ι} (hs : Strong J d z) : gate J h d z = 1 := by
  obtain ⟨j,hj,hz⟩ := hs
  have he : d ≤ amp J h z := hz.trans (Finset.le_sup' (fun j => |(z j : ℝ)|) hj)
  have he' : (2:ℝ) ≤ 2 * amp J h z / d := (le_div_iff₀ hd).mpr (by linarith)
  exact projIcc_of_right_le zero_le_one (show 1 ≤ 2 * amp J h z / d - 1 by linarith)

theorem gate_zero {J : Finset ι} (h : J.Nonempty) {d : ℝ} (hd : 0 < d)
    {z : DataCube ι} (hs : ¬Strong J (d/2) z) : gate J h d z = 0 := by
  have he : amp J h z ≤ d/2 := (Finset.sup'_le_iff h _).mpr fun j hj =>
    le_of_not_ge (fun h => hs ⟨j,hj,h⟩)
  have he' : 2 * amp J h z / d ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  exact projIcc_of_le_left zero_le_one (sub_nonpos.mpr he')


def separator (c : unitInterval) (a b : C(DataCube ι, unitInterval)) :
    C(DataCube ι, unitInterval) where
  toFun z := ⟨(c:ℝ) * a z + (1 - (c:ℝ)) * (1 - (b z:ℝ)),
    add_nonneg (mul_nonneg c.property.1 (a z).property.1)
      (mul_nonneg (sub_nonneg.mpr c.property.2) (sub_nonneg.mpr (b z).property.2)),
    by
      have ha := mul_le_mul_of_nonneg_left (a z).property.2 c.property.1
      have hb := mul_nonneg (sub_nonneg.mpr c.property.2) (b z).property.1
      nlinarith⟩
  continuous_toFun := by fun_prop

theorem sep_left {c : unitInterval} {a b : C(DataCube ι, unitInterval)}
    {z : DataCube ι} (ha : a z = 1) : c ≤ separator c a b z := by
  change (c:ℝ) ≤ (c:ℝ) * a z + (1 - (c:ℝ)) * (1 - (b z:ℝ))
  rw [ha, show ((1 : unitInterval) : ℝ) = 1 from rfl, mul_one]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr c.property.2)
    (sub_nonneg.mpr (b z).property.2))

theorem sep_right {c : unitInterval} {a b : C(DataCube ι, unitInterval)}
    {z : DataCube ι} (hb : b z = 1) : separator c a b z ≤ c := by
  change (c:ℝ) * a z + (1 - (c:ℝ)) * (1 - (b z:ℝ)) ≤ (c:ℝ)
  rw [hb, show ((1 : unitInterval) : ℝ) = 1 from rfl, sub_self, mul_zero, add_zero]
  exact mul_le_of_le_one_right c.property.1 (a z).property.2

theorem sep_zero {c : unitInterval} {a b : C(DataCube ι, unitInterval)}
    {z : DataCube ι} (ha : a z = 0) (hb : b z = 1) : separator c a b z = 0 := by
  ext
  simp [separator,ha,hb]

theorem sep_one {c : unitInterval} {a b : C(DataCube ι, unitInterval)}
    {z : DataCube ι} (ha : a z = 1) (hb : b z = 0) : separator c a b z = 1 := by
  ext
  simp [separator,ha,hb]

abbrev Color (n : ℕ) (ι : Type) := DataCube ι → Cube n → Bool

def Stable (F : Color n ι) (z : DataCube ι) (x : Cube n) : Prop :=
  ∀ᶠ u in 𝓝 (z,x), F u.1 u.2 = F z x

def ConstantOnSides (T : Finset (Test n ι)) (F : Color n ι) : Prop :=
  ∀ z x y, Avoid T z x → Avoid T z y → Side T z x y → F z x = F z y

theorem Avoid.mono {T S : Finset (Test n ι)} {z : DataCube ι} {x : Cube n}
    (h : Avoid T z x) (hS : S ⊆ T) : Avoid S z x :=
  fun a ha => h a (hS ha)

theorem Side.mono {T S : Finset (Test n ι)} {z : DataCube ι} {x y : Cube n}
    (h : Side T z x y) (hS : S ⊆ T) : Side S z x y :=
  fun a ha => h a (hS ha)

def branch (a : Test n ι) (F G : Color n ι) : Color n ι :=
  fun z x => if x a.1 < a.2 z then F z x else G z x


theorem branch_stable {a : Test n ι} {F G : Color n ι}
    {z : DataCube ι} {x : Cube n} (h : x a.1 ≠ a.2 z)
    (hl : x a.1 < a.2 z → Stable F z x)
    (hr : a.2 z < x a.1 → Stable G z x) :
    Stable (branch a F G) z x := by
  have hc : Continuous (fun u : DataCube ι × Cube n => u.2 a.1) :=
    (continuous_apply _).comp continuous_snd
  have hd : Continuous (fun u : DataCube ι × Cube n => a.2 u.1) :=
    a.2.continuous.comp continuous_fst
  unfold Stable
  rcases lt_or_gt_of_ne h with h|h
  · have he : ∀ᶠ u in 𝓝 (z,x), u.2 a.1 < a.2 u.1 :=
      hc.continuousAt.eventually_lt hd.continuousAt h
    filter_upwards [he, hl h] with u hu hf
    exact (if_pos hu).trans (hf.trans (if_pos h).symm)
  · have he : ∀ᶠ u in 𝓝 (z,x), a.2 u.1 < u.2 a.1 :=
      hd.continuousAt.eventually_lt hc.continuousAt h
    filter_upwards [he, hr h] with u hu hg
    exact (if_neg hu.not_gt).trans (hg.trans (if_neg h.not_gt).symm)

theorem branch_sides {a : Test n ι} {F G : Color n ι} {L R T : Finset (Test n ι)}
    (ha : a ∈ T) (hl : L ⊆ T) (hr : R ⊆ T)
    (hf : ConstantOnSides L F) (hg : ConstantOnSides R G) :
    ConstantOnSides T (branch a F G) := by
  intro z x y hx hy h
  unfold branch
  simp only [h a ha]
  split
  · exact hf _ _ _ (hx.mono hl) (hy.mono hl) (h.mono hl)
  · exact hg _ _ _ (hx.mono hr) (hy.mono hr) (h.mono hr)

variable {D : ι → Box n}

def Obeys (D : ι → Box n) (J : Finset ι) (F : Color n ι) : Prop :=
  ∀ j ∈ J, ∀ z x, Interior (D j) x → |(z j : ℝ)| = 1 →
    F z x = decide (0 < (z j : ℝ))

def Routed (D : ι → Box n) (J : Finset ι) (d : ℝ) : Prop :=
  ∃ (T : Finset (Test n ι)) (F : Color n ι), T.card + 1 ≤ J.card ∧
    ConstantOnSides T F ∧ Obeys D J F ∧
    ∀ z x, Strong J d z → Avoid T z x → Stable F z x


theorem routed_singleton (j : ι) {d : ℝ} (hd : 0 < d) :
    Routed D {j} d := by
  refine ⟨∅, fun z _ => decide (0 < (z j : ℝ)), by simp, fun _ _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro j' hj' _ _ _ _
    rw [Finset.mem_singleton.mp hj']
  · rintro z x ⟨j',hj',hp⟩ _
    rw [Finset.mem_singleton.mp hj'] at hp
    have hne := abs_pos.mp (lt_of_lt_of_le hd hp)
    have hc : Continuous (fun u : DataCube ι × Cube n => (u.1 j : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply _).comp continuous_fst)
    unfold Stable
    rcases lt_or_gt_of_ne hne with h|h
    · have he : ∀ᶠ u in 𝓝 (z,x), (u.1 j : ℝ) < 0 :=
        hc.continuousAt.eventually_lt continuousAt_const h
      filter_upwards [he] with u hu
      simp [hu.not_gt,h.not_gt]
    · have he : ∀ᶠ u in 𝓝 (z,x), 0 < (u.1 j : ℝ) :=
        continuousAt_const.eventually_lt hc.continuousAt h
      filter_upwards [he] with u hu
      simp [hu,h]

theorem strong_cases {J P Q : Finset ι} {d : ℝ} {z : DataCube ι}
    (hu : P ∪ Q = J) (h : Strong J d z) : Strong P d z ∨ Strong Q d z := by
  obtain ⟨j,hj,hz⟩ := h
  rw [← hu] at hj
  rcases Finset.mem_union.mp hj with h|h
  · exact Or.inl ⟨j,h,hz⟩
  · exact Or.inr ⟨j,h,hz⟩

theorem routed_split {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    {J P Q : Finset ι} (hp : P.Nonempty) (hq : Q.Nonempty)
    (hu : P ∪ Q = J) (hcard : P.card + Q.card = J.card)
    (i : Fin n) (c : unitInterval)
    (hl : ∀ j ∈ P, ∀ x : Cube n, Interior (D j) x → x i < c)
    (hr : ∀ j ∈ Q, ∀ x : Cube n, Interior (D j) x → c < x i)
    (hp' : Routed D P (d/2)) (hq' : Routed D Q (d/2)) : Routed D J d := by
  obtain ⟨L,F,hL,hsF,hF,hcF⟩ := hp'
  obtain ⟨R,G,hR,hsG,hG,hcG⟩ := hq'
  let a : Test n ι := ⟨i,separator c (gate P hp d) (gate Q hq d)⟩
  let T := insert a (L ∪ R)
  have ha : a ∈ T := Finset.mem_insert_self _ _
  have hLT : L ⊆ T := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl h))
  have hRT : R ⊆ T := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr h))
  refine ⟨T, branch a F G, ?_,branch_sides ha hLT hRT hsF hsG,?_,?_⟩
  · have ht : T.card ≤ (L ∪ R).card + 1 := Finset.card_insert_le _ _
    have := Finset.card_union_le L R
    omega
  · intro j hj z x hx hz
    rw [← hu] at hj
    rcases Finset.mem_union.mp hj with h|h
    · have hh : x a.1 < a.2 z := (hl j h x hx).trans_le
        (sep_left (gate_one hp hd (show Strong P d z from ⟨j,h,hz.symm ▸ hd1⟩)))
      rw [branch, if_pos hh]
      exact hF j h z x hx hz
    · have hh : a.2 z < x a.1 := (sep_right (gate_one hq hd
        (show Strong Q d z from ⟨j,h,hz.symm ▸ hd1⟩))).trans_lt (hr j h x hx)
      rw [branch, if_neg hh.not_gt]
      exact hG j h z x hx hz


  · intro z x hz hx
    refine branch_stable (hx a ha) ?_ ?_
    · intro h
      apply hcF z x _ (hx.mono hLT)
      by_contra hno
      have hh : Strong Q d z := (strong_cases hu hz).resolve_left (by
        rintro ⟨j,hj,hz'⟩
        exact hno ⟨j,hj,by linarith⟩)
      have he : a.2 z = 0 := sep_zero (gate_zero hp hd hno) (gate_one hq hd hh)
      rw [he] at h
      exact h.not_ge (x a.1).property.1
    · intro h
      apply hcG z x _ (hx.mono hRT)
      by_contra hno
      have hh : Strong P d z := (strong_cases hu hz).resolve_right (by
        rintro ⟨j,hj,hz'⟩
        exact hno ⟨j,hj,by linarith⟩)
      have he : a.2 z = 1 := sep_one (gate_one hp hd hh) (gate_zero hq hd hno)
      rw [he] at h
      exact h.not_ge (x a.1).property.2

theorem routed (w : GridWalls D) (J : Finset ι) (hj : J.Nonempty) (d : ℝ)
    (hd : 0 < d) (hd1 : d ≤ 1) : Routed D J d := by
  induction J using Finset.strongInductionOn generalizing d with
  | _ J ih =>
    by_cases h : 1 < J.card
    · obtain ⟨P,Q,i,c,hp,hq,hu,hN,hl,hr⟩ := split_grid w J h
      apply routed_split hd hd1 hp hq hu hN i c hl hr
      · exact ih P (Finset.ssubset_iff_subset_ne.mpr
          ⟨hu ▸ Finset.subset_union_left,fun e => by
            have := Finset.card_pos.mpr hq
            rw [e] at hN
            omega⟩) hp _ (by linarith) (by linarith)
      · exact ih Q (Finset.ssubset_iff_subset_ne.mpr
          ⟨hu ▸ Finset.subset_union_right,fun e => by
            have := Finset.card_pos.mpr hp
            rw [e] at hN
            omega⟩) hq _ (by linarith) (by linarith)
    · have h1 := Finset.card_pos.mpr hj
      obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp (show J.card = 1 by omega)
      exact routed_singleton j hd


/-- The extra test uses the first axis. At the parameter boundary it is
identically at the left endpoint and does not contribute to the cost. -/
theorem full_routing [NeZero n] [Fintype ι] [Nonempty ι] (w : GridWalls D) :
    ∃ (T : Finset (Test n ι)) (F : Color n ι), ConstantOnSides T F ∧
      (∀ z x, Avoid T z x → Stable F z x) ∧ Obeys D Finset.univ F ∧
      (∀ z, (ActiveTests T z).ncard ≤ Fintype.card ι) ∧
      (∀ z, Strong Finset.univ 1 z → (ActiveTests T z).ncard < Fintype.card ι) := by
  let J := (Finset.univ : Finset ι)
  have hj : J.Nonempty := Finset.univ_nonempty
  have hc : J.card = Fintype.card ι := by simp [J]
  obtain ⟨R,G,hR,hsG,hG,hcG⟩ := routed w J hj (1/2) (by norm_num) (by norm_num)
  let a : Test n ι := ⟨0, ⟨fun z => unitInterval.symm (gate J hj 1 z),by fun_prop⟩⟩
  let T := insert a R
  let F : Color n ι := fun _ _ => true
  have ha : a ∈ T := Finset.mem_insert_self _ _
  have hRT : R ⊆ T := Finset.subset_insert _ _
  have hz0 {z : DataCube ι} (hz : Strong J 1 z) : a.2 z = 0 := by
    change unitInterval.symm (gate J hj 1 z) = 0
    rw [gate_one hj zero_lt_one hz]
    simp
  refine ⟨T, branch a F G, branch_sides ha (Finset.empty_subset _) hRT
    (fun _ _ _ _ _ _ => rfl) hsG,?_,?_,?_,?_⟩
  · intro z x h
    refine branch_stable (h a ha) (fun _ => Eventually.of_forall (fun _ => rfl)) ?_
    intro hlt
    apply hcG z x _ (h.mono hRT)
    by_contra hn
    have hh : a.2 z = 1 := by
      change unitInterval.symm (gate J hj 1 z) = 1
      rw [gate_zero hj zero_lt_one hn]
      simp
    rw [hh] at hlt
    exact hlt.not_ge (x a.1).property.2
  · intro j h z x hx hz
    have ha' : ¬ x a.1 < a.2 z := by
      rw [hz0 (show Strong J 1 z from ⟨j,h,hz.ge⟩)]
      exact not_lt_of_ge (x a.1).property.1
    rw [branch, if_neg ha']
    exact hG j h z x hx hz
  · intro z
    have ht : ActiveTests T z ⊆ (T : Set (Test n ι)) := fun _ h => h.1
    have ht' : T.card ≤ R.card + 1 := Finset.card_insert_le _ _
    exact (ncard_le_ncard ht).trans (by rw [ncard_coe_finset]; omega)
  · intro z hz
    have ht : ActiveTests T z ⊆ (R : Set (Test n ι)) := by
      rintro b ⟨hb,hpos,_⟩
      rcases Finset.mem_insert.mp hb with rfl|hr
      · rw [hz0 hz] at hpos
        exact False.elim (lt_irrefl _ hpos)
      · exact hr
    exact lt_of_le_of_lt (ncard_le_ncard ht) (by rw [ncard_coe_finset]; omega)
end Schedules.Upper
