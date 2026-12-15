import FourteenCovers.VoltageKernel

/-!
## Exact order of the permutation image

Right changes of flag commute with the three left steps. Therefore the
base permutation is determined at one flag. The displacement is constant
at each end and changes sign at the opposite end. This bounds the image
by the sixty choices and the six independent coordinates already exhibited.
-/

namespace FourteenCovers.Voltage

open scoped Classical

private def rev (i : Flag) : Flag :=
  let xs : List ℕ :=
    [0,4,3,2,1,5,25,20,15,10,9,29,24,19,14,8,28,23,18,13,7,27,22,17,12,6,26,21,16,11,
     30,31,32,33,34,35,40,45,50,55,36,41,46,51,56,37,42,47,52,57,38,43,48,53,58,39,44,49,54,59]
  ⟨xs[i.val]?.getD 0 % 60, Nat.mod_lt _ (by decide)⟩

private def right (b : Bool) (i : Flag) : Flag :=
  rev ((if b then r.go else t.go) (rev i))

private theorem involution : ∀ i, rev (rev i) = i := by decide +kernel

private def compatible (a : Step) : Prop :=
  (∀ i b, a.go (right b i) = right b (a.go i)) ∧
  (∀ i j, endPoint i = endPoint j →
    endPoint (a.go i) = endPoint (a.go j) ∧ a.add i = a.add j) ∧
  (∀ i j, endPoint i = Vertices.opposite (endPoint j) →
    endPoint (a.go i) = Vertices.opposite (endPoint (a.go j)) ∧ a.add i = -a.add j)

set_option maxHeartbeats 6000000 in
private theorem compatibility : compatible r ∧ compatible s ∧ compatible t := by
  unfold compatible
  decide +kernel

variable {p : ℕ}

private def base (f : Equiv.Perm (Sheet p)) (i : Flag) : Flag := (f (i,0)).1
private def disp (f : Equiv.Perm (Sheet p)) (i : Flag) : ZMod p := (f (i,0)).2

private structure Good (f : Equiv.Perm (Sheet p)) : Prop where
  act : ∀ i z, f (i,z) = (base f i, z + disp f i)
  commute : ∀ i b, base f (right b i) = right b (base f i)
  same : ∀ i j, endPoint i = endPoint j →
    endPoint (base f i) = endPoint (base f j) ∧ disp f i = disp f j
  opp : ∀ i j, endPoint i = Vertices.opposite (endPoint j) →
    endPoint (base f i) = Vertices.opposite (endPoint (base f j)) ∧ disp f i = -disp f j

private theorem good_lift (a : Step) (n : ℕ) (h) (ha : compatible a) :
    Good (a.lift p n h) := by
  constructor
  · intro i z
    simp [base, disp, Step.lift_apply]
  · exact ha.1
  · intro i j he
    exact ⟨(ha.2.1 i j he).1, by simp [disp, Step.lift_apply, (ha.2.1 i j he).2]⟩
  · intro i j he
    exact ⟨(ha.2.2 i j he).1, by simp [disp, Step.lift_apply, (ha.2.2 i j he).2]⟩

private theorem good_one : Good (1 : Equiv.Perm (Sheet p)) := by
  constructor
  · simp [base, disp]
  · intro i b; rfl
  · intro i j he; exact ⟨he,rfl⟩
  · intro i j he; exact ⟨he,by simp [disp]⟩

private theorem Good.mul {f g : Equiv.Perm (Sheet p)} (hf : Good f) (hg : Good g) :
    Good (f*g) := by
  have hb (i) : base (f*g) i = base f (base g i) := by
    unfold base
    rw [Equiv.Perm.mul_apply, hg.act, hf.act]
    rfl
  have hd (i) : disp (f*g) i = disp g i + disp f (base g i) := by
    unfold disp
    rw [Equiv.Perm.mul_apply, hg.act, hf.act, zero_add]
    rfl
  constructor
  · intro i z
    rw [Equiv.Perm.mul_apply, hg.act, hf.act, hb, hd, add_assoc]
  · intro i b
    rw [hb, hg.commute, hf.commute, hb]
  · intro i j he
    obtain ⟨h₁,h₂⟩ := hg.same i j he
    obtain ⟨h₃,h₄⟩ := hf.same _ _ h₁
    rw [hb,hb,hd,hd,h₃,h₂,h₄]
    exact ⟨rfl,rfl⟩
  · intro i j he
    obtain ⟨h₁,h₂⟩ := hg.opp i j he
    obtain ⟨h₃,h₄⟩ := hf.opp _ _ h₁
    rw [hb,hb,hd,hd,h₃,h₂,h₄,neg_add]
    exact ⟨rfl,rfl⟩

variable [Fact p.Prime]

private theorem good_group {f : Equiv.Perm (Sheet p)} (hf : f ∈ monodromy p) : Good f := by
  induction hf using Subgroup.closure_induction with
  | mem f h =>
    rcases (show f = R p ∨ f = S p ∨ f = T p from h) with rfl | rfl | rfl
    · exact good_lift _ _ _ compatibility.1
    · exact good_lift _ _ _ compatibility.2.1
    · exact good_lift _ _ _ compatibility.2.2
  | one => exact good_one
  | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂
  | inv f _ h =>
    have hh (n : ℕ) : Good (f ^ n) := by
      induction n with
      | zero => rw [pow_zero]; exact good_one
      | succ n ih => rw [pow_succ]; exact ih.mul h
    have he : f ^ (orderOf f - 1) = f⁻¹ := by
      apply mul_right_cancel (b := f)
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos f), pow_orderOf_eq_one, inv_mul_cancel]
    rw [← he]
    exact hh _


omit [Fact p.Prime] in
private theorem base_unique {f g : Equiv.Perm (Sheet p)} (hf : Good f) (hg : Good g)
    (h : base f 0 = base g 0) : ∀ i, base f i = base g i := by
  have he (n a) : base f (rev (walk n a)) = base g (rev (walk n a)) := by
    induction n generalizing a with
    | zero => exact h
    | succ n ih =>
      by_cases ha : a ≤ 1
      · rw [walk, if_pos ha]; exact h
      have hh (b) : base f (right b (rev (walk n (a / 2)))) =
          base g (right b (rev (walk n (a / 2)))) := by rw [hf.commute, hg.commute, ih]
      rw [walk, if_neg ha]
      split
      · simpa only [right, involution, if_true] using hh true
      · simpa only [right, involution, Bool.false_eq_true, if_false] using hh false
  intro i
  simpa only [spanning, involution] using he 10 (path (rev i))

private def axis (i : Flag) : Axis := ⟨endPoint i % 6, Nat.mod_lt _ (by decide)⟩

omit [Fact p.Prime] in
private theorem choose_end : ∀ i : Flag,
    endPoint i = endPoint (rep (axis i)) ∨
    endPoint i = Vertices.opposite (endPoint (rep (axis i))) := by decide +kernel

/-- At most one permutation realizes the prescribed image of the
identity flag and the six displacements. -/
theorem monodromy_upper : Fintype.card (monodromy p) ≤ 60 * p^6 := by
  let code := fun g : monodromy p => (base g.val 0, fun a : Axis => disp g.val (rep a))
  have hi : Function.Injective code := by
    intro f g h
    obtain ⟨h0,h1⟩ := Prod.mk.inj h
    have hf := good_group f.property
    have hg := good_group g.property
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨i,z⟩
    have hb := base_unique hf hg h0 i
    have he : disp f.val (rep (axis i)) = disp g.val (rep (axis i)) := congrFun h1 _
    have hd : disp f.val i = disp g.val i := by
      rcases choose_end i with hs | hs
      · rw [(hf.same _ _ hs).2, (hg.same _ _ hs).2, he]
      · rw [(hf.opp _ _ hs).2, (hg.opp _ _ hs).2, he]
    rw [hf.act, hg.act, hb, hd]
  have hh := Fintype.card_le_of_injective code hi
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card] using hh

theorem monodromy_order (hp : 5 < p) :
    Fintype.card (monodromy p) = 60 * p^6 :=
  le_antisymm monodromy_upper (monodromy_lower hp)


/-- The kernel on flags is exactly the group of the six independent
translations. In fact fixing the identity flag alone is sufficient. -/
theorem kernel_iff (hp : 5 < p) (f : Equiv.Perm (Sheet p)) :
    (f ∈ monodromy p ∧ (f (0,0)).1 = 0) ↔
      ∃! v : Axis → ZMod p, f = translation v := by
  constructor
  · rintro ⟨hf, h0⟩
    let v := fun a => disp f (rep a)
    have ht := good_group (translation_mem hp v)
    have hg := good_group hf
    have hbase : base f 0 = base (translation v) 0 := h0
    have he : f = translation v := by
      apply Equiv.ext
      rintro ⟨i,z⟩
      have hb := base_unique hg ht hbase i
      have hh : disp f (rep (axis i)) = disp (translation v) (rep (axis i)) := by
        unfold disp
        rw [translation_apply, zero_add]
        rfl
      have hd : disp f i = disp (translation v) i := by
        rcases choose_end i with hs | hs
        · rw [(hg.same _ _ hs).2, (ht.same _ _ hs).2, hh]
        · rw [(hg.opp _ _ hs).2, (ht.opp _ _ hs).2, hh]
      rw [hg.act, ht.act, hb, hd]
    exact ⟨v, he, fun w hw => translation_injective (hw.symm.trans he)⟩
  · rintro ⟨v, rfl, _⟩
    exact ⟨translation_mem hp v, rfl⟩

/-- Each permutation splits into a pure permutation of flags and an
antisymmetric translation. Together with kernel_iff this states the
splitting at the level of the explicit action. -/
theorem split_action (hp : 5 < p) (f : Equiv.Perm (Sheet p)) (hf : f ∈ monodromy p) :
    ∃ (g : Equiv.Perm (Sheet p)) (v : Axis → ZMod p),
      g ∈ monodromy p ∧ (∀ x, (g x).2 = x.2) ∧ f = g * translation v := by
  let v := fun a => disp f (rep a)
  let g := f * (translation v)⁻¹
  have hgmem : g ∈ monodromy p :=
    (monodromy p).mul_mem hf ((monodromy p).inv_mem (translation_mem hp v))
  have hg := good_group hgmem
  have he : f = g * translation v := by simp [g]
  have hrep (a) : disp g (rep a) = 0 := by
    have hh := DFunLike.congr_fun he (rep a,0)
    rw [Equiv.Perm.mul_apply, translation_apply, zero_add, hg.act] at hh
    have hs : v a = v a + disp g (rep a) := congrArg Prod.snd hh
    exact add_eq_left.mp hs.symm
  refine ⟨g, v, hgmem, ?_, he⟩
  rintro ⟨i,z⟩
  have hh : disp g i = 0 := by
    rcases choose_end i with hs | hs
    · rw [(hg.same _ _ hs).2, hrep]
    · rw [(hg.opp _ _ hs).2, hrep, neg_zero]
  rw [hg.act, hh, add_zero]

end FourteenCovers.Voltage
