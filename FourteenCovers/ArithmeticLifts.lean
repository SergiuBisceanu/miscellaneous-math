import FourteenCovers.ArithmeticSigned

/-!
The split coordinates on the square come from pure permutations of
flags in the voltage model. They give a cocycle on every finite level.
Averaging this cocycle modulo the stabilizer's translation subspace
straightens the stabilizer by conjugation by one translation.
-/

namespace FourteenCovers.CyclotomicSquare.Arithmetic

open Lifting Coset
noncomputable section

variable {p n : ℕ} [Fact p.Prime] (hp : 5 < p) (hn : 2 ≤ n)

attribute [local instance] Coset.rotation_normal

theorem project_eq_one (g : GroupAt hp hn) :
    project hp hn g = 1 ↔ g ∈ (F hp hn).P 1 := QuotientGroup.eq_one_iff _

/-- Preimage of the complement preserving the sheet coordinate. -/
def pureFlags : Subgroup (GroupAt hp hn) where
  carrier := {g | ∀ x, (sheets hp hn g x).2 = x.2}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh x
    rw [map_mul,Equiv.Perm.mul_apply,hg,hh]
  inv_mem' := by
    intro g hg x
    rw [map_inv]
    have e := hg ((sheets hp hn g)⁻¹ x)
    rw [Equiv.Perm.apply_inv_self] at e
    exact e.symm

theorem pureFlags_kernel {g : GroupAt hp hn} (hg : g ∈ (F hp hn).P 1)
    (h : g ∈ pureFlags hp hn) : g ∈ (F hp hn).P 2 := by
  rw [← sheets_ker hp hn,MonoidHom.mem_ker]
  apply Equiv.ext
  intro x
  apply Prod.ext
  · rw [sheets_translation hp hn hg]
    rfl
  · exact h x

theorem realize_translation (v : Voltage.Axis → ZMod p) :
    ∃ x ∈ (F hp hn).P 1, sheets hp hn x = Voltage.translation v := by
  obtain ⟨u,hu⟩ := (axes hp hn).v.equivFun.surjective ((5 : ZMod p)⁻¹ • v)
  obtain ⟨x,_,hx,he⟩ := full hp hn u
  exact ⟨x,hx,by rw [sheets_translation hp hn hx,he,hu,smul_inv_smul₀ (Voltage.five_ne_zero hp)]⟩

theorem split_flags (g : GroupAt hp hn) :
    ∃ x ∈ (F hp hn).P 1, x⁻¹*g ∈ pureFlags hp hn := by
  obtain ⟨a,v,_,ha,he⟩ := Voltage.split_action hp (sheets hp hn g⁻¹) (squareMap hp hn g⁻¹).property
  obtain ⟨x,hx,hv⟩ := realize_translation hp hn v
  refine ⟨x⁻¹, (F hp hn).P 1 |>.inv_mem hx, ?_⟩
  apply (pureFlags hp hn).inv_mem_iff.mp
  intro y
  rw [mul_inv_rev,inv_inv,map_mul,he,map_inv,hv,mul_inv_cancel_right]
  exact ha y

def offset (g : GroupAt hp hn) : V (GoldenSquare.B p) :=
  (F hp hn).coeff 1 (split_flags hp hn g).choose

theorem offset_eq {g x : GroupAt hp hn} (hx : x ∈ (F hp hn).P 1)
    (hg : x⁻¹*g ∈ pureFlags hp hn) : offset hp hn g = (F hp hn).coeff 1 x := by
  obtain ⟨hy,hy'⟩ := (split_flags hp hn g).choose_spec
  apply (Layer.same _ (data hp hn).length hy hx).mpr
  apply pureFlags_kernel hp hn ((F hp hn).P 1 |>.mul_mem ((F hp hn).P 1 |>.inv_mem hy) hx)
  simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using
    (pureFlags hp hn).mul_mem hy' ((pureFlags hp hn).inv_mem hg)

theorem offset_kernel {g : GroupAt hp hn} (hg : g ∈ (F hp hn).P 1) :
    offset hp hn g = (F hp hn).coeff 1 g :=
  offset_eq hp hn hg (by rw [inv_mul_cancel]; exact (pureFlags hp hn).one_mem)

theorem offset_one : offset hp hn 1 = 0 := by
  rw [offset_kernel hp hn ((F hp hn).P 1).one_mem]
  exact ((F hp hn).ker le_rfl (data hp hn).length ((F hp hn).P 1).one_mem).mpr
    ((F hp hn).P 2).one_mem

theorem offset_mul (g k : GroupAt hp hn) :
    offset hp hn (g*k) = offset hp hn g + ad hp hn (project hp hn g) (offset hp hn k) := by
  obtain ⟨x,hx,hg⟩ := split_flags hp hn g
  obtain ⟨y,hy,hk⟩ := split_flags hp hn k
  have hc := (rotation_normal hp hn).conj_mem y hy g
  have hc' : (g*y*g⁻¹*x)⁻¹*(g*k) ∈ pureFlags hp hn := by
    convert (pureFlags hp hn).mul_mem hg hk using 1
    group
  rw [offset_eq hp hn (((F hp hn).P 1).mul_mem hc hx) hc',offset_eq hp hn hx hg,
    offset_eq hp hn hy hk,ad_coeff hp hn g y hy,(F hp hn).mul le_rfl (data hp hn).length hc hx,
    add_comm]


theorem pure_lift (j : Rot hp hn) :
    ∃ x : GroupAt hp hn, project hp hn x = j ∧ offset hp hn x = 0 := by
  obtain ⟨g,rfl⟩ := onto_project hp hn j
  obtain ⟨x,hx,hg⟩ := split_flags hp hn g
  refine ⟨x⁻¹*g,?_,?_⟩
  · rw [map_mul,map_inv,(project_eq_one hp hn _).mpr hx,inv_one,one_mul]
  · have h := offset_eq hp hn (g := x⁻¹*g) ((F hp hn).P 1).one_mem (by simpa using hg)
    exact h.trans ((offset_kernel hp hn ((F hp hn).P 1).one_mem).symm.trans (offset_one hp hn))

/-- The subspaces and rotation subgroups to enumerate, with the
stability relation required for their product to be a subgroup. -/
@[ext]
structure Pattern where
  space : Submodule (ZMod p) (V (GoldenSquare.B p))
  rot : Subgroup (Rot hp hn)
  stable : ∀ j ∈ rot, space ≤ space.comap (ad hp hn j)

def pattern (H : Subgroup (GroupAt hp hn)) : Pattern hp hn where
  space := W hp hn H
  rot := J hp hn H
  stable j hj := stable hp hn H ⟨j,hj⟩

namespace Pattern
variable {hp hn} (D : Pattern hp hn)

def stabilizer : Subgroup (GroupAt hp hn) where
  carrier := {g | project hp hn g ∈ D.rot ∧ offset hp hn g ∈ D.space}
  one_mem' := by
    change project hp hn 1 ∈ D.rot ∧ offset hp hn 1 ∈ D.space
    rw [map_one,offset_one]
    exact ⟨D.rot.one_mem,D.space.zero_mem⟩
  mul_mem' := by
    intro g k hg hk
    refine ⟨?_,?_⟩
    · rw [map_mul]
      exact D.rot.mul_mem hg.1 hk.1
    · rw [offset_mul]
      exact D.space.add_mem hg.2 (D.stable _ hg.1 hk.2)
  inv_mem' := by
    intro g hg
    have hi : project hp hn g⁻¹ ∈ D.rot := by rw [map_inv]; exact D.rot.inv_mem hg.1
    refine ⟨hi,?_⟩
    have h := offset_mul hp hn g⁻¹ g
    rw [inv_mul_cancel,offset_one] at h
    rw [eq_neg_of_add_eq_zero_left h.symm]
    exact D.space.neg_mem (D.stable _ hi hg.2)

theorem mem (g : GroupAt hp hn) :
    g ∈ D.stabilizer ↔ project hp hn g ∈ D.rot ∧ offset hp hn g ∈ D.space := Iff.rfl

theorem contains : (F hp hn).P 2 ≤ D.stabilizer := by
  intro g hg
  have hx : g ∈ (F hp hn).P 1 := Congruence.down (data hp hn) (pair hp hn).realization 1 hg
  rw [mem,(project_eq_one hp hn g).mpr hx,offset_kernel hp hn hx,
    ((F hp hn).ker le_rfl (data hp hn).length hx).mpr hg]
  exact ⟨D.rot.one_mem,D.space.zero_mem⟩

theorem realizes : pattern hp hn D.stabilizer = D := by
  apply Pattern.ext
  · apply le_antisymm
    · rintro _ ⟨x,hx,hx',rfl⟩
      rw [← offset_kernel hp hn hx']
      exact ((D.mem x).mp hx).2
    · intro v hv
      obtain ⟨x,_,hx,he⟩ := full hp hn v
      refine ⟨x,?_,hx,he⟩
      rw [mem,(project_eq_one hp hn x).mpr hx,offset_kernel hp hn hx,he]
      exact ⟨D.rot.one_mem,hv⟩
  · apply le_antisymm
    · rintro _ ⟨g,hg,rfl⟩
      exact ((D.mem g).mp hg).1
    · intro j hj
      obtain ⟨x,he,ho⟩ := pure_lift hp hn j
      exact ⟨x,(D.mem _).mpr (by rw [he,ho]; exact ⟨hj,D.space.zero_mem⟩),he⟩

end Pattern

/-- Elementary averaging, formulated for a linear action on an arbitrary
vector space over the prime field. -/
theorem fixed_average {A M : Type*} [Group A] [Finite A] [AddCommGroup M] [Module (ZMod p) M]
    (a : A →* Module.End (ZMod p) M) (d : A → M)
    (h : ∀ j k, d (j*k) = d j + a j (d k)) (hc : (Nat.card A : ZMod p) ≠ 0) :
    ∃ m : M, ∀ j, d j + a j m = m := by
  letI := Fintype.ofFinite A
  refine ⟨(Nat.card A : ZMod p)⁻¹ • ∑ j, d j, fun j => ?_⟩
  have e : ∑ k, d (j*k) = ∑ k, d k := Equiv.sum_comp (Equiv.mulLeft j) d
  simp_rw [h] at e
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_eq_nat_card,
    ← Nat.cast_smul_eq_nsmul (ZMod p),← map_sum] at e
  have t := congrArg (fun v => (Nat.card A : ZMod p)⁻¹ • v) e
  dsimp only at t
  rw [smul_add,inv_smul_smul₀ hc] at t
  rw [map_smul]
  exact t

theorem rot_card_unit (R : Subgroup (Rot hp hn)) : (Nat.card R : ZMod p) ≠ 0 := by
  have h := R.card_subgroup_dvd_card
  have he : Nat.card (Rot hp hn) = 60 := rotation_size hp hn
  rw [he] at h
  intro hz
  have hd := dvd_trans ((ZMod.natCast_eq_zero_iff _ _).mp hz) h
  have hpr : p.Prime := Fact.out
  rw [show 60 = 2*(2*(3*5)) by decide, hpr.dvd_mul,hpr.dvd_mul,hpr.dvd_mul] at hd
  rcases hd with h'|h'|h'|h' <;> have := Nat.le_of_dvd (by decide) h' <;> omega


variable (H : Subgroup (GroupAt hp hn))

private def liftRot (j : J hp hn H) : GroupAt hp hn := j.property.choose

private theorem lift_mem (j : J hp hn H) : liftRot hp hn H j ∈ H :=
  j.property.choose_spec.1

private theorem lift_project (j : J hp hn H) :
    project hp hn (liftRot hp hn H j) = j.val :=
  j.property.choose_spec.2

private def displacement (j : J hp hn H) : U hp hn H :=
  projV hp hn H (offset hp hn (liftRot hp hn H j))

private theorem displacement_eq (hH : (F hp hn).P 2 ≤ H)
    (j : J hp hn H) (g : GroupAt hp hn) (hg : project hp hn g = j.val) :
    projV hp hn H (offset hp hn g) = displacement hp hn H j ↔ g ∈ H := by
  let a := liftRot hp hn H j
  have ha : a ∈ H := lift_mem hp hn H j
  have hi : project hp hn (g*a⁻¹) = 1 := by
    rw [map_mul,map_inv,hg,show project hp hn a = j.val from lift_project hp hn H j,mul_inv_cancel]
  have hx := (project_eq_one hp hn _).mp hi
  have e := offset_mul hp hn (g*a⁻¹) a
  rw [inv_mul_cancel_right,hi,map_one,Module.End.one_apply,offset_kernel hp hn hx] at e
  change projV hp hn H (offset hp hn g) = projV hp hn H (offset hp hn a) ↔ _
  rw [e,map_add,add_eq_right,quotient_zero,hit_iff _ _ (data hp hn).length hH _ hx,H.mul_mem_cancel_right (H.inv_mem ha)]

private theorem displacement_mul (hH : (F hp hn).P 2 ≤ H) (j k : J hp hn H) :
    displacement hp hn H (j*k) = displacement hp hn H j +
      quotientAction hp hn H j (displacement hp hn H k) := by
  have hg := H.mul_mem (lift_mem hp hn H j) (lift_mem hp hn H k)
  have he := (displacement_eq hp hn H hH (j*k) _
    (by rw [map_mul,lift_project,lift_project,Subgroup.coe_mul])).mpr hg
  rw [← he,offset_mul,map_add,lift_project]
  rfl

theorem conjugate_offset (g x : GroupAt hp hn) (hx : x ∈ (F hp hn).P 1) :
    offset hp hn (x⁻¹*g*x) = -(F hp hn).coeff 1 x + offset hp hn g +
      ad hp hn (project hp hn g) ((F hp hn).coeff 1 x) := by
  have hi : project hp hn x⁻¹ = 1 := (project_eq_one hp hn _).mpr (((F hp hn).P 1).inv_mem hx)
  have e := offset_mul hp hn x⁻¹ x
  rw [inv_mul_cancel,offset_one,hi,map_one,Module.End.one_apply] at e
  rw [offset_mul,offset_mul,map_mul,hi,one_mul,map_one,Module.End.one_apply,
    eq_neg_of_add_eq_zero_left e.symm,offset_kernel hp hn hx]

/-- Every subgroup containing the second layer is a translation
conjugate of the split subgroup for its own pair. -/
theorem straighten (hH : (F hp hn).P 2 ≤ H) :
    ∃ x ∈ (F hp hn).P 1, ∀ g : GroupAt hp hn,
      g ∈ H ↔ x⁻¹*g*x ∈ (pattern hp hn H).stabilizer := by
  letI := finite_group hp hn
  obtain ⟨m,hm⟩ := fixed_average (quotientAction hp hn H) (displacement hp hn H)
    (displacement_mul hp hn H hH) (rot_card_unit hp hn (J hp hn H))
  obtain ⟨v,hv⟩ := (W hp hn H).mkQ_surjective m
  obtain ⟨x,_,hx,he⟩ := full hp hn v
  have hx' := (project_eq_one hp hn x).mpr hx
  refine ⟨x,hx,fun g => ?_⟩
  rw [Pattern.mem,conjugate_offset hp hn g x hx,he,map_mul,map_mul,map_inv,hx',inv_one,one_mul,
    mul_one]
  change g ∈ H ↔ project hp hn g ∈ J hp hn H ∧
    -v + offset hp hn g + ad hp hn (project hp hn g) v ∈ W hp hn H
  by_cases hj : project hp hn g ∈ J hp hn H
  · let j : J hp hn H := ⟨project hp hn g,hj⟩
    have e : displacement hp hn H j + projV hp hn H (ad hp hn (project hp hn g) v) =
        projV hp hn H v := by
      rw [← hv] at hm
      exact hm j
    rw [and_iff_right hj,← displacement_eq hp hn H hH j g rfl]
    change _ ↔ (F hp hn).Hit H 1 _
    rw [← quotient_zero p (F hp hn) (data hp hn).length H,map_add,map_add,map_neg,
      add_assoc,neg_add_eq_zero,← e,add_left_inj,eq_comm]
  · exact iff_of_false (fun h => hj ⟨g,h,rfl⟩) (fun h => hj h.1)


/-- Two patterns are in one rotation orbit when both entries are
transported by the same rotation. -/
def Pattern.Rotates {hp : 5 < p} {hn : 2 ≤ n} (D E : Pattern hp hn) (j : Rot hp hn) : Prop :=
  (∀ a, a ∈ D.rot ↔ j*a*j⁻¹ ∈ E.rot) ∧
  (∀ v, v ∈ D.space ↔ ad hp hn j v ∈ E.space)

variable (K : Subgroup (GroupAt hp hn))

theorem carries_pattern (hH : (F hp hn).P 2 ≤ H) (hK : (F hp hn).P 2 ≤ K)
    (x : GroupAt hp hn) (hx : ∀ g, g ∈ H ↔ x*g*x⁻¹ ∈ K) :
    (pattern hp hn H).Rotates (pattern hp hn K) (project hp hn x) := by
  constructor
  · intro j
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨_,(hx g).mp hg,by rw [map_mul,map_mul,map_inv]⟩
    · rintro ⟨g,hg,he⟩
      refine ⟨x⁻¹*g*x,(hx _).mpr ?_,?_⟩
      · simpa only [mul_assoc,mul_inv_cancel,inv_mul_cancel,mul_one,one_mul,mul_inv_cancel_left]
          using hg
      · rw [map_mul,map_mul,map_inv,he]
        group
  · intro v
    obtain ⟨g,_,hg,rfl⟩ := full hp hn v
    change (F hp hn).Hit H 1 _ ↔ (F hp hn).Hit K 1 _
    rw [ad_coeff hp hn x g hg,hit_iff _ _ (data hp hn).length hH _ hg,
      hit_iff _ _ (data hp hn).length hK _ ((rotation_normal hp hn).conj_mem g hg x),hx]

theorem pure_conjugation (x : GroupAt hp hn) (hx : offset hp hn x = 0)
    (g : GroupAt hp hn) :
    offset hp hn (x*g*x⁻¹) = ad hp hn (project hp hn x) (offset hp hn g) := by
  have e := offset_mul hp hn x⁻¹ x
  rw [inv_mul_cancel,offset_one,hx,map_zero,add_zero] at e
  rw [offset_mul,offset_mul,hx,← e,map_zero,add_zero,zero_add]

theorem lift_rotation (hH : (F hp hn).P 2 ≤ H) (hK : (F hp hn).P 2 ≤ K)
    (j : Rot hp hn) (hj : (pattern hp hn H).Rotates (pattern hp hn K) j) :
    ∃ x : GroupAt hp hn, project hp hn x = j ∧ ∀ g, g ∈ H ↔ x*g*x⁻¹ ∈ K := by
  obtain ⟨a,ha,ha'⟩ := straighten hp hn H hH
  obtain ⟨b,hb,hb'⟩ := straighten hp hn K hK
  obtain ⟨c,hc,hc'⟩ := pure_lift hp hn j
  have hd (g : GroupAt hp hn) :
      g ∈ (pattern hp hn H).stabilizer ↔ c*g*c⁻¹ ∈ (pattern hp hn K).stabilizer := by
    rw [Pattern.mem,Pattern.mem,pure_conjugation hp hn c hc',map_mul,map_mul,map_inv,hc,hj.1,hj.2]
  refine ⟨b*c*a⁻¹,?_,fun g => ?_⟩
  · rw [map_mul,map_mul,map_inv,(project_eq_one hp hn _).mpr ha,(project_eq_one hp hn _).mpr hb,
      hc,one_mul,inv_one,mul_one]
  · rw [ha',hb',hd]
    group

/-- The orbits of stable pairs under the order-sixty rotation group
classify the subgroups through the square, up to conjugacy. -/
theorem conjugate_iff (hH : (F hp hn).P 2 ≤ H) (hK : (F hp hn).P 2 ≤ K) :
    (∃ x : GroupAt hp hn, ∀ g, g ∈ H ↔ x*g*x⁻¹ ∈ K) ↔
      ∃ j, (pattern hp hn H).Rotates (pattern hp hn K) j := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,carries_pattern hp hn H K hH hK x hx⟩
  · rintro ⟨j,hj⟩
    obtain ⟨x,_,hx⟩ := lift_rotation hp hn H K hH hK j hj
    exact ⟨x,hx⟩

theorem translation_conjugate_iff (hH : (F hp hn).P 2 ≤ H) (hK : (F hp hn).P 2 ≤ K) :
    (∃ x ∈ (F hp hn).P 1, ∀ g, g ∈ H ↔ x*g*x⁻¹ ∈ K) ↔
      pattern hp hn H = pattern hp hn K := by
  constructor
  · rintro ⟨x,hx,hg⟩
    have h := carries_pattern hp hn H K hH hK x hg
    rw [(project_eq_one hp hn x).mpr hx] at h
    apply Pattern.ext
    · ext v
      simpa only [map_one,Module.End.one_apply] using h.2 v
    · ext j
      simpa only [one_mul,inv_one,mul_one] using h.1 j
  · intro h
    have he : (pattern hp hn H).Rotates (pattern hp hn K) 1 := by
      rw [h]
      simp [Pattern.Rotates]
    obtain ⟨x,hx,hg⟩ := lift_rotation hp hn H K hH hK 1 he
    exact ⟨x,(project_eq_one hp hn x).mp hx,hg⟩

end
end FourteenCovers.CyclotomicSquare.Arithmetic
