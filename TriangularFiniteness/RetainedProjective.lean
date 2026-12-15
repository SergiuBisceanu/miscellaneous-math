import TriangularFiniteness.RetainedKlein
import TriangularFiniteness.FractionalLinear

/-! Simplicity and the involution in each coset for the projective groups
    in Dickson's list. A quotient killing a nonscalar matrix identifies
    all the lower transvections with upper ones, hence is abelian. -/
namespace TriangularFiniteness.Reduction.ProjectiveType
noncomputable section
open scoped Classical
open Local ProductAction ProductAction.TestImage ProductAction.SL
open Finset

variable {K H : Type} [Field K] [Group H]

private theorem conjugate_lower (f : SL K →* H) (g : SL K)
    (hg : f g = 1) (hn : rep K g ≠ 1) :
    ∃ A : SL K, f A = 1 ∧ A.val.c ≠ 0 := by
  by_cases hc : g.val.c ≠ 0
  · exact ⟨g,hg,hc⟩
  by_cases hb : g.val.b ≠ 0
  · refine ⟨W*g*W⁻¹,by simp [hg],?_⟩
    change ((W.val.mul g.val).mul W.val.adj).c ≠ 0
    simpa [W,SL.val,Mat.mul,Mat.adj] using hb
  have hb' := not_ne_iff.mp hb
  have hc' := not_ne_iff.mp hc
  have hd : g.val.a ≠ g.val.d := fun h => hn ((Adjoint.scalar _).mpr ⟨hb',hc',h⟩)
  refine ⟨L 1*g*(L 1)⁻¹,by simp [hg],?_⟩
  change (((Mat.mk 1 0 1 1).mul g.val).mul (Mat.mk 1 0 1 1).adj).c ≠ 0
  simpa [Mat.mul,Mat.adj,hb',hc',← sub_eq_add_neg,sub_eq_zero] using hd

private theorem lower (f : SL K →* H) (g : SL K)
    (hg : f g = 1) (hc : g.val.c ≠ 0) (x : K) : ∃ t, f (L x) = f (U t) := by
  let y := -g.val.a/g.val.c
  let A := U y * g
  have ha : A.val.a = 0 := by
    change ((Mat.u y).mul g.val).a = 0
    simp [Mat.u,Mat.mul,y,div_mul_cancel₀ _ hc]
  have hc' : A.val.c ≠ 0 := by
    change ((Mat.u y).mul g.val).c ≠ 0
    simpa [Mat.u,Mat.mul] using hc
  let t := x * A.val.b / A.val.c
  have he : L x * A = A * U t := by
    apply SL.inj
    change (Mat.mk 1 0 x 1).mul A.val = A.val.mul (Mat.u t)
    simp [Mat.u,Mat.mul,ha,t,mul_div_cancel₀ _ hc']
  refine ⟨t,mul_right_cancel (b := f A) ?_⟩
  have ha' : f A = f (U y) := by simp [A,hg]
  rw [← map_mul,he,map_mul,ha',← map_mul,← map_mul,← U_add,← U_add,add_comm]

private theorem cell (g : SL K) (hc : g.val.c ≠ 0) :
    ∃ u v, g = U u * L g.val.c * U v := by
  refine ⟨(g.val.a - 1)/g.val.c,(g.val.d - 1)/g.val.c,SL.inj ?_⟩
  change g.val = ((Mat.u _).mul (L g.val.c).val).mul (Mat.u _)
  have h := g.det
  generalize g.val = M at *
  obtain ⟨a,b,c,d⟩ := M
  simp only [Mat.det,Mat.mul,Mat.u,L,SL.val,Mat.mk.injEq,one_mul,mul_one,mul_zero,zero_add,add_zero] at *
  refine ⟨?_,?_,?_,?_⟩
  · field_simp; ring
  · field_simp
    linear_combination -h
  · trivial
  field_simp
  ring

private theorem upper (f : SL K →* H)
    (hl : ∀ x, ∃ t, f (L x) = f (U t)) (g : SL K) : ∃ t, f g = f (U t) := by
  have aux (A : SL K) (hc : A.val.c ≠ 0) : ∃ t, f A = f (U t) := by
    obtain ⟨u,v,he⟩ := cell A hc
    obtain ⟨t,ht⟩ := hl A.val.c
    exact ⟨u+t+v,by rw [he,map_mul,map_mul,ht,← map_mul,← map_mul,← U_add,← U_add]⟩
  by_cases hc : g.val.c ≠ 0
  · exact aux g hc
  have ha : g.val.a ≠ 0 := by
    intro he
    have h := g.det
    simp [Mat.det,he,not_ne_iff.mp hc] at h
  have hx : (W*g).val.c ≠ 0 := by
    change (W.val.mul g.val).c ≠ 0
    simpa [Mat.mul,W,SL.val] using ha
  obtain ⟨s,hs⟩ := aux (W*g) hx
  obtain ⟨t,ht⟩ := aux W one_ne_zero
  refine ⟨s-t,mul_left_cancel (a := f W) ?_⟩
  rw [← map_mul,hs,ht,← map_mul,← U_add,add_sub_cancel]

private theorem scale_unit (size : 4 ≤ Nat.card K) : ∃ a : Kˣ, (a : K)^2 ≠ 1 := by
  letI : Finite K := Nat.finite_of_card_ne_zero (by omega)
  letI : Fintype K := Fintype.ofFinite _
  let T : Finset K := {0,1,-1}
  have ht : T.card ≤ 3 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) 1)
  have hs : T.card < (univ : Finset K).card := by
    rw [card_univ,← Nat.card_eq_fintype_card]
    omega
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hs
  simp only [T,mem_insert,mem_singleton,not_or] at hx
  refine ⟨Units.mk0 x hx.1,fun h => ?_⟩
  exact (sq_eq_one_iff.mp h).elim hx.2.1 hx.2.2

theorem killed (size : 4 ≤ Nat.card K) (f : SL K →* H) (g : SL K)
    (hg : f g = 1) (hn : rep K g ≠ 1) : ∀ A, f A = 1 := by
  obtain ⟨X,hX,hc⟩ := conjugate_lower f g hg hn
  have up := upper f (lower f X hX hc)
  obtain ⟨u,hu⟩ := scale_unit size
  obtain ⟨s,hs⟩ := up (D u)
  have he (x : K) : f (U ((u : K)^2*x)) = f (U x) := by
    apply mul_right_cancel (b := f (D u))
    rw [← map_mul,SL.scale,map_mul,hs,← map_mul,← map_mul,← U_add,← U_add,add_comm]
  intro A
  obtain ⟨t,ht⟩ := up A
  let x := t / ((u : K)^2 - 1)
  have hx : (u : K)^2 * x = t + x := by
    have := div_mul_cancel₀ t (sub_ne_zero.mpr hu)
    unfold x
    linear_combination this
  have h := he x
  rw [hx,U_add,map_mul,mul_eq_right] at h
  exact ht.trans h

theorem simple (size : 4 ≤ Nat.card K) : IsSimpleGroup (rep K).range := by
  haveI : Nontrivial (rep K).range := by
    refine ⟨⟨(rep K).rangeRestrict (U 1),1,fun e => ?_⟩⟩
    have h : rep K (U 1) = 1 := congrArg Subtype.val e
    exact one_ne_zero ((Adjoint.scalar _).mp h).1
  constructor
  intro N hN
  by_cases hn : N = ⊥
  · exact .inl hn
  right
  obtain ⟨x,hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hn
  let f := (QuotientGroup.mk' N).comp (rep K).rangeRestrict
  obtain ⟨g,hg⟩ := (rep K).rangeRestrict_surjective x.val
  have hf : f g = 1 := by
    change QuotientGroup.mk' N ((rep K).rangeRestrict g) = 1
    rw [hg]
    exact (QuotientGroup.eq_one_iff _).mpr x.property
  have hne : rep K g ≠ 1 := by
    intro he
    exact hx (Subtype.ext (hg.symm.trans (Subtype.ext he)))
  apply top_unique
  intro y _
  obtain ⟨A,rfl⟩ := (rep K).rangeRestrict_surjective y
  exact (QuotientGroup.eq_one_iff _).mp (killed size f g hf hne A)

open MatrixTools

private theorem same_det (A B : Linear K) (h : A.val.det = B.val.det) :
    Projective.mk K A * (Projective.mk K B)⁻¹ ∈ (rep K).range := by
  have hd : (A*B⁻¹).val.det = 1 := by
    change (A.val.mul B⁻¹.val).det = 1
    rw [det_mul,h,← det_mul]
    change (B*B⁻¹).val.det = 1
    rw [mul_inv_cancel]
    simp [show (1 : Linear K).val = idm from rfl,idm,Mat.det]
  refine ⟨⟨(A*B⁻¹).val,hd⟩,?_⟩
  rw [← map_inv,← map_mul]
  rfl

theorem commutator (x y : Projective K) : bracket x y ∈ (rep K).range := by
  obtain ⟨A,rfl⟩ := Projective.onto x
  obtain ⟨B,rfl⟩ := Projective.onto y
  have h : (A*B).val.det = (B*A).val.det := by
    change (A.val.mul B.val).det = (B.val.mul A.val).det
    rw [det_mul,det_mul,mul_comm]
  simpa only [map_mul,mul_inv_rev,bracket,mul_assoc] using same_det (A*B) (B*A) h

theorem involution (x : Projective K) :
    ∃ s ∈ (rep K).range, s*x ≠ 1 ∧ (s*x)^2 = 1 := by
  obtain ⟨A,rfl⟩ := Projective.onto x
  let B : Linear K := ⟨⟨0,-A.val.det,1,0⟩,by
    simpa only [Mat.det,zero_mul,mul_one,zero_sub,neg_neg] using A.det⟩
  have h : B.val.det = A.val.det := by
    change (Mat.mk 0 (-A.val.det) 1 0).det = _
    simp [Mat.det]
  refine ⟨_,same_det B A h,?_⟩
  rw [inv_mul_cancel_right]
  constructor
  · intro hn
    exact one_ne_zero ((Projective.trivial_iff _).mp hn).2.1
  rw [sq,← map_mul,Projective.trivial_iff]
  change ((B.val.mul B.val).b = 0 ∧ (B.val.mul B.val).c = 0 ∧
    (B.val.mul B.val).a = (B.val.mul B.val).d)
  simp [B,Linear.val,Mat.mul]

open Fractional

theorem centralizer (x : Projective K) (h : ∀ s ∈ (rep K).range, x*s=s*x) : x = 1 := by
  let f := RingHom.id K
  have commute (g : SL K) (y : Option K) :
      specialAction f g (action K x y) = action K x (specialAction f g y) := by
    change action K (rep K g) (action K x y) = action K x (action K (rep K g) y)
    rw [← Equiv.Perm.mul_apply,← map_mul,← h _ ⟨g,rfl⟩,map_mul,Equiv.Perm.mul_apply]
  have hi : action K x none = none := by
    apply (unique_fixed f _).mp
    rw [commute,(unique_fixed f _).mpr rfl]
  have all (y : Option K) : action K x y = y := by
    obtain ⟨g,rfl⟩ := trans f (fun a => ⟨a,rfl⟩) none y
    rw [← commute,hi]
  exact sharp x none (some 0) (some 1) (by simp) (by simp) (by simp) hi (all _) (all _)

end
end TriangularFiniteness.Reduction.ProjectiveType
