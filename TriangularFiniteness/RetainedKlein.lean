import TriangularFiniteness.RetainedLift
import Mathlib.GroupTheory.Transfer

/-! No extra choice of a Klein four is needed. If a candidate simple
    subgroup lacked one, centralizers of involutions in the subgroup
    would be abelian and Burnside transfer would contradict simplicity. -/
namespace TriangularFiniteness.Reduction
noncomputable section
open Local ProductAction ProductAction.MatrixTools ProductAction.TestImage
open Subgroup

private theorem obstruct_transfer {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (even : 2 ∣ Nat.card S)
    (moves : ∀ x : S, x ≠ 1 → ∃ y : S, x*y ≠ y*x)
    (unique : ∀ z : S, z ≠ 1 → z^2 = 1 → ∀ w : S, w ≠ 1 → w^2 = 1 → z*w = w*z → z = w)
    (abelian : ∀ z : S, z ≠ 1 → z^2 = 1 → ∀ u v : S, u*z = z*u → v*z = z*v → u*v = v*u) :
    False := by
  let P : Sylow 2 S := Classical.arbitrary _
  haveI : Nontrivial (P : Subgroup S) := by
    apply ((P : Subgroup S).nontrivial_iff_ne_bot).mpr
    intro h
    apply P.not_dvd_index
    rwa [h,index_bot]
  haveI := P.2.center_nontrivial
  have hd : 2 ∣ Nat.card (center (P : Subgroup S)) := by
    apply (P.2.to_subgroup (center _)).card_eq_or_dvd.resolve_left
    intro h
    exact not_subsingleton _ (Nat.card_eq_one_iff_unique.mp h).1
  obtain ⟨c,hc⟩ := exists_prime_orderOf_dvd_card' 2 hd
  obtain ⟨hc₂,hc₁⟩ := orderOf_eq_prime_iff.mp hc
  let z : S := c.val.val
  have hz : z ≠ 1 := fun h => hc₁ (Subtype.ext (Subtype.ext h))
  have hz₂ : z^2 = 1 := congrArg (fun x : center (P : Subgroup S) => x.val.val) hc₂
  have cen (x : S) (hx : x ∈ P) : x*z = z*x :=
    congrArg Subtype.val ((mem_center_iff.mp c.property) ⟨x,hx⟩)
  have hP : (P : Subgroup S).normalizer ≤ centralizer (P : Set S) := by
    intro g hg
    have hg' := (mem_normalizer_iff.mp hg z).mp c.val.property
    have he : z = g*z*g⁻¹ := by
      apply unique z hz hz₂ _ _ _ (cen _ hg').symm
      · intro hh
        rw [mul_inv_eq_one,mul_eq_left] at hh
        exact hz hh
      rw [sq,mul_assoc,← mul_assoc g⁻¹,← mul_assoc g⁻¹,inv_mul_cancel,one_mul,
        mul_assoc g z,← mul_assoc z,← sq,hz₂,one_mul,mul_inv_cancel]
    rw [eq_mul_inv_iff_mul_eq] at he
    exact mem_centralizer_iff.mpr fun x hx => abelian z hz hz₂ x g (cen x hx) he.symm
  let f := MonoidHom.transferSylow P hP
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker inferInstance with hf|hf
  · obtain ⟨y,hy⟩ := moves z hz
    apply hy
    apply (MonoidHom.ker_eq_bot_iff f).mp hf
    rw [map_mul,map_mul]
    exact Subtype.ext (hP (le_normalizer (f y).property) _ (f z).property)
  have h : ¬2 ∣ Nat.card f.ker := MonoidHom.not_dvd_card_ker_transferSylow P hP
  rw [hf,card_top] at h
  exact h even

namespace Adjoint
variable {K : Type} [Field K]

private theorem linear (A U : SL K) (hn : rep K A ≠ 1) (hu : U*A=A*U) :
    ∃ r : K, U.val.b = r*A.val.b ∧ U.val.c = r*A.val.c ∧
      U.val.a = U.val.d + r*(A.val.a - A.val.d) := by
  have he : U.val.mul A.val = A.val.mul U.val := congrArg SL.val hu
  simp only [Mat.mul, Mat.mk.injEq] at he
  by_cases hb : A.val.b ≠ 0
  · refine ⟨U.val.b/A.val.b,(div_mul_cancel₀ _ hb).symm,?_,?_⟩
    · field_simp
      linear_combination -he.1
    field_simp
    linear_combination he.2.1
  by_cases hc : A.val.c ≠ 0
  · refine ⟨U.val.c/A.val.c,?_,(div_mul_cancel₀ _ hc).symm,?_⟩
    · field_simp
      linear_combination he.1
    field_simp
    linear_combination -he.2.2.1
  have ha : A.val.a - A.val.d ≠ 0 := sub_ne_zero.mpr fun h =>
    hn ((scalar A).mpr ⟨not_ne_iff.mp hb,not_ne_iff.mp hc,h⟩)
  refine ⟨(U.val.a-U.val.d)/(A.val.a-A.val.d),?_,?_,?_⟩
  · field_simp
    linear_combination -he.2.1
  · field_simp
    linear_combination he.2.2.1
  rw [div_mul_cancel₀ _ ha]
  ring

theorem centralizer (A U V : SL K) (hn : rep K A ≠ 1) (hu : U*A=A*U) (hv : V*A=A*V) :
    U*V = V*U := by
  obtain ⟨_,bu,cu,au⟩ := linear A U hn hu
  obtain ⟨_,bv,cv,av⟩ := linear A V hn hv
  apply SL.inj
  change U.val.mul V.val = V.val.mul U.val
  simp only [Mat.mul, Mat.mk.injEq,bu,cu,au,bv,cv,av]
  exact ⟨by ring,by ring,by ring,by ring⟩

private theorem comm_of_scalar (A U : SL K) (h : rep K U = 1) : U*A = A*U := by
  obtain ⟨b,c,a⟩ := (scalar U).mp h
  apply SL.inj
  change U.val.mul A.val = A.val.mul U.val
  simp [Mat.mul,b,c,a,mul_comm]

/-- A projectively commuting lift either commutes or yields a second
    commuting involution. Compare the traces of the products in both orders. -/
theorem comm_of_unique (A U : SL K)
    (hs : rep K A ^ 2 = 1)
    (hu : rep K U * rep K A = rep K A * rep K U)
    (unique : rep K U ≠ 1 → rep K U ^ 2 = 1 → rep K A = rep K U) : U*A=A*U := by
  by_cases ht : tr (U*A).val = 0
  · have hs' : rep K (U*A) ^ 2 = 1 := by
      rw [← map_pow,square_neg _ ht,scalar]
      exact ⟨rfl,rfl,rfl⟩
    rw [map_mul,Commute.mul_pow hu,hs,mul_one] at hs'
    by_cases hn : rep K U = 1
    · exact comm_of_scalar _ _ hn
    have e : rep K (U*A⁻¹) = 1 := by rw [map_mul,map_inv,unique hn hs',mul_inv_cancel]
    have h := comm_of_scalar A _ e
    simpa [mul_assoc] using congrArg (fun x => x*A) h
  have he : rep K (U*A) = rep K (A*U) := by rw [map_mul,map_mul,hu]
  obtain ⟨r,hr⟩ := Projective.scale_of_eq (Linear.special (U*A)) (Linear.special (A*U)) he
  change (U*A).val = scale (r : K) (A*U).val at hr
  have htr : tr (U*A).val = tr (A*U).val := by
    change tr (U.val.mul A.val) = tr (A.val.mul U.val)
    unfold tr Mat.mul
    ring
  have h1 : (r : K) = 1 := by
    apply mul_right_cancel₀ ht
    rw [one_mul]
    calc
      _ = (r : K) * tr (A*U).val := by rw [htr]
      _ = tr (scale (r : K) (A*U).val) := by simp [scale,tr,mul_add]
      _ = _ := by rw [← hr]
  apply SL.inj
  simpa [scale,h1] using hr

end Adjoint

variable {G J ι : Type} [Group G] {Q : ι → Type} [∀ i, Group (Q i)]
variable {B : Residues G Q}

theorem Place.klein [Finite G] (P : Place B) : Klein B P.block := by
  let i := P.block
  let S := B.S i
  haveI : Finite (Q i) := Finite.of_surjective _ (B.onto i)
  haveI : IsSimpleGroup S := B.simple i
  have even : 2 ∣ Nat.card S := by
    obtain ⟨s,hs,hn,hsq⟩ := B.involution i 1
    rw [mul_one] at hn hsq
    let x : S := ⟨s,hs⟩
    have hx : orderOf x = 2 := orderOf_eq_prime_iff.mpr
      ⟨Subtype.ext hsq,fun h => hn (congrArg Subtype.val h)⟩
    exact hx ▸ orderOf_dvd_natCard x
  have moves (x : S) (hx : x ≠ 1) : ∃ y : S, x*y ≠ y*x := by
    obtain ⟨s,hs,h⟩ := B.moves i x.val (fun e => hx (Subtype.ext e))
    exact ⟨⟨s,hs⟩,fun e => h (congrArg Subtype.val e)⟩
  by_contra no
  have unique (z : S) (hz : z ≠ 1) (hz₂ : z^2 = 1) (w : S)
      (hw : w ≠ 1) (hw₂ : w^2 = 1) (h : z*w=w*z) : z=w := by
    by_contra ne
    exact no ⟨z.val,z.property,w.val,w.property,fun e => hz (Subtype.ext e),
      congrArg Subtype.val hz₂,fun e => hw (Subtype.ext e),congrArg Subtype.val hw₂,
      fun e => ne (Subtype.ext e),congrArg Subtype.val h⟩
  apply obstruct_transfer even moves unique
  intro z hz hz₂ u v hu hv
  obtain ⟨a,ha⟩ := B.onto i z.val
  have hn : P.proj a ≠ 1 := fun e => hz (Subtype.ext (ha.symm.trans ((P.eq_one a).mp e)))
  have hs : P.proj a ^ 2 = 1 := by
    rw [← map_pow,P.eq_one,map_pow,ha]
    exact congrArg Subtype.val hz₂
  have lift (x : S) (hx : x*z=z*x) (g : G) (hg : B.ρ i g = x.val) :
      P.modπ g * P.modπ a = P.modπ a * P.modπ g := by
    apply Adjoint.comm_of_unique _ _ hs
    · change P.proj g * P.proj a = P.proj a * P.proj g
      rw [← map_mul,← map_mul,P.eq,map_mul,map_mul,ha,hg]
      exact congrArg Subtype.val hx
    change P.proj g ≠ 1 → P.proj g ^ 2 = 1 → P.proj a = P.proj g
    rw [ne_eq,P.eq_one,← map_pow,P.eq_one,map_pow,P.eq,ha,hg]
    intro h₁ h₂
    exact congrArg Subtype.val (unique z hz hz₂ x
      (fun e => h₁ (congrArg Subtype.val e)) (Subtype.ext h₂) hx.symm)
  obtain ⟨b,hb⟩ := B.onto i u.val
  obtain ⟨c,hc⟩ := B.onto i v.val
  have he := Adjoint.centralizer _ _ _ hn (lift _ hu _ hb) (lift _ hv _ hc)
  apply Subtype.ext
  change u.val * v.val = v.val * u.val
  rw [← hb,← hc,← map_mul,← map_mul,← P.eq]
  change rep P.K (P.modπ (b*c)) = rep P.K (P.modπ (c*b))
  rw [map_mul P.modπ,map_mul P.modπ,he]

theorem Joint.four [Fintype J] (D : Joint B J) : D.Four := by
  letI := D.finite
  exact fun j _ => (D.P j).klein

end
end TriangularFiniteness.Reduction
