import TriangularFiniteness.RetainedPresentation

/-! The raw order bound in §9, before passing to the permutation
    action or restricting to the small places. -/
namespace TriangularFiniteness.Reduction
noncomputable section
open Local ProductAction ProductAction.TestImage Retained Subgroup

variable {G J H : Type} [Group G] [Group H]

private theorem elementary (a b c z : G) (f : G →* H) (onto : Function.Surjective f)
    (gen : closure {a,b,z} = ⊤) (hz : f z = 1) (ha : f a ^ 2 = 1)
    (hb : f b ^ 2 = 1) (hc : f c ^ 2 = 1) (hp : f a * f b * f c = 1) :
    Nat.card H ≤ 4 ∧ (∀ x : H, x^2 = 1) ∧ (∀ x y : H, x*y = y*x) := by
  have inv {x : H} (h : x^2 = 1) : x⁻¹ = x := inv_eq_of_mul_eq_one_left (by rwa [← sq])
  have he : Commute (f a) (f b) := by
    have e := inv_eq_of_mul_eq_one_left hp
    rw [inv hc] at e
    have k := inv hc
    rw [e,mul_inv_rev,inv ha,inv hb] at k
    exact k.symm
  have normal (w : H) : ∃ i j : ℕ, w = f a ^ i * f b ^ j := by
    obtain ⟨x,rfl⟩ := onto w
    have hx : x ∈ closure ({a,b,z} : Set G) := gen.symm ▸ mem_top _
    induction hx using closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl
      · exact ⟨1,0,by simp⟩
      · exact ⟨0,1,by simp⟩
      exact ⟨0,0,by simp [hz]⟩
    | one => exact ⟨0,0,by simp⟩
    | mul x y _ _ h k =>
      obtain ⟨i,j,h⟩ := h
      obtain ⟨l,m,k⟩ := k
      exact ⟨i+l,j+m,by rw [map_mul,h,k,(he.symm.pow_pow j l).mul_mul_mul_comm,
        pow_add,pow_add]⟩
    | inv x _ h =>
      obtain ⟨i,j,h⟩ := h
      exact ⟨i,j,by rw [map_inv,h,mul_inv_rev,← inv_pow,← inv_pow,inv ha,inv hb,
        (he.pow_pow i j).eq]⟩
  have squares (x : H) : x^2 = 1 := by
    obtain ⟨i,j,rfl⟩ := normal x
    rw [(he.pow_pow i j).mul_pow,← pow_mul,← pow_mul,mul_comm i,mul_comm j,pow_mul,
      pow_mul,ha,hb,one_pow,one_pow,one_mul]
  refine ⟨?_,squares,?_⟩
  · let m (i : Fin 2 × Fin 2) := f a ^ i.1.val * f b ^ i.2.val
    have surj : Function.Surjective m := by
      intro x
      obtain ⟨i,j,rfl⟩ := normal x
      exact ⟨(⟨i%2,Nat.mod_lt _ (by decide)⟩,⟨j%2,Nat.mod_lt _ (by decide)⟩),
        (congrArg₂ (· * ·) (pow_eq_pow_mod i ha) (pow_eq_pow_mod j hb)).symm⟩
    simpa [Nat.card_prod] using Nat.card_le_card_of_surjective m surj
  intro x y
  have h := inv (squares (x*y))
  rw [mul_inv_rev,inv (squares x),inv (squares y)] at h
  exact h.symm

namespace Family
variable (F : Family G J)

theorem central : zpowers F.z ≤ center G := by
  apply zpowers_le.mpr
  apply mem_center_iff.mpr
  intro x
  apply mul_inv_eq_one.mp
  apply F.faithful
  intro j
  rw [map_mul,map_inv,map_mul,map_mul,F.minus,mul_inv_eq_one]
  apply SL.inj
  change (F.raw j x).val.mul (Adjoint.negId _).val =
    (Adjoint.negId _).val.mul (F.raw j x).val
  simp [Mat.mul,Adjoint.negId,SL.val]

theorem normal : (zpowers F.z).Normal := by
  constructor
  intro x hx y
  rw [mem_center_iff.mp (F.central hx),mul_inv_cancel_right]
  exact hx

variable [Fintype J]

/-- Pull back the elementary quotient to G. Its square and commutator
    relations are stated as membership in the kernel including the sign. -/
theorem eight (C : Cover) (t : Fin 3 → G)
    (gen : closure {t 0,t 1,F.z} = ⊤)
    (retained : ∀ j i, orderOf (F.proj j (t i)) = C.s i)
    (powers : ∀ i, t i ^ C.s i ∈ zpowers F.z)
    (prod : t 0 * t 1 * t 2 ∈ zpowers F.z)
    (K : Subgroup G) [K.Normal] (seen : ∀ j, ∃ x ∈ K, F.proj j x ≠ 1) :
    let L := zpowers F.z ⊔ K
    K.index ≤ 8 ∧ L.index ≤ 4 ∧ (∀ x : G, x^2 ∈ L) ∧ (∀ x y : G, bracket x y ∈ L) := by
  intro L
  letI := F.joint.finite
  letI := F.normal
  letI : L.Normal := sup_normal _ _
  let f := QuotientGroup.mk' L
  have visible (i : F.Block) : F.residues.visible f.ker i := by
    obtain ⟨x,hx,he⟩ := seen (F.place i)
    refine ⟨x,?_,fun h => he (congrArg Subtype.val h)⟩
    exact (QuotientGroup.eq_one_iff _).mpr (show x ∈ L from (show K ≤ L from le_sup_right) hx)
  have kill (x : G) (h : x ∈ zpowers F.z) : f x = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (show x ∈ L from (show zpowers F.z ≤ L from le_sup_left) h)
  have period (i : F.Block) (k : Fin 3) : orderOf (F.residues.ρ i (t k)) = C.s k :=
    (F.order _ _).trans (retained _ _)
  have sign := kill _ (mem_zpowers F.z)
  have hp : f (t 0) * f (t 1) * f (t 2) = 1 := by rw [← map_mul,← map_mul,kill _ prod]
  have sq := (F.joint.lift F.joint.four t period).generators f sign visible t
    (fun i => by rw [← map_pow,kill _ (powers i)]) hp
  obtain ⟨small,square,comm⟩ := elementary _ _ _ _ f QuotientGroup.mk_surjective gen
    sign (sq 0) (sq 1) (sq 2) hp
  change L.index ≤ 4 at small
  refine ⟨?_,small,fun x => (QuotientGroup.eq_one_iff _).mp ?_,
    fun x y => (QuotientGroup.eq_one_iff _).mp ?_⟩
  · have h : K.relIndex (zpowers F.z) ≤ 2 := by
      apply (Nat.le_of_dvd Nat.card_pos (K.relIndex_dvd_card _)).trans
      rw [Nat.card_zpowers]
      exact Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr F.joint.sign)
    rw [← relIndex_mul_index (show K ≤ L from le_sup_right)]
    have hh : K.relIndex L ≤ 2 := by rw [relIndex_sup_right]; exact h
    exact Nat.mul_le_mul hh small
  · change f (x^2) = 1
    rw [map_pow,square]
  change f (bracket x y) = 1
  rw [bracket,map_mul,map_mul,map_mul,map_inv,map_inv,comm (f x) (f y),
    mul_inv_cancel_right,mul_inv_cancel]

end Family
end
end TriangularFiniteness.Reduction
