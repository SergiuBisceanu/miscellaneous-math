import TriangularFiniteness.TestImage

/-! Uniform size and derived-group obstructions at the test depths.
    At depth three even the residue size two gives 8² > 60.
    At depth one, two distinct unit squares give 2q² > 60. -/
namespace TriangularFiniteness.ProductAction.Truncated
noncomputable section
open scoped Classical
open Local MatrixTools TestImage Finset

variable {G : Type} [Group G] (A : Truncated G)

def Present : Prop := ∀ s, A.special s ∈ A.proj.range

def quotient : A.R →+* A.TestRing := Ideal.Quotient.mk _

theorem red_mem (H : A.Present) (s : SL A.R) :
    Projective.mk _ (Linear.map A.quotient (Linear.special s)) ∈ A.red.range := by
  obtain ⟨g,hg⟩ := H s
  exact ⟨g,by change Projective.reduce A.quotient (A.proj g) = _; rw [hg]; rfl⟩

theorem upper (H : A.Present) (x : A.TestRing) : rep _ (SL.U x) ∈ A.red.range := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  have he : Linear.special (SL.U (A.quotient a)) =
      Linear.map A.quotient (Linear.special (SL.U a)) := by
    apply Linear.inj
    change Mat.u _ = Linear.mapMat _ (Mat.u _)
    simp [Mat.u,Linear.mapMat]
  change Projective.mk _ (Linear.special (SL.U (A.quotient a))) ∈ _
  rw [he]; exact A.red_mem H _

theorem lower (H : A.Present) (x : A.TestRing) : rep _ (SL.L x) ∈ A.red.range := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  have he : Linear.special (SL.L (A.quotient a)) =
      Linear.map A.quotient (Linear.special (SL.L a)) := by
    apply Linear.inj
    change Mat.mk 1 0 _ 1 = Linear.mapMat _ ⟨1,0,a,1⟩
    simp [Linear.mapMat]
  change Projective.mk _ (Linear.special (SL.L (A.quotient a))) ∈ _
  rw [he]; exact A.red_mem H _

theorem diagonal (H : A.Present) (a : A.Rˣ) :
    rep _ (SL.D ((Units.map A.quotient.toMonoidHom) a)⁻¹) ∈ A.red.range := by
  let b := Units.map A.quotient.toMonoidHom a
  have he : Linear.special (SL.D b⁻¹) =
      Linear.map A.quotient (Linear.special (SL.D a⁻¹)) := by
    apply Linear.inj
    change (SL.D b⁻¹).val = Linear.mapMat A.quotient (SL.D a⁻¹).val
    rw [show b⁻¹ = Units.map A.quotient.toMonoidHom a⁻¹ from (map_inv _ _).symm]
    simp [Linear.mapMat,SL.D,SL.val,← map_inv]
  change Projective.mk _ (Linear.special (SL.D b⁻¹)) ∈ _
  rw [he]; exact A.red_mem H _

theorem qpos : 0 < A.V.q := lt_of_lt_of_le (by decide : 0 < 2) A.V.hq

theorem test_size (hd : A.depth ≤ A.V.e) : A.V.q ^ A.depth ≤ Nat.card A.TestRing := by
  have hi : Nat.card (A.V.level A.depth) ≤ A.V.q ^ (A.V.e - A.depth) := by
    let B := univ.filter fun x => x ∈ A.V.level A.depth
    have hs := A.V.ball 0 A.depth B (fun x hx => by
      rw [sub_zero]
      have h : min A.depth A.V.e ≤ A.V.v x := (mem_filter.mp hx).2
      rwa [min_eq_left hd] at h)
    let g (x : A.V.level A.depth) : B := ⟨x,mem_filter.mpr ⟨mem_univ _,x.property⟩⟩
    have hg : Function.Injective g := fun _ _ he =>
      Subtype.ext (congrArg (fun z : B => z.val) he)
    exact (Nat.card_le_card_of_injective g hg).trans (by simpa using hs)
  have := A.qpos
  apply Nat.le_of_mul_le_mul_left _ (show 0 < A.V.q ^ (A.V.e-A.depth) by positivity)
  calc
    _ = Nat.card A.R := by
      rw [← pow_add,Nat.sub_add_cancel hd,Nat.card_eq_fintype_card,A.size]
    _ = _ := Submodule.card_eq_card_quotient_mul_card (A.V.level A.depth)
    _ ≤ _ := Nat.mul_le_mul_right _ hi

/-- Choose a unit outside the residue classes of 1 and −1. -/
theorem extra_unit (hq : 5 < A.V.q) : ∃ a : A.Rˣ, A.V.v ((a : A.R)^2-1) = 0 := by
  let B (a : A.R) := univ.filter fun x => 1 ≤ A.V.v (x-a)
  let N := A.V.q ^ (A.V.e-1)
  have hb (a) : (B a).card ≤ N := A.V.ball a 1 _ (fun x hx => (mem_filter.mp hx).2)
  have h : ¬ univ ⊆ B 0 ∪ B 1 ∪ B (-1) := by
    intro hs
    have ht := (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (hb _) (hb _))) (hb _)))
    rw [card_univ,A.size] at ht
    have : A.V.q * N ≤ 3 * N := by
      rw [show A.V.q * N = A.V.q ^ A.V.e by
        unfold N; rw [← pow_succ',Nat.sub_add_cancel A.V.length_pos]]
      omega
    exact (by omega : ¬ A.V.q ≤ 3)
      (Nat.le_of_mul_le_mul_right this (show 0 < N by unfold N; positivity))
  obtain ⟨x,_,hx⟩ := not_subset.mp h
  simp [B] at hx
  obtain ⟨a,rfl⟩ := (A.V.isUnit_iff_zero x).mpr (by omega)
  refine ⟨a,?_⟩
  rw [← one_pow 2,sq_sub_sq,A.V.mul]
  omega

theorem quotient_ne (hd : A.depth ≤ A.V.e) {x : A.R} (hx : A.V.v x < A.depth) :
    A.quotient x ≠ 0 := by
  intro h
  have hm : min A.depth A.V.e ≤ A.V.v x := Ideal.Quotient.eq_zero_iff_mem.mp h
  omega

end
end TriangularFiniteness.ProductAction.Truncated

namespace TriangularFiniteness.ProductAction.Truncated
noncomputable section
open scoped Classical
open Local TestImage

variable {G : Type} [Group G] (A : Truncated G)

theorem large (H : A.Present) (hd : A.depth ≤ A.V.e) :
    60 < Nat.card A.red.range := by
  have hs := A.test_size hd
  by_cases h : A.V.q ≤ 5
  · rw [depth,if_pos h] at hs
    have hc : 8 ≤ Nat.card A.TestRing := (Nat.pow_le_pow_left A.V.hq 3).trans hs
    let a : Fin 1 → A.TestRingˣ := fun _ => Units.map A.quotient.toMonoidHom 1
    have hi : Function.Injective (fun i => (a i : A.TestRing)^2) :=
      fun i j _ => Subsingleton.elim i j
    have hcnt := TestImage.count A.red.range (A.upper H) (A.lower H) a
      (fun _ => A.diagonal H 1) hi
    exact lt_of_lt_of_le (by nlinarith) hcnt
  rw [depth,if_neg h,pow_one] at hs
  obtain ⟨b,hb⟩ := A.extra_unit (by omega)
  let a (i : Fin 2) : A.Rˣ := if i = 0 then 1 else b
  let c (i : Fin 2) : A.TestRingˣ := Units.map A.quotient.toMonoidHom (a i)
  have he : (c 1 : A.TestRing)^2 ≠ (c 0 : A.TestRing)^2 := by
    change (A.quotient (b : A.R))^2 ≠ (A.quotient 1)^2
    rw [map_one,one_pow,← map_pow]
    intro he
    have hn := A.quotient_ne hd (x := (b : A.R)^2-1) (by rw [hb,depth,if_neg h]; decide)
    exact hn (by rw [map_sub,map_one,he,sub_self])
  have hi : Function.Injective (fun i => (c i : A.TestRing)^2) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact fun _ => rfl
    · exact fun hij => (he hij.symm).elim
    · exact fun hij => (he hij).elim
    · exact fun _ => rfl
  have hcnt := TestImage.count A.red.range (A.upper H) (A.lower H) c
    (fun i => A.diagonal H (a i)) hi
  exact lt_of_lt_of_le (by nlinarith) hcnt

/-- An element which is neither zero nor annihilated by p²−1 in the
    test ring. At depth three use a uniformizer, even over two. -/
theorem witness (hd : A.depth ≤ A.V.e) :
    ∃ p : A.TestRing, p*(p^2-1) ≠ 0 := by
  have he : ∃ t, A.V.v (t*(t^2-1)) < A.depth := by
    by_cases h : A.V.q ≤ 5
    · rw [depth,if_pos h] at hd ⊢
      obtain ⟨π,hπ⟩ := A.uniform
      have hh := A.V.sub (π^2) (π^2-1)
      rw [sub_sub_cancel,(A.V.isUnit_iff_zero 1).mp isUnit_one] at hh
      have hp : A.V.v (π^2) = 2 := by rw [pow_two,A.V.mul,hπ]; omega
      refine ⟨π,?_⟩
      rw [A.V.mul]; omega
    obtain ⟨a,ha⟩ := A.extra_unit (by omega)
    refine ⟨a,?_⟩
    rw [A.V.mul,ha,(A.V.isUnit_iff_zero _).mp a.isUnit,depth,if_neg h]
    omega
  obtain ⟨t,ht⟩ := he
  refine ⟨A.quotient t,?_⟩
  simpa only [map_mul,map_sub,map_pow,map_one] using A.quotient_ne hd ht

theorem noncommuting (H : A.Present) (hd : A.depth ≤ A.V.e) :
    ∃ a b c : G,
      bracket (A.red a) (A.red b) * bracket (A.red a) (A.red c) ≠
      bracket (A.red a) (A.red c) * bracket (A.red a) (A.red b) := by
  obtain ⟨p,hp⟩ := A.witness hd
  obtain ⟨a,ha⟩ := A.upper H 1
  obtain ⟨b,hb⟩ := A.lower H 1
  obtain ⟨c,hc⟩ := A.lower H p
  exact ⟨a,b,c,by rw [ha,hb,hc]; exact obstruction p hp⟩

end
end TriangularFiniteness.ProductAction.Truncated
