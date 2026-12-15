import FourteenCovers.ArithmeticMonodromy
import FourteenCovers.SphereOrbits
import TriangularFiniteness.Spherical

/-!
## The projective residue group as the rotations of the icosahedron

Generate the graph of the two marked elements in the product with the
alternating group on five letters. The spherical coset enumeration gives
the upper bound sixty. Both projections are then isomorphisms.
-/

namespace FourteenCovers.Coset
open Square Congruence CyclotomicSquare.Arithmetic
noncomputable section

private def invol : Icosahedral :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide), neg_mul_neg, one_mul]⟩

private def third : Icosahedral :=
  ⟨Equiv.swap 1 2 * Equiv.swap 2 4, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide), neg_mul_neg, one_mul]⟩

private theorem invol_square : invol^2 = 1 := by
  apply Subtype.ext; ext i; fin_cases i <;> rfl
private theorem third_cube : third^3 = 1 := by
  apply Subtype.ext; ext i; fin_cases i <;> rfl
private theorem fifth : (invol*third)^5 = 1 := by
  apply Subtype.ext; ext i; fin_cases i <;> rfl

private theorem generates (H : Subgroup Icosahedral) (h : invol ∈ H) (k : third ∈ H) :
    H = ⊤ := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have two := orderOf_dvd_natCard (⟨invol,h⟩ : H)
  have three := orderOf_dvd_natCard (⟨third,k⟩ : H)
  have five := orderOf_dvd_natCard (⟨invol * third,H.mul_mem h k⟩ : H)
  have ha : invol ≠ 1 := fun e => by
    have := congrArg (fun x : Icosahedral => x.val 0) e
    exact absurd (show (1 : Fin 5) = 0 from this) (by decide)
  have hb : third ≠ 1 := fun e => by
    have := congrArg (fun x : Icosahedral => x.val 1) e
    exact absurd (show (2 : Fin 5) = 1 from this) (by decide)
  have hc : invol * third ≠ 1 := fun e => by
    have := congrArg (fun x : Icosahedral => x.val 0) e
    exact absurd (show (1 : Fin 5) = 0 from this) (by decide)
  rw [← Subgroup.orderOf_coe,orderOf_eq_prime invol_square ha] at two
  rw [← Subgroup.orderOf_coe,orderOf_eq_prime third_cube hb] at three
  rw [← Subgroup.orderOf_coe,orderOf_eq_prime fifth hc] at five
  have hz : 0 < Nat.card H := Nat.card_pos
  have hi := H.index_mul_card
  rw [nat_card_alternatingGroup,Nat.card_fin,
    show Nat.factorial 5 / 2 = 60 by decide] at hi
  have he : H.index ≤ 2 := by
    by_contra hf
    have := Nat.mul_le_mul (by omega : 3 ≤ H.index) (by omega : 30 ≤ Nat.card H)
    omega
  by_cases hh : H.index = 2
  · rcases (Subgroup.normal_of_index_eq_two hh).eq_bot_or_eq_top with h' | h'
    · rw [h'] at h
      exact (ha h).elim
    · exact h'
  · exact Subgroup.index_eq_one.mp (by
      have : H.index ≠ 0 := by intro hf; rw [hf, zero_mul] at hi; omega
      omega)

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
private theorem pair_gen (a b : G) :
    let S := Subgroup.closure ({a,b} : Set G)
    Subgroup.closure ({⟨a, Subgroup.subset_closure (by simp)⟩,
      ⟨b, Subgroup.subset_closure (by simp)⟩} : Set S) = ⊤ := by
  intro S
  apply top_unique
  intro x h
  clear h
  obtain ⟨x,hx⟩ := x
  induction hx using Subgroup.closure_induction with
  | mem g h =>
    apply Subgroup.subset_closure
    rcases (show g = a ∨ g = b from h) with rfl | rfl <;> simp
  | one => exact Subgroup.one_mem _
  | mul g h hg hh ih jh => exact Subgroup.mul_mem _ ih jh
  | inv g hg ih => exact Subgroup.inv_mem _ ih

def rotationIso (r t : G) (gen : Subgroup.closure {r,t} = ⊤)
    (hr : r^2 = 1) (ht : t^5 = 1) (hrt : (r*t)^3 = 1)
    (size : Nat.card G = 60) : G ≃* Icosahedral := by
  let a := (r,invol)
  let b := (r*t,third)
  let S := Subgroup.closure ({a,b} : Set (G × Icosahedral))
  let x : S := ⟨a, Subgroup.subset_closure (by simp)⟩
  let y : S := ⟨b, Subgroup.subset_closure (by simp)⟩
  have hs : Nat.card S ≤ 60 := by
    apply TriangularFiniteness.ProductAction.spherical x y (pair_gen _ _)
    refine ⟨Subtype.ext (Prod.ext hr invol_square), Subtype.ext (Prod.ext hrt third_cube),
      .inr (.inr (Subtype.ext (Prod.ext ?_ fifth)))⟩
    change (r * (r*t))^5 = 1
    rw [← mul_assoc, ← pow_two, hr, one_mul, ht]
  let f := (MonoidHom.fst G Icosahedral).comp S.subtype
  let g := (MonoidHom.snd G Icosahedral).comp S.subtype
  have hf : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← gen]
    apply (Subgroup.closure_le _).mpr
    rintro z (rfl | h)
    · exact ⟨x,rfl⟩
    · exact ⟨x⁻¹*y,by
        change r⁻¹ * (r*t) = _
        rw [inv_mul_cancel_left, Set.mem_singleton_iff.mp h]⟩
  have hg : Function.Surjective g :=
    MonoidHom.range_eq_top.mp (generates _ ⟨x,rfl⟩ ⟨y,rfl⟩)
  have hcard : Nat.card S = Nat.card G :=
    le_antisymm (hs.trans size.ge) (Nat.card_le_card_of_surjective _ hf)
  have hcard' : Nat.card S = Nat.card Icosahedral := by
    rw [hcard, size, nat_card_alternatingGroup, Nat.card_fin]
    decide
  exact (MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨hf,hcard⟩)).symm.trans (MulEquiv.ofBijective g
      ((Nat.bijective_iff_surjective_and_card _).mpr ⟨hg,hcard'⟩))

variable {p n : ℕ} [Fact p.Prime] (hp : 5 < p) (hn : 2 ≤ n)

theorem rotation_size : Nat.card (GroupAt hp hn ⧸ (F hp hn).P 1) = 60 := by
  have hc := (generators hp hn).quotient_card (pair hp hn).sign (generated hp hn)
    le_rfl (show 1 ≤ (data hp hn).e by exact le_trans (by decide : 1 ≤ 2) (data hp hn).length)
  simpa only [Nat.sub_self, mul_zero, pow_zero, mul_one] using hc

theorem rotation_normal : ((F hp hn).P 1).Normal :=
  normal (data hp hn) (pair hp hn).realization 1

def rotation :
    letI := rotation_normal hp hn
    (GroupAt hp hn ⧸ (F hp hn).P 1) ≃* Icosahedral := by
  letI := rotation_normal hp hn
  letI := finite_group hp hn
  let f := QuotientGroup.mk' ((F hp hn).P 1)
  let π := f.comp (marked hp hn)
  have gen := Residue.generated_map r t generate π
    ((QuotientGroup.mk'_surjective _).comp (pair hp hn).realization.onto)
  apply rotationIso (π r) (π t) gen _ _ _ (rotation_size hp hn)
  · rw [← map_pow]
    change f (marked hp hn (r^2)) = 1
    rw [show marked hp hn (r^2) = 1 from (pair hp hn).sign, map_one]
  · change f (marked hp hn t)^5 = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr
      ((generators hp hn).fifth_nonzero (pair hp hn).sign).1
  · rw [← map_mul]
    change f (marked hp hn (r*t))^3 = 1
    rw [← map_pow, show marked hp hn (r*t)^3 = 1 from (generators hp hn).cube, map_one]

theorem rotation_simple :
    letI := rotation_normal hp hn
    IsSimpleGroup (GroupAt hp hn ⧸ (F hp hn).P 1) := by
  letI := rotation_normal hp hn
  exact (rotation hp hn).isSimpleGroup

theorem rotation_period :
    letI := rotation_normal hp hn
    ∀ x : (GroupAt hp hn ⧸ (F hp hn).P 1),
      orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 5 := by
  letI := rotation_normal hp hn
  intro x
  rw [← (rotation hp hn).orderOf_eq x]
  exact rotation_orders _

end
end FourteenCovers.Coset
