import TriangularFiniteness.RetainedSection

/-! The proper stabilizer case of §8. The subgroup classification
    and intersection estimates refer to arbitrary residue subgroups,
    independently of the original permutation representation. -/
namespace TriangularFiniteness.Reduction
noncomputable section
open scoped Classical
open Subgroup Moving Retained Finset

variable {Q G : Type} [Group Q] [Group G] {q n : ℕ}

theorem Core.excludes (R : Core Q) (B : Subgroup Q) (y : Q) (hb : B ≤ R.S)
    (proper : ¬R.S ≤ B) (norm : y ∈ B.normalizer) :
    ¬ R.S ≤ B ⊔ zpowers y := by
  intro le
  have hn : (B.subgroupOf R.S).Normal :=
    (normal_subgroupOf_iff_le_normalizer hb).mpr
      (le.trans (sup_le le_normalizer (zpowers_le.mpr norm)))
  haveI := R.simple
  rcases hn.eq_bot_or_eq_top with h|h
  · have eq : B = ⊥ := by
      apply bot_unique
      intro b h'
      have e : (⟨b,hb h'⟩ : R.S) ∈ B.subgroupOf R.S := h'
      rw [h,mem_bot] at e
      exact mem_bot.mpr (congrArg Subtype.val e)
    rw [eq,bot_sup_eq] at le
    obtain ⟨x,hx⟩ := exists_ne (1 : R.S)
    obtain ⟨s,hs,hh⟩ := R.moves x.val (fun e => hx (Subtype.ext e))
    obtain ⟨a,ha⟩ := mem_zpowers_iff.mp (le x.property)
    obtain ⟨b,hb⟩ := mem_zpowers_iff.mp (le hs)
    rw [← ha,← hb] at hh
    exact hh ((Commute.refl y).zpow_zpow a b).eq
  apply proper
  intro b h'
  exact (show (⟨b,h'⟩ : R.S) ∈ B.subgroupOf R.S from h.symm ▸ mem_top _)

namespace Proper
variable (π : G →* Equiv.Perm (Fin n)) (D : Subgroup G) (ρ : G →* Q) (x : Fin n)

/-- The projected stabilizer. -/
def image := (Section.fixers π D x).map (ρ.comp D.subtype)

theorem mem (s : Q) :
    s ∈ image π D ρ x ↔ ∃ d ∈ D, π d x = x ∧ ρ d = s := by
  constructor
  · rintro ⟨d,h,e⟩
    exact ⟨d.val,d.property,h,e⟩
  rintro ⟨d,hd,h,e⟩
  exact ⟨⟨d,hd⟩,h,e⟩

theorem le : image π D ρ x ≤ D.map ρ := by
  intro s hs
  obtain ⟨d,hd,_,e⟩ := (mem _ _ _ _ _).mp hs
  exact ⟨d,hd,e⟩

theorem normalizes (hn : D.Normal) (t : G) (ht : π t x = x) :
    ρ t ∈ (image π D ρ x).normalizer := by
  have h (u : G) (hu : π u x = x) (s : Q) (hs : s ∈ image π D ρ x) :
      ρ u * s * (ρ u)⁻¹ ∈ image π D ρ x := by
    obtain ⟨d,hd,e,rfl⟩ := (mem _ _ _ _ _).mp hs
    apply (mem _ _ _ _ _).mpr
    refine ⟨u*d*u⁻¹,hn.conj_mem _ hd _,?_,by rw [map_mul,map_mul,map_inv]⟩
    have hi : (π u)⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.mpr hu.symm
    simp [hu,e,hi]
  apply mem_normalizer_iff.mpr
  intro s
  refine ⟨h _ ht s,fun hs => ?_⟩
  have hi : π t⁻¹ x = x := by rw [map_inv,Equiv.Perm.inv_eq_iff_eq]; exact ht.symm
  simpa [mul_assoc] using h _ hi _ hs

/-- Count a residue conjugacy class inside a subgroup. -/
abbrev intersection (H : Subgroup Q) (y : Q) :=
  {z : Q // z ∈ H ∧ ∃ g : Q, g*y*g⁻¹ = z}

theorem hit_bound [Fintype Q] (t : G) :
    (hits π D ρ t x).card ≤
    Nat.card (intersection (image π D ρ x ⊔ zpowers (ρ t)) (ρ t)) := by
  let f (z : ↥(hits π D ρ t x)) :
      intersection (image π D ρ x ⊔ zpowers (ρ t)) (ρ t) :=
    ⟨z.val.val,by
      obtain ⟨d,hd,e⟩ := (mem_filter.mp z.property).2
      rw [← e]
      exact Subgroup.mul_mem _ (mem_sup_left ((mem _ _ _ _ _).mpr
        ⟨d,d.property,hd,rfl⟩)) (mem_sup_right (mem_zpowers _)),
      by obtain ⟨d,e⟩ := z.val.property; exact ⟨ρ d,e⟩⟩
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective f
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : intersection
      (image π D ρ x ⊔ zpowers (ρ t)) (ρ t) => z.val) h)))

end Proper

namespace Proper
variable (L : ProjectiveLine Q q) (S : Subgroup Q)

/-- The three-point property and the order bound force transitivity.
    Otherwise the images of two points lie in disjoint sets. -/
theorem trans [Finite Q] (hq : 49 ≤ q)
    (size : q * (q-1) * (q+1) ≤ 2 * Nat.card S) (x y : Fin (q+1)) :
    ∃ s ∈ S, L.act s x = y := by
  by_contra hn
  have hxy : x ≠ y := by rintro rfl; exact hn ⟨1,S.one_mem,by simp⟩
  have hz : ∃ z : Fin (q+1), x ≠ z ∧ y ≠ z := by
    let a : Fin (q+1) := ⟨0,by omega⟩
    let b : Fin (q+1) := ⟨1,by omega⟩
    let c : Fin (q+1) := ⟨2,by omega⟩
    have hab : a ≠ b := by simp [a,b]
    have hac : a ≠ c := by simp [a,c]
    have hbc : b ≠ c := by simp [b,c]
    by_contra! h
    by_cases ha : x = a
    · exact hbc ((h b (ha ▸ hab)).symm.trans (h c (ha ▸ hac)))
    by_cases hb : x = b
    · exact hac ((h a ha).symm.trans (h c (hb ▸ hbc)))
    exact hab ((h a ha).symm.trans (h b hb))
  obtain ⟨z,hxz,hyz⟩ := hz
  let U := univ.filter fun p => ∃ s ∈ S, L.act s x = p
  have hx (g : S) : L.act g x ∈ U := mem_filter.mpr ⟨mem_univ _,g,g.property,rfl⟩
  have hy (g : S) : L.act g y ∈ univ \ U := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    obtain ⟨s,hs,e⟩ := (mem_filter.mp h).2
    exact hn ⟨g.val⁻¹*s,S.mul_mem (S.inv_mem g.property) hs,
      by rw [map_mul,map_inv,Equiv.Perm.mul_apply,e,Equiv.Perm.inv_apply_self]⟩
  let f (g : S) : ↥U × ↥(univ \ U) × Fin (q+1) :=
    (⟨_,hx g⟩,⟨_,hy g⟩,L.act g z)
  have hi : Function.Injective f := by
    intro g h e
    have eq (a : Fin (q+1)) (e' : L.act g a = L.act h a) :
        L.act (h.val⁻¹*g.val) a = a := by
      rw [map_mul,map_inv,Equiv.Perm.mul_apply,e',Equiv.Perm.inv_apply_self]
    apply Subtype.ext
    apply Eq.symm
    apply inv_mul_eq_one.mp
    apply L.sharp _ x y z hxy hxz hyz
    · exact eq _ (congrArg (fun b => b.1.val) e)
    · exact eq _ (congrArg (fun b => b.2.1.val) e)
    exact eq _ (congrArg (fun b => b.2.2) e)
  have h := Nat.card_le_card_of_injective f hi
  simp only [Fintype.card_prod,Nat.card_eq_fintype_card,Fintype.card_coe,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at h
  have hu : U.card ≤ q+1 := by simpa using card_le_univ U
  rw [← mul_assoc] at h
  have he := Nat.le_of_mul_le_mul_right (by
    rw [mul_assoc 2]
    exact size.trans (Nat.mul_le_mul_left 2 h) :
      q*(q-1)*(q+1) ≤ 2*(U.card*(q+1-U.card))*(q+1)) (Nat.succ_pos q)
  have h₀ : q-1+1 = q := by omega
  have h₁ : U.card + (q+1-U.card) = q+1 := by omega
  generalize q+1-U.card = m at he h₁
  have h₂ : 4*U.card*m ≤ (q+1)^2 := by
    conv_rhs => rw [← h₁]
    zify
    nlinarith [sq_nonneg ((U.card : ℤ) - m)]
  nlinarith [Nat.mul_le_mul_left q hq,congrArg (fun z => q*z) h₀]

end Proper

/-- The order and centralizer bounds, and the subgroup estimates of §8
    for arbitrary subgroups missing the simple subgroup. All counts
    concern the residue group alone. -/
structure Dickson (R : Core Q) (q : ℕ) : Prop where
  size : q*(q-1)*(q+1) ≤ 2 * Nat.card R.S
  centralizer : ∀ y : Q, y ≠ 1 → Nat.card {s : R.S // s.val * y = y * s.val} ≤ q+1
  subgroups : ∀ H : Subgroup Q, ¬ R.S ≤ H →
    (∃ (L : ProjectiveLine Q q) (z : Fin (q+1)), ∀ h ∈ H, L.act h z = z) ∨
    ∀ y ∈ H, y ≠ 1 → Intersection q (Nat.card (Proper.intersection H y))

theorem Dickson.stabilizer [Finite Q] (R : Core Q) (hq : 49 ≤ q) (data : Dickson R q)
    (π : G →* Equiv.Perm (Fin n)) (D : Subgroup G) (hn : D.Normal) (ρ : G →* Q)
    (image : D.map ρ = R.S) (x : Fin n) (t : G) (fixed : π t x = x) (ne : ρ t ≠ 1)
    (proper : ¬R.S ≤ Proper.image π D ρ x) : Stabilizer q π D t x := by
  let B := Proper.image π D ρ x
  let H := B ⊔ zpowers (ρ t)
  have he : ¬R.S ≤ H := R.excludes B (ρ t) ((Proper.le _ _ _ _).trans image.le)
    proper (Proper.normalizes π D ρ x hn t fixed)
  have hy : ρ t ∈ H := mem_sup_right (mem_zpowers _)
  rcases data.subgroups H he with ⟨L,z,hz⟩|hi
  · apply Stabilizer.point ρ L ne z (hz _ hy)
    · intro w
      obtain ⟨s,hs,eq⟩ := Proper.trans L _ hq data.size z w
      obtain ⟨d,hd,rfl⟩ := Subgroup.mem_map.mp (image.ge hs)
      exact ⟨⟨d,hd⟩,eq⟩
    intro d hd
    exact hz _ (mem_sup_left ((Proper.mem _ _ _ _ _).mpr ⟨_,d.property,hd,rfl⟩))
  letI := Fintype.ofFinite Q
  apply Stabilizer.proper ρ R.S image.ge
  · simpa only [Nat.card_eq_fintype_card] using data.size
  · simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using data.centralizer _ ne
  have cmp := Proper.hit_bound π D ρ x t
  cases hi _ hy ne with
  | torus h => exact .torus (cmp.trans h)
  | exceptional h => exact .exceptional (cmp.trans h)
  | subfield s hs h => exact .subfield s hs (cmp.trans h)

namespace Arithmetic
variable {J : Type} {C : Cover} (A : Arithmetic C G J)

/-- The two remaining moving-block inputs. The first is independent
    of point stabilizers, and the second uses the canonical quotient. -/
structure LocalData : Prop where
  proper : ∀ j, 49 ≤ A.q j → A.moves j → Dickson (A.core (A.block j)) (A.q j)
  linear : ∀ j, 49 ≤ A.q j → A.moves j →
    ∀ i a, 0 < a → a < C.s i → ∀ x, ∀ h : A.π (A.gen i ^ a) x = x,
      A.full (A.block j) x → A.acts (A.block j) x →
        Section.LinearSection (Section.T A.π (A.kernel (A.block j)) x (A.gen i ^ a) h)
          (A.q j)

theorem splitTests [Fintype J] (h : A.LocalData) : A.SplitTests := by
  intro j hj hm i a ha hb x hx
  refine ⟨h.linear j hj hm i a ha hb x hx,fun hp => ?_⟩
  letI := A.joint.finite
  letI : Finite (A.R (A.block j)) := Finite.of_surjective _ (A.onto (A.block j))
  apply Dickson.stabilizer _ hj (h.proper j hj hm) _ _ (A.normal_D _)
    (A.ρ (A.block j)) (A.projects _) _ _ hx
  · rw [map_pow]
    intro he
    have d := Nat.le_of_dvd ha (orderOf_dvd_iff_pow_eq_one.mpr he)
    change orderOf (A.residues.ρ (A.block j) (A.gen i)) ≤ a at d
    rw [A.residue] at d
    exact hb.not_ge d
  intro le
  exact hp (fun s hs => (Proper.mem _ _ _ _ _).mp (le hs))

end Arithmetic
end
end TriangularFiniteness.Reduction
