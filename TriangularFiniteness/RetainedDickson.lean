import TriangularFiniteness.RetainedProjective
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! The precise residue classification used for §7. The field in this
    description may be smaller than the original residue field. -/
namespace TriangularFiniteness.Reduction
noncomputable section
open scoped Classical
open ProductAction ProductAction.TestImage

/-- An abstract isomorphism to the icosahedral group, or an embedding
    over a field with at least four elements containing the special image. -/
inductive Classified (H : Type) [Group H] : ℕ → Prop
  | alternating (iso : H ≃* alternatingGroup (Fin 5)) : Classified H 4
  | projective {F : Type} [Field F] (size : 4 ≤ Nat.card F)
      (f : H →* Projective F) (inj : Function.Injective f) (full : (rep F).range ≤ f.range) :
      Classified H (Nat.card F)

structure Core (H : Type) [Group H] where
  S : Subgroup H
  simple : IsSimpleGroup S
  normal : S.Normal
  moves : ∀ x : H, x ≠ 1 → ∃ s ∈ S, x*s ≠ s*x
  involution : ∀ x : H, ∃ s ∈ S, s*x ≠ 1 ∧ (s*x)^2 = 1
  abelian : ∀ x y : H, bracket x y ∈ S

variable {q : ℕ} {H K G : Type} [Group H] [Group K] [Group G]

private theorem normal_of_bracket (S : Subgroup H) (h : ∀ x y : H, bracket x y ∈ S) :
    S.Normal := by
  constructor
  intro y hy x
  simpa only [bracket,inv_mul_cancel_right] using S.mul_mem (h x y) hy

theorem Classified.hasCore (h : Classified H q) : Nonempty (Core H) := by
  cases h with
  | alternating iso =>
    letI := iso.isSimpleGroup
    refine ⟨⟨⊤,Subgroup.topEquiv.isSimpleGroup,inferInstance,?_,?_,fun _ _ => Subgroup.mem_top _⟩⟩
    · intro x hx
      by_contra! comm
      have hc : iso x ∈ Subgroup.center (alternatingGroup (Fin 5)) := by
        apply Subgroup.mem_center_iff.mpr
        intro y
        obtain ⟨s,rfl⟩ := iso.surjective y
        rw [← map_mul,← map_mul,comm _ (Subgroup.mem_top _)]
      rw [alternatingGroup.center_eq_bot (by simp),Subgroup.mem_bot] at hc
      exact hx (iso.injective (hc.trans (map_one iso).symm))
    intro x
    have hc : 2 ∣ Nat.card (alternatingGroup (Fin 5)) := by
      rw [Nat.card_eq_fintype_card,card_alternatingGroup,Fintype.card_fin]
      decide
    obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' 2 hc
    obtain ⟨z,rfl⟩ := iso.surjective y
    obtain ⟨hs,hn⟩ := orderOf_eq_prime_iff.mp hy
    refine ⟨z*x⁻¹,Subgroup.mem_top _,?_⟩
    rw [inv_mul_cancel_right]
    exact ⟨fun e => hn (by rw [e,map_one]),iso.injective (by rw [map_pow,hs,map_one])⟩
  | @projective F _ size f inj full =>
    let S := (rep F).range.comap f
    have hs : IsSimpleGroup S := by
      rw [(S.equivMapOfInjective f inj).isSimpleGroup_congr]
      unfold S
      rw [Subgroup.map_comap_eq_self full]
      exact ProjectiveType.simple size
    have ab (x y : H) : bracket x y ∈ S := by
      rw [Subgroup.mem_comap]
      simpa only [bracket,map_mul,map_inv] using ProjectiveType.commutator (f x) (f y)
    refine ⟨⟨S,hs,normal_of_bracket S ab,?_,?_,ab⟩⟩
    · intro x hx
      by_contra! comm
      apply hx
      apply inj
      rw [map_one]
      apply ProjectiveType.centralizer
      intro y hy
      obtain ⟨s,rfl⟩ := full hy
      rw [← map_mul,← map_mul,comm s hy]
    intro x
    obtain ⟨s,hs,hn,h₂⟩ := ProjectiveType.involution (f x)
    obtain ⟨y,rfl⟩ := full hs
    refine ⟨y,hs,fun h => hn (by rw [← map_mul,h,map_one]),inj ?_⟩
    rw [map_pow,map_mul,h₂,map_one]

def Classified.core (h : Classified H q) : Core H := h.hasCore.some

namespace Core
variable (A : Core H)

private def singleton (f : G →* H) (hf : Function.Surjective f) :
    Residues G (fun _ : Unit => H) where
  ρ _ := f
  onto _ := hf
  S _ := A.S
  simple _ := A.simple
  normal _ := A.normal
  moves _ := A.moves
  involution _ := A.involution
  separate _ _ h := (h rfl).elim

include A in
/-- Distinct kernels are incomparable since every proper quotient is
    abelian, whereas every group in the list is nonabelian. -/
theorem separate (B : Core K) (f : G →* H) (hf : Function.Surjective f)
    (g : G →* K) (hg : Function.Surjective g) (hne : f.ker ≠ g.ker) :
    ∃ x, f x ≠ 1 ∧ g x = 1 := by
  by_contra! h
  have le : g.ker ≤ f.ker := by
    intro x hx
    by_contra hy
    exact h x hy hx
  have hv : (B.singleton g hg).visible f.ker () := by
    by_contra hn
    apply hne
    exact le_antisymm (fun x hx => by_contra fun hx' => hn ⟨x,hx,hx'⟩) le
  have proj : B.S ≤ f.ker.map g := (B.singleton g hg).projects f.ker inferInstance () hv
  haveI := A.simple
  obtain ⟨x,hx⟩ := exists_ne (1 : A.S)
  obtain ⟨y,_,hne'⟩ := A.moves x.val (fun e => hx (Subtype.ext e))
  obtain ⟨u,hu⟩ := hf x.val
  rw [← hu] at hne'
  obtain ⟨v,rfl⟩ := hf y
  obtain ⟨w,hw,he⟩ := Subgroup.mem_map.mp (proj (B.abelian (g u) (g v)))
  have hb : bracket u v * w⁻¹ ∈ g.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_eq_one]
    simp only [bracket,map_mul,map_inv]
  have ha := MonoidHom.mem_ker.mp (le hb)
  rw [map_mul,map_inv,MonoidHom.mem_ker.mp hw,inv_one,mul_one] at ha
  simp only [bracket,map_mul,map_inv,mul_inv_eq_iff_eq_mul,one_mul] at ha
  exact hne' ha

end Core
end
end TriangularFiniteness.Reduction
