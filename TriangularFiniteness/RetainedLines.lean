import TriangularFiniteness.RetainedPresentation
import TriangularFiniteness.MovingOrbits

/-! The period bound on each block uses the field of definition, not
    the size of the original residue field. For the icosahedral group
    the five-letter action has the same three-point property. -/
namespace TriangularFiniteness.Reduction
noncomputable section
open scoped Classical
open Moving Retained ProductAction Finset

variable {H G J : Type} [Group H] [Group G] {q : ℕ}

private theorem five_sharp (g : alternatingGroup (Fin 5)) (x y z : Fin 5)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : g.val x = x) (hy : g.val y = y) (hz : g.val z = z) : g = 1 := by
  let T : Finset (Fin 5) := {x,y,z}
  have ht : T.card = 3 := by simp [T,hxy,hxz,hyz]
  have h : g.val.support ⊆ univ \ T := by
    intro w hw
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rw [Equiv.Perm.mem_support] at hw
    simp only [T,mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl) <;> contradiction
  have hc := card_le_card h
  rw [card_sdiff_of_subset (subset_univ _),ht,card_univ,Fintype.card_fin] at hc
  have h₂ : g.val.support.card ≠ 2 := by
    intro e
    have hs := (Equiv.Perm.card_support_eq_two.mp e).sign_eq
    rw [Equiv.Perm.mem_alternatingGroup.mp g.property] at hs
    exact (by decide : (1 : ℤˣ) ≠ -1) hs
  have h₁ := Equiv.Perm.card_support_ne_one g.val
  exact Subtype.ext (Equiv.Perm.support_eq_empty_iff.mp
    (Finset.card_eq_zero.mp (by omega : g.val.support.card = 0)))

theorem Classified.line (h : Classified H q) : 2 ≤ q ∧ Nonempty (ProjectiveLine H q) := by
  cases h with
  | alternating iso =>
    refine ⟨by decide,⟨⟨(alternatingGroup (Fin 5)).subtype.comp iso.toMonoidHom,?_⟩⟩⟩
    intro g x y z hxy hxz hyz hx hy hz
    exact iso.injective ((five_sharp (iso g) x y z hxy hxz hyz hx hy hz).trans (map_one iso).symm)
  | @projective F _ size f inj _ =>
    letI : Finite F := Nat.finite_of_card_ne_zero (by omega)
    letI : Fintype F := Fintype.ofFinite _
    let e := Fintype.equivFinOfCardEq (α := Option F)
      (by rw [Fintype.card_option,Nat.card_eq_fintype_card] :
        Fintype.card (Option F) = Nat.card F + 1)
    let a := (Fractional.action F).comp f
    refine ⟨by omega,⟨⟨(Equiv.permCongrHom e).toMonoidHom.comp a,?_⟩⟩⟩
    intro g x y z hxy hxz hyz hx hy hz
    apply inj
    rw [map_one]
    apply Fractional.sharp _ (e.symm x) (e.symm y) (e.symm z)
      (e.symm.injective.ne hxy) (e.symm.injective.ne hxz) (e.symm.injective.ne hyz)
    · exact (e.apply_eq_iff_eq_symm_apply).mp hx
    · exact (e.apply_eq_iff_eq_symm_apply).mp hy
    · exact (e.apply_eq_iff_eq_symm_apply).mp hz

namespace Arithmetic
variable {C : Cover} (D : Arithmetic C G J)

theorem periods (j : J) (i : Fin 3) : C.s i ≤ D.q j + 1 := by
  obtain ⟨hq,⟨L⟩⟩ := (D.classified j).line
  rw [← D.retained j i]
  let g := (D.proj j).rangeRestrict (D.gen i)
  exact (orderOf_injective _ (D.proj j).range.subtype_injective g).le.trans (L.period hq g)

variable [Fintype J]

/-- Every residue killed by the action kernel has bounded field size.
    The second input consists of the stabilizer tests on a moving block. -/
theorem model
    (bounded : ∀ j, (∀ x ∈ D.π.ker, D.proj j x = 1) → D.q j ≤ max 48 q)
    (moving : 49 ≤ q → ∃ N : Subgroup G, N.Normal ∧
      ∀ t, (∀ j, D.proj j t ≠ 1) → ∀ x, D.π t x = x → Stabilizer q D.π N t x) :
    Model q C := by
  letI := D.joint.finite
  apply Blocks.model (P := D.presentation)
  constructor
  · intro i hi
    let j := D.place i
    obtain ⟨hr,hl⟩ := (D.classified j).line
    refine ⟨D.q j,hr,bounded j ?_,hl⟩
    intro x hx
    by_contra hn
    exact hi ⟨x,hx,fun e => hn (congrArg Subtype.val e)⟩
  intro hq
  obtain ⟨N,hn,hN⟩ := moving hq
  refine ⟨N,hn,fun t ht => hN t ?_⟩
  exact fun j => ((D.joint.P j).eq_one t).not.mpr (ht _)

end Arithmetic
end
end TriangularFiniteness.Reduction
