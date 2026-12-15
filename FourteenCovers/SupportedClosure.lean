import FourteenCovers.CommonClosure

/-! The common closure stated directly for marked actions over
arbitrary ideals of the trace order supported at p. -/
namespace FourteenCovers.Coset
open CyclotomicSquare CyclotomicSquare.Arithmetic
open scoped Classical
noncomputable section

variable {p m : ℕ} [Fact p.Prime] (hp : 5 < p)
    (π : Letters →* Equiv.Perm (Fin m)) (x : Fin m)
    (L : Lifts p) {I : Ideal (RealOrder p)}
    (support : (p : RealOrder p) ∈ I.radical) (ok : respects L π I)
    (trans : ∀ y, ∃ g, π g x = y) (h : sphere π) (moves : π t ^ 5 ≠ 1)
include hp support ok trans h moves

theorem exact_kernel : π.ker = (Arithmetic.action p).ker := by
  obtain ⟨n,hn,φ,hφ,hH⟩ := supported_iff x hp π L support ok trans
  letI := finite_group hp hn
  let H := stab φ x
  have hg : genus (projTriple hp hn) H = 0 := (arithmetic_iff hp hn H).mpr (hH.mp h)
  have nonres : ¬ (F hp hn).P 1 ≤ H := by
    intro inc
    apply moves
    apply Equiv.ext
    intro y
    obtain ⟨a,rfl⟩ := trans y
    have e := (rotation_normal hp hn).conj_mem _ (projOrders hp hn).2.2 (marked hp hn a)⁻¹
    have he : φ _ x = x := inc e
    rw [inv_inv,map_mul,map_mul,map_inv,map_pow,hφ,hφ,
      Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.Perm.inv_eq_iff_eq] at he
    exact he
  have le : φ.ker ≤ H.normalCore :=
    Subgroup.normal_le_normalCore.mpr (by
      intro g hg
      change φ g x = x
      rw [MonoidHom.mem_ker.mp hg]
      rfl)
  rw [common_kernel hp hn H hg nonres,← squareMap_ker] at le
  apply le_antisymm
  · intro g h₁
    have hc : marked hp hn g ∈ φ.ker := by rw [MonoidHom.mem_ker,hφ]; exact h₁
    exact le hc
  · obtain ⟨ψ,hψ,_⟩ := universal x hp π L support ok trans h
    intro g hg'
    rw [MonoidHom.mem_ker,← hψ,MonoidHom.mem_ker.mp hg',map_one]

/-- Every sphere on which the fifth turn moves a letter has the
same faithful marked group, including the split-prime case. -/
theorem supported_closure :
    ∃ e : π.range ≃* Voltage.monodromy p, ∀ g, e (π.rangeRestrict g) = Arithmetic.action p g := by
  let a := QuotientGroup.quotientKerEquivRange π
  let b := QuotientGroup.quotientMulEquivOfEq (exact_kernel hp π x L support ok trans h moves)
  let c := QuotientGroup.quotientKerEquivOfSurjective (Arithmetic.action p) (action_onto p)
  refine ⟨a.symm.trans (b.trans c),?_⟩
  intro g
  have he : a.symm (π.rangeRestrict g) = QuotientGroup.mk' _ g := a.symm_apply_eq.mpr rfl
  rw [MulEquiv.trans_apply,he]
  rfl

theorem supported_order : Nat.card π.range = 60 * p^6 ∧ orderOf (π t) = 5*p := by
  obtain ⟨e,he⟩ := supported_closure hp π x L support ok trans h moves
  constructor
  · rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,Voltage.monodromy_order hp]
  · have eq : (Arithmetic.action p t).val = Voltage.T p := by
      change (Arithmetic.action p (letters [false])).val = _
      rw [action_word]
      simp [FlagTable.perm]
    change orderOf (π.range.subtype (π.rangeRestrict t)) = _
    rw [orderOf_injective _ π.range.subtype_injective,
      ← orderOf_injective e.toMonoidHom e.injective (π.rangeRestrict t)]
    change orderOf (e (π.rangeRestrict t)) = _
    rw [he,← orderOf_injective _ (Voltage.monodromy p).subtype_injective]
    change orderOf (Arithmetic.action p t).val = _
    rw [eq]
    exact (Voltage.orders hp).2.2

end
end FourteenCovers.Coset
