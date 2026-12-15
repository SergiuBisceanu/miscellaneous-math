import FourteenCovers.CosetPoints

/-!
## The two fixed points of a rotation

A symmetry commuting with a transitive permutation group acts freely
on letters. Its cyclic quotient is again a transitive triple. When the
original triple has genus zero and the symmetry has prime order, the
incidence formula forces exactly two fixed points on the three marked
fibres. This argument uses no classification of automorphisms of a line.
-/

namespace FourteenCovers.Coset
open TriangularFiniteness.ProductAction MulAction Square
noncomputable section

variable {G : Type} [Group G] {A B : Action G} {t : Fin 3 → G}
  {D : Type*} [Group D]

/-- A faithful symmetry on letters commuting with the triple, together
with its induced action on the cycles. -/
structure Symmetry (D : Type*) [Group D] (A : Action G) (t : Fin 3 → G)
    [MulAction D (Points A t)] where
  move : D →* Equiv.Perm (Fin A.n)
  faithful : Function.Injective move
  comm : ∀ d g x, move d (A.act g x) = A.act g (move d x)
  compatible : ∀ d i x, d • point A t i x = point A t i (move d x)

namespace Symmetry

variable [MulAction D (Points A t)] (P : Symmetry D A t)

theorem free (x : Fin A.n) : Function.Injective (fun d => P.move d x) := by
  intro d e h
  change P.move d x = P.move e x at h
  apply P.faithful
  ext y
  obtain ⟨g,rfl⟩ := A.trans x y
  rw [P.comm,P.comm,h]

include P in
/-- Descend the given action to the orbits of a subgroup of symmetries. -/
theorem quotient (J : Subgroup D) : ∃ B : Action G, Nonempty (Deck J A B t) := by
  classical
  let f := P.move.comp J.subtype
  letI : MulAction J (Fin A.n) := MulAction.compHom (Fin A.n) f
  let S := orbitRel J (Fin A.n)
  letI := Fintype.ofFinite (Quotient S)
  let n := Fintype.card (Quotient S)
  let e : Quotient S ≃ Fin n := Fintype.equivFin _
  let π := fun x => e (Quotient.mk S x)
  have ho : Function.Surjective π := e.surjective.comp Quotient.mk_surjective
  have he (x y) : π x = π y ↔ ∃ d : J, f d y = x :=
    e.injective.eq_iff.trans (Quotient.eq.trans (orbitRel_apply.trans mem_orbit_iff))
  let a (g : G) (z : Fin n) : Fin n := Quotient.lift (fun x => π (A.act g x)) (by
    intro x y h
    obtain ⟨d,rfl⟩ := (he x y).mp (congrArg e (Quotient.sound h))
    exact (he _ _).mpr ⟨d, P.comm _ _ _⟩) (e.symm z)
  have act (g x) : a g (π x) = π (A.act g x) := by
    unfold a
    rw [show e.symm (π x) = Quotient.mk S x from e.symm_apply_apply _]
    rfl
  have hone (x) : a 1 x = x := by
    obtain ⟨y,rfl⟩ := ho x
    simp [act]
  have hmul (g h x) : a (g*h) x = a g (a h x) := by
    obtain ⟨y,rfl⟩ := ho x
    simp [act]
  let b : G →* Equiv.Perm (Fin n) :=
    { toFun g := ⟨a g, a g⁻¹, fun x => by rw [← hmul,inv_mul_cancel,hone],
        fun x => by rw [← hmul,mul_inv_cancel,hone]⟩
      map_one' := Equiv.ext hone
      map_mul' g h := Equiv.ext (hmul g h) }
  have tr (x y : Fin n) : ∃ g, b g x = y := by
    obtain ⟨u,rfl⟩ := ho x
    obtain ⟨v,rfl⟩ := ho y
    obtain ⟨g,rfl⟩ := A.trans u v
    exact ⟨g,act _ _⟩
  let B : Action G := ⟨n,b,(π ⟨0,A.pos⟩).pos,tr⟩
  exact ⟨B, ⟨{
    map := π
    act := fun g x => (act g x).symm
    move := f
    compatible := fun d i x => P.compatible d.val i x
    free := fun x _ _ h => Subtype.ext (P.free x h)
    fibres := he
  }⟩⟩

end Symmetry

namespace Deck
variable [MulAction D (Points A t)] (P : Deck D A B t) [Finite D]

omit [Finite D] in
private theorem common_fixed (hp : Nat.Prime (Nat.card D)) (d : D) (hd : d ≠ 1)
    (e : D) (he : e ≠ 1) : fixedBy (Points A t) e = fixedBy (Points A t) d := by
  haveI : Fact (Nat.Prime (Nat.card D)) := ⟨hp⟩
  have one (u : D) (hu : u ≠ 1) (v : D) (x : Points A t) (h : u • x = x) : v • x = x := by
    have hh := (MulAction.stabilizer D x).eq_bot_or_eq_top_of_prime_card
    have ht := hh.resolve_left (fun h₀ => hu (Subgroup.mem_bot.mp
      (h₀ ▸ (mem_stabilizer_iff.mpr h : u ∈ MulAction.stabilizer D x))))
    exact mem_stabilizer_iff.mp (by rw [ht]; exact Subgroup.mem_top _)
  exact Set.ext fun x => ⟨one e he d x,one d hd e x⟩

include P in
theorem two_fixed (hp : Nat.Prime (Nat.card D)) (d : D) (hd : d ≠ 1)
    (prod : t 0 * t 1 * t 2 = 1) (gen : Subgroup.closure (Set.range t) = ⊤)
    (sphere : TheoremB.genus A t = 0) : Nat.card (fixedBy (Points A t) d) = 2 := by
  classical
  have hh := P.hurwitz prod gen
  rw [sphere,Nat.cast_zero] at hh
  have hz : TheoremB.genus B t = 0 := by
    by_contra hn
    have : 0 ≤ (Nat.card D : ℤ) * (2 * (TheoremB.genus B t : ℤ) - 2) :=
      mul_nonneg (by omega) (by omega)
    omega
  rw [hz,Nat.cast_zero] at hh
  letI := Fintype.ofFinite D
  have hc : Nat.card (RotationPairs D (Points A t)) =
      (Nat.card D - 1) * Nat.card (fixedBy (Points A t) d) := by
    rw [Nat.card_sigma]
    have he (e : {e : D // e ≠ 1}) :
        Nat.card (fixedBy (Points A t) e.val) = Nat.card (fixedBy (Points A t) d) := by
      rw [common_fixed hp d hd e.val e.property]
    rw [Finset.sum_const_nat (fun e _ => he e), Finset.card_univ,
      Fintype.card_subtype_compl (· = (1 : D)), Fintype.card_subtype_eq, Nat.card_eq_fintype_card (α := D)]
  have h₂ := hp.two_le
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < Nat.card D - 1)
  rw [← hc]
  omega

end Deck

namespace Symmetry

variable [MulAction D (Points A t)] (P : Symmetry D A t)

include P in
theorem poles (prod : t 0 * t 1 * t 2 = 1) (gen : Subgroup.closure (Set.range t) = ⊤)
    (sphere : TheoremB.genus A t = 0) (d : D) (hp : Nat.Prime (orderOf d)) :
    Nat.card (fixedBy (Points A t) d) = 2 := by
  let J := Subgroup.zpowers d
  have hc : Nat.Prime (Nat.card J) := by rw [Nat.card_zpowers]; exact hp
  haveI : Finite J := Nat.finite_of_card_ne_zero hc.ne_zero
  have hd : (⟨d,Subgroup.mem_zpowers d⟩ : J) ≠ 1 := by
    intro h
    have he : d = 1 := congrArg Subtype.val h
    exact hp.ne_one (by rw [he,orderOf_one])
  obtain ⟨B,⟨R⟩⟩ := P.quotient J
  exact R.two_fixed hc _ hd prod gen sphere

end Symmetry
end
end FourteenCovers.Coset
