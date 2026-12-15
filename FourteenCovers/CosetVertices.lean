import FourteenCovers.CosetIntermediate

/-! Identify the points of the fifth branch fibre with orbits of signed
vertices. With left cosets, the letter g corresponds to the vertex
obtained by applying the inverse residual rotation of g. -/

namespace FourteenCovers.Coset.Layer
open Square MulAction
noncomputable section

variable {G : Type} [Group G] [Finite G] {A D K U B : Type*} [Group A] [Group D] [Field K]
  [AddCommGroup U] [Module K U] [CommRing B] [Algebra K B]
  {q : RotationImage A D} {ρ : D →* Module.End K U} {H S : Subgroup G}
  {ax : AllLevels.Axes K B} {π : Lifting.V B →ₗ[K] U}
  (M : Layer q ρ H S) (s : SignedAction q ρ ax π) (t : Fin 3 → G) (v : EndPoint)

def vertex (g : G) := s.turn (M.α g)⁻¹ v

omit [Finite G] in
theorem vertex_onto : Function.Surjective (M.vertex s v) := by
  intro w
  obtain ⟨a,ha⟩ := s.transitive v w
  obtain ⟨g,hg⟩ := M.onto a⁻¹
  exact ⟨g,by rw [vertex,hg,inv_inv,ha]⟩

def bpoint (g : G) := point (action M.V) t 2 (coset M.V g)

theorem bpoint_eq (g h : G) :
    M.bpoint t g = M.bpoint t h ↔ ∃ k : ℤ, g⁻¹ * (t 2 ^ k * h) ∈ M.V := by
  rw [bpoint,bpoint,point_eq]
  apply exists_congr
  intro k
  change perm M.V (t 2^k) (coset M.V h) = _ ↔ _
  rw [perm_coset, eq_comm, coset_eq]

variable {M s t v}

structure Pole (M : Layer q ρ H S) (s : SignedAction q ρ ax π) (t : Fin 3 → G)
    (v : EndPoint) : Prop where
  ord : orderOf (M.α (t 2)) = 5
  fixes : s.turn (M.α (t 2)) v = v

namespace Pole
variable (Z : M.Pole s t v)
include Z

omit [Finite G] in
theorem stab (a : A) : s.turn a v = v ↔ ∃ k : ℤ, M.α (t 2) ^ k = a := by
  letI : MulAction A EndPoint := MulAction.compHom EndPoint s.turn
  have he : orbit A v = Set.univ := Set.eq_univ_of_forall (fun w => s.transitive v w)
  have hc := (Nat.card_congr (orbitProdStabilizerEquivGroup A v)).trans q.size
  rw [Nat.card_prod, he, Nat.card_congr (Equiv.Set.univ EndPoint), Nat.card_eq_fintype_card
    (α := EndPoint), show Fintype.card EndPoint = 12 by decide] at hc
  have hh : Nat.card (MulAction.stabilizer A v) = 5 := by omega
  haveI : Finite (MulAction.stabilizer A v) := Nat.finite_of_card_ne_zero (by omega)
  have hz : Subgroup.zpowers (M.α (t 2)) = MulAction.stabilizer A v :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr Z.fixes)
      (by rw [Nat.card_zpowers,Z.ord,hh])
  change a ∈ MulAction.stabilizer A v ↔ _
  rw [← hz, Subgroup.mem_zpowers_iff]

theorem orbit_eq (g h : G) :
    M.bpoint t g = M.bpoint t h ↔
      ∃ j : q.J, q.π j = 1 ∧ s.turn j.val (M.vertex s v h) = M.vertex s v g := by
  rw [M.bpoint_eq]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨j,hj,e⟩ := (M.mem_V _).mp hk
    have hz := (Z.stab _).mpr ⟨k,rfl⟩
    refine ⟨j,hj,?_⟩
    rw [vertex,vertex,e,map_mul M.α,map_mul M.α,map_inv M.α,map_zpow M.α,← Equiv.Perm.mul_apply,← map_mul,
      mul_assoc, mul_assoc, mul_inv_cancel, mul_one, map_mul, Equiv.Perm.mul_apply,hz]
  · rintro ⟨j,hj,e⟩
    have he : s.turn (M.α g * (j.val * (M.α h)⁻¹)) v = v := by
      rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
      change s.turn (M.α g) (s.turn j.val (M.vertex s v h)) = _
      rw [e,vertex,← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one]
      rfl
    obtain ⟨k,hk⟩ := (Z.stab _).mp he
    refine ⟨k,(M.mem_V _).mpr ⟨j,hj,?_⟩⟩
    rw [map_mul,map_inv,map_mul,map_zpow,hk]
    group

end Pole

def Represents (M : Layer q ρ H S) (s : SignedAction q ρ ax π) (v : EndPoint)
    (b : s.Orbits) (g : G) : Prop :=
  ∃ w, M.vertex s v g = w.val ∧ s.orbit w = b

omit [Finite G] in
theorem represents (M : Layer q ρ H S) (s : SignedAction q ρ ax π) (v : EndPoint)
    (b : s.Orbits) : ∃ g, M.Represents s v b g := by
  obtain ⟨w,rfl⟩ := s.onto b
  obtain ⟨g,hg⟩ := M.vertex_onto s v w.val
  exact ⟨g,w,hg,rfl⟩

namespace Pole
variable (Z : M.Pole s t v)
include Z

theorem same {g h : G} {a b : s.Orbits}
    (hg : M.Represents s v a g) (hh : M.Represents s v b h) :
    M.bpoint t g = M.bpoint t h ↔ a = b := by
  obtain ⟨x,hx,rfl⟩ := hg
  obtain ⟨y,hy,rfl⟩ := hh
  rw [Z.orbit_eq,hx,hy,eq_comm (a := s.orbit _),SignedAction.orbit,SignedAction.orbit,
    Quotient.eq]
  exact ⟨fun ⟨j,hj,e⟩ => ⟨j,hj,Subtype.ext e⟩,
    fun ⟨j,hj,e⟩ => ⟨j,hj,congrArg Subtype.val e⟩⟩

def mark : s.Orbits ↪ Points (action M.V) t where
  toFun b := M.bpoint t (M.represents s v b).choose
  inj' := fun a b => (Z.same (M.represents s v a).choose_spec
    (M.represents s v b).choose_spec).mp

theorem marked {a : s.Orbits} {g : G} (hg : M.Represents s v a g) :
    Z.mark a = M.bpoint t g :=
  (Z.same (M.represents s v a).choose_spec hg).mpr rfl

theorem action (d : D) (b : s.Orbits) :
    letI := M.base.onPoints t
    Z.mark (d • b) = d • Z.mark b := by
  letI := M.base.onPoints t
  obtain ⟨h,rfl⟩ := M.onto_δ d
  obtain ⟨g,hg⟩ := M.represents s v b
  rw [Z.marked hg]
  change _ = point (Coset.action M.V) t 2 (M.base.move (M.δ h) (coset M.V g))
  rw [M.base.move_coset]
  apply Z.marked
  obtain ⟨w,hw,rfl⟩ := hg
  refine ⟨s.act (M.j h) w,?_,s.orbit_act (M.j h) w⟩
  change M.vertex s v _ = s.turn (M.α h.val) w.val
  rw [← hw,vertex,vertex,map_mul M.α,map_inv M.α,mul_inv_rev,inv_inv,
    map_mul,Equiv.Perm.mul_apply]

end Pole
end
end FourteenCovers.Coset.Layer
