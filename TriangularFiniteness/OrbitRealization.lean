import TriangularFiniteness.SpecialOrbit

/-! Recover the local matrix estimate on actual fibres, after any
    preceding orbit quotients. -/
namespace TriangularFiniteness.ProductAction
noncomputable section
open scoped Classical
open Finset Local

variable {G : Type} [Group G]

/-- A special projective factor acting through its determinant-one matrices.
    T g is any invertible representative in the coordinate, with the induced
    conjugation on the determinant-one group. -/
structure Coordinate (G : Type) [Group G] where
  R : Type
  [ring : CommRing R]
  [finite : Fintype R]
  [nontrivial : Nontrivial R]
  V : Depth R
  size : Fintype.card R = V.q ^ V.e
  inc : SL R →* G
  T : G → Mat R
  unit : ∀ g, IsUnit (T g).det
  conj : G → (SL R ≃* SL R)
  transport : ∀ g s, inc (conj g s) * g = g * inc s
  twists : ∀ g s, (T g).mul s.val = (conj g s).val.mul (T g)

attribute [instance] Coordinate.ring Coordinate.finite Coordinate.nontrivial

namespace Coordinate

variable (C : Coordinate G)

def factor : Factor G (SL C.R) :=
  ⟨C.inc, fun g s => ⟨C.conj g s,C.transport g s⟩⟩

/-- An arithmetic input on the three orders. Use residue orders for q ≥ 7
    and orders at depth three for smaller q. On shallow small rings
    (2,3,7) works because the scalar depth is always at most two. -/
structure Orders (t : Fin 3 → G) where
  r : Fin 3 → ℕ
  lower : ∀ i, 2 ≤ r i
  hyp : (∑ i, 1 / (r i : ℝ)) < 1
  depth : ∀ i a, ¬ r i ∣ a →
    C.V.scalarDepth (C.T (t i ^ a)) = 0 ∨
      (C.V.q ≤ 5 ∧ C.V.scalarDepth (C.T (t i ^ a)) ≤ 2)

variable {C} {A B : Action G} (P : A.Step C.factor B)

def active (A : Action G) (C : Coordinate G) : Prop :=
  ∃ s, A.act (C.inc s) ≠ 1

include P in
theorem min_size (h : active A C) : C.V.q + 1 ≤ 2 * P.m := by
  obtain ⟨s,hs⟩ := h
  have move : ∃ x, A.act (C.inc s) x ≠ x := by
    by_contra! h
    exact hs (Equiv.ext h)
  obtain ⟨x,hx⟩ := move
  let y := P.π x
  letI := P.orbitAction y
  have hm : P.m = Fintype.card (P.fibre y) :=
    (P.card y).symm.trans (Fintype.card_coe _).symm
  rw [hm]
  apply SL.min_size C.V C.size
  exact ⟨s,⟨x,(P.mem _ _).mpr rfl⟩,fun h => hx (congrArg Subtype.val h)⟩

/-- Restrict an element fixing a point downstairs to the fibre above it. -/
def restrict (g : G) (y : Fin B.n) (hy : B.act g y = y) : Equiv.Perm (P.fibre y) where
  toFun x := ⟨A.act g x, (P.mem _ _).mpr (by
    rw [P.equivariant,(P.mem _ _).mp x.property,hy])⟩
  invFun x := ⟨(A.act g)⁻¹ x, (P.mem _ _).mpr (by
    rw [← map_inv,P.equivariant,(P.mem _ _).mp x.property,map_inv]
    exact (Equiv.symm_apply_eq _).mpr hy.symm)⟩
  left_inv x := Subtype.ext (by change (A.act g)⁻¹ (A.act g x) = x.val; simp)
  right_inv x := Subtype.ext (by change A.act g ((A.act g)⁻¹ x) = x.val; simp)

def orbit (g : G) (y : Fin B.n) (hy : B.act g y = y) (x : P.fibre y)
    (hx : A.act g x = x.val) :
    letI := P.orbitAction y
    Depth.Orbit (SL C.R) (P.fibre y) C.R := by
  letI := P.orbitAction y
  exact {
    o := x
    t := restrict P g y hy
    fixes := Subtype.ext hx
    φ := C.conj g
    compat := by
      intro i v
      apply Subtype.ext
      change A.act g (A.act (C.inc i) v) = A.act (C.inc (C.conj g i)) (A.act g v)
      rw [← Equiv.Perm.mul_apply, ← map_mul, ← C.transport, map_mul,Equiv.Perm.mul_apply]
    ρ := SL.val
    inj := SL.inj
    mul := fun _ _ => rfl
    adj := fun _ => rfl
    special := SL.det
    T := C.T g
    full := fun Z hz => ⟨⟨Z,hz⟩,rfl⟩
    twists := C.twists g }

private theorem in_letters {R I Y : Type} [CommRing R] [Group I] [MulAction I Y]
    [Fintype Y] (o : Depth.Orbit I Y R) (y : Y) : y ∈ o.letters ↔ o.t y = y := by
  simp [Depth.Orbit.letters]

theorem realized {t : Fin 3 → G} (D : C.Orders t)
    (i : Fin 3) (a : ℕ) (ha : ¬ D.r i ∣ a)
    (y : Fin B.n) (hy : y ∈ fixes (B.act (t i)) a)
    (hk : 0 < ((fixes (A.act (t i)) a).filter fun x => P.π x = y).card) :
    Realized C.V.q P.m ((fixes (A.act (t i)) a).filter fun x => P.π x = y).card := by
  have hby : B.act (t i ^ a) y = y := by rw [map_pow]; exact (mem_filter.mp hy).2
  obtain ⟨z,hz⟩ := card_pos.mp hk
  obtain ⟨hz',hp⟩ := mem_filter.mp hz
  have hx : A.act (t i ^ a) z = z := by rw [map_pow]; exact (mem_filter.mp hz').2
  letI := P.orbitAction y
  letI := P.pretransitive y
  let O := orbit P (t i ^ a) y hby ⟨z,(P.mem _ _).mpr hp⟩ hx
  refine Realized.orbit C.V O C.size (C.unit _) (D.depth i a ha) rfl
    ((P.card y).symm.trans (Fintype.card_coe _).symm) ?_
  symm
  apply card_bij (fun (v : P.fibre y) _ => v.val)
  · intro v hv
    have hh : A.act (t i ^ a) v = v.val := congrArg Subtype.val ((in_letters O v).mp hv)
    rw [map_pow] at hh
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hh⟩,(P.mem _ _).mp v.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro v hv
    obtain ⟨hh,hp'⟩ := mem_filter.mp hv
    refine ⟨⟨v,(P.mem _ _).mpr hp'⟩,(in_letters O _).mpr (Subtype.ext ?_),rfl⟩
    change A.act (t i ^ a) v = v
    rw [map_pow]
    exact (mem_filter.mp hh).2

end Coordinate
end
end TriangularFiniteness.ProductAction
