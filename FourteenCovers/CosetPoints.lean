import FourteenCovers.CosetTower
import FourteenCovers.SphereGeometry

/-!
## Branch fibres of intermediate permutation actions

A point over one of the three marked values is the cycle containing
a letter. For a regular projection the cycles below are exactly the
deck-group orbits of cycles above. Burnside's formula then counts the
total ramification as pairs of a point with a nonidentity stabilizer.
-/

namespace FourteenCovers.Coset
open TriangularFiniteness.ProductAction MulAction Square
noncomputable section

variable {G : Type} [Group G] {A B : Action G} {t : Fin 3 → G}

abbrev Points (A : Action G) (t : Fin 3 → G) := Σ i, Euler.Cycles A t i

def point (A : Action G) (t : Fin 3 → G) (i : Fin 3) (x : Fin A.n) : Points A t :=
  ⟨i, Euler.cycle A t i x⟩

theorem point_surj (y : Points A t) : ∃ i x, point A t i x = y := by
  obtain ⟨i,y⟩ := y
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective y
  exact ⟨i,x,rfl⟩

theorem point_eq (i : Fin 3) (x y : Fin A.n) :
    point A t i x = point A t i y ↔ ∃ k : ℤ, A.act (t i ^ k) y = x := by
  rw [point, point, Sigma.mk.inj_iff, and_iff_right rfl, heq_eq_eq,
    Euler.cycle, Euler.cycle, Quotient.eq, orbitRel_apply, mem_orbit_iff]
  constructor
  · rintro ⟨⟨d,h⟩,hd⟩
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp h
    exact ⟨k,by rw [map_zpow]; exact hd⟩
  · rintro ⟨k,h⟩
    rw [map_zpow] at h
    exact ⟨⟨_,Subgroup.mem_zpowers_iff.mpr ⟨k,rfl⟩⟩,h⟩

theorem point_count (A : Action G) (t : Fin 3 → G) :
    Nat.card (Points A t) = TheoremB.totalCycles (marked A t) :=
  Nat.card_sigma

theorem euler (A : Action G) (prod : t 0 * t 1 * t 2 = 1)
    (gen : Subgroup.closure (Set.range t) = ⊤) :
    2 * (TheoremB.genus A t : ℤ) - 2 = A.n - (Nat.card (Points A t) : ℤ) := by
  rw [point_count]
  have := TheoremB.genus_identity A t prod gen
  omega

namespace Projection
variable (P : Projection A B)

theorem onto : Function.Surjective P.map := by
  intro z
  let x : Fin A.n := ⟨0,A.pos⟩
  obtain ⟨g,rfl⟩ := B.trans (P.map x) z
  exact ⟨_,P.act g x⟩

def onPoints (t : Fin 3 → G) : Points A t → Points B t
  | ⟨i,q⟩ => Quotient.lift (fun x => point B t i (P.map x)) (by
      intro x y he
      have hh : point A t i x = point A t i y :=
        congrArg (Sigma.mk i (β := Euler.Cycles A t)) (Quotient.sound he)
      obtain ⟨k,rfl⟩ := (point_eq _ _ _).mp hh
      exact (point_eq i _ _).mpr ⟨k, (P.act _ _).symm⟩) q

theorem on_point (t : Fin 3 → G) (i : Fin 3) (x : Fin A.n) :
    P.onPoints t (point A t i x) = point B t i (P.map x) := rfl

theorem points_onto : Function.Surjective (P.onPoints t) := by
  intro z
  obtain ⟨i,x,rfl⟩ := point_surj z
  obtain ⟨y,rfl⟩ := P.onto x
  exact ⟨point A t i y,rfl⟩

end Projection

/-- A deck group acts regularly on each fibre of the projection of
letters. Compatibility identifies its permutation of the branch fibres.
The points already carry this action, for instance by translation. -/
structure Deck (D : Type*) [Group D] (A B : Action G) (t : Fin 3 → G)
    [MulAction D (Points A t)] extends Projection A B where
  move : D →* Equiv.Perm (Fin A.n)
  compatible : ∀ d i x, d • point A t i x = point A t i (move d x)
  free : ∀ x, Function.Injective (fun d => move d x)
  fibres : ∀ x y, map x = map y ↔ ∃ d, move d y = x

namespace Deck
variable {D : Type*} [Group D] [MulAction D (Points A t)] (P : Deck D A B t)

theorem card : Nat.card D = P.degree := by
  let x : Fin A.n := ⟨0,A.pos⟩
  let f : D → P.fibre (P.map x) := fun d =>
    ⟨P.move d x,(P.mem _ _).mpr ((P.fibres _ _).mpr ⟨d,rfl⟩)⟩
  have hi : Function.Injective f := fun _ _ h => P.free x (congrArg Subtype.val h)
  have ho : Function.Surjective f := by
    rintro ⟨y,hy⟩
    obtain ⟨d,hd⟩ := (P.fibres _ _).mp ((P.mem _ _).mp hy)
    exact ⟨d,Subtype.ext hd⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hi,ho⟩), Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

theorem points_exact (u v : Points A t) :
    P.onPoints t u = P.onPoints t v ↔ orbitRel D (Points A t) u v := by
  rw [orbitRel_apply,mem_orbit_iff]
  obtain ⟨i,x,rfl⟩ := point_surj u
  obtain ⟨j,y,rfl⟩ := point_surj v
  rw [P.on_point,P.on_point]
  constructor
  · intro h
    have hij : i = j := congrArg Sigma.fst h
    subst j
    obtain ⟨k,hk⟩ := (point_eq _ _ _).mp h
    have hm : P.map (A.act (t i ^ k) y) = P.map x := (P.act _ _).trans hk
    obtain ⟨d,hd⟩ := (P.fibres _ _).mp hm.symm
    have he := (point_eq (A := A) (t := t) i (A.act (t i ^ k) y) y).mpr ⟨k,rfl⟩
    exact ⟨d,by rw [← he, P.compatible, hd]⟩
  · rintro ⟨d,h⟩
    rw [← P.on_point, ← h, P.compatible, P.on_point,
      (P.fibres _ _).mpr (show ∃ a, P.move a y = P.move d y from ⟨d,rfl⟩)]

def pointsEquiv : Quotient (orbitRel D (Points A t)) ≃ Points B t := by
  let f := Quotient.lift (P.onPoints t) (fun u v h => (P.points_exact u v).mpr h)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro u v
    obtain ⟨u,rfl⟩ := Quotient.mk_surjective u
    obtain ⟨v,rfl⟩ := Quotient.mk_surjective v
    exact fun h => Quotient.sound ((P.points_exact _ _).mp h)
  · intro z
    obtain ⟨u,rfl⟩ := P.points_onto z
    exact ⟨Quotient.mk _ u,rfl⟩

private def splitPairs (D Y : Type*) [Group D] [MulAction D Y] :
    Y ⊕ RotationPairs D Y ≃ Σ d : D, fixedBy Y d := by
  classical
  refine {
    toFun := Sum.elim (fun y => ⟨1,y,one_smul _ _⟩) (fun u => ⟨u.1.val,u.2⟩)
    invFun := fun z => if h : z.1 = 1 then Sum.inl z.2.val else Sum.inr ⟨⟨z.1,h⟩,z.2⟩
    left_inv := ?_
    right_inv := ?_ }
  · rintro (y|⟨⟨d,h⟩,y⟩) <;> simp [*]
  · rintro ⟨d,y⟩
    by_cases h : d = 1
    · subst d; simp
    · simp [h]

include P

theorem burnside [Finite D] :
    Nat.card (Points A t) + Nat.card (RotationPairs D (Points A t)) =
      Nat.card (Points B t) * Nat.card D := by
  classical
  letI := Fintype.ofFinite D
  letI := Fintype.ofFinite (Points A t)
  letI := Fintype.ofFinite (Quotient (orbitRel D (Points A t)))
  rw [← Nat.card_sum, Nat.card_congr (splitPairs D _), Nat.card_sigma,
    ← Nat.card_congr P.pointsEquiv]
  simp_rw [Nat.card_eq_fintype_card]
  exact sum_card_fixedBy_eq_card_orbits_mul_card_group _ _

/-- Riemann–Hurwitz for the regular projection, from incidence counting. -/
theorem hurwitz [Finite D] (prod : t 0 * t 1 * t 2 = 1)
    (gen : Subgroup.closure (Set.range t) = ⊤) :
    (Nat.card D : ℤ) * (2 * (TheoremB.genus B t : ℤ) - 2) =
      2 * (TheoremB.genus A t : ℤ) - 2 - Nat.card (RotationPairs D (Points A t)) := by
  have hh := congrArg (Nat.cast : ℕ → ℤ) P.burnside
  have hn := congrArg (Nat.cast : ℕ → ℤ) P.degree_mul
  rw [← P.card] at hn
  push_cast at hh hn
  rw [euler A prod gen, euler B prod gen]
  linarith only [hh,hn]

end Deck

variable {U : Type*} [AddCommGroup U]

/-- View the translation action as a multiplicative action when applying
the same incidence formula. -/
def translations (U Y : Type*) [AddCommGroup U] [AddAction U Y] :
    MulAction (Multiplicative U) Y where
  smul u y := u.toAdd +ᵥ y
  one_smul := zero_vadd _
  mul_smul u v y := add_vadd u.toAdd v.toAdd y

section
variable {Y : Type*} [AddAction U Y]
local instance : MulAction (Multiplicative U) Y := translations U Y

def translationEquiv : RotationPairs (Multiplicative U) Y ≃ TranslationPairs U Y where
  toFun z := ⟨z.2.val,⟨z.1.val.toAdd,z.2.property⟩,fun h => z.1.property
    (congrArg (fun u : AddAction.stabilizer U z.2.val => Multiplicative.ofAdd u.val) h)⟩
  invFun z := ⟨⟨Multiplicative.ofAdd z.2.val.val,
    fun h => z.2.property (Subtype.ext (congrArg Multiplicative.toAdd h))⟩,
      z.1,z.2.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end

/-- The two regular projections in the square-level argument. The
translation quotient is a sphere and the rotation quotient has the
computed genus of its coset action. -/
theorem incidence {D : Type*} [Group D] [Finite D] [Finite U]
    [AddAction U (Points A t)] [MulAction D (Points A t)] {C : Action G}
    (T : letI := translations U (Points A t)
         Deck (Multiplicative U) A B t) (P : Deck D A C t)
    (prod : t 0 * t 1 * t 2 = 1) (gen : Subgroup.closure (Set.range t) = ⊤)
    (hB : TheoremB.genus B t = 0) : Nonempty (Square.Euler D U (Points A t) (TheoremB.genus C t)) := by
  letI := translations U (Points A t)
  refine ⟨⟨TheoremB.genus A t,?_,P.hurwitz prod gen⟩⟩
  have hh := T.hurwitz prod gen
  rw [hB, Nat.card_congr (Multiplicative.toAdd : Multiplicative U ≃ U),
    Nat.card_congr (translationEquiv (U := U) (Y := Points A t))] at hh
  push_cast at hh
  linarith

end
end FourteenCovers.Coset
