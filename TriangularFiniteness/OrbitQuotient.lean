import TriangularFiniteness.Chain

/-!
Successive quotients of a finite transitive action. Each orbit set is
labelled afresh. No action kernel or direct-product decomposition of the
letters is required.
-/
namespace TriangularFiniteness.ProductAction
noncomputable section
open scoped Classical
open Finset

structure Action (G : Type) [Group G] where
  n : ℕ
  act : G →* Equiv.Perm (Fin n)
  pos : 0 < n
  trans : ∀ x y, ∃ g, act g x = y

variable {G I : Type} [Group G] [Group I]

/-- A projective special factor, allowing a kernel in its determinant-one
    presentation. The images must be normal only in the acting group. -/
structure Factor (G I : Type) [Group G] [Group I] where
  inc : I →* G
  normal : ∀ g i, ∃ j, inc j * g = g * inc i

namespace Action

variable (A : Action G) (F : Factor G I)

/-- A single quotient by a normal factor. Exactness says two letters
    lie over the same point precisely when they are in the same orbit. -/
structure Step (B : Action G) where
  π : Fin A.n → Fin B.n
  onto : Function.Surjective π
  equivariant : ∀ g x, π (A.act g x) = B.act g (π x)
  exact : ∀ x y, π x = π y ↔ ∃ i, A.act (F.inc i) x = y

def setoid : Setoid (Fin A.n) where
  r x y := ∃ i, A.act (F.inc i) x = y
  iseqv := by
    constructor
    · exact fun _ => ⟨1, by simp⟩
    · rintro x _ ⟨i,rfl⟩
      exact ⟨i⁻¹, by simp⟩
    · rintro x _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      exact ⟨j*i, by simp⟩

/-- Construct the quotient itself and the induced group homomorphism. -/
theorem exists_step : ∃ B, Nonempty (A.Step F B) := by
  let S := A.setoid F
  let Q := Quotient S
  letI : Fintype Q := Fintype.ofFinite _
  let n := Fintype.card Q
  let e : Q ≃ Fin n := Fintype.equivFin Q
  let π := fun x => e (Quotient.mk S x)
  have onto : Function.Surjective π := e.surjective.comp Quotient.mk_surjective
  have he (x y) : π x = π y ↔ ∃ i, A.act (F.inc i) x = y :=
    e.injective.eq_iff.trans Quotient.eq
  let f (g : G) : Fin n → Fin n := fun z =>
    Quotient.lift (fun x => π (A.act g x)) (by
      rintro x _ ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := F.normal g i
      exact (he _ _).mpr ⟨j, by rw [← Equiv.Perm.mul_apply, ← map_mul, hj, map_mul,
        Equiv.Perm.mul_apply]⟩) (e.symm z)
  have hf (g x) : f g (π x) = π (A.act g x) := by
    unfold f
    rw [show e.symm (π x) = Quotient.mk S x from e.symm_apply_apply _]
    rfl
  have hone (x) : f 1 x = x := by
    obtain ⟨y,rfl⟩ := onto x
    simp [hf]
  have hmul (g h x) : f (g*h) x = f g (f h x) := by
    obtain ⟨y,rfl⟩ := onto x
    simp [hf]
  let b : G →* Equiv.Perm (Fin n) := {
    toFun := fun g => ⟨f g, f g⁻¹, fun x => by rw [← hmul,inv_mul_cancel,hone],
      fun x => by rw [← hmul,mul_inv_cancel,hone]⟩
    map_one' := Equiv.ext hone
    map_mul' := fun g h => Equiv.ext (hmul g h) }
  have hn : 0 < n := (π ⟨0,A.pos⟩).pos
  have trans (x y) : ∃ g, b g x = y := by
    obtain ⟨u,rfl⟩ := onto x
    obtain ⟨v,rfl⟩ := onto y
    obtain ⟨g,rfl⟩ := A.trans u v
    exact ⟨g,hf g u⟩
  exact ⟨⟨n,b,hn,trans⟩,⟨⟨π,onto,fun g x => (hf g x).symm,he⟩⟩⟩

namespace Step
variable {A F} {B : Action G} (P : A.Step F B)

include P in
theorem kills (i : I) : B.act (F.inc i) = 1 := by
  apply Equiv.ext
  intro x
  obtain ⟨u,rfl⟩ := P.onto x
  rw [← P.equivariant]
  exact ((P.exact u _).mpr ⟨i,rfl⟩).symm

include P in
theorem preserves (g : G) (h : A.act g = 1) : B.act g = 1 := by
  apply Equiv.ext
  intro x
  obtain ⟨u,rfl⟩ := P.onto x
  rw [← P.equivariant,h]; rfl

def fibre (y : Fin B.n) : Finset (Fin A.n) := univ.filter fun x => P.π x = y

theorem mem (x y) : x ∈ P.fibre y ↔ P.π x = y := by simp [fibre]

/-- All fibres have equal size by transitivity on the quotient. -/
theorem same_card (y z : Fin B.n) : (P.fibre y).card = (P.fibre z).card := by
  obtain ⟨g,rfl⟩ := B.trans y z
  apply card_bij' (fun x _ => A.act g x) (fun x _ => (A.act g)⁻¹ x)
  · intro x hx
    rw [P.mem,P.equivariant,(P.mem _ _).mp hx]
  · intro x hx
    rw [P.mem] at hx ⊢
    rw [← map_inv,P.equivariant,hx,map_inv]
    simp
  · intro x _; simp
  · intro x _; simp

def m := (P.fibre ⟨0,B.pos⟩).card

theorem card (y) : (P.fibre y).card = P.m := P.same_card _ _

theorem fixed_over (i : I) (x) : P.π (A.act (F.inc i) x) = P.π x := by
  rw [P.equivariant, P.kills]; rfl

def orbitAction (y : Fin B.n) : MulAction I (P.fibre y) where
  smul i x := ⟨A.act (F.inc i) x, (P.mem _ _).mpr
    ((P.fixed_over i x).trans ((P.mem _ _).mp x.property))⟩
  one_smul x := Subtype.ext (by change A.act (F.inc 1) x.val = _; simp)
  mul_smul i j x := Subtype.ext (by
    change A.act (F.inc (i*j)) x.val = A.act (F.inc i) (A.act (F.inc j) x.val)
    simp)

theorem pretransitive (y : Fin B.n) :
    letI := P.orbitAction y
    MulAction.IsPretransitive I (P.fibre y) := by
  letI := P.orbitAction y
  constructor
  intro x z
  obtain ⟨i,h⟩ := (P.exact _ _).mp (((P.mem _ _).mp x.property).trans
    ((P.mem _ _).mp z.property).symm)
  exact ⟨i, Subtype.ext h⟩

end Step
end Action
end
end TriangularFiniteness.ProductAction
