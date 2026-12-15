import FourteenCovers.CyclicLift
import FourteenCovers.WholeIdeal

/-! A cyclic cover in the category of marked permutation triples.
Its fibres are torsors. No labelling of a fibre or choice of a
translation at either pole is part of the input. -/
namespace FourteenCovers.Cyclic
open Voltage FlagTable CyclotomicSquare
open scoped Classical
noncomputable section

variable {p : ℕ} {X : Type*}

structure Polar (p : ℕ) (X : Type*) [AddAction (ZMod p) X] where
  proj : X → Voltage.Flag
  onto : Function.Surjective proj
  deck : ∀ (u : ZMod p) x, proj (u +ᵥ x) = proj x
  fibre : ∀ x y, proj x = proj y → ∃! u : ZMod p, u +ᵥ x = y
  R : Equiv.Perm X
  S : Equiv.Perm X
  T : Equiv.Perm X
  first : ∀ x, proj (R x) = a (proj x)
  second : ∀ x, proj (S x) = b (proj x)
  third : ∀ x, proj (T x) = c (proj x)
  commR : ∀ (u : ZMod p) x, R (u +ᵥ x) = u +ᵥ R x
  commS : ∀ (u : ZMod p) x, S (u +ᵥ x) = u +ᵥ S x
  commT : ∀ (u : ZMod p) x, T (u +ᵥ x) = u +ᵥ T x
  half : R^2 = 1
  cube : S^3 = 1
  product : R*S*T = 1
  ramified : ∀ x, proj x = 0 → (T^5) x ≠ x
  ordinary : ∀ x, ¬ north (proj x) → ¬ south (proj x) → (T^5) x = x

namespace Polar
variable [AddAction (ZMod p) X] (P : Polar p X)

def origin (i : Voltage.Flag) : X := (P.onto i).choose

theorem over (i : Voltage.Flag) : P.proj (P.origin i) = i := (P.onto i).choose_spec

def chart : Sheet p ≃ X :=
  Equiv.ofBijective (fun z => z.2 +ᵥ P.origin z.1) (by
    constructor
    · rintro ⟨i,u⟩ ⟨j,v⟩ h
      change u +ᵥ P.origin i = v +ᵥ P.origin j at h
      have he := congrArg P.proj h
      rw [P.deck,P.deck,P.over,P.over] at he
      subst j
      have e := P.fibre (P.origin i) (v +ᵥ P.origin i) (P.deck v _).symm
      exact Prod.ext rfl (e.unique h rfl)
    · intro x
      obtain ⟨z,hz,_⟩ := P.fibre _ x (P.over (P.proj x))
      exact ⟨(P.proj x,z),hz⟩)

theorem chart_over (z : Sheet p) : P.proj (P.chart z) = z.1 :=
  (P.deck _ _).trans (P.over _)

theorem step (u : Equiv.Perm Voltage.Flag) (F : Equiv.Perm X)
    (base : ∀ x, P.proj (F x) = u (P.proj x))
    (comm : ∀ (z : ZMod p) x, F (z +ᵥ x) = z +ᵥ F x) :
    ∃ f : Voltage.Flag → ZMod p, ∀ x, P.chart (shift u f x) = F (P.chart x) := by
  have move (i : Voltage.Flag) := P.fibre (P.origin (u i)) (F (P.origin i))
    (by rw [P.over,base,P.over])
  refine ⟨fun i => (move i).choose,?_⟩
  rintro ⟨i,z⟩
  change (z + (move i).choose) +ᵥ P.origin (u i) = F (z +ᵥ P.origin i)
  rw [add_vadd,(move i).choose_spec.1,comm]

def word : Word → Equiv.Perm X
  | [] => 1
  | g::v => (if g then P.R else P.T) * word v

structure Marking where
  e : Sheet p ≃ X
  base : ∀ z, P.proj (e z) = z.1
  half : ∀ z, e (Voltage.R p z) = P.R (e z)
  third : ∀ z, e (Voltage.S p z) = P.S (e z)
  fifth : ∀ z, e (Voltage.T p z) = P.T (e z)

variable [Fact p.Prime]

theorem identify (hp : 5 < p) : Nonempty P.Marking := by
  obtain ⟨r,hr⟩ := P.step a P.R P.first P.commR
  obtain ⟨s,hs⟩ := P.step b P.S P.second P.commS
  obtain ⟨t,ht⟩ := P.step c P.T P.third P.commT
  let D : Data p := ⟨r,s,t⟩
  have hR : ∀ z, P.chart (D.A z) = P.R (P.chart z) := hr
  have hS : ∀ z, P.chart (D.B z) = P.S (P.chart z) := hs
  have hT : ∀ z, P.chart (D.C z) = P.T (P.chart z) := ht
  have pow (n : ℕ) (z : Sheet p) : P.chart ((D.C^n) z) = (P.T^n) (P.chart z) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hT,ih]
  have laws : D.Laws := by
    apply D.laws_of_relations <;> apply Equiv.ext <;> intro z <;> apply P.chart.injective
    · change P.chart (D.A (D.A z)) = P.chart z
      rw [hR,hR]
      exact DFunLike.congr_fun (show P.R * P.R = 1 by rw [← sq,P.half]) _
    · change P.chart (D.B (D.B (D.B z))) = P.chart z
      rw [hS,hS,hS]
      exact DFunLike.congr_fun P.cube _
    · change P.chart (D.A (D.B (D.C z))) = P.chart z
      rw [hR,hS,hT]
      exact DFunLike.congr_fun P.product _
  have pole : D.boundary 0 ≠ 0 := by
    intro he
    apply P.ramified (P.chart (0,0)) (P.chart_over _)
    rw [← pow,D.fifth,he,add_zero]
  have single (i) (hn : ¬ north i) (hs : ¬ south i) : D.boundary i = 0 := by
    have e := P.ordinary (P.chart (i,0)) (by rwa [P.chart_over]) (by rwa [P.chart_over])
    rw [← pow,D.fifth,zero_add] at e
    exact congrArg Prod.snd (P.chart.injective e)
  obtain ⟨m⟩ := uniqueness D hp laws pole single
  exact ⟨m.e.trans P.chart, fun z => (P.chart_over _).trans (m.base z),
    fun z => (congrArg P.chart (m.half z)).trans (hR _),
    fun z => (congrArg P.chart (m.third z)).trans (hS _),
    fun z => (congrArg P.chart (m.fifth z)).trans (hT _)⟩


omit [Fact p.Prime] in
theorem intertwine (m : P.Marking) (w : Word) (z : Sheet p) :
    m.e (perm p w z) = P.word w (m.e z) := by
  induction w with
  | nil => rfl
  | cons g v ih =>
    cases g
    · change m.e (Voltage.T p (perm p v z)) = P.T (P.word v (m.e z))
      rw [m.fifth,ih]
    · change m.e (Voltage.R p (perm p v z)) = P.R (P.word v (m.e z))
      rw [m.half,ih]

theorem relations (hp : 5 < p) (L : Lifts p) (w : Word) :
    (P.word w = 1 ↔ L.signed (level p) (L.word w)) ∧
    (P.word w = 1 ↔ L.scalar (level p) (L.word w)) := by
  obtain ⟨m⟩ := P.identify hp
  have eq : P.word w = 1 ↔ perm p w = 1 := by
    constructor
    · intro h
      apply Equiv.ext
      intro z
      apply m.e.injective
      rw [P.intertwine m,h]
      rfl
    · intro h
      apply Equiv.ext
      intro x
      obtain ⟨z,rfl⟩ := m.e.surjective x
      rw [← P.intertwine m,h]
      rfl
  rw [eq]
  exact (whole hp L).relations w

end Polar
end
end FourteenCovers.Cyclic
