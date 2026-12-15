import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype

/-!
## Recurring marked actions

After the arithmetic reduction, the three marked permutations have square
one and product one. We allow any set of letters and impose transitivity by
requiring that every nonempty invariant subset contain every letter. We
prove the classification up to simultaneous relabelling. The reduction
to this exponent and the realization by congruence quotients are inputs.
-/

namespace TriangularFiniteness.Recurring

inductive Label where
  | e | x | y | z
  deriving DecidableEq, Fintype

open Label

def combine : Label → Label → Label
  | e, i | i, e => i
  | x, x | y, y | z, z => e
  | x, y | y, x => z
  | y, z | z, y => x
  | z, x | x, z => y

structure Triple (Ω : Type*) where
  t : Label → Ω → Ω
  identity : ∀ a, t e a = a
  square : ∀ i a, t i (t i a) = a
  product : ∀ a, t x (t y (t z a)) = a
  transitive : ∀ S : Set Ω, S.Nonempty → (∀ i a, a ∈ S → t i a ∈ S) → ∀ a, a ∈ S

namespace Triple

variable {Ω Ψ : Type*} (T : Triple Ω) (U : Triple Ψ)

/-- The three involutions satisfy the four-group multiplication table,
possibly with identifications. -/
theorem law (i j : Label) (a : Ω) :
    T.t i (T.t j a) = T.t (combine i j) a := by
  have xy (b) : T.t x (T.t y b) = T.t z b := by
    simpa only [T.square] using T.product (T.t z b)
  have xz (b) : T.t x (T.t z b) = T.t y b := by
    rw [← xy, T.square]
  have yz (b) : T.t y (T.t z b) = T.t x b := by
    rw [← xz, T.square]
  have zx (b) : T.t z (T.t x b) = T.t y b := by
    rw [← xy, ← yz b, T.square, xz]
  have zy (b) : T.t z (T.t y b) = T.t x b := by
    rw [← xy, T.square]
  have yx (b) : T.t y (T.t x b) = T.t z b := by
    rw [← yz, T.square]
  cases i <;> cases j <;> simp only [combine, T.identity, T.square, xy, xz, yz, zx, zy, yx]

theorem orbit (a : Ω) : Function.Surjective (fun i => T.t i a) := by
  have h : (Set.range fun i => T.t i a).Nonempty := ⟨a, e, T.identity a⟩
  apply T.transitive _ h
  rintro i _ ⟨j, rfl⟩
  exact ⟨combine i j, (T.law i j a).symm⟩

def trivialAt (i : Label) := ∀ a, T.t i a = a

theorem regular (i : Label) (a : Ω) :
    T.t i a = a ↔ T.trivialAt i := by
  refine ⟨fun h b => ?_, fun h => h a⟩
  obtain ⟨j, rfl⟩ := T.orbit a b
  have hc : combine i j = combine j i := by cases i <;> cases j <;> rfl
  change T.t i (T.t j a) = T.t j a
  rw [T.law, hc, ← T.law, h]

theorem coincide (i j : Label) (a : Ω) :
    T.t i a = T.t j a ↔ T.trivialAt (combine i j) := by
  rw [← T.regular _ a, ← T.law]
  constructor
  · intro h
    rw [← h, T.square]
  · intro h
    simpa only [T.square] using (congrArg (T.t i) h).symm

/-- Isomorphism over the marked line retains the names of the generators. -/
def Isomorphic : Prop := ∃ f : Ω ≃ Ψ, ∀ i a, f (T.t i a) = U.t i (f a)

theorem isomorphic_iff [Nonempty Ω] [Nonempty Ψ] :
    T.Isomorphic U ↔ ∀ i, T.trivialAt i ↔ U.trivialAt i := by
  constructor
  · rintro ⟨f, hf⟩ i
    refine ⟨fun h b => ?_, fun h a => f.injective ?_⟩
    · obtain ⟨a, rfl⟩ := f.surjective b
      rw [← hf, h a]
    · rw [hf, h (f a)]
  · intro h
    obtain ⟨a⟩ := ‹Nonempty Ω›
    obtain ⟨b⟩ := ‹Nonempty Ψ›
    have hc (i j) : T.t i a = T.t j a ↔ U.t i b = U.t j b := by
      rw [T.coincide, U.coincide, h]
    choose l hl using T.orbit a
    let f : Ω → Ψ := fun c => U.t (l c) b
    have hf (i) : f (T.t i a) = U.t i b := (hc _ _).mp (hl _)
    have hi : Function.Injective f := by
      intro c d hcd
      exact (hl c).symm.trans (((hc _ _).mpr hcd).trans (hl d))
    have hs : Function.Surjective f := by
      intro d
      obtain ⟨i, rfl⟩ := U.orbit b d
      exact ⟨_, hf i⟩
    refine ⟨Equiv.ofBijective f ⟨hi, hs⟩, ?_⟩
    intro i c
    obtain ⟨j, rfl⟩ := T.orbit a c
    change f (T.t i (T.t j a)) = U.t i (f (T.t j a))
    rw [T.law, hf, hf, U.law]

end Triple

/-- For a double cover the subscript names the omitted branch value. -/
inductive Shape where
  | one | omitX | omitY | omitZ | klein
  deriving DecidableEq, Fintype

namespace Shape

def Letters : Shape → Type
  | one => Unit
  | omitX | omitY | omitZ => Bool
  | klein => Label

instance (s : Shape) : Nonempty s.Letters := by
  cases s <;> simp only [Letters] <;> first | exact ⟨e⟩ | infer_instance

instance (s : Shape) : Fintype s.Letters := by
  cases s <;> simp only [Letters] <;> infer_instance

instance (s : Shape) : DecidableEq s.Letters := by
  cases s <;> simp only [Letters] <;> infer_instance

def degree : Shape → ℕ
  | one => 1
  | omitX | omitY | omitZ => 2
  | klein => 4

def fixed : Shape → Label → Bool
  | one, _ | _, e | omitX, x | omitY, y | omitZ, z => true
  | _, _ => false

private def build {Ω : Type} (t : Label → Ω → Ω)
    (hi : ∀ a, t e a = a) (hs : ∀ i a, t i (t i a) = a)
    (hp : ∀ a, t x (t y (t z a)) = a) (ht : ∀ a b, ∃ i, t i a = b) : Triple Ω where
  t := t
  identity := hi
  square := hs
  product := hp
  transitive := by
    rintro S ⟨a, ha⟩ h b
    obtain ⟨i, rfl⟩ := ht a b
    exact h i a ha

private def double (k i : Label) (b : Bool) : Bool :=
  if i = e ∨ i = k then b else !b

/-- All five abstract transitive actions, with named generators. -/
def model : (s : Shape) → Triple s.Letters
  | one => build (fun _ (a : Unit) => a) (by decide) (by decide) (by decide) (by decide)
  | omitX => build (double x) (by decide) (by decide) (by decide) (by decide)
  | omitY => build (double y) (by decide) (by decide) (by decide) (by decide)
  | omitZ => build (double z) (by decide) (by decide) (by decide) (by decide)
  | klein => build (Ω := Label) combine (by decide) (by decide) (by decide) (by decide)

theorem model_pattern (s : Shape) (i : Label) :
    s.model.trivialAt i ↔ s.fixed i = true := by
  unfold Triple.trivialAt
  cases s <;> cases i <;> decide

theorem distinct : ∀ s t : Shape, (∀ i, s.fixed i = t.fixed i) → s = t := by
  decide

theorem model_degree (s : Shape) : Fintype.card s.Letters = s.degree := by
  cases s <;> decide

theorem exactly_five : Fintype.card Shape = 5 := by decide

end Shape

namespace Triple

variable {Ω : Type*} (T : Triple Ω)

theorem pattern : ∃ s : Shape, ∀ i, T.trivialAt i ↔ s.fixed i = true := by
  classical
  have pair (i j : Label) (hi : T.trivialAt i) (hj : T.trivialAt j) :
      T.trivialAt (combine i j) := by
    intro a
    rw [← T.law, hi, hj]
  have he : T.trivialAt e := T.identity
  by_cases hx : T.trivialAt x
  · by_cases hy : T.trivialAt y
    · have hz : T.trivialAt z := pair x y hx hy
      exact ⟨.one, fun i => by cases i <;> simp [Shape.fixed, he, hx, hy, hz]⟩
    · have hz : ¬T.trivialAt z := fun h => hy (pair x z hx h)
      exact ⟨.omitX, fun i => by cases i <;> simp [Shape.fixed, he, hx, hy, hz]⟩
  · by_cases hy : T.trivialAt y
    · have hz : ¬T.trivialAt z := fun h => hx (pair y z hy h)
      exact ⟨.omitY, fun i => by cases i <;> simp [Shape.fixed, he, hx, hy, hz]⟩
    · by_cases hz : T.trivialAt z
      · exact ⟨.omitZ, fun i => by cases i <;> simp [Shape.fixed, he, hx, hy, hz]⟩
      · exact ⟨.klein, fun i => by cases i <;> simp [Shape.fixed, he, hx, hy, hz]⟩

/-- Every nonempty connected exponent-two triple is simultaneously conjugate
to exactly one of the five explicit triples. -/
theorem classification [Nonempty Ω] : ∃! s : Shape, T.Isomorphic s.model := by
  obtain ⟨s, hs⟩ := T.pattern
  refine ⟨s, (T.isomorphic_iff _).mpr (fun i => (hs i).trans (s.model_pattern i).symm), ?_⟩
  intro t ht
  apply Shape.distinct
  intro i
  have h := (T.isomorphic_iff _).mp ht i
  rw [Shape.model_pattern, hs] at h
  exact Bool.eq_iff_iff.mpr h.symm

theorem degrees [Nonempty Ω] [Fintype Ω] (T' : Triple Ω) :
    Fintype.card Ω = 1 ∨ Fintype.card Ω = 2 ∨ Fintype.card Ω = 4 := by
  obtain ⟨s, ⟨f, _⟩, _⟩ := T'.classification
  rw [Fintype.card_congr f, s.model_degree]
  cases s <;> decide

end Triple
namespace Triple

variable {Ω : Type*}

/-- Construct the datum directly from the three monodromy permutations.
The subgroup generated by the first two is required to act transitively. -/
def ofPerm (X Y Z : Equiv.Perm Ω) (hx : X * X = 1) (hy : Y * Y = 1)
    (hz : Z * Z = 1) (hp : X * Y * Z = 1)
    (ht : ∀ a b, ∃ g ∈ Subgroup.closure ({X, Y} : Set (Equiv.Perm Ω)), g a = b) :
    Triple Ω where
  t := fun i => match i with
    | e => id
    | x => X
    | y => Y
    | z => Z
  identity := fun _ => rfl
  square := by
    intro i a
    cases i
    · rfl
    · exact DFunLike.congr_fun hx a
    · exact DFunLike.congr_fun hy a
    · exact DFunLike.congr_fun hz a
  product := fun a => DFunLike.congr_fun hp a
  transitive := by
    rintro S ⟨a, ha⟩ h b
    obtain ⟨g, hg, rfl⟩ := ht a b
    induction hg using Subgroup.closure_induction_left with
    | one => exact ha
    | mul_left g hg j _ ih =>
      rcases (show g = X ∨ g = Y from hg) with rfl | rfl
      · exact h x (j a) ih
      · exact h y (j a) ih
    | inv_mul_cancel g hg j _ ih =>
      rcases (show g = X ∨ g = Y from hg) with rfl | rfl
      · rw [inv_eq_of_mul_eq_one_right hx]
        exact h x (j a) ih
      · rw [inv_eq_of_mul_eq_one_right hy]
        exact h y (j a) ih

variable [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (T : Triple Ω)

def fixedCount (i : Label) : ℕ := (Finset.univ.filter fun a => T.t i a = a).card

theorem fixed_total :
    Fintype.card Ω + T.fixedCount x + T.fixedCount y + T.fixedCount z = 4 := by
  obtain ⟨s, hs, _⟩ := T.classification
  have hc : Fintype.card Ω = s.degree := (Fintype.card_congr hs.choose).trans s.model_degree
  have ht (i : Label) : T.fixedCount i = if s.fixed i then s.degree else 0 := by
    have hu := ((T.isomorphic_iff _).mp hs i).trans (s.model_pattern i)
    simp only [fixedCount, T.regular, hu]
    cases h : s.fixed i <;> simp [hc]
  rw [hc, ht, ht, ht]
  cases s <;> decide

/-- Each involution has (degree + fixed letters)/2 cycles.
The resulting Riemann–Hurwitz equation forces genus zero. -/
theorem genus_zero {g : ℕ} (h : 4 * g + Fintype.card Ω + T.fixedCount x +
    T.fixedCount y + T.fixedCount z = 4) : g = 0 := by
  have := T.fixed_total
  omega

end Triple
end TriangularFiniteness.Recurring
