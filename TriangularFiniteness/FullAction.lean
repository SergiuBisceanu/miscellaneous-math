import TriangularFiniteness.ResidueLine

/-!
Theorem B for the matrix model of a full product and a single transitive
action. Everything in LocalTests is independent of the action. In
particular, orders are taken in the prescribed test quotients, never
assumed to survive on the letters under consideration.
-/
namespace TriangularFiniteness.ProductAction
noncomputable section
open scoped Classical
open Finset

variable {G J : Type} [Group G]

/-- At a residue of size greater than five, test modulo the maximal ideal.
    Otherwise test at depth three. In either case the image of the marked
    triple must be hyperbolic, as in §5. -/
structure Test (P : Place G) (t : Fin 3 → G) where
  Q : Type
  [group : Group Q]
  [finite : Finite Q]
  reduce : G →* Q
  scalar : ∀ g, (if P.V.q ≤ 5 then 3 else 1) ≤ P.V.scalarDepth (P.T g) →
    reduce g = 1
  hyp : (∑ i, 1 / (orderOf (reduce (t i)) : ℝ)) < 1

attribute [instance] Test.group Test.finite

/-- Only residue sizes that occur are used. Shallow rings of small residue
    size require no hyperbolic quotient. -/
structure LocalTests (P : J → Place G) (t : Fin 3 → G) where
  line : ∀ q : ℕ, (∃ j, (P j).V.q = q) → Line P q
  test : ∀ j, 5 < (P j).V.q ∨ 3 ≤ (P j).V.e → Test (P j) t

variable {P : J → Place G} {t : Fin 3 → G}

namespace LocalTests

variable (D : LocalTests P t) (H : Full P)

def residue (q : ℕ) (hq : 0 < q) : Residue H.coord q := by
  by_cases he : ∃ k, (P k).V.q = q
  · have hlo : 2 ≤ q := by
      obtain ⟨k,h⟩ := he
      rw [← h]
      exact (P k).V.hq
    exact (D.line q he).residue H hlo
  have hn (k : J) (h : (H.coord k).V.q = q) : False := he ⟨k,h⟩
  exact {
    P := Unit
    size := by rw [Fintype.card_unit]; exact Nat.one_le_of_lt (by positivity)
    p := fun k h => (hn k h).elim
    support := fun k h => (hn k h).elim
    moves := fun k h => (hn k h).elim
    cent := fun k h => (hn k h).elim }

def orders (j : J) : (H.coord j).Orders t := by
  by_cases h : 5 < (P j).V.q ∨ 3 ≤ (P j).V.e
  · let E := D.test j h
    let r (i : Fin 3) := orderOf (E.reduce (t i))
    have hr (i : Fin 3) : 2 ≤ r i := by
      have hp : 0 < r i := orderOf_pos _
      by_contra hn
      have h1 : r i = 1 := by omega
      have hm := single_le_sum (f := fun i => 1 / (r i : ℝ))
        (fun i _ => by positivity) (mem_univ i)
      have hl : 1 / (r i : ℝ) < 1 := hm.trans_lt E.hyp
      norm_num [h1] at hl
    refine ⟨r, hr, E.hyp, ?_⟩
    intro i a ha
    have hh : (P j).V.scalarDepth ((P j).T (t i ^ a)) <
        (if (P j).V.q ≤ 5 then 3 else 1) := by
      by_contra! hz
      have hi := E.scalar _ hz
      rw [map_pow] at hi
      exact ha (orderOf_dvd_iff_pow_eq_one.mpr hi)
    change (P j).V.scalarDepth ((P j).T (t i ^ a)) = 0 ∨
      (P j).V.q ≤ 5 ∧ (P j).V.scalarDepth ((P j).T (t i ^ a)) ≤ 2
    split_ifs at hh <;> omega
  push Not at h
  refine ⟨fun _ => 4, fun _ => by norm_num, by norm_num [Fin.sum_univ_three], ?_⟩
  intro i a _
  refine Or.inr ⟨h.1, ?_⟩
  change (P j).V.scalarDepth ((P j).T (t i ^ a)) ≤ 2
  exact (min_le_left _ _).trans (((P j).V.le _).trans (by omega))

end LocalTests

/-- The assumptions concern the group alone. The special factors are
    required independently in the joint image. -/
structure FullTriple (P : J → Place G) (t : Fin 3 → G) where
  image : Full P
  product : t 0 * t 1 * t 2 = 1
  gen : Subgroup.closure (Set.range t) = ⊤
  tests : LocalTests P t

namespace FullTriple

variable (D : FullTriple P t)

include D in
theorem two_generators : Subgroup.closure ({t 0,t 1} : Set G) = ⊤ := by
  let S := Subgroup.closure ({t 0,t 1} : Set G)
  have h0 : t 0 ∈ S := Subgroup.subset_closure (by simp)
  have h1 : t 1 ∈ S := Subgroup.subset_closure (by simp)
  have h2 : t 2 ∈ S := by
    rw [← inv_eq_of_mul_eq_one_right D.product]
    exact S.inv_mem (S.mul_mem h0 h1)
  apply top_unique
  rw [← D.gen]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i <;> assumption

variable [Fintype J]

def family : Family D.image.coord t where
  product := D.product
  gen := D.two_generators
  square := D.image.square
  residue := D.tests.residue D.image
  orders := D.tests.orders D.image

include D in
theorem exists_chain (A : Action G) (g : ℕ) (rh : Hurwitz A t g) :
    ∃ B : Chain, B.g = g ∧ (⟨B.N 0,B.t 0⟩ : Tower.Labelled) = marked A t :=
  D.family.exists_chain A g rh

include D in
theorem degree_bound (A : Action G) (g : ℕ) (rh : Hurwitz A t g) :
    (A.n : ℝ) ≤ max ((2 : ℝ) ^ (2 ^ 226 : ℕ)) (168 * ((g : ℝ) - 1)) :=
  D.family.degree_bound A g rh

theorem genus_bound (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {H I : Type} [Group H] [Fintype I] {F : I → Place H}
      {x : Fin 3 → H}, FullTriple F x → ∀ A : Action H, ∀ g : ℕ, Hurwitz A x g →
      (A.n : ℝ) / 42 - K * (A.n : ℝ) ^ ((4 : ℝ) / 5 + ε) ≤ 2 * (g : ℝ) - 2 := by
  obtain ⟨K,hK,bound⟩ := Family.genus_bound ε he
  exact ⟨K,hK,fun {_ _} _ _ {_ _} D => bound D.family⟩

theorem finite_markings (g : ℕ) :
    Set.Finite {p : Tower.Labelled | ∃ (H I : Type) (_ : Group H) (_ : Fintype I)
      (F : I → Place H) (x : Fin 3 → H) (_ : FullTriple F x)
      (A : Action H) (h : ℕ), h ≤ g ∧ Hurwitz A x h ∧ marked A x = p} := by
  apply (Family.finite_markings g).subset
  rintro p ⟨H,I,hg,hi,F,x,d,A,h,hle,rh,rfl⟩
  exact ⟨H,I,hg,hi,d.image.coord,x,d.family,A,h,hle,rh,rfl⟩

end FullTriple
end
end TriangularFiniteness.ProductAction
