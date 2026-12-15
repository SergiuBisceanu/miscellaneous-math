import TriangularFiniteness.RetainedBlocks

/-! Theorem A with canonical moving cutoff. The local input concerns
    only a fixed letter for a proper power on a moving large block. -/
namespace TriangularFiniteness.Reduction.Arithmetic
noncomputable section
open scoped Classical
open Finset Retained Moving

section
variable {G J : Type} [Group G] {C : Cover} (A : Arithmetic C G J)

def moves (j : J) : Prop := ¬ A.D (A.block j) ≤ A.π.ker

def LocalTests : Prop :=
  ∀ j, 49 ≤ A.q j → A.moves j →
    ∀ i a, 0 < a → a < C.s i → ∀ x, A.π (A.gen i ^ a) x = x →
      Stabilizer (A.q j) A.π (A.D (A.block j)) (A.gen i ^ a) x

variable [Fintype J]

def large := univ.filter fun j => 49 ≤ A.q j ∧ A.moves j

def cutoff := A.large.sup A.q

theorem bounded (j : J) (h : ∀ x ∈ A.π.ker, A.proj j x = 1) :
    A.q j ≤ max 48 A.cutoff := by
  by_cases hj : 49 ≤ A.q j
  · have hm : A.moves j := by
      intro hk
      obtain ⟨x,hx,he⟩ := A.sees j
      exact he (h x (hk hx))
    exact le_max_of_le_right (Finset.le_sup (f := A.q)
      (show j ∈ A.large from mem_filter.mpr ⟨mem_univ _,hj,hm⟩))
  omega

theorem maximal (hq : 49 ≤ A.cutoff) :
    ∃ j, 49 ≤ A.q j ∧ A.moves j ∧ A.cutoff = A.q j := by
  have hn : A.large.Nonempty := by
    by_contra h
    rw [cutoff,Finset.not_nonempty_iff_eq_empty.mp h,sup_empty] at hq
    exact (by decide : ¬49 ≤ (⊥ : ℕ)) hq
  obtain ⟨j,hj,h⟩ := exists_mem_eq_sup A.large hn A.q
  exact ⟨j,(mem_filter.mp hj).2.1,(mem_filter.mp hj).2.2,h⟩

theorem moving_model (tests : A.LocalTests) : Model A.cutoff C := by
  refine Model.present A.presentation ?_ ?_
  · intro j hj i
    have le : A.q (A.place j) ≤ max 48 A.cutoff := by
      apply A.bounded
      intro x hx
      by_contra hn
      exact hj ⟨x,hx,fun e => hn (congrArg Subtype.val e)⟩
    have hp := A.periods (A.place j) i
    omega
  intro hq i a ha hb
  obtain ⟨j,hj,hm,he⟩ := A.maximal hq
  letI := A.joint.finite
  letI := Fintype.ofFinite G
  rw [he,← A.mark,← map_pow]
  exact partition (A.normal_D _) (tests j hj hm i a ha hb)

end

section
variable {I : Type*} {c : I → Cover} {g j : I → Type} [∀ i, Group (g i)] [∀ i, Fintype (j i)]
  (A : ∀ i, Arithmetic (c i) (g i) (j i))
  (tests : ∀ i, (A i).LocalTests)
  (fixed : FixedPlace.Presentations (fun i => (A i).cutoff) c)

include A tests fixed

theorem asymptotic (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ i, N ≤ (c i).n → |(c i).defect - (c i).ratio| < ε :=
  Moving.asymptotic (fun i => (A i).moving_model (tests i)) fixed ε he

theorem finite_markings (b : ℕ) :
    Set.Finite {x : Labelled | ∃ i, (c i).g ≤ b ∧ (c i).marking = x} :=
  Moving.finite_markings (fun i => (A i).moving_model (tests i)) fixed b
end
end
end TriangularFiniteness.Reduction.Arithmetic
