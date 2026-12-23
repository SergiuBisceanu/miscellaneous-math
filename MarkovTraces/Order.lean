import Mathlib

/-! First return on labelled state spaces. A stochastic matrix acts on observables
by taking their expected value after one step. The proof uses only monotonicity,
so it also covers substochastic first returns and nonterminating excursions. -/

noncomputable section
namespace MarkovTraces.FirstReturn

open scoped Classical

variable {ι : Type}

abbrev Observable (ι : Type) := ι → Set.Icc (0 : ℝ) 1
abbrev Step (ι : Type) := Observable ι →o Observable ι

/-- Stop on A with payoff f. Else take one step with continuation g. -/
def update (P : Step ι) (A : Set ι) (f : Observable ι) : Step ι where
  toFun g x := if x ∈ A then f x else P g x
  monotone' := by
    intro g h hgh x
    dsimp
    split
    · exact le_rfl
    · exact P.mono hgh x

/-- The least solution assigns zero payoff to runs that never reach A. -/
def hit (P : Step ι) (A : Set ι) : Step ι where
  toFun f := (update P A f).lfp
  monotone' := by
    intro f g hfg
    apply OrderHom.lfp.mono
    intro h x
    change (if x ∈ A then f x else P h x) ≤ (if x ∈ A then g x else P h x)
    split
    · exact hfg x
    · exact le_rfl

/-- Take one step before testing for a hit. Unlabelled rows are zero. -/
def trace (P : Step ι) (A : Set ι) : Step ι where
  toFun f x := if x ∈ A then P (hit P A f) x else ⊥
  monotone' := by
    intro f g hfg x
    dsimp
    split
    · exact P.mono ((hit P A).mono hfg) x
    · exact le_rfl

variable {P : Step ι} {A B : Set ι} {f g : Observable ι} {x : ι}

private theorem stop_here (hx : x ∈ A) : hit P A f x = f x := by
  have h := congrFun (update P A f).map_lfp x
  exact h.symm.trans (if_pos hx)

private theorem step_again (hx : x ∉ A) : hit P A f x = P (hit P A f) x := by
  have h := congrFun (update P A f).map_lfp x
  exact h.symm.trans (if_neg hx)

private theorem trace_apply (hx : x ∈ A) : trace P A f x = P (hit P A f) x :=
  if_pos hx

private theorem hit_le (hin : ∀ x ∈ A, f x ≤ g x)
    (hout : ∀ x ∉ A, P g x ≤ g x) : hit P A f ≤ g := by
  apply (update P A f).lfp_le
  intro x
  change (if x ∈ A then f x else P g x) ≤ g x
  split
  · exact hin x ‹_›
  · exact hout x ‹_›

private theorem hit_hit (h : A ⊆ B) (P : Step ι) (f : Observable ι) :
    hit P B (hit (trace P B) A f) = hit P A f := by
  have hB : hit P B (hit P A f) ≤ hit P A f := by
    apply hit_le (fun _ _ => le_rfl)
    exact fun _ hx => (step_again (mt (@h _) hx)).symm.le
  apply le_antisymm
  · refine le_trans ((hit P B).mono ?_) hB
    apply hit_le
    · exact fun _ hx => (stop_here hx).symm.le
    · intro x hx
      rw [step_again hx]
      by_cases hxB : x ∈ B
      · rw [trace_apply hxB]
        exact P.mono hB x
      · exact le_trans (le_of_eq (if_neg hxB)) bot_le
  · apply hit_le
    · intro x hx
      rw [stop_here (h hx), stop_here hx]
    · intro x hx
      by_cases hxB : x ∈ B
      · conv_rhs => rw [stop_here hxB, step_again hx, trace_apply hxB]
      · exact (step_again hxB).symm.le

/-- Restricting observations twice gives the direct first return. -/
theorem trace_trace (P : Step ι) (h : A ⊆ B) : trace (trace P B) A = trace P A := by
  apply OrderHom.ext
  funext f x
  by_cases hx : x ∈ A
  · rw [trace_apply hx, trace_apply (h hx), hit_hit h, trace_apply hx]
  · simp only [trace, OrderHom.coe_mk, if_neg hx]

/-- A kernel on a labelled support is unchanged by observing its own states. -/
@[ext] structure Kernel (ι : Type) where
  support : Set ι
  step : Step ι
  fixed : trace step support = step

namespace Kernel

def restrict (K : Kernel ι) (A : Set ι) : Kernel ι :=
  ⟨A, trace K.step A, trace_trace K.step (Set.Subset.refl A)⟩

instance : PartialOrder (Kernel ι) where
  le K L := K.support ⊆ L.support ∧ K.step = trace L.step K.support
  le_refl K := ⟨Set.Subset.refl _, K.fixed.symm⟩
  le_trans K L M h g := ⟨h.1.trans g.1, by rw [h.2, g.2, trace_trace _ h.1]⟩
  le_antisymm K L h g := by
    have e := Set.Subset.antisymm h.1 g.1
    exact Kernel.ext e (by rw [h.2, e, L.fixed])

variable {K L U : Kernel ι}

/-- A return to the indicated support occurs almost surely. -/
def Stochastic (K : Kernel ι) : Prop := ∀ x ∈ K.support, K.step ⊤ x = ⊤

def Completion (K L M : Kernel ι) : Prop :=
  M.support = K.support ∪ L.support ∧ K ≤ M ∧ L ≤ M

private theorem intermediate (h : K ≤ U) (hA : K.support ⊆ A) : K ≤ U.restrict A :=
  ⟨hA, h.2.trans (trace_trace U.step hA).symm⟩

/-- An upper bound always yields a completion by censoring to the union. -/
theorem compress (h : K ≤ U) (g : L ≤ U) :
    Completion K L (U.restrict (K.support ∪ L.support)) ∧
    U.restrict (K.support ∪ L.support) ≤ U :=
  ⟨⟨rfl, intermediate h Set.subset_union_left, intermediate g Set.subset_union_right⟩,
    Set.union_subset h.1 g.1, rfl⟩

private theorem sure_return (h : K ≤ U) (s : K.Stochastic) (hx : x ∈ K.support) :
    U.step ⊤ x = ⊤ := by
  apply top_unique
  have he := s x hx
  rw [h.2, trace_apply hx] at he
  exact he.symm.le.trans (U.step.mono le_top x)

/-- If both given kernels are stochastic, so is every completion on the union. -/
theorem Completion.stochastic (h : Completion K L U) (s : K.Stochastic) (t : L.Stochastic) :
    U.Stochastic := by
  intro x hx
  rw [h.1] at hx
  exact hx.elim (sure_return h.2.1 s) (sure_return h.2.2 t)

private theorem pair_upper : U ∈ upperBounds ({K, L} : Set (Kernel ι)) ↔ K ≤ U ∧ L ≤ U := by
  simp

private theorem eq_of_same_support (h : K ≤ U) (e : K.support = U.support) : K = U :=
  Kernel.ext e (by rw [h.2, e, U.fixed])

/-- A global join exists exactly when the two labelled kernels admit a unique
completion on the union. Distinct completions there are incomparable. -/
theorem join_iff_unique_completion (K L : Kernel ι) :
    (∃ J, IsLUB ({K, L} : Set (Kernel ι)) J) ↔ ∃! M, Completion K L M := by
  constructor
  · rintro ⟨J, hJ⟩
    obtain ⟨h, g⟩ := pair_upper.mp hJ.1
    obtain ⟨hc, hc'⟩ := compress h g
    have e := le_antisymm (hJ.2 (pair_upper.mpr hc.2)) hc'
    rw [← e] at hc
    exact ⟨J, hc, fun M hm => (eq_of_same_support (hJ.2 (pair_upper.mpr hm.2))
      (hc.1.trans hm.1.symm)).symm⟩
  · rintro ⟨J, hJ, hu⟩
    refine ⟨J, pair_upper.mpr hJ.2, ?_⟩
    intro M hM
    obtain ⟨h, g⟩ := pair_upper.mp hM
    obtain ⟨hc, hc'⟩ := compress h g
    exact (hu _ hc).symm.le.trans hc'

/-- The same criterion inside a specified class. It suffices that the class
be closed under those restrictions that return with probability one.
This distinguishes a join among stochastic matrices from a join among all
monotone operators. -/
theorem join_in_class_iff_unique_completion (C : Kernel ι → Prop)
    (closed : ∀ M A, C M → A ⊆ M.support → (M.restrict A).Stochastic → C (M.restrict A))
    (s : K.Stochastic) (t : L.Stochastic) :
    (∃ J, C J ∧ K ≤ J ∧ L ≤ J ∧ ∀ M, C M → K ≤ M → L ≤ M → J ≤ M) ↔
      ∃! M, C M ∧ Completion K L M := by
  have within (M : Kernel ι) (hm : C M) (h : K ≤ M) (g : L ≤ M) :
      C (M.restrict (K.support ∪ L.support)) :=
    closed M _ hm (Set.union_subset h.1 g.1) ((compress h g).1.stochastic s t)
  constructor
  · rintro ⟨J, hj, h, g, least⟩
    obtain ⟨hc, hc'⟩ := compress h g
    have e := le_antisymm (least _ (within J hj h g) hc.2.1 hc.2.2) hc'
    rw [← e] at hc
    refine ⟨J, ⟨hj, hc⟩, ?_⟩
    rintro M ⟨hm, he⟩
    exact (eq_of_same_support (least M hm he.2.1 he.2.2) (hc.1.trans he.1.symm)).symm
  · rintro ⟨J, ⟨hj, he⟩, unique⟩
    refine ⟨J, hj, he.2.1, he.2.2, ?_⟩
    intro M hm h g
    obtain ⟨hc, hc'⟩ := compress h g
    exact (unique _ ⟨within M hm h g, hc⟩).symm.le.trans hc'

end Kernel
end MarkovTraces.FirstReturn
