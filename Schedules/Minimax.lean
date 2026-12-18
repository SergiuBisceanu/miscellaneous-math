import Schedules.TheoremB

/-! The infimum and supremum in Theorem B, taken in the extended naturals.
The supremum for a general selector is allowed to be infinite. -/
noncomputable section
namespace Schedules
open Upper
open scoped NNReal

abbrev Selector (n : ℕ) := {h : Maps n → Binary n //
  Continuous h ∧ ∀ f : Maps n, Fits binaryCover f (h f)}

abbrev Ball (n : ℕ) (L : ℝ≥0) := {f : Maps n // LipschitzWith L f}

/-- Literal minimax formula, including L = 0. -/
theorem minimax (n : ℕ) [NeZero n] (L : ℝ≥0) :
    (⨅ h : Selector n, ⨆ f : Ball n L, (cost (h.val f.val) : ℕ∞)) =
      (((⌊(L : ℝ)⌋₊ + 1)^n : ℕ) : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨h,hc,hf,_,hd⟩ := (theorem_B n L).2
    refine iInf_le_of_le (⟨h,hc,hf⟩ : Selector n) (iSup_le (fun f => ?_))
    exact_mod_cast hd f.val f.property
  · refine le_iInf (fun h => ?_)
    obtain ⟨f,hl,hd⟩ := Lower.lower_bound L h.val h.property.1 h.property.2
    refine le_iSup_of_le (⟨f,hl⟩ : Ball n L) ?_
    exact_mod_cast hd

end Schedules
