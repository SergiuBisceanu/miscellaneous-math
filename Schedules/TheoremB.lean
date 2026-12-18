import Schedules.Motions
import Schedules.CutGrid
import Schedules.Routing
import Schedules.Lower

/-! The two bounds use the same quotient, fitting condition and cost. -/
noncomputable section
namespace Schedules
open scoped NNReal
variable {n : ℕ} [NeZero n]

namespace Upper
open Set

omit [NeZero n] in
theorem FiniteCharts.continuous {X : Type} [TopologicalSpace X] {g : X → Binary n}
    (h : FiniteCharts g) : Continuous g := by
  obtain ⟨ι,hi,A,hc,hcov,hu⟩ := h
  have ha : LocallyFinite A :=
    fun _ => ⟨univ, Filter.univ_mem, (finite_univ (α := ι)).subset (subset_univ _)⟩
  apply ha.continuous (iUnion_eq_univ_iff.mpr hcov) hc
  intro i
  obtain ⟨S, R, hr, hq⟩ := hu i
  apply continuousOn_iff_continuous_restrict.mpr
  rw [show (A i).restrict g = (fun f => q ⟨S, R f⟩) from funext fun f => (hq f).symm]
  exact continuous_q.comp (continuous_sigmaMk.comp hr)

/-- On the boundary of the parameter cube the initial cut disappears. -/
theorem prescribed_signs {ι : Type} [Fintype ι] [Nonempty ι]
    {D : ι → Box n} (w : GridWalls D) :
    ∃ g : DataCube ι → Binary n, Continuous g ∧ FiniteCharts g ∧
      ∀ z, Lower.Prescribes D z (g z) ∧ cost (g z) ≤ Fintype.card ι ∧
        (Strong Finset.univ 1 z → cost (g z) < Fintype.card ι) := by
  obtain ⟨T,F,hs,hl,hf,hc,hb⟩ := full_routing w
  obtain ⟨g,hg,hcost,hbox⟩ := cut_grid T F hs hl
  refine ⟨g,hg.continuous,hg,fun z => ⟨?_,(hcost z).trans (hc z),
    fun hz => (hcost z).trans_lt (hb z hz)⟩⟩
  intro b s hbs j hj
  obtain ⟨x,hx,hb'⟩ := overlap_point (part_corners hbs).1 (w.positive j) hj
  have eq := (hbox z b s hbs x hb').2
  constructor <;> intro he
  · rw [← eq, hf j (Finset.mem_univ _) z x hx (by rw [he]; norm_num)]
    norm_num [he]
  · rw [← eq, hf j (Finset.mem_univ _) z x hx (by rw [he]; norm_num)]
    norm_num [he]

theorem sign_choice (m : ℕ) [NeZero m] : SignChoice n m := by
  obtain ⟨g,_,hg,h⟩ := prescribed_signs (tile_walls (n := n) (m := m))
  exact ⟨g,hg,fun z => ⟨(h z).1,(h z).2.1.trans_eq card_index⟩⟩

theorem upper_bound (L : ℝ≥0) : UpperBound n L :=
  upper_of_signs L 0 (canMove 0) (sign_choice _)

end Upper

open Upper

/-- A budget only restricts the Lipschitz subspace. The selector is global. -/
def Budgets (n : ℕ) (L : ℝ≥0) : Set ℕ :=
  {d | ∃ h : Maps n → Binary n, Continuous h ∧ (∀ f : Maps n, Fits binaryCover f (h f)) ∧
    ∀ f : Maps n, LipschitzWith L f → cost (h f) ≤ d}

/-- Theorem B. The minimum over all selectors is attained with fitting lifts. -/
theorem theorem_B (n : ℕ) [NeZero n] (L : ℝ≥0) :
    IsLeast (Budgets n L) ((⌊(L : ℝ)⌋₊ + 1)^n) ∧ UpperBound n L := by
  have hu := upper_bound (n := n) L
  refine ⟨⟨?_,?_⟩,hu⟩
  · obtain ⟨h,hc,hf,_,hd⟩ := hu
    exact ⟨h,hc,hf,hd⟩
  · rintro d ⟨h,hc,hf,hd⟩
    obtain ⟨f,hl,hm⟩ := Lower.lower_bound L h hc hf
    exact hm.trans (hd f hl)

end Schedules
