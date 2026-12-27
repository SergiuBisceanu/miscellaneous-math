import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous arguments along a family of paths

Use a finite subdivision for one path, then Mathlib's lifting lemma for families.
-/

open Topology unitInterval

namespace MoorePods

/-- Lift a path from 1. Adjacent local arguments differ at the join by a period. -/
private theorem lift_path (p : I → Circle) (hp : Continuous p) (h0 : p 0 = 1) :
    ∃ g : I → ℝ, Continuous g ∧ g 0 = 0 ∧ ∀ t, Circle.exp (g t) = p t := by
  choose q hq hmap using isLocalHomeomorph_circleExp
  obtain ⟨t, start, mono, ⟨N, stop⟩, sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun r ↦ (q r).open_target.preimage hp) fun s _ ↦ by
        refine Set.mem_iUnion.mpr ⟨(p s : ℂ).arg, ?_⟩
        have h := (q _).map_source (hq (p s : ℂ).arg)
        rwa [← hmap, Circle.exp_arg] at h
  suffices ∀ n : ℕ, ∃ g : I → ℝ, ContinuousOn g (Set.Iic (t n)) ∧ g 0 = 0 ∧
      ∀ s ≤ t n, Circle.exp (g s) = p s by
    obtain ⟨g, hg, hz, he⟩ := this N
    rw [stop _ le_rfl] at hg he
    exact ⟨g, continuousOn_univ.mp (hg.mono fun s _ ↦ Set.mem_Iic.mpr (unitInterval.le_one s)),
      hz, fun s ↦ he s (unitInterval.le_one s)⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ ↦ 0, continuousOn_const, rfl, fun s hs ↦ ?_⟩
    rw [start] at hs
    rw [le_antisymm hs bot_le, h0, Circle.exp_zero]
  | succ n ih =>
    obtain ⟨g, hg, hz, he⟩ := ih
    obtain ⟨r, hr⟩ := sub n
    let u (s : I) := (q r).symm (p s)
    have hu : ContinuousOn u (Set.Icc (t n) (t (n + 1))) :=
      (q r).continuousOn_symm.comp hp.continuousOn hr
    have hu' (s : I) (hs : s ∈ Set.Icc (t n) (t (n + 1))) : Circle.exp (u s) = p s := by
      rw [hmap r]
      exact (q r).right_inv (hr hs)
    refine ⟨fun s ↦ if s ≤ t n then g s else g (t n) + (u s - u (t n)),
      .if ?_ (hg.mono ?_) ((continuousOn_const.add (hu.sub continuousOn_const)).mono ?_),
      by dsimp only; rw [if_pos (show (0 : I) ≤ t n from bot_le), hz], fun s hs ↦ ?_⟩
    · intro s hs
      cases frontier_Iic_subset _ hs.2
      rw [sub_self, add_zero]
    · intro s hs
      exact isClosed_Iic.closure_subset_iff.mpr (Set.Subset.refl _) hs.2
    · intro s hs
      have h := hs.2
      simp only [not_le] at h
      exact ⟨closure_lt_subset_le continuous_const continuous_subtype_val h, hs.1⟩
    · dsimp only
      split_ifs with h
      · exact he _ h
      · rw [Circle.exp_add, Circle.exp_sub, he _ le_rfl, hu' s ⟨le_of_not_ge h, hs⟩,
            hu' _ ⟨le_rfl, mono n.le_succ⟩, mul_div_cancel]

/-- Lift the argument continuously from zero. On paths avoiding the branch cut
the lift is simply the principal argument. -/
theorem lift_angle {X : Type} [TopologicalSpace X] (f : unitInterval × X → ℂ)
    (hf : Continuous f) (hn : ∀ p, f p ≠ 0) (h0 : ∀ x, f (0, x) = 1) :
    ∃ a : X → ℝ, Continuous a ∧
      (∀ x, Circle.exp (a x) = Circle.exp (Complex.arg (f (1, x)))) ∧
      ∀ x, (∀ t : unitInterval, f (t, x) ∈ Complex.slitPlane) →
        a x = Complex.arg (f (1, x)) := by
  let p (z : I × X) := Circle.exp (f z).arg
  have hp : Continuous p := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact AddCircle.homeomorphCircle'.continuous.continuousAt.comp
      ((Complex.continuousAt_arg_coe_angle (hn z)).comp hf.continuousAt)
  choose g hg hz he using fun x ↦ lift_path (fun t ↦ p (t, x))
    (hp.comp (Continuous.prodMk_left x)) (by simp [p, h0])
  let G (z : I × X) := g z.2 z.1
  have sep := T2Space.isSeparatedMap (Circle.exp : ℝ → Circle)
  have hc : Continuous G :=
    isLocalHomeomorph_circleExp.continuous_lift sep ⟨p, hp⟩
      (funext fun z ↦ he z.2 z.1) (by simp only [G, hz]; exact continuous_const) hg
  refine ⟨fun x ↦ g x 1, hc.comp (Continuous.prodMk_right 1), fun x ↦ he x 1, ?_⟩
  intro x hx
  have ha : Continuous (fun t : I ↦ (f (t, x)).arg) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (Complex.continuousAt_arg (hx t)).comp (f := f ∘ (fun s : I ↦ (s, x)))
        (hf.comp (Continuous.prodMk_left x)).continuousAt
  have eq := sep.eq_of_comp_eq isLocalHomeomorph_circleExp.isLocallyInjective (hg x) ha
    (funext (he x)) 0 (by simp [hz, h0])
  exact congrFun eq 1

end MoorePods
