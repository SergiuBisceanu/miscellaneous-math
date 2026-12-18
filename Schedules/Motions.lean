import Schedules.MotionGlue
import Schedules.MotionLaws

/-!
# The motions joining two families of reduced schedules

The three stages are paths through the same family of mixed arrays, with
parameters (1,b,0), (1,1,t) and (a,1,1). At the internal joins the arrays
already coincide. At the two outer ends the extra slots disappear in the
quotient. The extension has fixed charts on a locally finite closed cover
obtained by intersecting the original two covers.
-/

noncomputable section
namespace Schedules.Upper
open Set

variable {n : ℕ} (k : Fin n) {S T : Maps n → Binary n}

namespace Motion

def motions (hs : HasCharts S) (ht : HasCharts T) : Motions k S T where
  start z := mix k 1 z.2 0 (S z.1) (T z.1)
  middle z := mix k 1 1 z.2 (S z.1) (T z.1)
  finish z := mix k z.2 1 1 (S z.1) (T z.1)
  continuous_start := continuous_mix k hs ht continuous_const continuous_snd continuous_const
  continuous_middle := continuous_mix k hs ht continuous_const continuous_const continuous_snd
  continuous_finish := continuous_mix k hs ht continuous_snd continuous_const continuous_const
  at_start _ := Motion.at_start k _ _
  at_first _ := rfl
  at_second _ := rfl
  at_finish _ := Motion.at_finish k _ _
  start_source _ _ _ _ h := (Motion.start_source k h).refines
  middle_source _ _ := Motion.middle_source k _ _ _
  finish_source _ _ _ _ h := (Motion.finish_source k h).refines

private theorem phase_full {d : ℝ} (hd : 0 < d) {x : ℝ} (hx : d ≤ x) :
    phase hd x = 1 :=
  projIcc_of_right_le zero_le_one ((one_le_div hd).mpr hx)

/-- On the successive thirds exactly one of these three parameters moves. -/
theorem extend_eq_mix (hs : HasCharts S) (ht : HasCharts T) {d : ℝ} (hd : 0 < d)
    (m : ℕ) [NeZero m] :
    (motions k hs ht).extend hd m =
      fun f => mix k (phase hd (margin m f - d)) (phase hd (4*d - margin m f))
        (phase hd (3*d - margin m f)) (S f) (T f) := by
  funext f
  unfold Motions.extend
  split_ifs with h h'
  · rw [phase_full hd (show d ≤ margin m f - d by linarith),
      phase_zero hd (show 3*d - margin m f ≤ 0 by linarith)]
    rfl
  · rw [phase_full hd (show d ≤ margin m f - d by linarith),
      phase_full hd (show d ≤ 4*d - margin m f by linarith)]
    rfl
  · rw [phase_full hd (show d ≤ 4*d - margin m f by linarith),
      phase_full hd (show d ≤ 3*d - margin m f by linarith)]
    rfl

end Motion

theorem exists_motions (S T : Maps n → Binary n) (hs : HasCharts S) (ht : HasCharts T) :
    ∃ H : Motions k S T, ∀ {d : ℝ} (hd : 0 < d) (m : ℕ) [NeZero m],
      HasCharts (H.extend hd m) := by
  refine ⟨Motion.motions k hs ht, ?_⟩
  intro d hd m hm
  rw [Motion.extend_eq_mix]
  have hc : Continuous (margin (n := n) m) := continuous_margin
  exact Motion.hasCharts_mix k hs ht
    ((continuous_phase hd).comp (hc.sub continuous_const))
    ((continuous_phase hd).comp (continuous_const.sub hc))
    ((continuous_phase hd).comp (continuous_const.sub hc))

/-- The extension step works for arbitrary families having the stated
locally finite closed lifts, without any product-of-quotients assumption. -/
theorem canMove : CanMove k := exists_motions k

end Schedules.Upper
