import MarkovTraces.Inputs
import MarkovTraces.Scalar
import MarkovTraces.Threshold

/-! The threshold for actual row-stochastic completions. -/
noncomputable section
namespace MarkovTraces

variable {ι : Type} [Fintype ι] {d : Data ι} {M : Joint ι}

/-- The two crossing probabilities are coordinates on the entire solution set. -/
theorem completion_iff (hd : Normalized d) (ha : d.a < 1) (hb : d.b < 1) :
    Completes d M ↔ Feasible d M.r M.s ∧ M = candidate d M.r M.s := by
  constructor
  · intro hm
    obtain ⟨hx, hy, hr, hs⟩ := completion_bounds ha hb hm
    exact candidate_of_traces ha hb hm.1.1 hm.2 hx hy hr hs
  · rintro ⟨hf, he⟩
    obtain ⟨hn, ht⟩ := traces_candidate ha hb hf
    exact he.symm ▸ (show Completes d (candidate d M.r M.s) from ⟨candidate_stochastic hd hn, ht⟩)

def coordinates (hd : Normalized d) (ha : d.a < 1) (hb : d.b < 1) :
    {z : ℝ × ℝ // Feasible d z.1 z.2} ≃ {N : Joint ι // Completes d N} where
  toFun z := ⟨candidate d z.val.1 z.val.2, by
    obtain ⟨hn, ht⟩ := traces_candidate ha hb z.property
    exact ⟨candidate_stochastic hd hn, ht⟩⟩
  invFun N := ⟨(N.val.r, N.val.s), ((completion_iff hd ha hb).mp N.property).1⟩
  left_inv z := Subtype.ext (Prod.ext (recover_candidate ha hb z.property).1
    (recover_candidate ha hb z.property).2)
  right_inv N := Subtype.ext ((completion_iff hd ha hb).mp N.property).2.symm

/-- State the examples directly using the sums of probabilities of returns. -/
def Solution (h : ℝ) (N : Joint (Fin 2)) : Prop :=
  N.Stochastic ∧ Returns (family h) N

theorem solution_iff {h : ℝ} {N : Joint (Fin 2)} (hh : h < 1) :
    Solution h N ↔ Feasible (family h) N.r N.s ∧ N = candidate (family h) N.r N.s := by
  rw [← completion_iff (family_normalized h) hh hh]
  exact and_congr_right (fun hs => returns_iff hs)

theorem solution_of_feasible {h r s : ℝ} (hh : h < 1) (hf : Feasible (family h) r s) :
    Solution h (candidate (family h) r s) := by
  obtain ⟨hn, ht⟩ := traces_candidate hh hh hf
  have hs := candidate_stochastic (family_normalized h) hn
  exact ⟨hs, (returns_iff hs).mpr ht⟩

theorem existence_iff {h : ℝ} (hh : h < 1) :
    (∃ N, Solution h N) ↔ 1 / 9 ≤ h := by
  constructor
  · rintro ⟨N, hN⟩
    exact (threshold_bound ((solution_iff hh).mp hN).1).1
  · intro he
    exact ⟨_, solution_of_feasible hh (threshold_witness he)⟩

theorem unique_at_threshold : ∃! N, Solution (1 / 9) N := by
  have hh : (1 / 9 : ℝ) < 1 := by norm_num
  refine ⟨_, solution_of_feasible hh (threshold_witness le_rfl), ?_⟩
  intro N hN
  obtain ⟨hf, he⟩ := (solution_iff hh).mp hN
  obtain ⟨hr, hs⟩ := (threshold_bound hf).2 rfl
  rwa [hr, hs] at he

theorem positive_square {h : ℝ} (lo : 1 / 9 < h) (hi : h < 1) :
    ∃ b : ℝ, 1 / 3 < b ∧ ∀ r s : ℝ, 1 / 3 < r → r < b → 1 / 3 < s → s < b →
      ∃ N, Solution h N ∧ N.Positive ∧ N.r = r ∧ N.s = s := by
  obtain ⟨b, hb, box⟩ := threshold_box lo hi
  refine ⟨b, hb, fun r s hr hr' hs hs' => ?_⟩
  obtain ⟨hf, hp⟩ := box r s hr hr' hs hs'
  exact ⟨_, solution_of_feasible hi hf, hp, recover_candidate hi hi hf⟩

theorem uniqueness_iff {h : ℝ} (hi : h < 1) :
    (∃! N, Solution h N) ↔ h = 1 / 9 := by
  constructor
  · rintro ⟨M, hm, uniq⟩
    rcases ((existence_iff hi).mp ⟨M, hm⟩).eq_or_lt with he | hl
    · exact he.symm
    obtain ⟨b, hb, box⟩ := positive_square hl hi
    obtain ⟨t, ht, ht'⟩ := exists_between hb
    obtain ⟨w, hw, hw'⟩ := exists_between ht'
    obtain ⟨N, hn, _, rn, _⟩ := box t t ht ht' ht ht'
    obtain ⟨P, hp, _, rp, _⟩ := box w t (ht.trans hw) hw' ht ht'
    rw [uniq _ hn] at rn
    rw [uniq _ hp] at rp
    exact False.elim (hw.ne (rn.symm.trans rp))
  · rintro rfl
    exact unique_at_threshold

/-- Nonuniqueness can occur even if a solution with no direct crossings exists. -/
def separatedData : Data (Fin 2) where
  T := fun _ _ => 1/2
  c := fun _ => 1/4
  f := fun _ => 1/4
  u := fun _ => 1/2
  v := fun _ => 1/2
  a := 1/2
  b := 1/2

theorem separated_not_unique :
    ∃ M N, Completes separatedData M ∧ M.xy = 0 ∧ M.yx = 0 ∧
      Completes separatedData N ∧ 0 < N.xy ∧ M ≠ N := by
  have hd : Normalized separatedData := by
    norm_num [Normalized, separatedData, Fin.sum_univ_two]
  have ha : separatedData.a < 1 := by norm_num [separatedData]
  have hb : separatedData.b < 1 := by norm_num [separatedData]
  have hc : ∀ r s, Feasible separatedData r s → Completes separatedData
      (candidate separatedData r s) := by
    intro r s hf
    obtain ⟨hn, ht⟩ := traces_candidate ha hb hf
    exact ⟨candidate_stochastic hd hn, ht⟩
  refine ⟨_, _, hc 0 0 ?_, ?_, ?_, hc (1/2) (1/2) ?_, ?_, ?_⟩
  all_goals norm_num [Feasible, direct, enterX, enterY, separatedData, candidate]

end MarkovTraces
