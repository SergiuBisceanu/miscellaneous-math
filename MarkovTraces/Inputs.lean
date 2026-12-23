import MarkovTraces.Stochastic

/-! The two three-state chains. The private state is indexed by none. -/
noncomputable section
namespace MarkovTraces

abbrev State := Option (Fin 2)

def input (T : Fin 2 → Fin 2 → ℝ) (c u : Fin 2 → ℝ) (h : ℝ) : State → State → ℝ
  | some i, some j => T i j - c i * u j
  | some i, none => c i
  | none, some j => (1-h) * u j
  | none, none => h

def left (d : Data (Fin 2)) := input d.T d.c d.u d.a
def right (d : Data (Fin 2)) := input d.T d.f d.v d.b

def weight (h : ℝ) : State → ℝ
  | none => 1 / (1-h)
  | some _ => 1

def Regular (h : ℝ) (P : State → State → ℝ) : Prop :=
  (∀ i j, 0 < P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧
  (∀ i, 0 < weight h i) ∧ (∀ i j, weight h i * P i j = weight h j * P j i)

def shared (P : State → State → ℝ) (i j : Fin 2) : ℝ :=
  step (P (some i) (some j)) (P (some i) none) (P none none) (P none (some j))

theorem shared_input (T : Fin 2 → Fin 2 → ℝ) (c u : Fin 2 → ℝ)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) : shared (input T c u h) = T := by
  funext i j
  have ht := sub_ne_zero.mpr h1.ne'
  simp only [shared, input, step_eq h0 h1]
  field_simp
  ring

theorem family_overlap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    shared (left (family h)) = (family h).T ∧ shared (right (family h)) = (family h).T :=
  ⟨shared_input _ _ _ h0.le h1, shared_input _ _ _ h0.le h1⟩

theorem family_normalized (h : ℝ) : Normalized (family h) := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [Fin.sum_univ_two, family]
  all_goals norm_num [Fin.sum_univ_two, family]

private theorem regular_input {h : ℝ} (h0 : 0 < h) (h1 : h < 1)
    (T : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → ℝ) (ht : ∀ i, ∑ j, T i j = 1)
    (hu : ∑ j, u j = 1) (hp : ∀ i, 0 < u i)
    (hs : ∀ i j, T i j = T j i) (hr : ∀ i j, u i * u j < T i j) :
    Regular h (input T u u h) := by
  have hl := sub_pos.mpr h1
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · cases i <;> cases j
    · exact h0
    · exact mul_pos hl (hp _)
    · exact hp _
    · exact sub_pos.mpr (hr _ _)
  · rw [Fintype.sum_option]
    cases i <;> simp only [input, Finset.sum_sub_distrib, ← Finset.mul_sum, ht, hu] <;> ring
  · cases i <;> simp only [weight] <;> positivity
  · cases i <;> cases j <;> simp only [weight, input, one_mul]
    · field_simp
    · field_simp
    · rw [hs, mul_comm]

theorem family_regular (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Regular h (left (family h)) ∧ Regular h (right (family h)) := by
  obtain ⟨ht, hu, hv⟩ := family_normalized h
  have hs : ∀ i j, (family h).T i j = (family h).T j i := by
    intro i j
    simp [family, eq_comm]
  constructor
  · apply regular_input h0 h1 _ (family h).u ht hu _ hs
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [family]
    · intro i
      fin_cases i <;> norm_num [family]
  · apply regular_input h0 h1 _ (family h).v ht hv _ hs
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [family]
    · intro i
      fin_cases i <;> norm_num [family]

end MarkovTraces
