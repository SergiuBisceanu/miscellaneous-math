import TriangularFiniteness.EulerBound
import TriangularFiniteness.CycleParity
import TriangularFiniteness.TriangleAlternative

/-!
## Theorem B for transitive marked actions

The genus is a natural number computed from the three permutations
alone. The sign of their product gives integrality, and transitivity
gives nonnegativity. The bounds are uniform over all finite collections
of levels, all groups with the stated projective inclusions and all
transitive actions, including actions with nontrivial kernel.
-/

namespace TriangularFiniteness.ProductAction.TheoremB
noncomputable section

open DVR

/-- Count all cycles of the three marked permutations, including fixed letters. -/
def totalCycles (m : Tower.Labelled) : ℕ :=
  ∑ i, Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (m.2 i)) (Fin m.1)))

/-- The combinatorial genus of a transitive product-one triple. -/
def markedGenus (m : Tower.Labelled) : ℕ := (m.1 + 2 - totalCycles m) / 2

variable {G J : Type} [Group G]

def genus (A : Action G) (t : Fin 3 → G) : ℕ := markedGenus (marked A t)

theorem cycle_sum (A : Action G) (t : Fin 3 → G) :
    (totalCycles (marked A t) : ℝ) = ∑ i, cycleCount (A.act (t i)) := by
  rw [totalCycles, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => (cycle_orbits (A.act (t i))).symm

/-- Neither subtraction nor division loses any terms. -/
theorem genus_identity (A : Action G) (t : Fin 3 → G) (h : t 0 * t 1 * t 2 = 1)
    (gen : Subgroup.closure (Set.range t) = ⊤) :
    2 * genus A t + totalCycles (marked A t) = A.n + 2 := by
  have hb : totalCycles (marked A t) ≤ A.n + 2 := euler_bound A t h gen
  have hp := congrArg A.act h
  rw [map_mul, map_mul, map_one] at hp
  obtain ⟨k, hk⟩ := cycle_parity _ _ _ hp
  rw [← Fin.sum_univ_three (fun i => cycleCount (A.act (t i))), ← cycle_sum] at hk
  have hi : (A.n : ℤ) + 2 - totalCycles (marked A t) = 2 * k := by exact_mod_cast hk
  change 2 * ((A.n + 2 - totalCycles (marked A t)) / 2) + _ = _
  omega

theorem hurwitz (A : Action G) (t : Fin 3 → G) (h : t 0 * t 1 * t 2 = 1)
    (gen : Subgroup.closure (Set.range t) = ⊤) :
    Hurwitz A t (genus A t) := by
  have he := congrArg (Nat.cast : ℕ → ℝ) (genus_identity A t h gen)
  push_cast at he
  rw [Hurwitz, ← cycle_sum]
  linarith

theorem hurwitz_iff (A : Action G) (t : Fin 3 → G) (h : t 0 * t 1 * t 2 = 1)
    (gen : Subgroup.closure (Set.range t) = ⊤) (g : ℕ) :
    Hurwitz A t g ↔ g = genus A t := by
  have he := hurwitz A t h gen
  refine ⟨fun hg => ?_, fun h' => h'.symm ▸ he⟩
  unfold Hurwitz at hg he
  have : (g : ℝ) = genus A t := by linarith
  exact_mod_cast this

variable {L : J → Level} {t : Fin 3 → G}

/-- The absolute effective degree bound of Theorem B. -/
theorem degree_bound [Finite J] (D : Data L t) (A : Action G) :
    (A.n : ℝ) ≤ max ((2 : ℝ) ^ (2 ^ 226 : ℕ)) (168 * ((genus A t : ℝ) - 1)) := by
  letI := Fintype.ofFinite J
  exact DVR.degree_bound D A (genus A t) (hurwitz A t D.product D.gen)

/-- The constant is independent of every datum other than ε. -/
theorem genus_bound (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H I : Type} [Group H] [Finite I] {F : I → Level}
      {x : Fin 3 → H}, Data F x → ∀ A : Action H,
      (A.n : ℝ) / 42 - B * (A.n : ℝ) ^ ((4 : ℝ) / 5 + ε) ≤ 2 * (genus A x : ℝ) - 2 := by
  obtain ⟨B,hB,bound⟩ := DVR.genus_bound ε he
  refine ⟨B,hB,?_⟩
  intro H I _ _ F x d A
  letI := Fintype.ofFinite I
  exact bound d A (genus A x) (hurwitz A x d.product d.gen)

/-- Markings count distinct triples of permutations on labelled letters.
Different choices of levels and of the presenting group give one marking
when the three permutations agree. -/
def realizable (m : Tower.Labelled) : Prop :=
  ∃ (H I : Type) (_ : Group H) (_ : Finite I) (F : I → Level)
    (x : Fin 3 → H) (_ : Data F x) (A : Action H), marked A x = m

theorem finite_markings (g : ℕ) :
    Set.Finite {m : Tower.Labelled | realizable m ∧ markedGenus m ≤ g} := by
  apply (DVR.finite_markings g).subset
  rintro m ⟨⟨H,I,hg,hi,F,x,d,A,rfl⟩,hle⟩
  exact ⟨H,I,hg,Fintype.ofFinite I,F,x,d,A,genus A x,hle,hurwitz A x d.product d.gen,rfl⟩

/-- The finite set itself, with no auxiliary levels attached to its elements. -/
def markedActions (g : ℕ) : Finset Tower.Labelled := (finite_markings g).toFinset

theorem mem_markedActions (g : ℕ) (m : Tower.Labelled) :
    m ∈ markedActions g ↔ realizable m ∧ markedGenus m ≤ g :=
  Set.Finite.mem_toFinset _

theorem marked_mem [Finite J] (D : Data L t) (A : Action G) (g : ℕ) :
    marked A t ∈ markedActions g ↔ genus A t ≤ g := by
  rw [mem_markedActions]
  exact and_iff_right ⟨G,J,inferInstance,inferInstance,L,t,D,A,rfl⟩

/-- Finiteness with all presenting data quantified inside the set. -/
theorem finite_marked_actions (g : ℕ) :
    Set.Finite {m : Tower.Labelled | ∃ (H I : Type) (_ : Group H) (_ : Finite I)
      (F : I → Level) (x : Fin 3 → H) (_ : Data F x) (A : Action H),
      genus A x ≤ g ∧ marked A x = m} := by
  apply (finite_markings g).subset
  rintro m ⟨H,I,hg,hi,F,x,d,A,hle,rfl⟩
  exact ⟨⟨H,I,hg,hi,F,x,d,A,rfl⟩,hle⟩

def cutoff (g : ℕ) : ℕ := max (2 ^ (2 ^ 226 : ℕ)) (168 * (g - 1))

theorem degree_bound_nat [Finite J] (D : Data L t) (A : Action G) :
    A.n ≤ cutoff (genus A t) := by
  have hh : (genus A t : ℝ) - 1 ≤ ((genus A t - 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (genus A t) with h | h
    · simp [h]
    · rw [Nat.cast_sub h, Nat.cast_one]
  have hb := (degree_bound D A).trans (max_le_max_left _ (mul_le_mul_of_nonneg_left hh
    (by norm_num : (0 : ℝ) ≤ 168)))
  unfold cutoff
  exact_mod_cast hb

theorem degree_marked {g : ℕ} {m : Tower.Labelled} (hm : m ∈ markedActions g) :
    m.1 ≤ cutoff g := by
  obtain ⟨⟨H,I,hg,hi,F,x,d,A,rfl⟩,hle⟩ := (mem_markedActions g m).mp hm
  exact (degree_bound_nat d A).trans (max_le_max le_rfl (Nat.mul_le_mul_left _
    (Nat.sub_le_sub_right hle _)))

private theorem last_perm {m : Tower.Labelled} (hm : realizable m) :
    m.2 2 = (m.2 0 * m.2 1)⁻¹ := by
  obtain ⟨H,I,hg,hi,F,x,d,A,rfl⟩ := hm
  apply eq_inv_of_mul_eq_one_right
  change A.act (x 0) * A.act (x 1) * A.act (x 2) = 1
  rw [← map_mul, ← map_mul, d.product, map_one]

/-- At each degree two permutations determine the third. This estimate
counts labelled triples before taking simultaneous conjugacy classes. -/
theorem card_markedActions (g : ℕ) :
    (markedActions g).card ≤ ∑ n : Fin (cutoff g + 1), n.val.factorial ^ 2 := by
  let P := Σ n : Fin (cutoff g + 1), Equiv.Perm (Fin n.val) × Equiv.Perm (Fin n.val)
  let recover : P → Tower.Labelled :=
    fun p => ⟨p.1.val, ![p.2.1, p.2.2, (p.2.1 * p.2.2)⁻¹]⟩
  let encode : markedActions g → P := fun m =>
    ⟨⟨m.val.1, Nat.lt_succ_of_le (degree_marked m.property)⟩, m.val.2 0, m.val.2 1⟩
  have he (m : markedActions g) : recover (encode m) = m.val := by
    obtain ⟨⟨n,t⟩,hm⟩ := m
    change (⟨n, ![t 0,t 1,(t 0*t 1)⁻¹]⟩ : Tower.Labelled) = ⟨n,t⟩
    congr 1
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact (last_perm ((mem_markedActions g _).mp hm).1).symm
  have hi : Function.Injective encode := fun m n h =>
    Subtype.ext ((he m).symm.trans ((congrArg recover h).trans (he n)))
  have hb := Fintype.card_le_of_injective encode hi
  simpa only [P, Fintype.card_coe, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_fin, pow_two] using hb

end
end TriangularFiniteness.ProductAction.TheoremB
