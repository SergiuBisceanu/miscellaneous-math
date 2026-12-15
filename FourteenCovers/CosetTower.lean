import FourteenCovers.CosetGenus

/-!
## Projecting cosets and comparing genera

In an equivariant projection the period at a letter is divisible by
the period of its image. Every fibre has the same size, so summing
the reciprocals gives the three inequalities needed for the genus.
-/

namespace FourteenCovers.Coset
open TriangularFiniteness.ProductAction Finset AllLevels
noncomputable section

variable {G : Type} [Group G]

structure Projection (A B : Action G) where
  map : Fin A.n → Fin B.n
  act : ∀ (g : G) x, map (A.act g x) = B.act g (map x)

namespace Projection
variable {A B : Action G} (P : Projection A B)

def fibre (y : Fin B.n) := univ.filter (fun x => P.map x = y)

theorem mem (x : Fin A.n) (y : Fin B.n) : x ∈ P.fibre y ↔ P.map x = y := by
  simp [fibre]

/-- Count a fibre over a point in the image. -/
def degree := (P.fibre (P.map ⟨0,A.pos⟩)).card

theorem degree_pos : 0 < P.degree :=
  card_pos.mpr ⟨_, (P.mem _ _).mpr rfl⟩

theorem card (y : Fin B.n) : (P.fibre y).card = P.degree := by
  obtain ⟨g, hg⟩ := B.trans y (P.map ⟨0,A.pos⟩)
  apply card_bij' (fun x _ => A.act g x) (fun x _ => (A.act g)⁻¹ x)
  · intro x hx
    rw [P.mem, P.act, (P.mem _ _).mp hx, hg]
  · intro x hx
    rw [P.mem, ← map_inv, P.act, map_inv, (P.mem _ _).mp hx, ← hg]
    simp
  · intro x _; simp
  · intro x _; simp

theorem degree_mul : P.degree * B.n = A.n := by
  have he := sum_fiberwise univ P.map (fun _ => (1 : ℕ))
  have hs (y : Fin B.n) : ∑ _x ∈ P.fibre y, (1 : ℕ) = P.degree := by simp [P.card]
  change ∑ y, (∑ _x ∈ P.fibre y, (1 : ℕ)) = _ at he
  simpa [hs, mul_comm] using he

theorem period_dvd (a : G) (x : Fin A.n) :
    Function.minimalPeriod (B.act a) (P.map x) ∣ Function.minimalPeriod (A.act a) x := by
  have h : Function.Semiconj P.map (A.act a) (B.act a) := P.act a
  apply Function.IsPeriodicPt.minimalPeriod_dvd
  exact ((h.iterate_right _ x).symm.trans (congrArg P.map (Function.isPeriodicPt_minimalPeriod _ _)))

private theorem period_pos {n : ℕ} (a : Equiv.Perm (Fin n)) (x : Fin n) :
    0 < Function.minimalPeriod a x := by
  apply Nat.pos_of_dvd_of_pos _ (orderOf_pos a)
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  change (⇑a)^[orderOf a] x = x
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

theorem cycles_le (a : G) :
    cycles (A.act a) ≤ (P.degree : ℚ) * cycles (B.act a) := by
  unfold cycles
  calc
    _ ≤ ∑ x, 1 / (Function.minimalPeriod (B.act a) (P.map x) : ℚ) := by
      exact sum_le_sum fun x _ => one_div_le_one_div_of_le
        (by exact_mod_cast period_pos (B.act a) (P.map x))
        (by exact_mod_cast Nat.le_of_dvd (period_pos (A.act a) x) (P.period_dvd a x))
    _ = _ := by
      rw [← sum_fiberwise univ P.map, mul_sum]
      apply sum_congr rfl
      intro y _
      calc
        _ = ∑ _x ∈ P.fibre y, 1 / (Function.minimalPeriod (B.act a) y : ℚ) :=
          sum_congr rfl fun x hx => by rw [(P.mem _ _).mp hx]
        _ = _ := by rw [sum_const, nsmul_eq_mul, P.card]

theorem genus_le (t : Fin 3 → G) (prod : t 0 * t 1 * t 2 = 1)
    (gen : Subgroup.closure (Set.range t) = ⊤) :
    (P.degree : ℤ) * (2 * (TheoremB.genus B t : ℤ) - 2) ≤ 2 * (TheoremB.genus A t : ℤ) - 2 := by
  have he : (P.degree : ℚ) * B.n = A.n := by exact_mod_cast P.degree_mul
  suffices (P.degree : ℚ) * (2 * (TheoremB.genus B t : ℚ) - 2) ≤
      2 * (TheoremB.genus A t : ℚ) - 2 by exact_mod_cast this
  rw [genus_formula A t prod gen, genus_formula B t prod gen]
  linarith only [he, P.cycles_le (t 0), P.cycles_le (t 1), P.cycles_le (t 2)]

end Projection

variable [Finite G] {L S : Subgroup G}

def forget (h : L ≤ S) : (G ⧸ L) → (G ⧸ S) :=
  Quotient.map' id fun _ _ he =>
    QuotientGroup.leftRel_apply.mpr (h (QuotientGroup.leftRel_apply.mp he))

def projection (h : L ≤ S) : Projection (action L) (action S) where
  map x := number S (forget h ((number L).symm x))
  act g x := by
    obtain ⟨r,rfl⟩ := onto L x
    change number S (forget h ((number L).symm (perm L g (coset L r)))) =
      perm S g (number S (forget h ((number L).symm (coset L r))))
    rw [perm_coset, coset, coset, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (perm_coset S g r).symm

theorem degree_eq (h : L ≤ S) : (projection h).degree = L.relIndex S := by
  apply Nat.mul_right_cancel (coset S 1).pos
  exact (projection h).degree_mul.trans (Subgroup.relIndex_mul_index h).symm

theorem genus_mono (t : Fin 3 → G) (prod : t 0 * t 1 * t 2 = 1)
    (gen : Subgroup.closure (Set.range t) = ⊤) (h : L ≤ S) :
    (L.relIndex S : ℤ) * (2 * (genus t S : ℤ) - 2) ≤ 2 * (genus t L : ℤ) - 2 := by
  rw [← degree_eq h]
  exact (projection h).genus_le t prod gen

theorem tower (t : Fin 3 → G) (prod : t 0 * t 1 * t 2 = 1)
    (gen : Subgroup.closure (Set.range t) = ⊤) : AllLevels.Tower (genus t) := by
  intro L S h
  exact ⟨_,(projection h).degree_pos,(projection h).genus_le t prod gen⟩

end
end FourteenCovers.Coset
