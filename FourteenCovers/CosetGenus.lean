import FourteenCovers.AllLevels
import TriangularFiniteness.TheoremB

/-!
## The genus of a coset action

Use the left action on G/H with the identity coset as origin.
The genus is the natural number calculated from the three permutations.
The Euler inequality and parity theorem for transitive triples give the
cycle formula used by the lifting argument.
-/

namespace FourteenCovers.Coset
open TriangularFiniteness TriangularFiniteness.ProductAction
noncomputable section

variable {G : Type} [Group G]

/-- The rational cycle sum agrees with the real reciprocal-period sum. -/
theorem cycles_cast {n : ℕ} (a : Equiv.Perm (Fin n)) :
    (AllLevels.cycles a : ℝ) = cycleCount a := by
  simp [AllLevels.cycles,cycleCount]

/-- The same sum counts the cyclic orbits, with fixed letters included. -/
theorem cycles_orbits {n : ℕ} (a : Equiv.Perm (Fin n)) :
    AllLevels.cycles a =
      (Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers a) (Fin n))) : ℚ) := by
  apply Rat.cast_injective (α := ℝ)
  rw [cycles_cast, cycle_orbits, Rat.cast_natCast]

theorem genus_formula (A : Action G) (t : Fin 3 → G) (prod : t 0 * t 1 * t 2 = 1)
    (gen : Subgroup.closure (Set.range t) = ⊤) :
    2 * (TheoremB.genus A t : ℚ) - 2 = (A.n : ℚ) - AllLevels.cycles (A.act (t 0))
      - AllLevels.cycles (A.act (t 1)) - AllLevels.cycles (A.act (t 2)) := by
  have he := TheoremB.hurwitz A t prod gen
  rw [Hurwitz, Fin.sum_univ_three] at he
  apply Rat.cast_injective (α := ℝ)
  push_cast
  rw [cycles_cast, cycles_cast, cycles_cast]
  linarith

variable [Finite G] (H : Subgroup G)

def number : (G ⧸ H) ≃ Fin H.index := by
  letI := Fintype.ofFinite (G ⧸ H)
  exact Fintype.equivFinOfCardEq (by rw [H.index_eq_card, Nat.card_eq_fintype_card])

def coset (g : G) : Fin H.index := number H (QuotientGroup.mk g)

theorem onto : Function.Surjective (coset H) :=
  (number H).surjective.comp QuotientGroup.mk_surjective

theorem coset_eq (x y : G) : coset H x = coset H y ↔ x⁻¹*y ∈ H :=
  (number H).injective.eq_iff.trans QuotientGroup.eq

def perm : G →* Equiv.Perm (Fin H.index) :=
  (number H).permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H))

theorem perm_coset (g x : G) : perm H g (coset H x) = coset H (g*x) := by
  change number H (g • (number H).symm (number H (QuotientGroup.mk x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem perm_ker : (perm H).ker = H.normalCore := by
  rw [Subgroup.normalCore_eq_ker]
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  change (number H).permCongrHom _ = 1 ↔ _
  rw [← map_one (number H).permCongrHom, (number H).permCongrHom.injective.eq_iff]

theorem stabilizer (g : G) : perm H g (coset H 1) = coset H 1 ↔ g ∈ H := by
  rw [perm_coset, mul_one, eq_comm, coset_eq, inv_one, one_mul]

theorem transitive (x : Fin H.index) : ∃ g, perm H g (coset H 1) = x := by
  obtain ⟨g,rfl⟩ := onto H x
  exact ⟨g,by rw [perm_coset,mul_one]⟩

def action : Action G where
  n := H.index
  act := perm H
  pos := (coset H 1).pos
  trans x y := by
    obtain ⟨u,rfl⟩ := onto H x
    obtain ⟨v,rfl⟩ := onto H y
    exact ⟨v*u⁻¹, by rw [perm_coset,inv_mul_cancel_right]⟩

variable (t : Fin 3 → G)

def genus (t : Fin 3 → G) (H : Subgroup G) : ℕ := TheoremB.genus (action H) t

/-- The sheets of the subgroup with the computed genus. -/
def sheets (prod : t 0 * t 1 * t 2 = 1) (gen : Subgroup.closure (Set.range t) = ⊤) :
    AllLevels.Sheets H (genus t H) where
  n := H.index
  origin := coset H 1
  action := perm H
  stabilizer := stabilizer H
  transitive := transitive H
  x := t 0
  y := t 1
  z := t 2
  rh := genus_formula _ _ prod gen

end
end FourteenCovers.Coset
