import FourteenCovers.CosetArithmetic

/-!
## The genus gap, including levels above the square

A subgroup that fails to contain the square kernel has index at least p
in its inverse image from the square. Rigidity excludes a genus-zero
image there. Thus the original square gap holds throughout the tower,
with a stronger estimate away from the square.
-/

namespace FourteenCovers.Coset
open CyclotomicSquare.Arithmetic Square AllLevels
noncomputable section

theorem relIndex_sup_normal {G : Type*} [Group G] [Finite G] (H K : Subgroup G)
    [K.Normal] : H.relIndex (H ⊔ K) = H.relIndex K := by
  have e := (Subgroup.relIndex_mul_relIndex (H ⊓ K) H (H ⊔ K) inf_le_left le_sup_left).trans
    (Subgroup.relIndex_mul_relIndex (H ⊓ K) K (H ⊔ K) inf_le_right le_sup_right).symm
  rw [Subgroup.inf_relIndex_left, Subgroup.inf_relIndex_right, Subgroup.relIndex_sup_right,
    mul_comm (H.relIndex K)] at e
  exact Nat.eq_of_mul_eq_mul_left (show 0 < K.relIndex H from
    (Nat.card_pos : 0 < Nat.card (H ⧸ K.subgroupOf H))) e

variable {p n : ℕ} [Fact p.Prime] (hp : 5 < p) (hn : 2 ≤ n)
  (H : Subgroup (GroupAt hp hn))
attribute [local instance] rotation_normal square_normal

theorem projection_index :
    ∃ k ≤ 6 * (n-2), H.relIndex (projSquare hp hn H) = p^k := by
  letI := finite_group hp hn
  rw [projSquare,Subgroup.comap_map_eq,squareMap_ker,relIndex_sup_normal]
  apply (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
  have e : Nat.card ((F hp hn).P 2) = p ^ (6 * (n-2)) :=
    (generators hp hn).level_card (pair hp hn).sign (by decide : 1 ≤ 2) (data hp hn).length
  rw [← e]
  exact Subgroup.relIndex_dvd_card _ _

theorem projection_small (h : ¬ (F hp hn).P 2 ≤ H) :
    p ≤ H.relIndex (projSquare hp hn H) := by
  obtain ⟨k,_,e⟩ := projection_index hp hn H
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero,Subgroup.relIndex_eq_one,projSquare,Subgroup.comap_map_eq,
      squareMap_ker,sup_le_iff] at e
    exact h e.2
  rw [e]
  exact Nat.le_of_dvd (pow_pos (by omega) k) (dvd_pow_self _ hk)

abbrev projGenus :=
  letI := finite_group hp hn
  genus (projTriple hp hn) H

abbrev branches := Nat.card (signedAction hp hn H).Orbits

private theorem seven (hp : 5 < p) : 7 ≤ p := by
  have : p ≠ 6 := fun h => absurd (h ▸ (Fact.out : p.Prime) : Nat.Prime 6) (by decide)
  omega

def squareData : SquareData (F hp hn) (projSquare hp hn H) (projAxes hp hn)
    (projV hp hn H) p (branches hp hn H) (Nat.card (Effective hp hn H))
    (projGenus hp hn (projSquare hp hn H)) := by
  letI := finite_group hp hn
  letI := rotation_simple hp hn
  have size : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  exact Diagram.ofNonzero (fun _ => arithmeticDiagram hp hn H) (F hp hn)
    (projSquare hp hn H) size (seven hp) (rho_faithful hp hn H)
    (product _ _) (projGen hp hn) (projKlein hp hn)
    (square_layer p (F hp hn) (data hp hn).length H (squareMap hp hn)
      (squareMap_ker hp hn) (Congruence.down (data hp hn) (pair hp hn).realization 1))

theorem square_eq (h : (F hp hn).P 2 ≤ H) : projSquare hp hn H = H :=
  Subgroup.comap_map_eq_self (by rw [squareMap_ker]; exact h)

theorem projection_zero : projGenus hp hn (projSquare hp hn H) = 0 ↔ projGenus hp hn H = 0 := by
  letI := finite_group hp hn
  constructor
  · intro hs
    have hh := square_rigid (F hp hn) (data hp hn).length (squareMap hp hn)
      (squareMap_ker hp hn) (Congruence.down (data hp hn) (pair hp hn).realization 1)
      (full hp hn) H hp (squareData hp hn H) hs
    rwa [square_eq hp hn H hh.1] at hs
  · exact (tower _ (product _ _) (projGen hp hn)).down (Subgroup.le_comap_map _ _)

/-- The gap and equality case calculated on the projected stabilizer.
The labels, their orbit set and the effective group all come from H. -/
theorem square_gap (hg : 0 < projGenus hp hn H) :
    p-1 ≤ 2 * projGenus hp hn (projSquare hp hn H) ∧
      (2 * projGenus hp hn (projSquare hp hn H) = p-1 ↔
        Module.finrank (ZMod p) (U hp hn H) = 1 ∧ branches hp hn H = 4 ∧
          Nat.card (Effective hp hn H) = 2) := by
  letI := finite_group hp hn
  have hnz : projGenus hp hn (projSquare hp hn H) ≠ 0 :=
    fun h => hg.ne' ((projection_zero hp hn H).mp h)
  have he : ¬ (F hp hn).P 1 ≤ projSquare hp hn H :=
    fun h => hnz ((tower _ (product _ _) (projGen hp hn)).down h (projKlein hp hn))
  let a := (squareData hp hn H).geometry he
  have hb : branches hp hn H ≠ 2 := fun h => hnz (a.sphere_iff.mpr h)
  obtain ⟨hl,k,hk⟩ := a.hb
  exact a.genus_gap (by omega)

/-- A genuine higher-level cover has genus at least 1 + p(p−3)/2. -/
theorem deep_gap (h : ¬ (F hp hn).P 2 ≤ H) :
    2 + p * (p-3) ≤ 2 * projGenus hp hn H := by
  letI := finite_group hp hn
  have hg : 0 < projGenus hp hn H := Nat.pos_of_ne_zero
    (fun e => h (((arithmetic_iff hp hn H).mp e).1))
  have hs := (square_gap hp hn H hg).1
  have hd := projection_small hp hn H h
  have he : (H.relIndex (projSquare hp hn H) : ℤ) *
      (2 * (projGenus hp hn (projSquare hp hn H) : ℤ) - 2) ≤ 2 * (projGenus hp hn H : ℤ) - 2 :=
    genus_mono _ (product _ _) (projGen hp hn) (Subgroup.le_comap_map _ _)
  have hc : (p : ℤ) * ((p-3 : ℕ) : ℤ) ≤ 2 * (projGenus hp hn H : ℤ) - 2 :=
    le_trans (mul_le_mul (by exact_mod_cast hd) (by omega) (by omega) (by omega)) he
  rw [← Nat.cast_mul] at hc
  omega

/-- An arithmetic coset action of positive genus satisfies the same
gap at every depth. Equality occurs only at the square, in rank one
with four surviving orbits and an effective involution. -/
theorem arithmetic_gap (hg : 0 < projGenus hp hn H) :
    p-1 ≤ 2 * projGenus hp hn H ∧
      (2 * projGenus hp hn H = p-1 ↔ (F hp hn).P 2 ≤ H ∧
        Module.finrank (ZMod p) (U hp hn H) = 1 ∧ branches hp hn H = 4 ∧
          Nat.card (Effective hp hn H) = 2) := by
  by_cases h : (F hp hn).P 2 ≤ H
  · have e := square_gap hp hn H hg
    rw [square_eq hp hn H h] at e
    rw [and_iff_right h]
    exact e
  have e := deep_gap hp hn H h
  have h₀ := Nat.mul_le_mul (by omega : 2 ≤ p) (le_refl (p-3))
  rw [iff_false_intro h, false_and, iff_false]
  omega

end
end FourteenCovers.Coset
