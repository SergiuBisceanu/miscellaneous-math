import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Units
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
## Slopes at the first positive genus (§12)

Given the support and kernel reductions in the paper, we count the actual
parameter sets over every prime field of characteristic at least seven.
The finite permutation checks for this reduction are in SpheresCount.
-/

namespace FourteenCovers.Slopes

variable (p : ℕ) [Fact p.Prime]

def value (x : (ZMod p)ˣ) := (x : ZMod p).val

theorem value_injective : Function.Injective (value p) :=
  (ZMod.val_injective p).comp Units.val_injective

/-- A canonical representative under inversion is the smaller residue. -/
def representatives : Finset (ZMod p)ˣ :=
  Finset.univ.filter fun x => value p x ≤ value p x⁻¹

theorem mem_representatives (x : (ZMod p)ˣ) :
    x ∈ representatives p ↔ value p x ≤ value p x⁻¹ := by
  simp [representatives]

theorem representatives_cover (x : (ZMod p)ˣ) :
    x ∈ representatives p ∨ x⁻¹ ∈ representatives p := by
  simp only [mem_representatives, inv_inv]
  exact le_total _ _

theorem representatives_unique {x y : (ZMod p)ˣ}
    (hx : x ∈ representatives p) (hy : y ∈ representatives p)
    (h : x = y ∨ x = y⁻¹) : x = y := by
  rcases h with h | rfl
  · exact h
  · rw [mem_representatives, inv_inv] at hx
    exact value_injective p (le_antisymm hx ((mem_representatives p y).mp hy))

private theorem signs_distinct (hp : 7 ≤ p) : (1 : (ZMod p)ˣ) ≠ -1 := by
  letI : Fact (2 < p) := ⟨by omega⟩
  intro h
  exact CharP.neg_one_ne_one (ZMod p) p (congrArg Units.val h.symm)

/-- Inversion on the nonzero slopes has exactly two fixed points. -/
theorem inverse_count (hp : 7 ≤ p) :
    2 * (representatives p).card = p + 1 := by
  let R := representatives p
  let T := R.image Inv.inv
  have ht (x : (ZMod p)ˣ) : x ∈ T ↔ x⁻¹ ∈ R := by
    refine ⟨fun h => ?_, fun h => Finset.mem_image.mpr ⟨x⁻¹, h, inv_inv x⟩⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    simpa using hy
  have hu : R ∪ T = Finset.univ := by
    ext x
    rw [Finset.mem_union, ht]
    exact iff_of_true (representatives_cover p x) (Finset.mem_univ _)
  have hi : R ∩ T = {1, -1} := by
    ext x
    rw [Finset.mem_inter, ht, Finset.mem_insert, Finset.mem_singleton,
      ← Units.inv_eq_self_iff]
    refine ⟨fun h => representatives_unique p h.2 h.1 (.inr rfl), fun h => ?_⟩
    simp [R, mem_representatives, h]
  have hc := Finset.card_union_add_card_inter R T
  have he : T.card = R.card := Finset.card_image_of_injective _ inv_injective
  rw [hu, hi, he, Finset.card_pair (signs_distinct p hp), Finset.card_univ,
    Fintype.card_units, ZMod.card] at hc
  change 2 * R.card = p + 1
  omega

/-- Each signed swap sends the normalized vector `(1, α)` to
`(ε * α, ε)`. Retain the pairs `(ε, α)` on its negative eigenline. -/
def swaps : Finset ((ZMod p)ˣ × (ZMod p)ˣ) :=
  Finset.univ.filter fun q =>
    (q.1 = 1 ∨ q.1 = -1) ∧ q.1 * q.2 = -1 ∧ q.1 = -q.2

theorem signed_swaps : swaps p = {(1, -1), (-1, 1)} := by
  ext ⟨s, x⟩
  simp only [swaps, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hs, _, h⟩
    have hx : x = -s := by rw [h, neg_neg]
    rcases hs with rfl | rfl <;> simp [hx]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- For trivial kernel, simultaneous reversal contributes slopes up to
inversion, while the two swap subgroups remain distinct. -/
abbrev DegreeThirty := ↥(representatives p) ⊕ ↥(swaps p)

theorem degree_thirty (hp : 7 ≤ p) : Fintype.card (DegreeThirty p) = (p + 5) / 2 := by
  have h : ((1, -1) : (ZMod p)ˣ × (ZMod p)ˣ) ≠ (-1, 1) :=
    fun e => signs_distinct p hp (congrArg Prod.fst e)
  unfold DegreeThirty
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
    signed_swaps, Finset.card_pair h]
  have := inverse_count p hp
  omega

/-- The three nontrivial kernels of orders two, three, five each give one
copy of the nonzero slopes. The remaining summand has degree `30p`. -/
abbrev Parameters := (Fin 3 × (ZMod p)ˣ) ⊕ DegreeThirty p

theorem first_positive_count (hp : 7 ≤ p) :
    Fintype.card (Parameters p) = (7 * p - 1) / 2 := by
  unfold Parameters
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_units, ZMod.card, degree_thirty p hp]
  omega

end FourteenCovers.Slopes
