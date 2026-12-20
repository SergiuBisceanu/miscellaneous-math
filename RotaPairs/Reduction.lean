import RotaPairs.Arithmetic
import RotaPairs.Counts
import RotaPairs.DoubleCount
import RotaPairs.Symmetry
import RotaPairs.Split
import RotaPairs.Normalize
import RotaPairs.Vanish
import RotaPairs.Lift

/-!
From splitting off a transposition to sequential placement.
The signed weight is defined by the actual determinants of coordinate vectors.
-/

namespace RotaPairs
open Equiv Finset
noncomputable section

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The signed completion count with identity first row and specified second row. -/
def weight (first i : ι) (is : List ι) : Perm ι → ℤ :=
  w (place (0 : Table ι ℤ) first 1 1) i is

/-- Drisko's congruence, expressed using the determinant sum with one fixed row.
The factor n! restores all choices of that row. -/
def Drisko (v : Perm ι → ℤ) (p : ℕ) : Prop :=
  ∃ t : ℤ, ((p + 1).factorial : ℤ) * (∑ π, v π) =
    (-1 : ℤ) ^ ((p + 1) / 2) * p ^ 2 + p ^ 3 * t

/-- Integer pair counts, prior to reduction modulo the characteristic. -/
theorem pair_counts (v : Perm ι → ℤ) {p : ℕ}
    (hn : p + 1 = Fintype.card ι) (hp2 : 2 < p)
    (hc : ∀ π ρ : Perm ι, v (ρ * π * ρ⁻¹) = v π)
    (hfix : ∀ (i : ι) (π : Perm ι), π i = i → v π = 0)
    (hsplit : ∀ i j : ι, i ≠ j → ∀ π : Perm ι, π i = j → π j ≠ i →
      2 * v π = v (swap i (π j) * π))
    {S : Finset ι} (hS : S.card = 2) :
    let n := p + 1
    let A := (n.factorial : ℤ) * ∑ π, v π
    ∃ W₂ W₁ W₀ : ℤ, (∀ T : Finset ι, T.card = 2 → ∑ π ∈ fiber S T, v π =
      if (S ∩ T).card = 2 then W₂ else if (S ∩ T).card = 1 then W₁ else W₀) ∧
    W₂ * n * p * n.factorial = 2 * A ∧
    W₁ * n * p * n.factorial = A ∧
    W₀ * n * ((p : ℤ) - 2) * n.factorial = 2 * A := by
  obtain ⟨W₂,W₁,W₀,hw⟩ := pair_weights_of_class v hc
  have one := single_image_count v hc hfix hn rfl
  have hw' := fun T hT => hw S T hS hT
  have two := pair_split_count v hS hn one hfix hw' hsplit
  obtain ⟨hint,total⟩ := pair_double_count v hS hn rfl one hfix hw'
  exact ⟨W₂,W₁,W₀,hw',pair_count_equations (by omega) rfl rfl two hint total⟩

theorem pair_reduction (first i : ι) (is : List ι) {p : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p) (hn : p + 1 = Fintype.card ι)
    (ha : Drisko (weight first i is) p)
    (hc : ∀ π ρ : Perm ι, weight first i is (ρ * π * ρ⁻¹) = weight first i is π)
    (hfix : ∀ (a : ι) (π : Perm ι), π a = a → weight first i is π = 0)
    (hsplit : ∀ a b : ι, a ≠ b → ∀ π : Perm ι, π a = b → π b ≠ a →
      2 * weight first i is π = weight first i is (swap a (π b) * π))
    (S T : Finset ι) (hS : S.card = 2) (hT : T.card = 2) :
    ∑ π ∈ fiber S T, w (place (0 : Table ι K) first 1 1) i is π =
      -((-1 : K) ^ ((p + 1) / 2)) * (S ∩ T).card := by
  obtain ⟨W₂,W₁,W₀,hw,e₂,e₁,e₀⟩ := pair_counts _ hn hp2 hc hfix hsplit hS
  obtain ⟨t,ht⟩ := ha
  obtain ⟨r₂,r₁,r₀⟩ := pair_weights_mod K hp hp2 rfl ht e₂ e₁ e₀
  have hcard : (S ∩ T).card ≤ S.card := card_le_card inter_subset_left
  have he : (∑ π ∈ fiber S T, w (place (0 : Table ι K) first 1 1) i is π) =
      ((∑ π ∈ fiber S T, weight first i is π : ℤ) : K) := by
    simp only [Int.cast_sum, weight, cast_w]
  rw [he, hw T hT]
  rcases (show (S ∩ T).card = 2 ∨ (S ∩ T).card = 1 ∨ (S ∩ T).card = 0 by omega)
    with h|h|h
  · simp [h, r₂, mul_comm]
  · simp [h, r₁]
  · simp [h, r₀]

/-- The restricted identity evaluated with an arbitrary second basis and
coordinate bases in the remaining rows. -/
theorem placement_identity (first i : ι) (is : List ι) (hd : (first :: i :: is).Nodup)
    {M : Finset (Finset ι)} {d : ℕ} (hM : Regular M d)
    {U : Finset ι} (hU : U.card = 2) {c : K}
    (hw : ∀ S T : Finset ι, S.card = 2 → T.card = 2 →
      ∑ π ∈ fiber S T, w (place (0 : Table ι K) first 1 1) i is π = c * (S ∩ T).card)
    (C : Matrix ι ι K) :
    ∑ S ∈ M, ∑ τ ∈ fiber S U, ((Perm.sign τ : ℤ) : K) *
      potential is (place (place 0 first 1 1) i C τ) = C.det * (2 * d * c) := by
  have hi := (List.nodup_cons.mp (List.nodup_cons.mp hd).2).1
  apply restricted_det hM hU hw C
  intro τ
  exact expand_second _ i is hi C τ (potential_placeCoords_not_bijective first i is hd)

/-- For each arriving pair of bases, the second placement can be made
before any of the later inputs are known. -/
theorem sequential_of_pair_sums (first i : ι) (is : List ι) (hd : (first :: i :: is).Nodup)
    {M : Finset (Finset ι)} {d : ℕ} (hM : Regular M d)
    {U : Finset ι} (hU : U.card = 2) {c : K} (hu : 2 * (d : K) * c ≠ 0)
    (hw : ∀ S T : Finset ι, S.card = 2 → T.card = 2 →
      ∑ π ∈ fiber S T, w (place (0 : Table ι K) first 1 1) i is π = c * (S ∩ T).card)
    (B C : Matrix ι ι K) (hB : B.det ≠ 0) (hC : C.det ≠ 0) :
    ∃ τ : Perm ι, (∃ S ∈ M, S.map τ.toEmbedding = U) ∧
      Wins is (place (place 0 first B 1) i C τ) := by
  have hs := placement_identity first i is hd hM hU hw (B⁻¹ * C)
  have hn := ne_of_eq_of_ne hs (mul_ne_zero (normalized_nonsingular B C hB hC) hu)
  obtain ⟨S, hS, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨τ, hτ, hwin⟩ := wins_of_restricted_sum i is (List.nodup_cons.mp hd).2
    (place 0 first 1 1) (B⁻¹ * C) (fiber S U) hsum
  exact ⟨τ, ⟨S,hS,(mem_filter.mp hτ).2⟩, wins_original first i is B C hB τ hwin⟩

end
end RotaPairs
