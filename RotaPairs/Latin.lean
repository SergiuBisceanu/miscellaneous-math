import RotaPairs.Reduction
import RotaPairs.Equivariance

/-!
The full signed count and the count with the first row fixed.
Rows are listed in arrival order. In the full sum a permutation in
each row contributes its sign times the product of column determinants.
-/

namespace RotaPairs
open Equiv Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The full signed Latin square sum in determinant form. -/
def imbalance (rows : List ι) : ℤ := potential rows (0 : Table ι ℤ)

theorem fix_first (first i : ι) (is : List ι) (he : Even is.length) :
    imbalance (first :: i :: is) =
      ((Fintype.card ι).factorial : ℤ) * ∑ π, weight first i is π := by
  let A := place (0 : Table ι ℤ) first 1 1
  have step (σ : Perm ι) :
      (Perm.sign σ : ℤ) * potential (i :: is) (place 0 first 1 σ) =
      potential (i :: is) A := by
    change (Perm.sign σ : ℤ) * potential (i :: is) (A ∘ σ) = _
    rw [potential_reindex_pow, List.length_cons, pow_succ]
    have hsign : (↑(Perm.sign σ) : ℤ) ^ is.length = 1 := by
      obtain ⟨k, hk⟩ := he
      rw [hk, ← two_mul, pow_mul, sq, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_pow]
    simp only [Int.cast_id, hsign, one_mul, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one]
  rw [imbalance, potential_cons, signedStep]
  simp only [Int.cast_id, step, sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
  rfl

/-- The external number-theoretic input in the sign convention of the paper. -/
def DriskoCongruence (rows : List ι) (p : ℕ) : Prop :=
  ∃ t : ℤ, imbalance rows = (-1 : ℤ) ^ ((p + 1) / 2) * p ^ 2 + p ^ 3 * t

theorem drisko_fixed {first i : ι} {is : List ι} {p : ℕ}
    (hn : p + 1 = Fintype.card ι) (he : Even is.length)
    (h : DriskoCongruence (first :: i :: is) p) : Drisko (weight first i is) p := by
  unfold DriskoCongruence at h
  rw [fix_first first i is he, ← hn] at h
  exact h

end
end RotaPairs
