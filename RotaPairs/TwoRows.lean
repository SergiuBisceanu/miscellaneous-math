import RotaPairs.Latin
import RotaPairs.Shear
import RotaPairs.Alternating
import RotaPairs.Uniqueness

/-!
The two prescribed rows lemma in any even order.
No congruence or nonvanishing hypothesis is used here.
-/

namespace RotaPairs
open Equiv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- With the first row fixed, n! times the weight of the second row is
the weight of all second rows times the number of alternating colourings. -/
theorem two_rows_fixed (first i : ι) (is : List ι) (hd : (first :: i :: is).Nodup)
    (he : Even (Fintype.card ι)) (hl : is.length + 2 = Fintype.card ι) (π : Perm ι) :
    weight first i is π * (Fintype.card ι).factorial =
      alt π * ∑ τ, weight first i is τ := by
  have he' : Even is.length := by
    rw [Nat.even_iff] at he ⊢
    omega
  rw [← alt_sum he]
  exact pair_uniqueness_sum _ _ (w_conjugate first i is hd he' he) (w_fixed first i is hd)
    (weight_split first i is hd he') alt_conjugate alt_fixed alt_split π

/-- Equation (1), with the denominator cleared. The factor alt counts
the colourings that alternate along every arrow of the permutation. -/
theorem two_rows (first i : ι) (is : List ι) (hd : (first :: i :: is).Nodup)
    (he : Even (Fintype.card ι)) (hl : is.length + 2 = Fintype.card ι) (π : Perm ι) :
    ((Fintype.card ι).factorial : ℤ) ^ 2 * weight first i is π =
      imbalance (first :: i :: is) * alt π := by
  have he' : Even is.length := by
    rw [Nat.even_iff] at he ⊢
    omega
  rw [fix_first first i is he', sq, mul_assoc, mul_comm _ (weight _ _ _ _),
    two_rows_fixed first i is hd he hl π]
  ac_rfl

end RotaPairs
