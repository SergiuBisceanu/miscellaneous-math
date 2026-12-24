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

/-- The alternating colour count on a prescribed pair is twice the
factorial of the number of remaining letters. Here we compute the same
count by splitting cycles, without choosing an ordering of the complement. -/
theorem alt_pair_sum {i j : ι} (hij : i ≠ j) (he : Even (Fintype.card ι))
    {m : ℕ} (hm : Fintype.card ι = m + 2) :
    (∑ π ∈ fiber {i,j} {i,j}, alt π) = 2 * (m.factorial : ℤ) := by
  have one := single_image_count alt alt_conjugate alt_fixed hm.symm
    (alt_sum he).symm i j hij
  have two := split_count alt hij alt_fixed (alt_split i j hij)
  rw [hm, Nat.factorial_succ, Nat.factorial_succ] at one
  rw [hm] at two
  push_cast at one two
  apply mul_left_cancel₀ (show ((m : ℤ) + 1 + 1) * (m + 1) ≠ 0 by positivity)
  linear_combination 2 * one - ((m : ℤ) + 1) * two

/-- The W₂ calculation in (4), with the denominator cleared. -/
theorem fixed_pair_weight (first i : ι) (is : List ι) (hd : (first :: i :: is).Nodup)
    (he : Even (Fintype.card ι)) (hl : is.length + 2 = Fintype.card ι)
    {a b : ι} (hab : a ≠ b) :
    (∑ π ∈ fiber {a,b} {a,b}, weight first i is π) * (Fintype.card ι).factorial =
      2 * (is.length.factorial : ℤ) * ∑ τ, weight first i is τ := by
  rw [← alt_pair_sum hab he hl.symm, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun π _ => two_rows_fixed first i is hd he hl π

end RotaPairs
