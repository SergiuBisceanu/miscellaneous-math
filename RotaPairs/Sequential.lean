import RotaPairs.Latin
import RotaPairs.Shear
import RotaPairs.Existence

/-!
Sequential Rota in dimension p+1. The sole imported mathematical
hypothesis beyond the problem data is Drisko's congruence for the
ordinary, unrestricted signed Latin square sum.
-/

namespace RotaPairs
open Equiv Finset

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
variable {p : ℕ} [CharP K p]

omit [DecidableEq ι] in
private theorem even_sizes (hp : p.Prime) (hp2 : 2 < p)
    (hn : Fintype.card ι = p + 1) {is : List ι} (hl : is.length + 2 = Fintype.card ι) :
    Even is.length ∧ Even (Fintype.card ι) := by
  have := hp.eq_two_or_odd
  simp only [Nat.even_iff]
  omega

/-- The signed weight of an image of a pair is proportional to the overlap.
The argument uses no prior information about signed two-row counts. -/
theorem signed_pair_images (hp : p.Prime) (hp2 : 2 < p) (hn : Fintype.card ι = p + 1)
    (first i : ι) (is : List ι) (hd : (first :: i :: is).Nodup)
    (hl : is.length + 2 = Fintype.card ι)
    (hD : DriskoCongruence (first :: i :: is) p)
    (S T : Finset ι) (hS : S.card = 2) (hT : T.card = 2) :
    ∑ π ∈ fiber S T, w (place (0 : Table ι K) first 1 1) i is π =
      -((-1 : K) ^ ((p + 1) / 2)) * (S ∩ T).card := by
  obtain ⟨he,hcard⟩ := even_sizes hp hp2 hn hl
  exact pair_reduction first i is hp hp2 hn.symm (drisko_fixed hn.symm he hD)
    (w_conjugate first i is hd he hcard) (w_fixed first i is hd)
    (weight_split first i is hd he) S T hS hT

/-- The second row can respect any prescribed regular graph with positive
degree below p. The remaining bases arrive one at a time. -/
theorem sequential_regular (hp : p.Prime) (hp2 : 2 < p) (hn : Fintype.card ι = p + 1)
    (first i : ι) (is : List ι) (hd : (first :: i :: is).Nodup)
    (hl : is.length + 2 = Fintype.card ι)
    (hD : DriskoCongruence (first :: i :: is) p)
    (B C : Matrix ι ι K) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    {M : Finset (Finset ι)} {d : ℕ} (hM : Regular M d) (hd₁ : 0 < d) (hd₂ : d < p)
    {U : Finset ι} (hU : U.card = 2) :
    ∃ τ : Perm ι, (∃ S ∈ M, S.map τ.toEmbedding = U) ∧
      Wins is (place (place 0 first B 1) i C τ) := by
  have nz (k : ℕ) (h : 0 < k) (hle : k < p) : (k : K) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff K p k).mp (Nat.not_dvd_of_pos_of_lt h hle)
  have htwo : (2 : K) ≠ 0 := by simpa using nz 2 (by decide) hp2
  exact sequential_of_pair_sums first i is hd hM hU
    (mul_ne_zero (mul_ne_zero htwo (nz d hd₁ hd₂))
      (neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))))
    (signed_pair_images hp hp2 hn first i is hd hl hD) B C hB hC

/-- The marked-pair theorem. The first basis is placed in its given order. -/
theorem sequential_pairs (hp : p.Prime) (hp2 : 2 < p) (hn : Fintype.card ι = p + 1)
    (first i : ι) (is : List ι) (hd : (first :: i :: is).Nodup)
    (hl : is.length + 2 = Fintype.card ι)
    (hD : DriskoCongruence (first :: i :: is) p)
    (B C : Matrix ι ι K) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    {M : Finset (Finset ι)} (hM : Matching M) {U : Finset ι} (hU : U.card = 2) :
    ∃ τ : Perm ι, (∃ S ∈ M, S.map τ.toEmbedding = U) ∧
      Wins is (place (place 0 first B 1) i C τ) :=
  sequential_regular hp hp2 hn first i is hd hl hD B C hB hC hM (by decide) hp.one_lt hU

/-- Sequential Rota with no extra data. Every first placement works. -/
theorem sequential_rota (hp : p.Prime) (hp2 : 2 < p) (hn : Fintype.card ι = p + 1)
    (first i : ι) (is : List ι) (hd : (first :: i :: is).Nodup)
    (hl : is.length + 2 = Fintype.card ι)
    (hD : DriskoCongruence (first :: i :: is) p) :
    Wins (first :: i :: is) (0 : Table ι K) := by
  obtain ⟨M, hM⟩ := exists_matching (even_sizes hp hp2 hn hl).2
  obtain ⟨U, hU⟩ := exists_marked (show 2 ≤ Fintype.card ι by omega)
  intro B hB
  refine ⟨1, ?_⟩
  intro C hC
  obtain ⟨τ, _, hτ⟩ := sequential_pairs hp hp2 hn first i is hd hl hD B C hB hC hM hU
  exact ⟨τ, hτ⟩

end RotaPairs
