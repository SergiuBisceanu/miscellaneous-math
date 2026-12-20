import RotaPairs.Matching

/-!
A common nonzero pair weight forces the ordinary degrees to coincide.
-/

namespace RotaPairs

open Finset

/-- Compare two vertices against a third. The common residue is nonzero,
so each degree in the interval from zero to p is its unique representative. -/
theorem regular_of_pair_weights {ι K : Type*} [Fintype ι] [Field K]
    {p : ℕ} [CharP K p] (d : ι → ℕ) (hd : ∀ i, d i ≤ p)
    (hn : 3 ≤ Fintype.card ι) (c u : K) (hu : u ≠ 0)
    (h : ∀ i j, i ≠ j → c * ((d i : K) + (d j : K)) = u) :
    ∃ r : ℕ, 0 < r ∧ r < p ∧ ∀ i, d i = r := by
  classical
  have he (i j : ι) : (d i : K) = (d j : K) := by
    by_cases hij : i = j
    · rw [hij]
    have hl : ({i,j} : Finset ι).card < (univ : Finset ι).card := by
      rw [card_pair hij, card_univ]
      omega
    obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hl
    simp only [mem_insert, mem_singleton, not_or] at hk
    have hc : c ≠ 0 := by
      intro hz
      exact hu ((h k i hk.1).symm.trans (by rw [hz, zero_mul]))
    exact add_left_cancel (mul_left_cancel₀ hc ((h k i hk.1).trans (h k j hk.2).symm))
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  have hl : ({i} : Finset ι).card < (univ : Finset ι).card := by
    rw [card_singleton, card_univ]
    omega
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card hl
  have nz (k : ι) : (d k : K) ≠ 0 := by
    intro hz
    have hh := h j i (fun e => hj (mem_singleton.mpr e))
    rw [he j k, he i k, hz, add_zero, mul_zero] at hh
    exact hu hh.symm
  have lt (k : ι) : d k < p :=
    lt_of_le_of_ne (hd k) fun e => nz k (by rw [e, CharP.cast_eq_zero K p])
  have le (x y : ι) : d x ≤ d y := by
    by_contra! hxy
    have hdiv : p ∣ d x - d y := (CharP.cast_eq_zero_iff K p _).mp (by
      rw [Nat.cast_sub hxy.le, he x y, sub_self])
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hdiv
    have := lt x
    omega
  exact ⟨d i, Nat.pos_of_ne_zero (fun e => nz i (by rw [e, Nat.cast_zero])), lt i,
    fun k => le_antisymm (le k i) (le i k)⟩

end RotaPairs
