import GridTower.Tail
import GridTower.Planes
import GridTower.Three
import GridTower.Simple

/-! # Eight cyclic groups

The classical simple-group inputs are isolated in BinaryFacts. All uses of
the theorem on the centerless factors, including the character count and
the separation from the three affine groups, are derived here.
-/

namespace GridTower
open Units
noncomputable section

/-- Two classical facts about GL(q,2), in its concrete form as the full
automorphism group of the elementary abelian group of order 2^q. -/
def BinaryFacts (q : ℕ) : Prop :=
  IsSimpleGroup (MulAut (E q)) ∧ Nat.card (MulAut (MulAut (E q))) = 2 * Nat.card (MulAut (E q))

/-- The factor on the right acts by arbitrary permutations of the two
four-point planes, together with the interchange. -/
abbrev Terminal (q : ℕ) :=
  (MulAut (GL (Fin q) (ZMod 2)) × Equiv.Perm (Fin 3)) × Planes.Wreath

theorem common (q : ℕ) (h : BinaryFacts q) (hl : 12 < Nat.card (MulAut (E q))) :
    StopsAt (E q × C 3 × C 7) 6 ((2 * Nat.card (MulAut (E q)) * 6) * 1152)
      (Terminal q) := by
  let L := MulAut (E q)
  letI : IsSimpleGroup L := h.1
  have ha : Nat.card (MulAut L) = 2 * Nat.card L := h.2
  have h₂ : 2 < Nat.card L := lt_trans (by decide : 2 < 12) hl
  have h₆ : Nat.card Three.X < Nat.card L := by
    rw [card_autE2]
    exact lt_trans (by decide : 6 < 12) hl
  have h₁₂ : Nat.card (C 2 × C 6) < Nat.card L := by
    rw [Nat.card_prod, card_C, card_C]
    exact hl
  have hc := Product.complete (Simple.complete ha h₂) Three.complete Three.noTwo
    (Simple.small_sq ha h₆)
  have hn := Product.noTwo (Simple.noTwo ha) Three.noTwo
  let χ : (Base L →* C 2) ≃* C 2 × C 2 :=
    Product.restrictChars.trans <| (Simple.characters ha h₂).prodCongr Three.chars
  let target : Base L × Square.F₃ ≃* Terminal q :=
    ((MulAut.congr (autEGL q)).prodCongr Three.equiv).prodCongr Planes.finalEquiv
  have he := four_steps hc hn χ target
  rw [Nat.card_prod, ha, card_autE2] at he
  exact StopsAt.step (second q) (StopsAt.step
    (toBase (Simple.centerless ha) (Simple.small h₁₂)) he)

/-- The first stages of stabilization, terminal groups and their orders. -/
def Eight : Prop :=
  (∀ n ∈ ({344, 392, 516, 588} : Finset ℕ), StopsAt (C n) 7 2322432 (Terminal 3)) ∧
  (∀ n ∈ ({1032, 1176} : Finset ℕ), StopsAt (C n) 7 278691840 (Terminal 4)) ∧
  (∀ n ∈ ({1033, 2066} : Finset ℕ), StopsAt (C n) 8 278691840 (Terminal 4))

theorem eight_of_binary (h₃ : BinaryFacts 3) (h₄ : BinaryFacts 4) : Eight := by
  have a := common 3 h₃ (by rw [card_autE3]; decide)
  have b := common 4 h₄ (by rw [card_autE4]; decide)
  rw [card_autE3] at a
  rw [card_autE4] at b
  have mid : StopsAt (C 1032) 7 278691840 (Terminal 4) := StopsAt.step aut1032 b
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact StopsAt.step aut344 a
    · exact StopsAt.step aut392 a
    · exact StopsAt.step aut516 a
    · exact StopsAt.step aut588 a
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact mid
    · exact StopsAt.step aut1176 b
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact StopsAt.step aut1033 mid
    · exact StopsAt.step aut2066 mid

end
end GridTower
