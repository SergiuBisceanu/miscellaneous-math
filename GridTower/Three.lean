import GridTower.Factors
import GridTower.Primary
import GridTower.Grid
import Mathlib.GroupTheory.Perm.Sign

/-!
# The automorphism group of the binary plane

Two adjacent transpositions generate S₃. An automorphism takes them to
distinct involutions, and each ordered pair of distinct involutions is
obtained by conjugation in exactly one way. The sign is the nontrivial
binary character.
-/

namespace GridTower.Three

open GridTower.Units

noncomputable section

abbrev X := MulAut (E 2)

/-- The action on the three nonzero vectors. -/
def equiv : X ≃* Equiv.Perm (Fin 3) :=
  (MulAut.congr twoBits.symm).trans <| (MulAutMultiplicative Grid.W).trans <|
    Grid.diagonalEquiv.trans Grid.rowEquiv.symm

private abbrev S := Equiv.Perm (Fin 3)
private def s : S := Equiv.swap 0 1
private def t : S := Equiv.swap 1 2
private def word (i : Fin 6) : S := ![1, s, t, s * t, t * s, s * t * s] i

private theorem covers : Function.Surjective word := by
  apply ((Nat.bijective_iff_injective_and_card word).mpr ?_).surjective
  exact ⟨(by decide : ∀ i j, word i = word j → i = j), (Nat.card_fin 6).trans Grid.card_S.symm⟩

private theorem generated {G : Type*} [Group G] {f g : S →* G}
    (hs : f s = g s) (ht : f t = g t) : f = g := by
  apply MonoidHom.ext
  intro x
  obtain ⟨i, rfl⟩ := covers x
  rcases (by decide : ∀ i, word i = 1 ∨ word i = s ∨ word i = t ∨
      word i = s * t ∨ word i = t * s ∨ word i = s * t * s) i with h|h|h|h|h|h <;>
    simp [h, hs, ht]

private theorem conjugator (u v : S) (hu : u ≠ 1) (hv : v ≠ 1) (hne : u ≠ v)
    (hu2 : u ^ 2 = 1) (hv2 : v ^ 2 = 1) :
    ∃ k : S, MulAut.conj k s = u ∧ MulAut.conj k t = v := by
  obtain ⟨i, rfl⟩ := covers u
  obtain ⟨j, rfl⟩ := covers v
  obtain ⟨k, hk⟩ := (by decide : ∀ i j, word i ≠ 1 → word j ≠ 1 → word i ≠ word j →
      word i ^ 2 = 1 → word j ^ 2 = 1 →
      ∃ k, MulAut.conj (word k) s = word i ∧ MulAut.conj (word k) t = word j)
    i j hu hv hne hu2 hv2
  exact ⟨word k, hk⟩

private theorem completeS : Function.Bijective (MulAut.conj : S → MulAut S) := by
  constructor
  · intro x y he
    obtain ⟨i, rfl⟩ := covers x
    obtain ⟨j, rfl⟩ := covers y
    have hij := (by decide : ∀ i j, MulAut.conj (word i) s = MulAut.conj (word j) s →
      MulAut.conj (word i) t = MulAut.conj (word j) t → i = j)
      i j (DFunLike.congr_fun he s) (DFunLike.congr_fun he t)
    exact congrArg word hij
  · intro f
    obtain ⟨k, hs, ht⟩ := conjugator (f s) (f t)
      ((map_ne_one_iff f f.injective).mpr (by decide))
      ((map_ne_one_iff f f.injective).mpr (by decide))
      (f.injective.ne (by decide)) (by rw [← map_pow, show s ^ 2 = 1 by decide, map_one])
      (by rw [← map_pow, show t ^ 2 = 1 by decide, map_one])
    have hh := generated (f := (MulAut.conj k).toMonoidHom) (g := f.toMonoidHom) hs ht
    exact ⟨k, MulEquiv.ext (fun x => DFunLike.congr_fun hh x)⟩

theorem complete : Function.Bijective (MulAut.conj : X → MulAut X) := by
  have he (x : X) : MulAut.congr equiv (MulAut.conj x) = MulAut.conj (equiv x) := by
    apply MulEquiv.ext
    intro y
    simp [MulAut.congr_apply, MulAut.conj_apply]
  constructor
  · intro x y h
    apply equiv.injective
    apply completeS.injective
    rw [← he, ← he, h]
  · intro f
    obtain ⟨g, hg⟩ := completeS.surjective (MulAut.congr equiv f)
    refine ⟨equiv.symm g, (MulAut.congr equiv).injective ?_⟩
    rw [he, equiv.apply_symm_apply, hg]

private theorem witness (x : S) (hx : x ≠ 1) (h2 : x ^ 2 = 1) :
    ∃ y : S, (x * (y * x * y⁻¹)) ^ 2 ≠ 1 := by
  obtain ⟨i, rfl⟩ := covers x
  obtain ⟨j, hj⟩ := (by decide : ∀ i, word i ≠ 1 → word i ^ 2 = 1 →
    ∃ j, (word i * (word j * word i * (word j)⁻¹)) ^ 2 ≠ 1) i hx h2
  exact ⟨word j, hj⟩

theorem noTwo : Factors.NoTwo X := by
  intro P hn he x hx
  by_contra h
  obtain ⟨y, hy⟩ := witness (equiv x) ((map_ne_one_iff equiv equiv.injective).mpr h)
    (by rw [← map_pow, he x hx, map_one])
  apply hy
  have ht := he _ (P.mul_mem hx (hn.conj_mem x hx (equiv.symm y)))
  simpa only [map_pow, map_mul, map_inv, map_one, equiv.apply_symm_apply] using congrArg equiv ht

private def signBit : ℤˣ ≃* C 2 :=
  mulEquivOfPrimeCardEq (p := 2) (by rw [Nat.card_eq_fintype_card]; decide) (card_C 2)

private theorem eq_on_swaps (χ : S →* C 2) : χ t = χ s := by
  have ht : t = s * t * s * s * (s * t * s)⁻¹ := by decide
  calc
    χ t = χ (s * t * s * s * (s * t * s)⁻¹) := congrArg χ ht
    _ = χ s := by rw [map_mul, map_mul χ (s * t * s) s, map_inv, mul_comm (χ (s * t * s)),
      mul_assoc, mul_inv_cancel, mul_one]

/-- Evaluation on a transposition identifies the binary character group. -/
def chars : (X →* C 2) ≃* C 2 := by
  let ev : (X →* C 2) →* C 2 := MonoidHom.eval (equiv.symm s)
  refine MulEquiv.ofBijective ev ⟨?_, ?_⟩
  · intro f g h
    let a := f.comp equiv.symm.toMonoidHom
    let b := g.comp equiv.symm.toMonoidHom
    have hs : a s = b s := h
    have hh : a = b := generated hs (by rw [eq_on_swaps, eq_on_swaps, hs])
    apply MonoidHom.ext
    intro x
    simpa only [a, b, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      equiv.symm_apply_apply] using DFunLike.congr_fun hh (equiv x)
  · intro b
    obtain ⟨v, rfl⟩ := signBit.surjective b
    rcases Int.units_eq_one_or v with rfl | rfl
    · exact ⟨1, (map_one signBit).symm⟩
    · refine ⟨signBit.toMonoidHom.comp (Equiv.Perm.sign.comp equiv.toMonoidHom), ?_⟩
      change signBit (Equiv.Perm.sign (equiv (equiv.symm s))) = signBit (-1)
      rw [equiv.apply_symm_apply, s, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]

end

end GridTower.Three
