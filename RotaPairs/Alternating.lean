import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm

/-!
Alternating two-colorings of permutations. Splitting off a transposition
introduces a free choice of its first color. For even order the total number
of colored permutations is the factorial of the order.
-/

namespace RotaPairs
open Equiv
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev Coloring (π : Perm ι) :=
  {b : ι → Bool // ∀ x, b (π x) = !(b x)}

/-- The number of ways to color each cycle alternately with two colors. -/
def alt (π : Perm ι) : ℤ := Fintype.card (Coloring π)

theorem alt_conjugate (π ρ : Perm ι) : alt (ρ * π * ρ⁻¹) = alt π := by
  let e : Coloring (ρ * π * ρ⁻¹) ≃ Coloring π := {
    toFun c := ⟨fun x => c.val (ρ x), fun x => by
      simpa [Perm.mul_apply] using c.property (ρ x)⟩
    invFun c := ⟨fun x => c.val (ρ⁻¹ x), fun x => by
      simpa [Perm.mul_apply] using c.property (ρ⁻¹ x)⟩
    left_inv c := by ext x; simp
    right_inv c := by ext x; simp }
  unfold alt
  rw [Fintype.card_congr e]

theorem alt_fixed (i : ι) (π : Perm ι) (h : π i = i) : alt π = 0 := by
  have hc : IsEmpty (Coloring π) := ⟨fun c => by
    have hc := c.property i
    rw [h] at hc
    exact (Bool.eq_not_self _).mp hc⟩
  simp [alt]

private def replacePair (i j : ι) (t : Bool) (b : ι → Bool) (x : ι) :=
  if x = i then t else if x = j then !t else b x

theorem alt_split (i j : ι) (hij : i ≠ j) (π : Perm ι) (hi : π i = j) (hj : π j ≠ i) :
    2 * alt π = alt (swap i (π j) * π) := by
  let σ := swap i (π j) * π
  have hkj : π j ≠ j := fun e => hij (π.injective (hi.trans e.symm))
  have si : σ i = j := by
    simp [σ, Perm.mul_apply, hi, swap_apply_of_ne_of_ne hij.symm hkj.symm]
  have sj : σ j = i := by simp [σ, Perm.mul_apply]
  have bk (b : Coloring π) : b.val (π j) = b.val i := by
    have e : b.val j = !(b.val i) := by simpa [hi] using b.property i
    simp [b.property j, e]
  let e : Bool × Coloring π ≃ Coloring σ := {
    toFun p := ⟨replacePair i j p.1 p.2.val, fun x => by
      by_cases xi : x = i
      · simp [xi, si, replacePair, hij.symm]
      by_cases xj : x = j
      · simp [xj, sj, replacePair, hij.symm]
      have pj : π x ≠ j := fun e => xi (π.injective (e.trans hi.symm))
      have pk : π x ≠ π j := π.injective.ne xj
      have h := p.2.property x
      by_cases pi : π x = i
      · rw [pi] at h
        simp [σ, Perm.mul_apply, pi, replacePair, xi, xj, hj, hkj, bk, h]
      · simp [σ, Perm.mul_apply, swap_apply_of_ne_of_ne pi pk,
          replacePair, pi, pj, xi, xj, h]⟩
    invFun c := (c.val i, ⟨replacePair i j (c.val (π j)) c.val, fun x => by
      by_cases xi : x = i
      · simp [xi, hi, replacePair, hij.symm]
      by_cases xj : x = j
      · simp [xj, replacePair, hij.symm, hj, hkj]
      have pj : π x ≠ j := fun e => xi (π.injective (e.trans hi.symm))
      have pk : π x ≠ π j := π.injective.ne xj
      have h := c.property x
      by_cases pi : π x = i
      · simp [σ, Perm.mul_apply, pi] at h
        simp [pi, replacePair, xi, xj, h]
      · simp [σ, Perm.mul_apply, swap_apply_of_ne_of_ne pi pk] at h
        simp [replacePair, pi, pj, xi, xj, h]⟩)
    left_inv p := by
      apply Prod.ext
      · simp [replacePair]
      apply Subtype.ext
      funext x
      have h : p.2.val j = !(p.2.val i) := by simpa [hi] using p.2.property i
      by_cases xi : x = i
      · simp [xi, replacePair, hj, hkj, bk]
      by_cases xj : x = j
      · simp [xj, replacePair, hij.symm, hj, hkj, bk, h]
      simp [replacePair, xi, xj]
    right_inv c := by
      apply Subtype.ext
      funext x
      have h : c.val j = !(c.val i) := by simpa [si] using c.property i
      by_cases xi : x = i
      · simp [xi, replacePair]
      by_cases xj : x = j
      · simp [xj, replacePair, hij.symm, h]
      simp [replacePair, xi, xj] }
  have card := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_bool] at card
  unfold alt
  exact_mod_cast card

variable {m : ℕ}

private def Balanced (b : ι → Bool) (m : ℕ) :=
  ∀ t : Bool, Fintype.card {x // b x = t} = m

omit [DecidableEq ι] in
private theorem balanced_of_coloring (hm : Fintype.card ι = m + m)
    (π : Perm ι) (c : Coloring π) : Balanced c.val m := by
  let e : {x // c.val x = false} ≃ {x // c.val x = true} :=
    subtypeEquiv π fun x => by rw [c.property x]; cases c.val x <;> decide
  have eq := Fintype.card_congr e
  have tot := Fintype.card_congr (sigmaFiberEquiv c.val)
  rw [Fintype.card_sigma, Fintype.sum_bool, hm] at tot
  intro t
  cases t <;> omega

/-- Order each color class once and for all, independently of the permutation. -/
private def colorOrder (b : ι → Bool) (hb : Balanced b m) : (Bool × Fin m) ≃ ι :=
  let f (t : Bool) : Fin m ≃ {x // b x = t} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hb t])
  let e : (Bool × Fin m) ≃ Σ _ : Bool, Fin m :=
    ⟨fun p => ⟨p.1, p.2⟩, fun p => (p.1, p.2), fun _ => rfl, fun _ => rfl⟩
  (e.trans (sigmaCongrRight f)).trans (sigmaFiberEquiv b)

omit [DecidableEq ι] in
private theorem colorOrder_apply (b : ι → Bool) (hb : Balanced b m) (p : Bool × Fin m) :
    b (colorOrder b hb p) = p.1 := by
  let f : Fin m ≃ {x // b x = p.1} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hb p.1])
  exact (f p.2).property

private def colorOf (e : (Bool × Fin m) ≃ ι) (x : ι) : Bool := !((e.symm x).1)

omit [DecidableEq ι] in
private theorem colorOf_balanced (e : (Bool × Fin m) ≃ ι) : Balanced (colorOf e) m := by
  intro t
  let f : Fin m ≃ {x // colorOf e x = t} := {
    toFun j := ⟨e (!t, j), by simp [colorOf]⟩
    invFun x := (e.symm x.val).2
    left_inv j := by simp
    right_inv x := by
      apply Subtype.ext
      apply (e.eq_symm_apply).mp
      apply Prod.ext
      · change (!t) = (e.symm x.val).1
        simpa [colorOf] using congrArg Bool.not x.property.symm
      · rfl }
  exact (Fintype.card_congr f).symm.trans (Fintype.card_fin _)

/-- List the images of one color class, then of the other. The target color
of each entry is determined by its position, so the list recovers both
the coloring and the permutation. -/
private def encodeColoring (hm : Fintype.card ι = m + m)
    (p : Σ π : Perm ι, Coloring π) : (Bool × Fin m) ≃ ι :=
  (colorOrder p.2.val (balanced_of_coloring hm p.1 p.2)).trans p.1

omit [DecidableEq ι] in
private theorem colorOf_encode (hm : Fintype.card ι = m + m)
    (p : Σ π : Perm ι, Coloring π) : colorOf (encodeColoring hm p) = p.2.val := by
  funext x
  obtain ⟨y, rfl⟩ := (encodeColoring hm p).surjective x
  rw [colorOf, symm_apply_apply]
  exact ((p.2.property _).trans (congrArg Bool.not (colorOrder_apply _ _ y))).symm

omit [DecidableEq ι] in
private theorem encode_bijective (hm : Fintype.card ι = m + m) :
    Function.Bijective (encodeColoring hm) := by
  constructor
  · rintro ⟨π, ⟨b, hb⟩⟩ ⟨τ, ⟨c, hc⟩⟩ heq
    have hbc : b = c := by
      simpa only [colorOf_encode] using congrArg colorOf heq
    subst c
    have hπτ : π = τ := by
      ext x
      obtain ⟨p, rfl⟩ := (colorOrder b (balanced_of_coloring hm π ⟨b, hb⟩)).surjective x
      exact Equiv.congr_fun heq p
    subst τ
    rfl
  · intro e
    let f := colorOrder (colorOf e) (colorOf_balanced e)
    let π : Perm ι := f.symm.trans e
    have h : ∀ x, colorOf e (π x) = !(colorOf e x) := by
      intro x
      obtain ⟨y, rfl⟩ := f.surjective x
      change colorOf e (e (f.symm (f y))) = !(colorOf e (f y))
      rw [symm_apply_apply, colorOrder_apply (colorOf e) (colorOf_balanced e) y]
      simp [colorOf]
    refine ⟨⟨π, ⟨colorOf e, h⟩⟩, ?_⟩
    ext p
    change e (f.symm (f p)) = e p
    rw [symm_apply_apply]

theorem alt_sum (he : Even (Fintype.card ι)) :
    (∑ π : Perm ι, alt π) = (Fintype.card ι).factorial := by
  obtain ⟨m, hm⟩ := he
  have c : Fintype.card (Bool × Fin m) = Fintype.card ι := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, two_mul, hm]
  have h := Fintype.card_congr (Equiv.ofBijective _ (encode_bijective hm))
  rw [Fintype.card_sigma, Fintype.card_equiv (Fintype.equivOfCardEq c), c] at h
  unfold alt
  rw [← Nat.cast_sum, h]

end
end RotaPairs
