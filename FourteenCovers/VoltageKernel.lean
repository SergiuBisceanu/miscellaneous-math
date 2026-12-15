import FourteenCovers.VoltageCover
import Mathlib.Data.Fintype.BigOperators

/-!
## The six independent directions

Conjugates of the fifth power of the third branch permutation give
arbitrary translations on the six axes, with opposite signs at the two
ends of each axis. We construct these permutations inside the generated
group and distinguish all their translates by the sixty base flags.
-/

namespace FourteenCovers.Voltage

open Finset
open scoped Classical

abbrev Axis := Fin 6

def endPoint (i : Flag) := Vertices.act (flag i) 0

def weight (a : Axis) (i : Flag) : ℤ :=
  if endPoint i = a.val then 1 else if endPoint i = a.val + 6 then -1 else 0

def rep (a : Axis) : Flag := ⟨5*a.val, by omega⟩

theorem rep_value : ∀ a b : Axis, weight a (rep b) = if b = a then 1 else 0 := by
  decide +kernel

/-- Move the chosen axis to the pole. -/
def toPoleBase (a : Axis) (i : Flag) : Flag :=
  if a = 0 then i else r.go (t.trace (6-a.val) i).1

set_option maxHeartbeats 3000000 in
theorem pole_weights : ∀ a : Axis, ∀ i : Flag,
    poleStep (toPoleBase a i) = 5 * weight a i := by
  decide +kernel

variable (p : ℕ)

def toPole (a : Axis) : Equiv.Perm (Sheet p) :=
  if a = 0 then 1 else R p * T p ^ (6-a.val)

theorem toPole_mem (a : Axis) : toPole p a ∈ monodromy p := by
  unfold toPole
  split
  · exact (monodromy p).one_mem
  · apply (monodromy p).mul_mem
    · exact Subgroup.subset_closure (by simp)
    · exact (monodromy p).pow_mem (Subgroup.subset_closure (by simp)) _

theorem toPole_action (a : Axis) (i : Flag) :
    ∃ b : ZMod p, ∀ z, toPole p a (i,z) = (toPoleBase a i, z+b) := by
  by_cases h : a = 0
  · exact ⟨0, fun z => by simp [toPole, toPoleBase, h]⟩
  let f := t.trace (6-a.val) i
  refine ⟨(f.2 : ZMod p) + (r.add f.1 : ZMod p), ?_⟩
  intro z
  rw [toPole, if_neg h, Equiv.Perm.mul_apply, T, Step.lift_power, R, Step.lift_apply,
    toPoleBase, if_neg h, add_assoc]

variable {p}

def translation (v : Axis → ZMod p) : Equiv.Perm (Sheet p) where
  toFun x := (x.1, x.2 + ∑ a, v a * (weight a x.1 : ZMod p))
  invFun x := (x.1, x.2 - ∑ a, v a * (weight a x.1 : ZMod p))
  left_inv := fun _ => by simp
  right_inv := fun _ => by simp

theorem translation_apply (v : Axis → ZMod p) (b : Axis) (z : ZMod p) :
    translation v (rep b,z) = (rep b,z+v b) := by
  simp [translation, rep_value]

theorem translation_injective :
    Function.Injective (translation (p := p)) := by
  intro v w h
  funext b
  have hh := DFunLike.congr_fun h (rep b,0)
  simpa only [translation_apply, zero_add, Prod.mk.injEq, true_and] using hh

theorem translation_add (v w : Axis → ZMod p) :
    translation (v+w) = translation v * translation w := by
  apply Equiv.ext
  rintro ⟨i,z⟩
  simp only [translation, Equiv.coe_fn_mk, Pi.add_apply, add_mul, sum_add_distrib,
    Equiv.Perm.mul_apply]
  rw [add_assoc, add_comm (∑ a, v a * (weight a i : ZMod p))]

variable [Fact p.Prime] (hp : 5 < p)
include hp

theorem coordinate_mem (a : Axis) (u : ZMod p) :
    translation (fun b => if b = a then u else 0) ∈ monodromy p := by
  let n := (u/5).val
  have hn : (n : ZMod p) * 5 = u := by
    unfold n
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ (five_ne_zero hp)]
  let f := toPole p a
  have he : f * translation (fun b => if b = a then u else 0) = T p ^ (5*n) * f := by
    apply Equiv.ext
    rintro ⟨i,z⟩
    obtain ⟨b,hb⟩ := toPole_action p a i
    change toPole p a (i, z + ∑ j : Axis, (if j = a then u else 0) * (weight j i : ZMod p)) =
      (T p ^ (5*n)) (toPole p a (i,z))
    rw [hb, hb, fifth_multiple, pole_weights, Int.cast_mul, Int.cast_ofNat, ← mul_assoc, hn]
    simp [ite_mul, add_right_comm]
  have hT : T p ∈ monodromy p := Subgroup.subset_closure (by simp)
  have hf : f ∈ monodromy p := toPole_mem p a
  have hh := (monodromy p).mul_mem ((monodromy p).inv_mem hf)
    ((monodromy p).mul_mem ((monodromy p).pow_mem hT (5*n)) hf)
  rwa [← he, inv_mul_cancel_left] at hh

theorem translation_mem (v : Axis → ZMod p) : translation v ∈ monodromy p := by
  suffices hh : ∀ A : Finset Axis, translation (fun b => if b ∈ A then v b else 0) ∈ monodromy p by
    simpa using hh univ
  intro A
  induction A using Finset.induction_on with
  | empty =>
    have he : translation (fun _ => (0 : ZMod p)) = 1 := by
      apply Equiv.ext
      intro x
      simp [translation]
    simp [he]
  | @insert a A ha ih =>
    have he : (fun b => if b ∈ insert a A then v b else 0) =
        (fun b => if b = a then v a else 0) + (fun b => if b ∈ A then v b else 0) := by
      funext b
      by_cases h : b = a
      · subst b; simp [ha]
      · simp [h]
    rw [he, translation_add]
    exact (monodromy p).mul_mem (coordinate_mem hp a (v a)) ih

theorem monodromy_lower :
    60 * p^6 ≤ Fintype.card (monodromy p) := by
  have hpaths (i : Flag) : ∃ g ∈ monodromy p, ∃ d : ZMod p, ∀ z, g (0,z) = (i,z+d) := by
    simpa only [spanning] using lift_path p 10 (path i)
  choose g hg d hd using hpaths
  let code : Flag × (Axis → ZMod p) → monodromy p := fun x =>
    ⟨g x.1 * translation x.2, (monodromy p).mul_mem (hg x.1) (translation_mem hp _)⟩
  have hinj : Function.Injective code := by
    rintro ⟨i,v⟩ ⟨j,w⟩ he
    have hh : g i * translation v = g j * translation w := congrArg Subtype.val he
    have h₀ := DFunLike.congr_fun hh (rep 0,0)
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, translation_apply, translation_apply,
      show rep 0 = 0 by decide, hd, hd] at h₀
    have hij := (Prod.mk.inj h₀).1
    subst j
    rw [translation_injective (mul_left_cancel hh)]
  have hh := Fintype.card_le_of_injective code hinj
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card] using hh

end FourteenCovers.Voltage
