import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness

/-!
## Fixed points over one fixed point of the base (§8)

The affine formula works also with nonunique coordinates on a ramified
fibre. A difference of coordinates for the same point belongs to inertia.
The only local input needed is that the linear part fixes these differences.
-/

namespace FourteenCovers.Square
open Module LinearMap

variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
  [FiniteDimensional K U]

theorem scalar_of_rank_one (hr : finrank K U = 1) (f : Module.End K U) :
    f = f.det • (1 : Module.End K U) := by
  haveI : Nontrivial U := finrank_pos_iff.mp (by omega : 0 < finrank K U)
  obtain ⟨x, hx⟩ := exists_ne (0 : U)
  have gen := (finrank_eq_one_iff_of_nonzero' x hx).mp hr
  obtain ⟨a, ha⟩ := gen (f x)
  have h : f = a • (1 : Module.End K U) := by
    ext y
    obtain ⟨b, rfl⟩ := gen y
    rw [map_smul, ← ha, smul_comm, smul_apply, Module.End.one_apply]
  rw [h, det_smul, hr, pow_one, map_one, mul_one]

private theorem det_range (f : Module.End K U) :
    (1 + f).det = (1 + f.rangeRestrict.comp (LinearMap.range f).subtype).det := by
  classical
  let b := Module.finBasis K U
  let c := Module.finBasis K (LinearMap.range f)
  have he : f = (LinearMap.range f).subtype.comp f.rangeRestrict := rfl
  calc
    _ = (1 + toMatrix c b (LinearMap.range f).subtype * toMatrix b c f.rangeRestrict).det := by
      rw [← det_toMatrix b, map_add, toMatrix_one, ← toMatrix_comp, ← he]
    _ = _ := by
      rw [Matrix.det_one_add_mul_comm, ← det_toMatrix c, map_add, toMatrix_one, toMatrix_comp c b c]

omit [FiniteDimensional K U] in
/-- A displacement which is fixed must vanish when the action has order
invertible in the field. -/
theorem displacement {f : Module.End K U} {m : ℕ} (hm : (m : K) ≠ 0)
    (hf : f ^ m = 1) {x : U} (h : f (f x - x) = f x - x) : f x = x := by
  have step (n : ℕ) : (f ^ n) x = x + (n : K) • (f x - x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, h,
        Nat.cast_succ, add_smul, one_smul]
      abel
  have he := step m
  rw [hf, Module.End.one_apply] at he
  exact sub_eq_zero.mp ((smul_eq_zero.mp (add_eq_left.mp he.symm)).resolve_left hm)

theorem moved_rank {f : Module.End K U} (hne : f ≠ 1) :
    1 ≤ finrank K (LinearMap.range (f - 1)) := by
  have : ∃ x, f x ≠ x := by
    by_contra! h
    exact hne (LinearMap.ext h)
  obtain ⟨x, hx⟩ := this
  have h : (f - 1).rangeRestrict x ≠ 0 := by
    intro he
    exact hx (sub_eq_zero.mp (congrArg Subtype.val he))
  exact finrank_pos_iff.mpr ⟨_, _, h⟩

/-- An element of determinant one and order prime to the characteristic
cannot move just one dimension. -/
theorem moved_rank_two {f : Module.End K U} {m : ℕ} (hm : (m : K) ≠ 0)
    (hf : f ^ m = 1) (hne : f ≠ 1) (hd : f.det = 1) :
    2 ≤ finrank K (LinearMap.range (f - 1)) := by
  by_contra h
  have hr := moved_rank hne
  let L := f - 1
  have hr' : finrank K (LinearMap.range L) = 1 := by unfold L; omega
  have he := scalar_of_rank_one hr' (1 + L.rangeRestrict.comp (LinearMap.range L).subtype)
  rw [← det_range, show 1 + L = f by unfold L; abel, hd, one_smul] at he
  have hz := add_eq_left.mp he
  apply hne
  ext x
  apply displacement hm hf
  have hv := LinearMap.congr_fun hz (L.rangeRestrict x)
  exact sub_eq_zero.mp (congrArg Subtype.val hv)

/-- Coordinates from the translation group, with an affine lift of the
action and pointwise fixed inertia. The coordinate map may be many-to-one. -/
structure Fibre (f : Module.End K U) where
  Point : Type
  coord : U → Point
  onto : Function.Surjective coord
  act : Point → Point
  offset : U
  affine : ∀ u, act (coord u) = coord (f u + offset)
  inertia : ∀ x y, coord x = coord y → f (x - y) = x - y

namespace Fibre

variable {f : Module.End K U} {m p : ℕ} (a : Fibre f)

noncomputable def count := Nat.card (Function.fixedPoints a.act)

omit [FiniteDimensional K U] in
private theorem difference (hm : (m : K) ≠ 0) (hf : f ^ m = 1) (x y : U)
    (hx : a.act (a.coord x) = a.coord x) (hy : a.act (a.coord y) = a.coord y) :
    f (x-y) = x-y := by
  rw [a.affine] at hx hy
  have he := a.inertia _ _ hx
  have he' := a.inertia _ _ hy
  apply displacement hm hf
  rw [show f (x-y) - (x-y) = (f x + a.offset - x) - (f y + a.offset - y) by
    rw [map_sub]; abel, map_sub, he, he']

/-- Choose lifts at a fixed origin. Their differences inject the fixed
points into the kernel of the displacement map. -/
theorem bound [Finite K] (hp : Nat.card K = p)
    (hm : (m : K) ≠ 0) (hf : f ^ m = 1) {k : ℕ}
    (hk : k ≤ finrank K (LinearMap.range (f - 1))) :
    a.count ≤ p ^ (finrank K U - k) := by
  classical
  by_cases hn : Nonempty (Function.fixedPoints a.act)
  · obtain ⟨z⟩ := hn
    choose lift hl using fun x : Function.fixedPoints a.act => a.onto x.val
    have hh (x : Function.fixedPoints a.act) : a.act (a.coord (lift x)) = a.coord (lift x) := by
      rw [hl]; exact x.property
    let j : Function.fixedPoints a.act → LinearMap.ker (f - 1) :=
      fun x => ⟨lift x - lift z, sub_eq_zero.mpr (a.difference hm hf _ _ (hh x) (hh z))⟩
    have hj : Function.Injective j := by
      intro x y he
      have e : lift x = lift y := sub_left_inj.mp (congrArg Subtype.val he)
      exact Subtype.ext (by rw [← hl x, ← hl y, e])
    haveI : Finite (LinearMap.ker (f - 1)) := Module.finite_of_finite K
    have hk' := LinearMap.finrank_range_add_finrank_ker (f-1)
    have hpos : 0 < p := hp ▸ Nat.card_pos
    refine (Nat.card_le_card_of_injective j hj).trans ?_
    rw [Module.natCard_eq_pow_finrank (K := K), hp]
    exact Nat.pow_le_pow_right hpos (by omega)
  · haveI : IsEmpty (Function.fixedPoints a.act) := not_nonempty_iff.mp hn
    simp [count]

theorem unique [Finite K] (hp : Nat.card K = p) (hm : (m : K) ≠ 0) (hf : f ^ m = 1)
    (hne : f ≠ 1) (hr : finrank K U = 1) : a.count = 1 := by
  have hk := moved_rank hne
  have h := a.bound hp hm hf hk
  rw [hr, Nat.sub_self, pow_zero] at h
  have he := LinearMap.finrank_range_add_finrank_ker (f-1)
  have hz : finrank K (LinearMap.ker (f-1)) = 0 := by omega
  have hi := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hi (-a.offset)
  have hh : f x + a.offset = x := by
    change f x - x = -a.offset at hx
    rw [sub_eq_iff_eq_add.mp hx]; abel
  haveI : Nonempty (Function.fixedPoints a.act) :=
    ⟨⟨a.coord x, by change a.act _ = _; rw [a.affine, hh]⟩⟩
  haveI : Finite U := Module.finite_of_finite K
  haveI : Finite a.Point := Finite.of_surjective a.coord a.onto
  exact h.antisymm Nat.card_pos

end Fibre
end FourteenCovers.Square
