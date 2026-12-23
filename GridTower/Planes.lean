import Mathlib.GroupTheory.Perm.Fin
import GridTower.Square

/-!
# The two planes and the last affine group

The two triples of invertible binary matrices, each with zero adjoined,
are complementary planes. In these coordinates the rank-one matrices are
precisely the pairs with both entries nonzero. The affine group is the
wreath product of the two symmetric groups on the four-point planes by
the involution interchanging the planes.
-/

namespace GridTower.Planes

open GridTower.Grid GridTower.Square SemidirectProduct

/-- Write a matrix as aI + bR + cS + dSR, where R cycles the nonzero
vectors and S exchanges the coordinates. -/
private def combine (x : V) : V :=
  let (a,b) := x.1
  let (c,d) := x.2
  ((a+d,b+c), (b+c+d,a+b+d))

private def split (x : V) : V :=
  let (a,b) := x.1
  let (c,d) := x.2
  ((a+c+b,d+a), (b+d+a,c+b))

def planes : L :=
  ⟨⟨combine, split, by decide, by decide⟩,
    (by decide : ∀ x y, combine (x + y) = combine x + combine y)⟩

theorem grid_in_planes (x : V) : OnGrid (planes x) ↔ x.1 ≠ 0 ∧ x.2 ≠ 0 :=
  (by decide : ∀ x : V, (∃ i j, combine x = cell i j) ↔ x.1 ≠ 0 ∧ x.2 ≠ 0) x

abbrev Bit := Multiplicative (Fin 2)
abbrev Four := Equiv.Perm W

private def flip : Bit := Multiplicative.ofAdd 1

private theorem bit (t : Bit) : t = 1 ∨ t = flip :=
  (by decide : ∀ t : Bit, t = 1 ∨ t = flip) t


/-- The nonidentity bit exchanges the factors. -/
def interchange : Bit →* MulAut (Four × Four) where
  toFun t := if t = 1 then 1 else MulEquiv.prodComm
  map_one' := rfl
  map_mul' s t := by
    rcases bit s with rfl | rfl <;> rcases bit t with rfl | rfl <;> rfl

abbrev Wreath := (Four × Four) ⋊[interchange] Bit

def act (a : Wreath) (v : V) : V :=
  if a.right = 1 then (a.left.1 v.1, a.left.2 v.2) else (a.left.1 v.2, a.left.2 v.1)

private theorem act_one (v : V) : act 1 v = v := rfl

private theorem act_mul (a b : Wreath) (v : V) : act (a * b) v = act a (act b v) := by
  rcases a with ⟨a, s⟩
  rcases b with ⟨b, t⟩
  rcases bit s with rfl | rfl <;> rcases bit t with rfl | rfl <;> rfl

private theorem faithful {a : Wreath} (h : ∀ v, act a v = v) : a = 1 := by
  rcases a with ⟨⟨s,t⟩, r⟩
  rcases bit r with rfl | rfl
  · exact SemidirectProduct.ext (Prod.ext
      (Equiv.Perm.ext (fun x => congrArg Prod.fst (h (x,0))))
      (Equiv.Perm.ext (fun x => congrArg Prod.snd (h (0,x))))) rfl
  · have h₀ : s 0 = 0 := congrArg Prod.fst (h (0,0))
    have h₁ : s 0 = (1,0) := congrArg Prod.fst (h ((1,0),0))
    exact absurd (h₀.symm.trans h₁) (by decide)

private theorem four_affine : ∀ (s : Four) (x y : W),
    s (x + y) - s 0 = (s x - s 0) + (s y - s 0) := by decide

noncomputable section

private def linearPart (a : Wreath) : L := by
  let f (v : V) := act a v - act a 0
  have inj : Function.Injective f := by
    intro x y he
    have e : act a x = act a y := sub_left_injective he
    simpa only [← act_mul, inv_mul_cancel, act_one] using congrArg (act a⁻¹) e
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun x y => ?_⟩
  change act a (x+y) - act a 0 = (act a x - act a 0) + (act a y - act a 0)
  by_cases hr : a.right = 1
  · simp only [act, if_pos hr]
    exact Prod.ext (four_affine _ _ _) (four_affine _ _ _)
  · simp only [act, if_neg hr]
    exact Prod.ext (four_affine _ _ _) (four_affine _ _ _)

private theorem preserves_grid (a : Wreath) : planes * linearPart a * planes⁻¹ ∈ C := by
  apply (mem_C_iff _).mpr
  intro v
  obtain ⟨x, rfl⟩ := planes.surjective v
  rw [AddAut.mul_apply, AddAut.apply_inv_self, AddAut.mul_apply, grid_in_planes, grid_in_planes]
  change (act a x - act a 0).1 ≠ 0 ∧ (act a x - act a 0).2 ≠ 0 ↔ _
  by_cases hr : a.right = 1
  · simp [act, hr, sub_eq_zero]
  · simp [act, hr, sub_eq_zero, and_comm]

/-- Express an independent pair of permutations and a possible swap in the
original matrix coordinates. -/
def asAffine (a : Wreath) : F₃ :=
  ⟨Multiplicative.ofAdd (planes (act a 0)),
    (linEquiv C).symm ⟨_, preserves_grid a⟩⟩

private def eval (g : F₃) (v : V) : V :=
  g.left.toAdd + (linEquiv C g.right).val v

private theorem eval_mul (g h : F₃) (v : V) : eval (g * h) v = eval g (eval h v) := by
  rw [eval, eval, eval, map_add, ← add_assoc]
  rfl

private theorem eval_faithful {g h : F₃} (he : ∀ v, eval g v = eval h v) : g = h := by
  have ht := he 0
  simp only [eval, map_zero, add_zero] at ht
  refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ht)
    ((linEquiv C).injective (Subtype.ext (AddEquiv.ext (fun v => ?_))))
  have e := he v
  rw [eval, eval, ht] at e
  exact add_left_cancel e

theorem affine_action (a : Wreath) (v : V) :
    (asAffine a).left.toAdd + (linEquiv C (asAffine a).right).val (planes v) =
      planes (act a v) := by
  change planes (act a 0) + (planes * linearPart a * planes⁻¹) (planes v) = _
  rw [AddAut.mul_apply, AddAut.apply_inv_self, AddAut.mul_apply, ← map_add]
  change planes (act a 0 + (act a v - act a 0)) = _
  rw [add_comm, sub_add_cancel]

def realize : Wreath →* F₃ := MonoidHom.mk' asAffine (by
  intro a b
  apply eval_faithful
  intro v
  obtain ⟨w, rfl⟩ := planes.surjective v
  have h (g : Wreath) (u : V) : eval (asAffine g) (planes u) = planes (act g u) :=
    affine_action _ _
  rw [eval_mul, h, h, h, act_mul])

private theorem injective : Function.Injective realize := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro a ha
  have he : asAffine a = 1 := MonoidHom.mem_ker.mp ha
  apply faithful
  intro v
  apply planes.injective
  have hv := affine_action a v
  rw [he] at hv
  change 0 + planes v = _ at hv
  exact hv.symm.trans (zero_add _)

theorem card_wreath : Nat.card Wreath = 1152 := by
  have h : Nat.card Four = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_prod, Fintype.card_fin]
    rfl
  rw [SemidirectProduct.card, Nat.card_prod, h]
  change 24 * 24 * Nat.card (Fin 2) = 1152
  rw [Nat.card_fin]

/-- The last affine factor is the wreath product S₄ wr C₂. -/
def finalEquiv : F₃ ≃* Wreath := by
  letI : Finite F₃ := Nat.finite_of_card_ne_zero (by rw [card_F₃]; decide)
  exact (MulEquiv.ofBijective realize ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨injective, card_wreath.trans card_F₃.symm⟩)).symm

end
end GridTower.Planes
