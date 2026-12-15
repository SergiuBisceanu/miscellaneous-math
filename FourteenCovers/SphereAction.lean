import FourteenCovers.SphereLinear
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.Linarith

/-!
## Rotation subquotients and branch orbits (§§7–8)

The only ambient group facts used here are simplicity, cardinality sixty
and the rotation orders. For the proper-subgroup bound we avoid listing
the subgroups. A nontrivial branch stabilizer gives a fifth-turn, hence
two fixed branches and a multiple of five more. With antipodal parity
and at least four branches this forces all twelve. A proper subgroup
has index at least five by the action on its cosets.
-/

namespace FourteenCovers.Square
open Module MulAction

structure RotationImage (A D : Type*) [Group A] [Group D] where
  size : Nat.card A = 60
  period : ∀ x : A, orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 5
  J : Subgroup A
  π : J →* D
  onto : Function.Surjective π

variable {A D K U : Type*} [Group A] [Group D] [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

namespace RotationImage

variable (q : RotationImage A D)

include q in
theorem orders (x : D) : orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 5 := by
  obtain ⟨y, rfl⟩ := q.onto x
  have hd := orderOf_map_dvd q.π y
  have h := q.period y
  rw [Subgroup.orderOf_coe] at h
  rcases h with h | h | h | h <;> rw [h] at hd
  · exact .inl (Nat.eq_one_of_dvd_one hd)
  · have := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd
    tauto
  · have := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd
    tauto
  · have := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd
    tauto

include q in
theorem order_unit {p : ℕ} [CharP K p] (hp : 7 ≤ p) (x : D) : (orderOf x : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p]
  intro hd
  have hx := q.orders x
  have := Nat.le_of_dvd (by omega : 0 < orderOf x) hd
  omega

include q in
theorem cyclic [Finite D] (φ : D →* K) (hφ : Function.Injective φ) :
    Odd (Nat.card D) ∨ Nat.card D = 2 := by
  haveI := isCyclic_of_subgroup_isDomain φ hφ
  obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := D)
  rw [← hx]
  rcases q.orders x with h | h | h | h <;> rw [h] <;> decide

include q in
theorem scalar [Finite D] (ρ : D →* Module.End K U) (faith : Function.Injective ρ)
    (hr : finrank K U = 1) : Odd (Nat.card D) ∨ Nat.card D = 2 := by
  apply q.cyclic (LinearMap.det.comp ρ)
  intro x y he
  apply faith
  rw [scalar_of_rank_one hr (ρ x), scalar_of_rank_one hr (ρ y)]
  exact congrArg (fun a : K => a • (1 : Module.End K U)) he

include q in
theorem large [IsSimpleGroup A] [Finite A] [Finite D] (hd : 12 < Nat.card D) :
    Nat.card D = 60 ∧ IsSimpleGroup D := by
  have h : q.J = ⊤ := by
    have hc := q.J.index_mul_card.trans q.size
    have hh := Nat.card_le_card_of_surjective q.π q.onto
    have hi : q.J.index ≤ 4 := by
      by_contra ht
      have := Nat.mul_le_mul (by omega : 5 ≤ q.J.index) (by omega : 13 ≤ Nat.card q.J)
      omega
    rcases q.J.normalCore_normal.eq_bot_or_eq_top with h | h
    · have hdiv : q.J.normalCore.index ∣ q.J.index.factorial := by
        rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
        exact Subgroup.card_subgroup_dvd_card _
      rw [h, Subgroup.index_bot, q.size] at hdiv
      have := (Nat.le_of_dvd (Nat.factorial_pos _) hdiv).trans (Nat.factorial_le hi)
      exact absurd this (by decide)
    · exact top_unique (h ▸ q.J.normalCore_le)
  haveI : IsSimpleGroup q.J := by
    rw [h]
    exact Subgroup.topEquiv.isSimpleGroup
  haveI : Nontrivial D := by
    letI := Fintype.ofFinite D
    exact Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card]; omega)
  refine ⟨?_, IsSimpleGroup.isSimpleGroup_of_surjective q.π q.onto⟩
  rcases q.π.normal_ker.eq_bot_or_eq_top with hk | hk
  · rw [← Nat.card_congr (Equiv.ofBijective q.π ⟨(q.π.ker_eq_bot_iff).mp hk, q.onto⟩)]
    rw [h, Nat.card_congr Subgroup.topEquiv.toEquiv, q.size]
  · have he := MonoidHom.ker_eq_top_iff.mp hk
    obtain ⟨x, hx⟩ := exists_ne (1 : D)
    obtain ⟨z, rfl⟩ := q.onto x
    exact absurd (by rw [he]; rfl) hx

omit [FiniteDimensional K U] in
include q in
theorem det_one [IsSimpleGroup A] [Finite A] [Finite D] (hd : 12 < Nat.card D)
    (ρ : D →* Module.End K U) (x : D) : (ρ x).det = 1 := by
  let φ := LinearMap.det.comp ρ
  obtain ⟨hc, hs⟩ := q.large hd
  haveI := hs
  rcases φ.normal_ker.eq_bot_or_eq_top with h | h
  · haveI := isCyclic_of_subgroup_isDomain φ ((φ.ker_eq_bot_iff).mp h)
    obtain ⟨y, hy⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := D)
    have := q.orders y
    omega
  · change φ x = 1
    rw [MonoidHom.ker_eq_top_iff.mp h]
    rfl

end RotationImage

/-- The surviving signed vertices are `V`, their kernel-orbits are `B`.
Only the fifth-turn property of vertex stabilizers is needed. The
condition on equal images asks for transitivity of the kernel on each
fibre. Constancy in the other direction follows from equivariance. -/
structure Branches (q : RotationImage A D) (ρ : D →* Module.End K U)
    (V B : Type*) [MulAction D B] where
  size : Nat.card V ≤ 12
  turn : q.J →* Equiv.Perm V
  pole : ∀ j v, turn j v = v → j ^ 5 = 1
  opp : V → V
  inv : Function.Involutive opp
  commute : ∀ j v, opp (turn j v) = turn j (opp v)
  orbit : V → B
  onto : Function.Surjective orbit
  act : ∀ j v, orbit (turn j v) = q.π j • orbit v
  descend : ∀ v w, orbit v = orbit w → ∃ j, q.π j = 1 ∧ turn j v = w
  label : B → U
  nonzero : ∀ b, label b ≠ 0
  antipode : ∀ v, label (orbit (opp v)) = -label (orbit v)
  equivariant : ∀ d b, label (d • b) = ρ d (label b)

variable {q : RotationImage A D} {ρ : D →* Module.End K U}
  {V B : Type*} [MulAction D B]

namespace Branches

variable (a : Branches q ρ V B)

noncomputable def opposite (b : B) : B := a.orbit (a.opp (Function.surjInv a.onto b))

omit [FiniteDimensional K U] in
theorem opp_orbit (v : V) : a.opposite (a.orbit v) = a.orbit (a.opp v) := by
  obtain ⟨j,hj,h⟩ := a.descend _ v (Function.surjInv_eq a.onto (a.orbit v))
  have hw := a.act j (a.opp (Function.surjInv a.onto (a.orbit v)))
  rw [← a.commute, h, hj, one_smul] at hw
  exact hw.symm

omit [FiniteDimensional K U] in
theorem opp_inv : Function.Involutive a.opposite := by
  intro b
  obtain ⟨v, rfl⟩ := a.onto b
  rw [a.opp_orbit, a.opp_orbit, a.inv v]

omit [FiniteDimensional K U] in
theorem opp_commute (d : D) (b : B) : a.opposite (d • b) = d • a.opposite b := by
  obtain ⟨v, rfl⟩ := a.onto b
  obtain ⟨j, rfl⟩ := q.onto d
  rw [← a.act, a.opp_orbit, a.commute, a.act, a.opp_orbit]

omit [FiniteDimensional K U] in
theorem opp_ne (h₂ : (2 : K) ≠ 0) (b : B) : a.opposite b ≠ b := by
  obtain ⟨v, rfl⟩ := a.onto b
  rw [a.opp_orbit]
  intro h
  have he := a.antipode v
  rw [h] at he
  apply smul_ne_zero h₂ (a.nonzero (a.orbit v))
  rw [two_smul, ← neg_eq_iff_add_eq_zero]
  exact he.symm

include a in
theorem rank_pos [Nonempty V] : 1 ≤ finrank K U := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact finrank_pos_iff.mpr ⟨_, _, a.nonzero (a.orbit v)⟩

omit [FiniteDimensional K U] in
include a in
theorem parity [Nonempty V] [Finite B] (h₂ : (2 : K) ≠ 0) :
    2 ≤ Nat.card B ∧ Even (Nat.card B) := by
  classical
  letI := Fintype.ofFinite B
  let s : Function.End B := a.opposite
  have hs : s ^ 2 ^ 1 = 1 := by
    rw [pow_one, sq]
    exact funext a.opp_inv
  haveI : IsEmpty (Function.fixedPoints s) := ⟨fun x => a.opp_ne h₂ x.1 x.2⟩
  have h := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hs
  rw [Fintype.card_eq_zero (α := Function.fixedPoints s), ← Nat.card_eq_fintype_card] at h
  haveI : Nonempty B := Nonempty.map a.orbit inferInstance
  have : Nat.card B % 2 = 0 := h
  have := Nat.card_pos (α := B)
  exact ⟨by omega, Nat.even_iff.mpr (by omega)⟩

omit [FiniteDimensional K U] in
include a in
theorem fifth {d : D} {b : B} (h : d • b = b) : d ^ 5 = 1 := by
  obtain ⟨v, rfl⟩ := a.onto b
  obtain ⟨j, rfl⟩ := q.onto d
  obtain ⟨k, hk, hv⟩ := a.descend _ _ ((a.act j v).trans h)
  have he : a.turn (k*j) v = v := by rw [map_mul, Equiv.Perm.mul_apply, hv]
  have hw := congrArg q.π (a.pole _ _ he)
  simpa only [map_pow, map_mul, hk, one_mul, map_one] using hw

omit [FiniteDimensional K U] in
include a in
theorem free (faith : Function.Injective ρ) (hr : finrank K U = 1)
    (d : D) (b : B) (h : d • b = b) : d = 1 := by
  have hh := a.equivariant d b
  rw [h] at hh
  have he : ρ d = 1 := by
    ext x
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ (a.nonzero b)).mp hr x
    rw [map_smul, ← hh, Module.End.one_apply]
  exact faith (he.trans (map_one ρ).symm)

theorem free_dvd [Finite D] [Finite B] (h : ∀ d : D, ∀ b : B, d • b = b → d = 1) :
    Nat.card D ∣ Nat.card B := by
  classical
  letI := Fintype.ofFinite B
  letI := Fintype.ofFinite D
  letI := Fintype.ofFinite (Quotient (orbitRel D B))
  have hs (b : B) : Fintype.card (stabilizer D b) = 1 := by
    rw [← Nat.card_eq_fintype_card, Subgroup.card_eq_one]
    exact bot_unique (fun d hd => h d b (mem_stabilizer_iff.mp hd))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    card_eq_sum_card_group_div_card_stabilizer D B]
  apply Finset.dvd_sum
  intro i _
  rw [hs, Nat.div_one]

omit [FiniteDimensional K U] in
include a in
/-- If there are more rotations than branches, no branch can have a
free orbit. Already one nontrivial stabilizer forces twelve branches. -/
theorem twelve [Finite D] [Finite V] [Nonempty V] [Finite B]
    (h₂ : (2 : K) ≠ 0) (hb : 4 ≤ Nat.card B) (hd : Nat.card B < Nat.card D)
    (fix : ∀ d : D, d ≠ 1 → Nat.card (fixedBy B d) ≤ 2) : Nat.card B = 12 := by
  classical
  have hn : ¬ ∀ d : D, ∀ b : B, d • b = b → d = 1 :=
    fun h => (Nat.le_of_dvd (by omega) (free_dvd h)).not_gt hd
  push_neg at hn
  obtain ⟨d, b, he, hn⟩ := hn
  letI := Fintype.ofFinite B
  let s : Function.End B := MulAction.toEndHom d
  have hs : s ^ 5 ^ 1 = 1 := by
    unfold s
    rw [pow_one, ← map_pow, a.fifth he, map_one]
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hm := Equiv.Perm.card_fixedPoints_modEq (p := 5) (n := 1) hs
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hm
  have hcard : Nat.card (Function.fixedPoints s) = 2 := by
    refine le_antisymm (fix d hn) ?_
    have he' : d • a.opposite b = a.opposite b := by rw [← a.opp_commute, he]
    haveI : Nontrivial (Function.fixedPoints s) :=
      ⟨⟨⟨a.opposite b, he'⟩, ⟨b, he⟩, fun h => a.opp_ne h₂ b (congrArg Subtype.val h)⟩⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  rw [hcard] at hm
  have hc := (Nat.card_le_card_of_surjective a.orbit a.onto).trans a.size
  have hpar := (a.parity h₂).2
  rw [Nat.even_iff] at hpar
  change Nat.card B % 5 = 2 at hm
  omega

end Branches
end FourteenCovers.Square
