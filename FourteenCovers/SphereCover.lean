import FourteenCovers.SphereAction

/-!
## The two group actions on an intermediate cover (§§7–8)

The spaces of points may be infinite. We count the fibres and the fixed
points of individual rotations. The inertia-line hypothesis identifies
the translation stabilizers with the lines of the signed branch labels.
-/

namespace FourteenCovers.Square
open Module MulAction

variable {A D K U V B R : Type*} {Y : Type} [Group A] [Group D] [Field K]
  [AddCommGroup U] [Module K U] [MulAction D B]
  {q : RotationImage A D} {ρ : D →* Module.End K U}

/-- `Y → R` is the translation quotient. The branch embedding and the
inertia formula identify its ramified fibres. -/
structure Cover (a : Branches q ρ V B) (Y : Type) (R : Type*)
    [AddAction U Y] [MulAction D Y] [MulAction D R] where
  proj : Y → R
  onto : Function.Surjective proj
  preserve : ∀ u : U, ∀ y, proj (u +ᵥ y) = proj y
  transitive : ∀ y z, proj y = proj z → ∃ u : U, u +ᵥ y = z
  equivariant : ∀ d : D, ∀ y, proj (d • y) = d • proj y
  normal : ∀ (d : D) (u : U) (y : Y), d • (u +ᵥ y) = ρ d u +ᵥ d • y
  mark : B ↪ R
  action : ∀ d : D, ∀ b, mark (d • b) = d • mark b
  inertia : ∀ (y : Y) (u : U), u +ᵥ y = y ↔
    u = 0 ∨ ∃ b, proj y = mark b ∧ ∃ c : K, c • a.label b = u
  poles : ∀ d : D, d ≠ 1 → Nat.card (fixedBy R d) = 2

namespace Cover

variable [AddAction U Y] [MulAction D Y] [MulAction D R]
  {a : Branches q ρ V B} (C : Cover a Y R) {p : ℕ}

theorem branch_stabilizer (b : B) (y : Y) (hy : C.proj y = C.mark b) :
    Nat.card (AddAction.stabilizer U y) = Nat.card K := by
  let f : K → AddAction.stabilizer U y := fun c =>
    ⟨c • a.label b, (C.inertia _ _).mpr (.inr ⟨b, hy, c, rfl⟩)⟩
  have hf : Function.Injective f := by
    intro x z h
    exact (smul_left_injective K (a.nonzero b)) (congrArg Subtype.val h)
  have hg : Function.Surjective f := by
    intro u
    rcases (C.inertia _ _).mp u.property with h | ⟨b', h', c, hc⟩
    · exact ⟨0, Subtype.ext (by simp [f, h])⟩
    · obtain rfl := C.mark.injective (hy.symm.trans h')
      exact ⟨c, Subtype.ext hc⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨hf, hg⟩).symm

theorem branch_card [FiniteDimensional K U] (hp : Nat.card K = p)
    (hp' : 0 < p) (b : B) :
    Nat.card {y // C.proj y = C.mark b} = p ^ (finrank K U - 1) := by
  obtain ⟨y, hy⟩ := C.onto (C.mark b)
  have horb : {z | C.proj z = C.mark b} = AddAction.orbit U y := by
    ext z
    constructor
    · intro hz
      exact AddAction.mem_orbit_iff.mpr (C.transitive y z (hy.trans (Eq.symm hz)))
    · intro hz
      obtain ⟨u, rfl⟩ := AddAction.mem_orbit_iff.mp hz
      exact (C.preserve _ _).trans hy
  have hc := Nat.card_congr (AddAction.orbitProdStabilizerEquivAddGroup U y)
  rw [Nat.card_prod, C.branch_stabilizer b y hy, ← horb,
    Module.natCard_eq_pow_finrank (K := K) (V := U), hp] at hc
  have hr : 0 < finrank K U := finrank_pos_iff.mpr ⟨_, _, a.nonzero b⟩
  apply Nat.mul_right_cancel hp'
  rw [← pow_succ, Nat.sub_add_cancel hr]
  exact hc

include C in
theorem branch_fixed (d : D) (hd : d ≠ 1) : Nat.card (fixedBy B d) ≤ 2 := by
  haveI : Finite (fixedBy R d) := Nat.finite_of_card_ne_zero (by rw [C.poles d hd]; decide)
  let f : fixedBy B d → fixedBy R d := fun b =>
    ⟨C.mark b, (C.action d b).symm.trans (congrArg C.mark b.property)⟩
  refine (Nat.card_le_card_of_injective f ?_).trans (C.poles d hd).le
  exact fun _ _ h => Subtype.ext (C.mark.injective (congrArg Subtype.val h))

theorem fixes_inertia (d : D) (y : Y) (hy : d • C.proj y = C.proj y)
    (u : U) (hu : u +ᵥ y = y) : ρ d u = u := by
  rcases (C.inertia y u).mp hu with rfl | ⟨b, hb, c, rfl⟩
  · exact map_zero _
  · rw [hb, ← C.action] at hy
    rw [map_smul, ← a.equivariant, C.mark.injective hy]

def restrict (d : D) (x : fixedBy R d) :
    {y // C.proj y = x.val} → {y // C.proj y = x.val} :=
  fun y => ⟨d • y.val, by rw [C.equivariant, y.property]; exact x.property⟩

/-- An arbitrary point of a fibre supplies affine coordinates. -/
noncomputable def fibre (d : D) (x : fixedBy R d) : Fibre (ρ d) := by
  let y := Function.surjInv C.onto x.val
  have hy : C.proj y = x.val := Function.surjInv_eq _ _
  have hx : d • C.proj y = C.proj y := by rw [hy]; exact x.property
  have ho := C.transitive y (d • y) (by rw [C.equivariant, hx])
  refine {
    Point := {z // C.proj z = x.val}
    coord := fun u => ⟨u +ᵥ y, (C.preserve _ _).trans hy⟩
    onto := ?_
    act := C.restrict d x
    offset := Classical.choose ho
    affine := ?_
    inertia := ?_
  }
  · intro z
    obtain ⟨u, hu⟩ := C.transitive y z.val (hy.trans z.property.symm)
    exact ⟨u, Subtype.ext hu⟩
  · intro u
    apply Subtype.ext
    change d • (u +ᵥ y) = (ρ d u + Classical.choose ho) +ᵥ y
    rw [C.normal, add_vadd, Classical.choose_spec ho]
  · intro u v huv
    have hh : u +ᵥ y = v +ᵥ y := congrArg Subtype.val huv
    apply C.fixes_inertia d y hx
    rw [sub_eq_neg_add, add_vadd, hh, neg_vadd_vadd]

def fixedProjection (d : D) (y : fixedBy Y d) : fixedBy R d :=
  ⟨C.proj y, (C.equivariant d y).symm.trans (congrArg C.proj y.property)⟩

def fixedEquiv (d : D) (x : fixedBy R d) :
    {y // C.fixedProjection d y = x} ≃ Function.fixedPoints (C.restrict d x) where
  toFun y := ⟨⟨y.val.val, congrArg Subtype.val y.property⟩, Subtype.ext y.val.property⟩
  invFun y := ⟨⟨y.val.val, congrArg Subtype.val y.property⟩, Subtype.ext y.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [FiniteDimensional K U] [Finite K]

theorem fixed_sum (d : D) [Fintype (fixedBy R d)] :
    Nat.card (fixedBy Y d) = ∑ x, (C.fibre d x).count := by
  haveI : Finite U := Module.finite_of_finite K
  haveI (x : fixedBy R d) : Finite (C.fibre d x).Point :=
    Finite.of_surjective _ (C.fibre d x).onto
  haveI (x : fixedBy R d) : Finite {y // C.fixedProjection d y = x} := by
    haveI : Finite {z // C.proj z = x.val} := this x
    exact Finite.of_equiv _ (C.fixedEquiv d x).symm
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (C.fixedProjection d)), Nat.card_sigma]
  exact Finset.sum_congr rfl fun x _ => Nat.card_congr (C.fixedEquiv d x)

include C in
theorem fixed_bound [CharP K p] (hp : Nat.card K = p) (hp' : 7 ≤ p)
    (d : D) (hd : d ≠ 1) {k : ℕ}
    (hk : k ≤ finrank K (LinearMap.range (ρ d - 1))) :
    Nat.card (fixedBy Y d) ≤ 2 * p ^ (finrank K U - k) := by
  haveI : Finite (fixedBy R d) := Nat.finite_of_card_ne_zero (by rw [C.poles d hd]; decide)
  letI := Fintype.ofFinite (fixedBy R d)
  have he : ρ d ^ orderOf d = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  rw [C.fixed_sum]
  calc
    _ ≤ ∑ _ : fixedBy R d, p ^ (finrank K U - k) :=
      Finset.sum_le_sum fun x _ => (C.fibre d x).bound hp (q.order_unit hp' d) he hk
    _ = _ := by
      rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ,
        ← Nat.card_eq_fintype_card, C.poles d hd]

include C in
theorem fixed_exact [CharP K p] (hp : Nat.card K = p) (hp' : 7 ≤ p)
    (faith : Function.Injective ρ) (hr : finrank K U = 1)
    (d : D) (hd : d ≠ 1) : Nat.card (fixedBy Y d) = 2 := by
  haveI : Finite (fixedBy R d) := Nat.finite_of_card_ne_zero (by rw [C.poles d hd]; decide)
  letI := Fintype.ofFinite (fixedBy R d)
  have he : ρ d ^ orderOf d = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hn : ρ d ≠ 1 := fun h => hd (faith (h.trans (map_one ρ).symm))
  rw [C.fixed_sum, Finset.sum_const_nat (fun x _ =>
    (C.fibre d x).unique hp (q.order_unit hp' d) he hn hr), mul_one, Finset.card_univ,
    ← Nat.card_eq_fintype_card, C.poles d hd]

end Cover
end FourteenCovers.Square
