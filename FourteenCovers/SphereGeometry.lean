import FourteenCovers.Spheres
import FourteenCovers.SphereCover

/-!
## The square-level genus theorem from actions and Euler characteristics

The two geometric identities count the incidence pairs of a point and
a nonidentity stabilizer element. Their evaluation, branch parity, the
rotation constraints and both fixed-point bounds are proved here.
-/

namespace FourteenCovers.Square
open Module MulAction

variable {A D K U V B R : Type*} {Y : Type} [Group A] [Group D] [Field K]
  [AddCommGroup U] [Module K U] [MulAction D B]
  {q : RotationImage A D} {ρ : D →* Module.End K U} {a : Branches q ρ V B}
  [AddAction U Y] [MulAction D Y] [MulAction D R]

/-- At each point of the source, count every nonzero translation fixing it. -/
abbrev TranslationPairs (U Y : Type*) [AddCommGroup U] [AddAction U Y] :=
  Σ y : Y, {u : AddAction.stabilizer U y // u ≠ 0}

/-- The same incidence count for rotations, grouped by the rotation. -/
abbrev RotationPairs (D Y : Type*) [Group D] [MulAction D Y] :=
  Σ d : {d : D // d ≠ 1}, fixedBy Y d.val

/-- Riemann–Hurwitz for the translation quotient of genus zero and for
the rotation quotient of genus `g`. -/
structure Euler (D U Y : Type*) [Group D] [AddCommGroup U] [MulAction D Y] [AddAction U Y]
    (g : ℕ) where
  upstairs : ℕ
  translations : 2 * (upstairs : ℤ) - 2 =
    -2 * (Nat.card U : ℤ) + Nat.card (TranslationPairs U Y)
  rotations : (Nat.card D : ℤ) * (2 * (g : ℤ) - 2) =
    2 * (upstairs : ℤ) - 2 - Nat.card (RotationPairs D Y)

private theorem omit_card {X : Type*} [Finite X] (x : X) :
    Nat.card {y // y ≠ x} = Nat.card X - 1 := by
  classical
  letI := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (· = x), Fintype.card_subtype_eq]

namespace Cover

variable (C : Cover a Y R) {p g : ℕ}

private abbrev MarkedPairs := Σ b : B, Σ y : {y // C.proj y = C.mark b},
    {u : AddAction.stabilizer U y.val // u ≠ 0}

private def forgetMark : C.MarkedPairs → TranslationPairs U Y
  | ⟨_, y, u⟩ => ⟨y.val, u⟩

private theorem forget_bijective : Function.Bijective C.forgetMark := by
  constructor
  · rintro ⟨b, ⟨y,hy⟩, u⟩ ⟨c, ⟨z,hz⟩, v⟩ h
    change (⟨y,u⟩ : TranslationPairs U Y) = ⟨z,v⟩ at h
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj h
    obtain rfl := C.mark.injective (hy.symm.trans hz)
    obtain rfl := eq_of_heq h'
    rfl
  · rintro ⟨y, u⟩
    rcases (C.inertia y u.val.val).mp u.val.property with h | ⟨b, hb, _⟩
    · exact (u.property (Subtype.ext h)).elim
    · exact ⟨⟨b, ⟨y,hb⟩, u⟩, rfl⟩

variable [FiniteDimensional K U] [Finite K]

include C in
theorem translation_count [Finite B] (hp : Nat.card K = p) (hp' : 0 < p) :
    Nat.card (TranslationPairs U Y) = Nat.card B * (p ^ (finrank K U - 1) * (p - 1)) := by
  haveI : Finite U := Module.finite_of_finite K
  letI := Fintype.ofFinite B
  haveI (b : B) : Finite {y // C.proj y = C.mark b} :=
    Nat.finite_of_card_ne_zero (by rw [C.branch_card hp hp']; exact (pow_pos hp' _).ne')
  rw [← Nat.card_congr (Equiv.ofBijective C.forgetMark C.forget_bijective), Nat.card_sigma]
  have hc (b : B) :
      Nat.card (Σ y : {y // C.proj y = C.mark b}, {u : AddAction.stabilizer U y.val // u ≠ 0}) =
        p ^ (finrank K U - 1) * (p - 1) := by
    letI := Fintype.ofFinite {y // C.proj y = C.mark b}
    rw [Nat.card_sigma, Finset.sum_const_nat (m := p-1), Finset.card_univ,
      ← Nat.card_eq_fintype_card, C.branch_card hp hp']
    intro y _
    rw [omit_card, C.branch_stabilizer b y.val y.property, hp]
  rw [Finset.sum_const_nat (fun b _ => hc b), Finset.card_univ, Nat.card_eq_fintype_card]

include C in
theorem finite_fixed (d : D) (hd : d ≠ 1) : Finite (fixedBy Y d) := by
  haveI : Finite (fixedBy R d) := Nat.finite_of_card_ne_zero (by rw [C.poles d hd]; decide)
  haveI : Finite U := Module.finite_of_finite K
  haveI (x : fixedBy R d) : Finite (C.fibre d x).Point :=
    Finite.of_surjective _ (C.fibre d x).onto
  haveI (x : fixedBy R d) : Finite {y // C.fixedProjection d y = x} := by
    haveI : Finite {z // C.proj z = x.val} := this x
    exact Finite.of_equiv _ (C.fixedEquiv d x).symm
  exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv (C.fixedProjection d))

variable [Finite D]

noncomputable def indexRotations (D : Type*) [Group D] [Finite D] :
    Fin (Nat.card D - 1) ≃ {d : D // d ≠ 1} := by
  letI := Fintype.ofFinite {d : D // d ≠ 1}
  exact (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, omit_card])).symm

include C in
theorem rotation_count :
    Nat.card (RotationPairs D Y) =
      ∑ i, Nat.card (fixedBy Y (indexRotations D i).val) := by
  letI := Fintype.ofFinite {d : D // d ≠ 1}
  haveI (d : {d : D // d ≠ 1}) : Finite (fixedBy Y d.val) := C.finite_fixed d.val d.property
  rw [Nat.card_sigma]
  exact (Fintype.sum_equiv (indexRotations D) _ _ (fun _ => rfl)).symm

variable [IsSimpleGroup A] [Finite A] [Finite V] [Nonempty V] [Finite B] [CharP K p]

/-- Supply every arithmetic input of `SphereData` from the two actions
and the ordinary (unevaluated) incidence formulas. -/
noncomputable def sphereData (hp : Nat.card K = p) (hp' : 7 ≤ p)
    (faith : Function.Injective ρ) (e : Euler D U Y g) :
    SphereData p (finrank K U) (Nat.card B) (Nat.card D) g := by
  have h₂ : (2 : K) ≠ 0 := by
    have hn : ((2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact fun h => (Nat.le_of_dvd (by decide : 0 < 2) h).not_gt (by omega)
    simpa using hn
  have hr := a.rank_pos
  have hn (d : D) (hd : d ≠ 1) : ρ d ≠ 1 := fun h => hd (faith (h.trans (map_one ρ).symm))
  refine {
    hp := hp'
    hr := hr
    hd := Nat.card_pos
    hb := a.parity h₂
    upstairs := e.upstairs
    fixed := fun i => Nat.card (fixedBy Y (indexRotations D i).val)
    firstRH := ?_
    secondRH := ?_
    fibre := ?_
    scalar := ?_
    higher := ?_
    involution := ?_
  }
  · rw [e.translations, C.translation_count hp (by omega),
      Module.natCard_eq_pow_finrank (K := K) (V := U), hp,
      show p ^ finrank K U = p ^ (finrank K U - 1) * p by
        rw [← pow_succ, Nat.sub_add_cancel hr]]
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)]
    ring
  · rw [e.rotations, C.rotation_count, Nat.cast_sum]
  · intro i
    obtain ⟨d,hd⟩ := indexRotations D i
    have hf := C.fixed_bound hp hp' d hd (moved_rank (hn d hd))
    exact_mod_cast hf
  · intro _ h
    exact ⟨Branches.free_dvd (a.free faith h), q.scalar ρ faith h⟩
  · intro hb _
    rcases le_or_gt (Nat.card D) (Nat.card B) with h | h
    · exact .inl h
    have ht := a.twelve h₂ hb h C.branch_fixed
    rw [ht] at h
    refine .inr ⟨(q.large h).1, ht, ?_⟩
    intro i
    obtain ⟨d,hd⟩ := indexRotations D i
    have he : ρ d ^ orderOf d = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
    have hm := moved_rank_two (q.order_unit hp' d) he (hn d hd) (q.det_one h ρ d)
    have hf := C.fixed_bound hp hp' d hd hm
    exact_mod_cast hf
  · intro h _ _ i
    exact C.fixed_exact hp hp' faith h _ (indexRotations D i).property

include C in
theorem sphere_iff (hp : Nat.card K = p) (hp' : 7 ≤ p)
    (faith : Function.Injective ρ) (e : Euler D U Y g) :
    g = 0 ↔ Nat.card B = 2 := (C.sphereData hp hp' faith e).sphere_iff

include C in
theorem genus_gap (hp : Nat.card K = p) (hp' : 7 ≤ p)
    (faith : Function.Injective ρ) (e : Euler D U Y g) (hb : 4 ≤ Nat.card B) :
    p - 1 ≤ 2 * g ∧
      (2 * g = p - 1 ↔ finrank K U = 1 ∧ Nat.card B = 4 ∧ Nat.card D = 2) :=
  (C.sphereData hp hp' faith e).genus_gap hb

end Cover
end FourteenCovers.Square
