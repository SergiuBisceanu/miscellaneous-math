import FourteenCovers.SphereAxes

/-!
## Constructing the branches from the projected axes

The rotation action on six signed axes is transitive. Restrict it to
the surviving vertices, then form the actual orbit quotient by the
kernel of the projected group. The resulting labels intertwine the
quotient action and give both signs for every surviving coordinate.
-/

namespace FourteenCovers.Square
open AllLevels Lifting MulAction

abbrev EndPoint := Axis × Bool

def reverseEnd (w : EndPoint) : EndPoint := (w.1, !w.2)

variable {A D K U T : Type*} [Group A] [Group D] [Field K] [AddCommGroup U]
  [Module K U] [CommRing T] [Algebra K T] {q : RotationImage A D}
  {ρ : D →* Module.End K U} {ax : Axes K T} {π : V T →ₗ[K] U}

noncomputable def signedValue (ax : Axes K T) (π : V T →ₗ[K] U) (w : EndPoint) : U :=
  if w.2 then -π (ax.v w.1) else π (ax.v w.1)

theorem signed_neg (w : EndPoint) :
    signedValue ax π (reverseEnd w) = -signedValue ax π w := by
  rcases w with ⟨i, _ | _⟩ <;> simp [signedValue, reverseEnd]

abbrev Surviving (ax : Axes K T) (π : V T →ₗ[K] U) :=
  {w : EndPoint // signedValue ax π w ≠ 0}

theorem surviving_nonempty (ax : Axes K T) (h : π ≠ 0) : Nonempty (Surviving ax π) := by
  by_contra hn
  apply h
  apply ax.v.ext
  intro i
  by_contra hi
  exact hn ⟨⟨(i,false), hi⟩⟩

structure SignedAction (q : RotationImage A D) (ρ : D →* Module.End K U)
    (ax : Axes K T) (π : V T →ₗ[K] U) where
  turn : A →* Equiv.Perm EndPoint
  transitive : ∀ v w, ∃ d, turn d v = w
  comm : ∀ d v, reverseEnd (turn d v) = turn d (reverseEnd v)
  action : ∀ (j : q.J) v, signedValue ax π (turn j.val v) = ρ (q.π j) (signedValue ax π v)

namespace SignedAction
variable (s : SignedAction q ρ ax π)

theorem fifth (d : A) (v : EndPoint) (h : s.turn d v = v) : d ^ 5 = 1 := by
  letI : MulAction A EndPoint := MulAction.compHom EndPoint s.turn
  have he : orbit A v = Set.univ := Set.eq_univ_of_forall (fun w => s.transitive v w)
  have hc := (Nat.card_congr (orbitProdStabilizerEquivGroup A v)).trans q.size
  rw [Nat.card_prod, he, Nat.card_congr (Equiv.Set.univ EndPoint), Nat.card_eq_fintype_card
    (α := EndPoint), show Fintype.card EndPoint = 12 by decide] at hc
  have hh : Nat.card (stabilizer A v) = 5 := by omega
  let z : stabilizer A v := ⟨d,h⟩
  have hz := pow_card_eq_one' (x := z)
  rw [hh] at hz
  exact congrArg Subtype.val hz

private theorem stable (j : q.J) (v : EndPoint) :
    signedValue ax π (s.turn j.val v) ≠ 0 ↔ signedValue ax π v ≠ 0 := by
  rw [s.action]
  constructor
  · intro hn h
    exact hn (by rw [h, map_zero])
  · intro hn h
    have hh := congrArg (ρ (q.π j)⁻¹) h
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply, map_zero] at hh
    exact hn hh

def act : q.J →* Equiv.Perm (Surviving ax π) where
  toFun j := (s.turn j.val).subtypePerm (s.stable j)
  map_one' := by ext v <;> simp
  map_mul' i j := by ext v <;> simp

def rel : Setoid (Surviving ax π) where
  r v w := ∃ j, q.π j = 1 ∧ s.act j v = w
  iseqv := {
    refl := fun v => ⟨1, map_one _, by simp⟩
    symm := by
      rintro v _ ⟨j, hj, rfl⟩
      exact ⟨j⁻¹, by simp [hj], by simp⟩
    trans := by
      rintro v _ _ ⟨j, hj, rfl⟩ ⟨k, hk, rfl⟩
      exact ⟨k*j, by simp [hj,hk], by simp⟩
  }

def Orbits := Quotient s.rel

def orbit (v : Surviving ax π) : s.Orbits := Quotient.mk s.rel v

theorem onto : Function.Surjective s.orbit := Quotient.mk_surjective

instance : Finite s.Orbits := Finite.of_surjective _ s.onto

private theorem same (j k : q.J) (h : q.π j = q.π k) (v : Surviving ax π) :
    s.orbit (s.act j v) = s.orbit (s.act k v) := by
  exact Quotient.sound (s := s.rel) ⟨k*j⁻¹, by simp [h], by simp⟩

private def move (j : q.J) : s.Orbits → s.Orbits :=
  Quotient.map (s.act j) (by
    rintro v _ ⟨k, hk, rfl⟩
    exact ⟨j*k*j⁻¹, by simp [hk], by simp⟩)

noncomputable instance : MulAction D s.Orbits where
  smul d := s.move (Function.surjInv q.onto d)
  one_smul b := by
    obtain ⟨v,rfl⟩ := s.onto b
    exact (s.same _ 1 ((Function.surjInv_eq q.onto 1).trans (map_one q.π).symm) v).trans (by simp)
  mul_smul d e b := by
    obtain ⟨v,rfl⟩ := s.onto b
    have he := s.same (Function.surjInv q.onto (d*e))
      (Function.surjInv q.onto d * Function.surjInv q.onto e)
      (by simp [Function.surjInv_eq q.onto]) v
    rw [map_mul, Equiv.Perm.mul_apply] at he
    exact he

private noncomputable def label : s.Orbits → U :=
  Quotient.lift (fun v => signedValue ax π v.val) (by
    rintro v _ ⟨j,hj,rfl⟩
    exact (by rw [hj,map_one,Module.End.one_apply] : ρ (q.π j) (signedValue ax π v.val) =
      signedValue ax π v.val).symm.trans (s.action j v.val).symm)

theorem orbit_act (j : q.J) (v : Surviving ax π) :
    s.orbit (s.act j v) = q.π j • s.orbit v :=
  s.same j _ (Function.surjInv_eq q.onto (q.π j)).symm v

noncomputable def branches : Branches q ρ (Surviving ax π) s.Orbits where
  size := by
    refine (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ?_
    rw [Nat.card_eq_fintype_card]
    decide
  turn := s.act
  pole := fun j v h => Subtype.ext (s.fifth j.val v.val (congrArg Subtype.val h))
  opp v := ⟨reverseEnd v.val, by rw [signed_neg]; exact neg_ne_zero.mpr v.property⟩
  inv := by
    intro v
    exact Subtype.ext (by simp [reverseEnd])
  commute := fun j v => Subtype.ext (s.comm j.val v.val)
  orbit := s.orbit
  onto := s.onto
  act := s.orbit_act
  descend := fun _ _ h => Quotient.exact (s := s.rel) h
  label := s.label
  nonzero := by
    intro b
    obtain ⟨v,rfl⟩ := s.onto b
    exact v.property
  antipode := fun v => signed_neg v.val
  equivariant := by
    intro d b
    obtain ⟨j,rfl⟩ := q.onto d
    obtain ⟨v,rfl⟩ := s.onto b
    rw [← s.orbit_act]
    exact s.action j v.val

theorem labels (i : Axis) (hi : π (ax.v i) ≠ 0) :
    ∃ w, s.branches.label (s.branches.orbit w) = π (ax.v i) := ⟨⟨(i,false),hi⟩, rfl⟩

variable {R G : Type*} {Y : Type} [Group G] [AddAction U Y] [MulAction D Y] [MulAction D R]
  [FiniteDimensional K U] [IsSimpleGroup A] [Finite A] [Finite D] [Finite K]
  {p g : ℕ} [CharP K p]

/-- From the projected signed basis to the exact input of the lifting
argument. The branch count is the cardinal of the kernel-orbit type. -/
noncomputable def squareData (C : Cover s.branches Y R) (F : Filtration G T) (S : Subgroup G)
    (hp : Nat.card K = p) (hp' : 7 ≤ p) (faith : Function.Injective ρ) (e : Euler D U Y g)
    (hπ : π ≠ 0) (layer : ∀ x ∈ F.P 1, x ∈ S ↔ π (F.coeff 1 x) = 0) :
    SquareData F S ax π p (Nat.card s.Orbits) (Nat.card D) g := by
  haveI := surviving_nonempty ax hπ
  exact C.squareData F S hp hp' faith e layer s.labels

/-- The two-orbit test in terms of actual vertices. Starting from one
surviving end, the kernel reaches one end of every surviving axis. -/
def reachesAxes : Prop :=
  ∃ w, ∀ v, ∃ j, q.π j = 1 ∧ (s.act j w = v ∨ s.act j w = s.branches.opp v)

omit [FiniteDimensional K U] [IsSimpleGroup A] [Finite A] [Finite D] [Finite K] in
theorem two_iff (h₂ : (2 : K) ≠ 0) : Nat.card s.Orbits = 2 ↔ s.reachesAxes := by
  let a := s.branches
  have he (v w : Surviving ax π) :
      a.orbit v = a.orbit w ∨ a.orbit v = a.opposite (a.orbit w) ↔
      ∃ j, q.π j = 1 ∧ (s.act j w = v ∨ s.act j w = a.opp v) := by
    constructor
    · rintro (h | h)
      · obtain ⟨j,hj,hv⟩ := a.descend _ _ h.symm
        exact ⟨j,hj,.inl hv⟩
      · have hv := congrArg a.opposite h
        rw [a.opp_inv _, a.opp_orbit] at hv
        obtain ⟨j,hj,hv⟩ := a.descend _ _ hv.symm
        exact ⟨j,hj,.inr hv⟩
    · rintro ⟨j,hj,hv | hv⟩
      · left
        exact Quotient.sound (s := s.rel) ⟨j,hj,hv⟩ |>.symm
      · right
        have h : a.orbit w = a.orbit (a.opp v) := Quotient.sound (s := s.rel) ⟨j,hj,hv⟩
        rw [h, ← a.opp_orbit, a.opp_inv]
  rw [Nat.card_eq_two_iff]
  constructor
  · rintro ⟨x, y, hxy, hp⟩
    have h : a.opposite x ∈ ({x,y} : Set s.Orbits) := hp.symm ▸ Set.mem_univ _
    have hy : a.opposite x = y := (Set.mem_insert_iff.mp h).resolve_left (a.opp_ne h₂ x)
    obtain ⟨w,hw⟩ := a.onto x
    refine ⟨w, fun v => (he v w).mp ?_⟩
    rw [hw,hy]
    have h' : a.orbit v ∈ ({x,y} : Set s.Orbits) := hp.symm ▸ Set.mem_univ _
    exact Set.mem_insert_iff.mp h'
  · rintro ⟨w,hw⟩
    refine ⟨a.orbit w, a.opposite (a.orbit w), (a.opp_ne h₂ _).symm, Set.eq_univ_of_forall ?_⟩
    intro x
    obtain ⟨v,rfl⟩ := a.onto x
    exact Set.mem_insert_iff.mpr ((he v w).mpr (hw v))

/-- A sphere exactly when the kernel is transitive up to antipodes on
the nonzero ends of the six projected coordinates. -/
theorem sphere_iff (C : Cover s.branches Y R) (hp : Nat.card K = p) (hp' : 7 ≤ p)
    (faith : Function.Injective ρ) (e : Euler D U Y g) (hπ : π ≠ 0) :
    g = 0 ↔ s.reachesAxes := by
  haveI := surviving_nonempty ax hπ
  have h₂ : ((2 : ℕ) : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact fun h => (Nat.le_of_dvd (by decide : 0 < 2) h).not_gt (by omega)
  exact (C.sphere_iff hp hp' faith e).trans (s.two_iff (by simpa using h₂))

end SignedAction
end FourteenCovers.Square
