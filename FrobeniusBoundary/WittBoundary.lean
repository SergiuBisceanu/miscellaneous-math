import FrobeniusBoundary.Boundary

/-!
# The boundary at a vertical divisor as a pushout

Represent a pole by a numerator in A with fixed denominator q. Thus the
regular inclusion multiplies by q and ρ sends b to the outer germ of b/q.
Only solvability of the integral difference equation is needed for the
pushout. Injectivity of multiplication by q makes the finite sequence
short exact. No splitting of the difference operator is chosen.
-/

namespace FrobeniusBoundary

open Function

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Difference operators and restriction of a divided numerator. -/
structure WittDatum (A B : Type*) [AddCommGroup A] [AddCommGroup B] where
  q : ℕ
  d : A →+ A
  D : B →+ B
  ρ : A →+ B
  comm : ∀ b, D (ρ b) = ρ (d b)

namespace WittDatum

variable (X : WittDatum A B)

def boundary : Datum A A B where
  i := nsmulAddMonoidHom X.q
  r := X.ρ
  d := X.d
  D := X.D
  comm b := by rw [X.comm, nsmulAddMonoidHom_apply, map_nsmul]; rfl

/-- Truncated numerators and truncated integral constants. -/
abbrev T := X.boundary.P
abbrev C := X.d.ker ⧸ (nsmulAddMonoidHom (α := X.d.ker) X.q).range

def reduce : A →+ X.T := X.boundary.mkP
def reduceConst : X.d.ker →+ X.C := QuotientAddGroup.mk' _

theorem reduce_zero (b : A) : X.reduce b = 0 ↔ ∃ a : A, X.q • a = b :=
  Datum.mk_zero X.boundary.i b

theorem reduce_onto : Surjective X.reduce := QuotientAddGroup.mk'_surjective _
theorem reduceConst_onto : Surjective X.reduceConst := QuotientAddGroup.mk'_surjective _

/-- The finite difference operator. -/
def delta : X.T →+ X.T :=
  QuotientAddGroup.lift X.boundary.i.range (X.reduce.comp X.d) (by
    rintro _ ⟨a, rfl⟩
    change X.reduce (X.d (X.q • a)) = 0
    exact (X.reduce_zero _).mpr ⟨X.d a, (map_nsmul _ _ _).symm⟩)

theorem delta_reduce (b : A) : X.delta (X.reduce b) = X.reduce (X.d b) := rfl

def mark : X.C →+ X.T :=
  QuotientAddGroup.lift _ (X.reduce.comp X.d.ker.subtype) (by
    rintro _ ⟨a, rfl⟩
    exact (X.reduce_zero _).mpr ⟨a, rfl⟩)

theorem mark_reduce (a : X.d.ker) : X.mark (X.reduceConst a) = X.reduce a := rfl

theorem mark_injective (hq : Injective (fun a : A => X.q • a)) : Injective X.mark := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c
  obtain ⟨a, rfl⟩ := X.reduceConst_onto c
  rw [X.mark_reduce, X.reduce_zero]
  rintro ⟨b, hb⟩
  have hd : X.d b = 0 := by
    apply hq
    change X.q • X.d b = X.q • (0 : A)
    rw [← map_nsmul, hb, AddMonoidHom.mem_ker.mp a.property, smul_zero]
  apply (Datum.mk_zero (nsmulAddMonoidHom (α := X.d.ker) X.q) a).mpr
  refine ⟨⟨b, hd⟩, ?_⟩
  apply Subtype.ext
  rw [nsmulAddMonoidHom_apply, AddSubgroup.coe_nsmul]
  exact hb

theorem delta_onto (hd : Surjective X.d) : Surjective X.delta := by
  intro x
  obtain ⟨b, rfl⟩ := X.reduce_onto x
  obtain ⟨a, rfl⟩ := hd b
  exact ⟨X.reduce a, rfl⟩

theorem finite_exact (hd : Surjective X.d) : Exact X.mark X.delta := by
  intro x
  constructor
  · obtain ⟨b, rfl⟩ := X.reduce_onto x
    rw [X.delta_reduce, X.reduce_zero]
    rintro ⟨a, ha⟩
    obtain ⟨u, rfl⟩ := hd a
    have hc : X.d (b - X.q • u) = 0 := by rw [map_sub, map_nsmul, ha, sub_self]
    refine ⟨X.reduceConst ⟨_, hc⟩, ?_⟩
    change X.reduce (b - X.q • u) = X.reduce b
    rw [map_sub, (X.reduce_zero _).mpr ⟨u, rfl⟩, sub_zero]
  · rintro ⟨c, rfl⟩
    obtain ⟨a, rfl⟩ := X.reduceConst_onto c
    rw [X.mark_reduce, X.delta_reduce, AddMonoidHom.mem_ker.mp a.property, map_zero]

/-- The numerator b gives the pair (d b, ρ b). -/
def pair : A →+ X.boundary.pairs where
  toFun b := ⟨(X.d b, X.ρ b), X.comm b⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; simp

theorem pair_multiple (a : A) : X.pair (X.q • a) = X.boundary.gauge a := by
  apply Subtype.ext
  exact Prod.ext (map_nsmul X.d _ _) rfl

/-- The direct map from the finite difference sequence to the boundary. -/
def witt : X.T →+ X.boundary.E :=
  QuotientAddGroup.lift X.boundary.i.range (X.boundary.mkE.comp X.pair) (by
    rintro _ ⟨a, rfl⟩
    change X.boundary.mkE (X.pair (X.q • a)) = 0
    rw [X.pair_multiple, Datum.gauge_zero])

theorem witt_reduce (b : A) : X.witt (X.reduce b) = X.boundary.mkE (X.pair b) := rfl

theorem proj_witt (x : X.T) : X.boundary.proj (X.witt x) = X.delta x := by
  obtain ⟨b, rfl⟩ := X.reduce_onto x
  rfl

/-- The numerator of a constant restricts to the corresponding divided
outer constant. -/
def divided : X.d.ker →+ X.boundary.D.ker where
  toFun a := ⟨X.ρ a, by
    change X.D (X.ρ a) = 0
    rw [X.comm, AddMonoidHom.mem_ker.mp a.property, map_zero]⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; simp

def divide : X.C →+ X.boundary.K :=
  QuotientAddGroup.lift _ (X.boundary.mkK.comp X.divided) (by
    rintro _ ⟨a, rfl⟩
    exact (Datum.mk_zero X.boundary.constants _).mpr ⟨a, rfl⟩)

theorem divide_reduce (a : X.d.ker) :
    X.divide (X.reduceConst a) = X.boundary.mkK (X.divided a) := rfl

theorem witt_mark (c : X.C) : X.witt (X.mark c) = X.boundary.inc (X.divide c) := by
  obtain ⟨a, rfl⟩ := X.reduceConst_onto c
  rw [X.mark_reduce, X.witt_reduce, X.divide_reduce, Datum.inc_mk]
  exact congrArg X.boundary.mkE (Subtype.ext (Prod.ext (AddMonoidHom.mem_ker.mp a.property) rfl))

/-- Add an arbitrary outer constant to a divided lift. -/
def present : X.T × X.boundary.K →+ X.boundary.E := X.witt.coprod X.boundary.inc

def relation : X.C →+ X.T × X.boundary.K := X.mark.prod (-X.divide)

theorem present_relation (c : X.C) : X.present (X.relation c) = 0 := by
  change X.witt (X.mark c) + X.boundary.inc (-X.divide c) = 0
  rw [X.witt_mark, map_neg, add_neg_cancel]

theorem present_onto (hd : Surjective X.d) : Surjective X.present := by
  intro e
  obtain ⟨x, hx⟩ := X.delta_onto hd (X.boundary.proj e)
  obtain ⟨k, hk⟩ := (X.boundary.exact hd (e - X.witt x)).mp
    (by rw [map_sub, X.proj_witt, hx, sub_self])
  refine ⟨(x, k), ?_⟩
  change X.witt x + X.boundary.inc k = e
  rw [hk, add_sub_cancel]

/-- Exactly the opposite translations by a truncated integral constant
are identified in the boundary. -/
theorem present_exact : Exact X.relation X.present := by
  rintro ⟨x, k⟩
  constructor
  · obtain ⟨b, rfl⟩ := X.reduce_onto x
    obtain ⟨z, rfl⟩ :=
      (show Surjective X.boundary.mkK from QuotientAddGroup.mk'_surjective _) k
    intro h
    change X.boundary.mkE (X.pair b) + X.boundary.mkE (X.boundary.vertical z) = 0 at h
    rw [← map_add] at h
    obtain ⟨a, ha⟩ := (Datum.mk_zero X.boundary.gauge _).mp h
    have he : X.pair (b - X.q • a) = -X.boundary.vertical z := by
      rw [map_sub, X.pair_multiple, ha, sub_add_cancel_left]
    have hc : X.d (b - X.q • a) = 0 := by
      have h₁ := congrArg (fun w : X.boundary.pairs => w.val.1) he
      change X.d (b - X.q • a) = -(0 : A) at h₁
      rwa [neg_zero] at h₁
    let c : X.d.ker := ⟨_, hc⟩
    have hz : X.divided c = -z :=
      Subtype.ext (congrArg (fun w : X.boundary.pairs => w.val.2) he)
    refine ⟨X.reduceConst c, Prod.ext ?_ ?_⟩
    · change X.reduce (b - X.q • a) = X.reduce b
      rw [map_sub, (X.reduce_zero _).mpr ⟨a, rfl⟩, sub_zero]
    · change -X.boundary.mkK (X.divided c) = X.boundary.mkK z
      rw [hz, map_neg, neg_neg]
  · rintro ⟨c, hc⟩
    rw [← hc, X.present_relation]

/-- Two decompositions represent the same lift exactly when their
difference is the relation attached to a unique finite constant. -/
theorem present_eq_iff (hq : Injective (fun a : A => X.q • a))
    (u v : X.T × X.boundary.K) :
    X.present u = X.present v ↔ ∃! c, X.relation c = u - v := by
  rw [← sub_eq_zero, ← map_sub, X.present_exact (u - v)]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, hc, ?_⟩
    intro b hb
    exact X.mark_injective hq (congrArg Prod.fst (hb.trans hc.symm))
  · exact fun h => h.exists

abbrev Pushout := (X.T × X.boundary.K) ⧸ X.relation.range

def fromPushout : X.Pushout →+ X.boundary.E :=
  QuotientAddGroup.lift X.relation.range X.present (by
    rintro _ ⟨c, rfl⟩
    exact X.present_relation c)

theorem fromPushout_bijective (hd : Surjective X.d) :
    Bijective X.fromPushout := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective X.relation.range x
    intro h
    exact (Datum.mk_zero X.relation z).mpr ((X.present_exact z).mp h)
  · intro e
    obtain ⟨z, rfl⟩ := X.present_onto hd e
    exact ⟨QuotientAddGroup.mk' X.relation.range z, rfl⟩

/-- The pushout of the finite extension along division on constants. -/
noncomputable def pushoutEquiv (hd : Surjective X.d) :
    X.Pushout ≃+ X.boundary.E :=
  AddEquiv.ofBijective X.fromPushout (X.fromPushout_bijective hd)

theorem pushoutEquiv_mk (hd : Surjective X.d)
    (b : A) (k : X.boundary.K) :
    X.pushoutEquiv hd (QuotientAddGroup.mk' X.relation.range (X.reduce b, k)) =
      X.boundary.mkE (X.pair b) + X.boundary.inc k := rfl

end WittDatum
end FrobeniusBoundary
