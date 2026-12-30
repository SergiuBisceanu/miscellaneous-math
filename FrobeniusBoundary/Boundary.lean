import Mathlib.Algebra.Exact
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
The additive boundary extension. All groups here are ordinary abelian groups.
The arguments also allow a difference operator on the outer group which is
only solvable on the image of the meromorphic group.
-/

namespace FrobeniusBoundary

open Function

variable {A M B : Type*} [AddCommGroup A] [AddCommGroup M] [AddCommGroup B]

/-- Regular functions, meromorphic functions and outer germs, with their
restriction maps and the two difference operators. -/
structure Datum (A M B : Type*) [AddCommGroup A] [AddCommGroup M] [AddCommGroup B] where
  i : A →+ M
  r : M →+ B
  d : A →+ A
  D : B →+ B
  comm : ∀ a, D (r (i a)) = r (i (d a))

namespace Datum

variable (X : Datum A M B)

/-- A meromorphic representative and an outer solution. -/
def pairs : AddSubgroup (M × B) where
  carrier := {z | X.D z.2 = X.r z.1}
  zero_mem' := by change X.D 0 = X.r 0; simp
  add_mem' := by
    intro x y hx hy
    change X.D x.2 = X.r x.1 at hx
    change X.D y.2 = X.r y.1 at hy
    change X.D (x.2 + y.2) = X.r (x.1 + y.1)
    rw [map_add, map_add, hx, hy]
  neg_mem' := by
    intro x hx
    change X.D x.2 = X.r x.1 at hx
    change X.D (-x.2) = X.r (-x.1)
    rw [map_neg, map_neg, hx]

def gauge : A →+ X.pairs where
  toFun a := ⟨(X.i (X.d a), X.r (X.i a)), X.comm a⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; simp

def constants : X.d.ker →+ X.D.ker where
  toFun a := ⟨X.r (X.i a), by
    rw [AddMonoidHom.mem_ker, X.comm, AddMonoidHom.mem_ker.mp a.property, map_zero, map_zero]⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; simp

def vertical : X.D.ker →+ X.pairs where
  toFun q := ⟨(0, q), by
    change X.D q = X.r 0
    rw [AddMonoidHom.mem_ker.mp q.property, map_zero]⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; simp

abbrev K := X.D.ker ⧸ X.constants.range
abbrev E := X.pairs ⧸ X.gauge.range
abbrev P := M ⧸ X.i.range

def mkK : X.D.ker →+ X.K := QuotientAddGroup.mk' _
def mkE : X.pairs →+ X.E := QuotientAddGroup.mk' _
def mkP : M →+ X.P := QuotientAddGroup.mk' _

theorem mk_zero {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (h : H) :
    QuotientAddGroup.mk' f.range h = 0 ↔ ∃ g, f g = h :=
  (QuotientAddGroup.eq_zero_iff h).trans AddMonoidHom.mem_range

theorem gauge_zero (a : A) : X.mkE (X.gauge a) = 0 :=
  (mk_zero X.gauge _).mpr ⟨a, rfl⟩

def inc : X.K →+ X.E :=
  QuotientAddGroup.lift X.constants.range (X.mkE.comp X.vertical) (by
    rintro _ ⟨a, rfl⟩
    change X.mkE (X.vertical (X.constants a)) = 0
    have e : X.vertical (X.constants a) = X.gauge a := by
      apply Subtype.ext
      change ((0 : M), X.r (X.i a)) = (X.i (X.d a), X.r (X.i a))
      rw [AddMonoidHom.mem_ker.mp a.property, map_zero]
    rw [e, X.gauge_zero])

def proj : X.E →+ X.P :=
  QuotientAddGroup.lift X.gauge.range
    (X.mkP.comp ((AddMonoidHom.fst M B).comp X.pairs.subtype)) (by
      rintro _ ⟨a, rfl⟩
      exact (mk_zero X.i _).mpr ⟨X.d a, rfl⟩)

theorem inc_mk (q : X.D.ker) :
    X.inc (X.mkK q) = X.mkE (X.vertical q) := rfl

theorem proj_mk (z : X.pairs) :
    X.proj (X.mkE z) = X.mkP z.val.1 := rfl

theorem inc_injective (hi : Injective X.i) : Injective X.inc := by
  apply (injective_iff_map_eq_zero _).mpr
  intro k
  obtain ⟨q, rfl⟩ := (show Surjective X.mkK from QuotientAddGroup.mk'_surjective _) k
  rw [inc_mk]
  intro h
  obtain ⟨a, ha⟩ := (mk_zero X.gauge _).mp h
  have hd : X.d a = 0 := by
    apply hi
    rw [map_zero]
    exact congrArg (fun z : X.pairs => z.val.1) ha
  apply (mk_zero X.constants _).mpr
  refine ⟨⟨a, hd⟩, ?_⟩
  exact Subtype.ext (congrArg (fun z : X.pairs => z.val.2) ha)

theorem exact (hd : Surjective X.d) : Exact X.inc X.proj := by
  intro e
  constructor
  · obtain ⟨z, rfl⟩ := (show Surjective X.mkE from QuotientAddGroup.mk'_surjective _) e
    rw [proj_mk]
    intro h
    obtain ⟨a, ha⟩ := (mk_zero X.i _).mp h
    obtain ⟨b, hb⟩ := hd a
    have hq : X.D (z.val.2 - X.r (X.i b)) = 0 := by
      rw [map_sub, X.comm, hb, ha, show X.D z.val.2 = X.r z.val.1 from z.property, sub_self]
    let q : X.D.ker := ⟨_, hq⟩
    have hz : X.vertical q = z - X.gauge b := by
      apply Subtype.ext
      change ((0 : M), z.val.2 - X.r (X.i b)) =
        (z.val.1 - X.i (X.d b), z.val.2 - X.r (X.i b))
      rw [hb, ha, sub_self]
    exact ⟨X.mkK q, by rw [inc_mk, hz, map_sub, gauge_zero, sub_zero]⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨q, rfl⟩ := (show Surjective X.mkK from QuotientAddGroup.mk'_surjective _) k
    rw [inc_mk, proj_mk]
    exact map_zero X.mkP

theorem proj_surjective (hD : ∀ f, ∃ g, X.D g = X.r f) : Surjective X.proj := by
  intro x
  obtain ⟨f, rfl⟩ := (show Surjective X.mkP from QuotientAddGroup.mk'_surjective _) x
  obtain ⟨g, hg⟩ := hD f
  exact ⟨X.mkE ⟨(f, g), hg⟩, rfl⟩

/-- Only the outer equations attached to meromorphic representatives
need solutions. -/
theorem short_exact_of_lifts (hi : Injective X.i) (hd : Surjective X.d)
    (hD : ∀ f, ∃ g, X.D g = X.r f) :
    Injective X.inc ∧ Exact X.inc X.proj ∧ Surjective X.proj :=
  ⟨X.inc_injective hi, X.exact hd, X.proj_surjective hD⟩

/-- The extension is short exact, without choices of additive splittings. -/
theorem short_exact (hi : Injective X.i) (hd : Surjective X.d) (hD : Surjective X.D) :
    Injective X.inc ∧ Exact X.inc X.proj ∧ Surjective X.proj :=
  X.short_exact_of_lifts hi hd (fun f => hD (X.r f))

/-- Over any given representative of a principal part, all other
representatives differ by a unique constant modulo integral constants. -/
theorem fibre (hi : Injective X.i) (hd : Surjective X.d) (e z : X.E)
    (h : X.proj e = X.proj z) : ∃! k : X.K, z + X.inc k = e := by
  obtain ⟨k, hk⟩ := (X.exact hd (e - z)).mp (by rw [map_sub, h, sub_self])
  refine ⟨k, by dsimp; rw [hk, add_sub_cancel], ?_⟩
  intro l hl
  exact X.inc_injective hi (add_left_cancel (hl.trans (by rw [hk, add_sub_cancel])))

variable {A' M' B' A'' M'' B'' : Type*}
  [AddCommGroup A'] [AddCommGroup M'] [AddCommGroup B']
  [AddCommGroup A''] [AddCommGroup M''] [AddCommGroup B'']

/-- A change of all three function groups respecting restrictions and differences. -/
structure Hom (X : Datum A M B) (Y : Datum A' M' B') where
  a : A →+ A'
  m : M →+ M'
  b : B →+ B'
  reg : ∀ t, m (X.i t) = Y.i (a t)
  outer : ∀ f, b (X.r f) = Y.r (m f)
  innerDiff : ∀ t, a (X.d t) = Y.d (a t)
  outerDiff : ∀ g, b (X.D g) = Y.D (b g)

namespace Hom

variable {X} {Y : Datum A' M' B'} {Z : Datum A'' M'' B''} (u : Hom X Y)

def mapPairs : X.pairs →+ Y.pairs where
  toFun z := ⟨(u.m z.val.1, u.b z.val.2), by
    change Y.D (u.b z.val.2) = Y.r (u.m z.val.1)
    rw [← u.outerDiff, show X.D z.val.2 = X.r z.val.1 from z.property, u.outer]⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp

def mapInv : X.D.ker →+ Y.D.ker where
  toFun q := ⟨u.b q, by
    rw [AddMonoidHom.mem_ker, ← u.outerDiff, AddMonoidHom.mem_ker.mp q.property, map_zero]⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp

theorem map_gauge (t : A) : u.mapPairs (X.gauge t) = Y.gauge (u.a t) := by
  apply Subtype.ext
  change (u.m (X.i (X.d t)), u.b (X.r (X.i t))) = (Y.i (Y.d (u.a t)), Y.r (Y.i (u.a t)))
  rw [u.reg, u.innerDiff, u.outer, u.reg]

def mapE : X.E →+ Y.E :=
  QuotientAddGroup.lift X.gauge.range (Y.mkE.comp u.mapPairs) (by
    rintro _ ⟨t, rfl⟩
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, map_gauge, gauge_zero])

def mapP : X.P →+ Y.P :=
  QuotientAddGroup.lift X.i.range (Y.mkP.comp u.m) (by
    rintro _ ⟨t, rfl⟩
    exact (mk_zero Y.i _).mpr ⟨u.a t, (u.reg t).symm⟩)

def mapK : X.K →+ Y.K :=
  QuotientAddGroup.lift X.constants.range (Y.mkK.comp u.mapInv) (by
    rintro _ ⟨t, rfl⟩
    apply (mk_zero Y.constants _).mpr
    have ht : Y.d (u.a t) = 0 := by
      rw [← u.innerDiff, AddMonoidHom.mem_ker.mp t.property, map_zero]
    refine ⟨⟨u.a t, ht⟩, ?_⟩
    apply Subtype.ext
    change Y.r (Y.i (u.a t)) = u.b (X.r (X.i t))
    rw [u.outer, u.reg])

theorem mapE_mk (z : X.pairs) : u.mapE (X.mkE z) = Y.mkE (u.mapPairs z) := rfl
theorem mapP_mk (f : M) : u.mapP (X.mkP f) = Y.mkP (u.m f) := rfl
theorem mapK_mk (q : X.D.ker) : u.mapK (X.mkK q) = Y.mkK (u.mapInv q) := rfl

theorem proj_map (e : X.E) : Y.proj (u.mapE e) = u.mapP (X.proj e) := by
  obtain ⟨z, rfl⟩ := (show Surjective X.mkE from QuotientAddGroup.mk'_surjective _) e
  rfl

theorem map_inc (k : X.K) : u.mapE (X.inc k) = Y.inc (u.mapK k) := by
  obtain ⟨q, rfl⟩ := (show Surjective X.mkK from QuotientAddGroup.mk'_surjective _) k
  have h : u.mapPairs (X.vertical q) = Y.vertical (u.mapInv q) := by
    apply Subtype.ext
    change (u.m 0, u.b q) = (0, u.b q)
    rw [map_zero]
  rw [inc_mk, mapE_mk, h, mapK_mk, inc_mk]

def identity (X : Datum A M B) : Hom X X where
  a := AddMonoidHom.id _
  m := AddMonoidHom.id _
  b := AddMonoidHom.id _
  reg _ := rfl
  outer _ := rfl
  innerDiff _ := rfl
  outerDiff _ := rfl

def comp (v : Hom Y Z) (u : Hom X Y) : Hom X Z where
  a := v.a.comp u.a
  m := v.m.comp u.m
  b := v.b.comp u.b
  reg t := by simp only [AddMonoidHom.comp_apply, u.reg, v.reg]
  outer f := by simp only [AddMonoidHom.comp_apply, u.outer, v.outer]
  innerDiff t := by simp only [AddMonoidHom.comp_apply, u.innerDiff, v.innerDiff]
  outerDiff g := by simp only [AddMonoidHom.comp_apply, u.outerDiff, v.outerDiff]

theorem mapE_identity (e : X.E) : (identity X).mapE e = e := by
  obtain ⟨z, rfl⟩ := (show Surjective X.mkE from QuotientAddGroup.mk'_surjective _) e
  rfl

theorem mapE_comp (v : Hom Y Z) (e : X.E) :
    (v.comp u).mapE e = v.mapE (u.mapE e) := by
  obtain ⟨z, rfl⟩ := (show Surjective X.mkE from QuotientAddGroup.mk'_surjective _) e
  rfl


theorem mapK_identity (k : X.K) : (identity X).mapK k = k := by
  obtain ⟨q, rfl⟩ := (show Surjective X.mkK from QuotientAddGroup.mk'_surjective _) k
  rfl

theorem mapK_comp (v : Hom Y Z) (k : X.K) :
    (v.comp u).mapK k = v.mapK (u.mapK k) := by
  obtain ⟨q, rfl⟩ := (show Surjective X.mkK from QuotientAddGroup.mk'_surjective _) k
  rfl

theorem mapP_identity (x : X.P) : (identity X).mapP x = x := by
  obtain ⟨f, rfl⟩ := (show Surjective X.mkP from QuotientAddGroup.mk'_surjective _) x
  rfl

theorem mapP_comp (v : Hom Y Z) (x : X.P) :
    (v.comp u).mapP x = v.mapP (u.mapP x) := by
  obtain ⟨f, rfl⟩ := (show Surjective X.mkP from QuotientAddGroup.mk'_surjective _) x
  rfl

theorem mapP_injective (ha : Surjective u.a) (hm : Injective u.m) : Injective u.mapP := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨f, rfl⟩ := (show Surjective X.mkP from QuotientAddGroup.mk'_surjective _) x
  rw [mapP_mk]
  intro h
  obtain ⟨a, ha'⟩ := (mk_zero Y.i _).mp h
  obtain ⟨t, rfl⟩ := ha a
  exact (mk_zero X.i _).mpr ⟨t, hm ((u.reg t).trans ha')⟩

theorem mapE_injective (ha : Surjective u.a) (hm : Injective u.m)
    (hb : Injective u.b) : Injective u.mapE := by
  apply (injective_iff_map_eq_zero _).mpr
  intro e
  obtain ⟨z, rfl⟩ := (show Surjective X.mkE from QuotientAddGroup.mk'_surjective _) e
  rw [mapE_mk]
  intro h
  obtain ⟨a, ha'⟩ := (mk_zero Y.gauge _).mp h
  obtain ⟨t, rfl⟩ := ha a
  rw [← map_gauge] at ha'
  apply (mk_zero X.gauge _).mpr
  refine ⟨t, Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact hm (congrArg (fun w : Y.pairs => w.val.1) ha')
  · exact hb (congrArg (fun w : Y.pairs => w.val.2) ha')

/-- Enlarging the allowed polar support gives a cartesian square over
principal parts. Only the target regular equation must be solvable. -/
theorem support_pullback (ha : Surjective u.a) (hm : Injective u.m)
    (hb : Bijective u.b) (hd : Surjective Y.d) (x : X.P) (e : Y.E)
    (h : Y.proj e = u.mapP x) :
    ∃! z : X.E, X.proj z = x ∧ u.mapE z = e := by
  obtain ⟨f, rfl⟩ := (show Surjective X.mkP from QuotientAddGroup.mk'_surjective _) x
  obtain ⟨w, rfl⟩ := (show Surjective Y.mkE from QuotientAddGroup.mk'_surjective _) e
  rw [proj_mk, mapP_mk] at h
  have he : Y.mkP (w.val.1 - u.m f) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨a, ha'⟩ := (mk_zero Y.i _).mp he
  obtain ⟨t, rfl⟩ := hd a
  let v := w - Y.gauge t
  have hv : v.val.1 = u.m f := by
    change w.val.1 - Y.i (Y.d t) = u.m f
    rw [ha', sub_sub_cancel]
  obtain ⟨g, hg⟩ := hb.2 v.val.2
  have hg' : X.D g = X.r f := by
    apply hb.1
    rw [u.outerDiff, hg, u.outer, ← hv]
    exact v.property
  let z : X.pairs := ⟨(f, g), hg'⟩
  have hz : u.mapPairs z = v := Subtype.ext (Prod.ext hv.symm hg)
  have he' : u.mapE (X.mkE z) = Y.mkE w := by
    rw [mapE_mk, hz]
    change Y.mkE (w - Y.gauge t) = Y.mkE w
    rw [map_sub, gauge_zero, sub_zero]
  exact ⟨X.mkE z, ⟨rfl, he'⟩, fun _ h' => u.mapE_injective ha hm hb.1 (h'.2.trans he'.symm)⟩

/-- For two allowed supports, opposite translations by a common
constant cancel after passage to the larger support. -/
theorem same_support_sum {v : Hom X Z} {w : Hom Y Z}
    (e : X.E) (f : Y.E) (k : X.K) (l : Y.K) (h : v.mapK k = w.mapK l) :
    v.mapE (e + X.inc k) + w.mapE (f - Y.inc l) = v.mapE e + w.mapE f := by
  rw [map_add, map_sub, v.map_inc, w.map_inc, h]
  rw [add_assoc, add_sub_cancel]

end Hom

/-- Addition on fibres identifies precisely the opposite translations
by the constants. No condition on the intersection of supports enters. -/
theorem sum_fibre (hi : Injective X.i) (hd : Surjective X.d)
    (e f e' f' : X.E) (he : X.proj e' = X.proj e) :
    e' + f' = e + f ↔ ∃! k : X.K, e' = e + X.inc k ∧ f' = f - X.inc k := by
  constructor
  · intro h
    obtain ⟨k, hk, hu⟩ := X.fibre hi hd e' e he
    have hf : f' = f - X.inc k := by
      apply add_left_cancel (a := e + X.inc k)
      rw [add_assoc e (X.inc k) (f - X.inc k), add_sub_cancel, hk, h]
    exact ⟨k, ⟨hk.symm, hf⟩, fun t ht => hu t ht.1.symm⟩
  · rintro ⟨k, ⟨h, h'⟩, _⟩
    rw [h, h', add_assoc, add_sub_cancel]

/-- Every lift of a sum is a sum of lifts whenever the first part lifts. -/
theorem sum_exists (x y : X.P) (z : X.E) (e : X.E)
    (hz : X.proj z = x + y) (he : X.proj e = x) :
    ∃ f : X.E, X.proj f = y ∧ e + f = z :=
  ⟨z - e, by rw [map_sub, hz, he, add_sub_cancel_left], add_sub_cancel _ _⟩

end Datum

end FrobeniusBoundary
