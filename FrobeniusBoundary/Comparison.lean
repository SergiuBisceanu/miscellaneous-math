import FrobeniusBoundary.Boundary
import FrobeniusBoundary.Propagation

/-!
Comparison by subtraction of two prolongations.

The group C models meromorphic functions on the punctured space. The
subgroup of pairs (f,h) records all admissible inner solutions, while
each boundary pair has a prescribed outer prolongation. The final test
map may record both the Frobenius difference and the principal part.
-/

namespace FrobeniusBoundary.Datum

open Function

variable {A M B C W : Type*} [AddCommGroup A] [AddCommGroup M]
  [AddCommGroup B] [AddCommGroup C] [AddCommGroup W]

/-- Inner solutions need not have an additive section. Only their ambiguity
over zero and their compatibility with regular translations are prescribed. -/
structure Comparison (X : Datum A M B) (C : Type*) [AddCommGroup C] where
  outer : X.pairs →+ C
  inner : AddSubgroup (M × C)
  exists_inner : ∀ f, ∃ h, (f, h) ∈ inner
  ambiguity : ∀ h, (0, h) ∈ inner → ∃ t, outer (X.vertical (X.constants t)) = h
  regular : ∀ a, (X.i (X.d a), outer (X.gauge a)) ∈ inner

namespace Comparison

variable {X : Datum A M B} (L : X.Comparison C)

def rational : X.D.ker →+ C := L.outer.comp X.vertical

def integral : X.d.ker →+ C := L.rational.comp X.constants

abbrev Q := C ⧸ L.integral.range

def mkQ : C →+ L.Q := QuotientAddGroup.mk' _

theorem same_inner {f : M} {h h' : C}
    (hh : (f, h) ∈ L.inner) (hh' : (f, h') ∈ L.inner) : L.mkQ h = L.mkQ h' := by
  have h0 : (0, h - h') ∈ L.inner := by
    have e : (f, h) - (f, h') = ((0 : M), h - h') := by simp
    rw [← e]
    exact L.inner.sub_mem hh hh'
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (mk_zero L.integral _).mpr (L.ambiguity _ h0)

private noncomputable def pick (f : M) : C := Classical.choose (L.exists_inner f)

private theorem pick_mem (f : M) : (f, L.pick f) ∈ L.inner :=
  Classical.choose_spec (L.exists_inner f)

/-- The inner prolongation has a canonical additive class. -/
noncomputable def innerClass : M →+ L.Q where
  toFun f := L.mkQ (L.pick f)
  map_zero' := by
    have hz : ((0 : M), (0 : C)) ∈ L.inner := L.inner.zero_mem
    exact (L.same_inner (L.pick_mem 0) hz).trans (map_zero L.mkQ)
  map_add' f g := by
    rw [← map_add]
    exact L.same_inner (L.pick_mem _) (L.inner.add_mem (L.pick_mem f) (L.pick_mem g))

theorem innerClass_of {f : M} {h : C} (hh : (f, h) ∈ L.inner) :
    L.innerClass f = L.mkQ h := L.same_inner (L.pick_mem f) hh

/-- Subtraction kills regular translations, hence descends to E. -/
noncomputable def compare : X.E →+ L.Q :=
  QuotientAddGroup.lift X.gauge.range
    ((L.mkQ.comp L.outer) - L.innerClass.comp ((AddMonoidHom.fst M B).comp X.pairs.subtype)) (by
      rintro _ ⟨a, rfl⟩
      change L.mkQ (L.outer (X.gauge a)) - L.innerClass (X.i (X.d a)) = 0
      rw [L.innerClass_of (L.regular a), sub_self])

theorem compare_mk (p : X.pairs) {h : C} (hh : (p.val.1, h) ∈ L.inner) :
    L.compare (X.mkE p) = L.mkQ (L.outer p - h) := by
  change L.mkQ (L.outer p) - L.innerClass p.val.1 = _
  rw [L.innerClass_of hh, map_sub]

def deck : X.K →+ L.Q :=
  QuotientAddGroup.lift X.constants.range (L.mkQ.comp L.rational) (by
    rintro _ ⟨t, rfl⟩
    exact (mk_zero L.integral _).mpr ⟨t, rfl⟩)

theorem deck_mk (q : X.D.ker) : L.deck (X.mkK q) = L.mkQ (L.rational q) := rfl

theorem compare_inc (k : X.K) : L.compare (X.inc k) = L.deck k := by
  obtain ⟨q, rfl⟩ := (show Surjective X.mkK from QuotientAddGroup.mk'_surjective _) k
  rw [inc_mk, L.compare_mk (X.vertical q) (h := 0) L.inner.zero_mem, sub_zero]
  rfl

theorem equivariant (e : X.E) (k : X.K) :
    L.compare (e + X.inc k) = L.compare e + L.deck k := by
  rw [map_add, compare_inc]

theorem deck_injective (hi : Injective L.rational) : Injective L.deck := by
  apply (injective_iff_map_eq_zero _).mpr
  intro k
  obtain ⟨q, rfl⟩ := (show Surjective X.mkK from QuotientAddGroup.mk'_surjective _) k
  rw [deck_mk]
  intro h
  obtain ⟨a, ha⟩ := (mk_zero L.integral _).mp h
  exact (mk_zero X.constants _).mpr ⟨a, hi ha⟩

/-- A test can comprise the difference equation and the principal part in one
product group. For example, the outer and inner data there are (f,−x) and
(f,0), and the transported principal part is (0,x). -/
structure Test (L : X.Comparison C) (W : Type*) [AddCommGroup W] where
  observe : C →+ W
  outerData : M →+ W
  transport : X.P →+ W
  observe_outer : ∀ p, observe (L.outer p) = outerData p.val.1
  observe_inner : ∀ f h, (f, h) ∈ L.inner → observe h = outerData f + transport (X.mkP f)

namespace Test

variable {L} (T : L.Test W)

theorem observe_rational (q : X.D.ker) : T.observe (L.rational q) = 0 := by
  rw [rational, AddMonoidHom.comp_apply, T.observe_outer]
  exact map_zero T.outerData

def test : L.Q →+ W :=
  QuotientAddGroup.lift L.integral.range T.observe (by
    rintro _ ⟨t, rfl⟩
    exact T.observe_rational (X.constants t))

theorem test_mk (c : C) : T.test (L.mkQ c) = T.observe c := rfl

theorem test_compare (e : X.E) :
    T.test (L.compare e) = -T.transport (X.proj e) := by
  obtain ⟨p, rfl⟩ := (show Surjective X.mkE from QuotientAddGroup.mk'_surjective _) e
  obtain ⟨h, hh⟩ := L.exists_inner p.val.1
  rw [L.compare_mk p hh, test_mk, map_sub, T.observe_outer, T.observe_inner _ _ hh,
    proj_mk, ← sub_sub, sub_self, zero_sub]

theorem test_exact (hc : ∀ c, T.observe c = 0 → ∃ q, L.rational q = c) :
    Exact L.deck T.test := by
  intro z
  constructor
  · obtain ⟨c, rfl⟩ := (show Surjective L.mkQ from QuotientAddGroup.mk'_surjective _) z
    rw [test_mk]
    intro h
    obtain ⟨q, rfl⟩ := hc c h
    exact ⟨X.mkK q, rfl⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨q, rfl⟩ := (show Surjective X.mkK from QuotientAddGroup.mk'_surjective _) k
    rw [deck_mk, test_mk, observe_rational]

/-- The comparison goes to the fibre over the negative transported principal part. -/
noncomputable def fibreMap (x : X.P) :
    {e : X.E // X.proj e = x} → {z : L.Q // T.test z = -T.transport x} :=
  fun e => ⟨L.compare e, by rw [test_compare, e.property]⟩

/-- An equivariant comparison with a torsor under the same constants is
bijective. It suffices that the specified source fibre be inhabited. -/
theorem fibre_bijective_of_exact (hd : Surjective X.d) (hinj : Injective L.deck)
    (hex : Exact L.deck T.test) (x : X.P) (hx : ∃ e, X.proj e = x) :
    Bijective (T.fibreMap x) := by
  constructor
  · intro e f hef
    have hc : L.compare e.val = L.compare f.val := congrArg Subtype.val hef
    have hp : X.proj (e.val - f.val) = 0 := by
      rw [map_sub, e.property, f.property, sub_self]
    obtain ⟨k, hk⟩ := (X.exact hd _).mp hp
    have hk0 : k = 0 := by
      apply hinj
      rw [← L.compare_inc, hk, map_sub, hc, sub_self, map_zero]
    apply Subtype.ext
    apply sub_eq_zero.mp
    rw [← hk, hk0, map_zero]
  · intro z
    obtain ⟨e, he⟩ := hx
    have ht : T.test (z.val - L.compare e) = 0 := by
      rw [map_sub, z.property, test_compare, he, sub_self]
    obtain ⟨k, hk⟩ := (hex _).mp ht
    have hp : X.proj (X.inc k) = 0 := (X.exact hd _).mpr ⟨k, rfl⟩
    refine ⟨⟨e + X.inc k, by rw [map_add, he, hp, add_zero]⟩, ?_⟩
    apply Subtype.ext
    change L.compare (e + X.inc k) = z.val
    rw [L.equivariant, hk, add_sub_cancel]

/-- It is enough to identify meromorphic functions with vanishing test
as the rational constants, before taking the quotient by integral constants. -/
theorem fibre_bijective (hd : Surjective X.d) (hD : ∀ f, ∃ g, X.D g = X.r f)
    (hi : Injective L.rational) (hc : ∀ c, T.observe c = 0 → ∃ q, L.rational q = c)
    (x : X.P) : Bijective (T.fibreMap x) :=
  T.fibre_bijective_of_exact hd (L.deck_injective hi) (T.test_exact hc) x
    (X.proj_surjective hD x)

end Test

open Filter

/-- Orbit data before subtraction. Both prolongations solve the same
inhomogeneous equation. Their principal parts vanish at opposite ends. -/
structure OrbitData (L : X.Comparison C) (P : Type*) [AddCommGroup P] where
  diff : C →+ C
  forcing : M →+ C
  pole : ℤ → (C →+ P)
  input : X.P →+ (ℤ → P)
  finite : ∀ x, (support (input x)).Finite
  step : ∀ c f, diff c = forcing f →
    ∀ j, pole (j + 1) c - pole j c = input (X.mkP f) j
  outer_eq : ∀ p, diff (L.outer p) = forcing p.val.1
  inner_eq : ∀ f h, (f, h) ∈ L.inner → diff h = forcing f
  outer_end : ∀ p, ∀ᶠ j in atTop, pole j (L.outer p) = 0
  inner_end : ∀ f h, (f, h) ∈ L.inner → ∀ᶠ j in atBot, pole j h = 0

namespace OrbitData

variable {L} {P : Type*} [AddCommGroup P] (O : L.OrbitData P)

noncomputable def total : X.P →+ P where
  toFun x := ∑ᶠ j, O.input x j
  map_zero' := by simp
  map_add' x y := by
    rw [map_add]
    exact finsum_add_distrib (O.finite x) (O.finite y)

noncomputable def tail (n : ℤ) : X.P →+ P where
  toFun x := outerPart (O.input x) n
  map_zero' := by simp [outerPart]
  map_add' x y := by
    rw [map_add]
    exact outer_add (O.finite x) (O.finite y) n

/-- Construct the joint equation and principal-part test from the two
one-sided boundary conditions, with no comparison assumed. -/
noncomputable def orbitTest (n : ℤ) : L.Test (C × P) where
  observe := O.diff.prod (O.pole n)
  outerData := O.forcing.prod ((O.tail n).comp X.mkP)
  transport := (0 : X.P →+ C).prod O.total
  observe_outer p := by
    apply Prod.ext (O.outer_eq p)
    have h := outer_formula (g := fun j => O.pole j (L.outer p))
      (O.finite (X.mkP p.val.1)) (O.step _ _ (O.outer_eq p)) (O.outer_end p)
    exact congrFun h n
  observe_inner f h hh := by
    apply Prod.ext
    · change O.diff h = O.forcing f + 0
      rw [O.inner_eq _ _ hh, add_zero]
    · have h' := inner_formula (h := fun j => O.pole j h)
        (O.finite (X.mkP f)) (O.step _ _ (O.inner_eq _ _ hh)) (O.inner_end _ _ hh)
      change O.pole n h = outerPart (O.input (X.mkP f)) n + ∑ᶠ j, O.input (X.mkP f) j
      rw [congrFun h' n, sub_eq_iff_eq_add.mp (outer_sub_inner (O.finite (X.mkP f)) n)]
      abel

/-- The descended comparison is periodic and has the negative orbit sum
as principal part at every index. -/
theorem periodic_and_pole (e : X.E) (n : ℤ) :
    (O.orbitTest n).test (L.compare e) = (0, -(∑ᶠ j, O.input (X.proj e) j)) := by
  rw [Test.test_compare]
  change ((-(0 : C)), -(∑ᶠ j, O.input (X.proj e) j)) = _
  rw [neg_zero]

/-- If periodic functions regular at the chosen orbit index are precisely
the rational constants, the joint test gives the target torsor fibre. -/
theorem orbit_fibre_bijective (n : ℤ)
    (hd : Surjective X.d) (hD : ∀ f, ∃ g, X.D g = X.r f)
    (hi : Injective L.rational)
    (hc : ∀ c, O.diff c = 0 → O.pole n c = 0 → ∃ q, L.rational q = c)
    (x : X.P) : Bijective ((O.orbitTest n).fibreMap x) := by
  refine (O.orbitTest n).fibre_bijective hd hD hi ?_ x
  intro c h
  exact hc c (congrArg Prod.fst h) (congrArg Prod.snd h)

end OrbitData

end Comparison

end FrobeniusBoundary.Datum
