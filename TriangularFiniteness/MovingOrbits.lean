import TriangularFiniteness.Moving
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Uniform samples from a moving subgroup. A partition or an
equivalence of sample spaces is never supplied by the user. -/
namespace TriangularFiniteness.Moving
noncomputable section
open scoped Classical
open Finset

variable {G X Y : Type} [Group G]

/-- Fibres of a transitive sample are translates of the fibre at one. -/
def Fibre (f : G → Y) := {u // f u = f 1}

instance (f : G → Y) : Nonempty (Fibre f) := ⟨⟨1,rfl⟩⟩
instance (f : G → Y) [Fintype G] : Fintype (Fibre f) := by unfold Fibre; infer_instance

structure Sample (G Y : Type) [Group G] where
  read : G → Y
  onto : Function.Surjective read
  left : ∀ a g h, read g = read h → read (a*g) = read (a*h)

namespace Sample
variable (s : Sample G Y)

def rep (y : Y) := (s.onto y).choose
theorem value (y : Y) : s.read (s.rep y) = y := (s.onto y).choose_spec

def uniform : Y × Fibre s.read ≃ G where
  toFun x := s.rep x.1 * x.2.val
  invFun g := (s.read g,⟨(s.rep (s.read g))⁻¹*g,by
    have e := s.left (s.rep (s.read g))⁻¹ g _ (s.value (s.read g)).symm
    rwa [inv_mul_cancel] at e⟩)
  left_inv := by
    rintro ⟨y,u⟩
    have e := s.left (s.rep y) _ _ u.property
    rw [mul_one,s.value] at e
    simp only [e,inv_mul_cancel_left]
    rfl
  right_inv := by intro g; simp

theorem uniform_read (y : Y) (u : Fibre s.read) : s.read (s.uniform (y,u)) = y := by
  have e := s.left (s.rep y) _ _ u.property
  rw [mul_one,s.value] at e
  exact e

theorem read_symm (g : G) : (s.uniform.symm g).1 = s.read g := rfl

end Sample

/-- A projective action of a residue group, over its field of definition. -/
structure ProjectiveLine (G : Type) [Group G] (q : ℕ) where
  act : G →* Equiv.Perm (Fin (q+1))
  sharp : ∀ g x y z, x ≠ y → x ≠ z → y ≠ z →
    act g x = x → act g y = y → act g z = z → g = 1

namespace ProjectiveLine
variable {q : ℕ} (L : ProjectiveLine G q)

theorem at_most_two {g : G} (hg : g ≠ 1) :
    (univ.filter fun x => L.act g x = x).card ≤ 2 := by
  by_contra! h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp h
  exact hg (L.sharp g x y z hxy hxz hyz (mem_filter.mp hx).2 (mem_filter.mp hy).2
    (mem_filter.mp hz).2)

include L in
/-- Three distinct letters of a cycle determine a projectivity. -/
theorem period (hq : 2 ≤ q) (g : G) : orderOf g ≤ q+1 := by
  by_cases h : g^2 = 1
  · exact (Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_iff_pow_eq_one.mpr h)).trans
      (by omega)
  obtain ⟨x,hx⟩ : ∃ x, (L.act g ^ 2) x ≠ x := by
    by_contra! e
    simp only [← map_pow] at e
    exact h (L.sharp _ ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩ (by simp) (by simp)
      (by simp) (e _) (e _) (e _))
  let f := L.act g
  change f (f x) ≠ x at hx
  have hn : x ≠ f x := fun e => hx (by rw [← e,e.symm])
  let d := Function.minimalPeriod f x
  have hd : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts
    ⟨orderOf f, orderOf_pos f, by
      change (⇑f)^[orderOf f] x = x
      rw [← Equiv.Perm.coe_pow,pow_orderOf_eq_one]; rfl⟩
  have he : (f^d) x = x := by
    rw [Equiv.Perm.coe_pow]; exact Function.isPeriodicPt_minimalPeriod f x
  have hc (z) : (f^d) (f z) = f ((f^d) z) :=
    congrArg (fun u : Equiv.Perm _ => u z) ((Commute.refl f).pow_left d).eq
  have hp : g^d = 1 := by
    apply L.sharp _ x (f x) (f (f x)) hn (Ne.symm hx) (f.injective.ne hn)
    · rw [map_pow]; exact he
    · rw [map_pow]; exact (hc _).trans (congrArg f he)
    · rw [map_pow]; exact (hc _).trans (congrArg f ((hc _).trans (congrArg f he)))
  exact (Nat.le_of_dvd hd (orderOf_dvd_iff_pow_eq_one.mpr hp)).trans
    (by simpa only [Fintype.card_fin] using Function.minimalPeriod_le_card (f := ⇑f) (x := x))

end ProjectiveLine


variable {n q : ℕ} (π : G →* Equiv.Perm (Fin n)) (D : Subgroup G)

def orbit : Setoid (Fin n) where
  r x y := ∃ g : D, π g x = y
  iseqv := by
    refine ⟨fun x => ⟨1,by simp⟩,?_,?_⟩
    · rintro x _ ⟨g,rfl⟩
      exact ⟨g⁻¹, by simp⟩
    · rintro x _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
      exact ⟨h*g,by simp⟩

abbrev O := Quotient (orbit π D)
abbrev proj : Fin n → O π D := Quotient.mk _
abbrev Letters (i : O π D) := {x // proj π D x = i}

def orbitSample {i : O π D} (x : Letters π D i) (N : Subgroup G) (le : N ≤ D)
    (reach : ∀ d : D, ∃ u : N, π u x = π d x) : Sample N (Letters π D i) where
  read g := ⟨π g x, (Quotient.sound (s := orbit π D)
    (show (orbit π D).r x (π g x) from ⟨⟨g,le g.property⟩,rfl⟩)).symm.trans x.property⟩
  onto y := by
    obtain ⟨g,hg⟩ : ∃ g : D, π g x = y := Quotient.exact (x.property.trans y.property.symm)
    obtain ⟨u,hu⟩ := reach g
    exact ⟨u,Subtype.ext (hu.trans hg)⟩
  left a g h he := by
    have e : π g x = π h x := congrArg Subtype.val he
    exact Subtype.ext (by simp only [Subgroup.coe_mul,map_mul,Equiv.Perm.mul_apply,e])

def fullOrbit {i : O π D} (x : Letters π D i) : Sample D (Letters π D i) :=
  orbitSample π D x D le_rfl fun d => ⟨d,rfl⟩

variable {Q : Type} [Group Q] (ρ : G →* Q) (t : G)

/-- The class sampled under the simple image of the moving block. -/
def conjugate (d : D) : Q := ρ d * ρ t * (ρ d)⁻¹
def Class : Set Q := {y | ∃ d : D, conjugate D ρ t d = y}
instance : Nonempty (Class D ρ t) := ⟨⟨_,1,rfl⟩⟩

def conjugates : Sample D (Class D ρ t) where
  read d := ⟨_,d,rfl⟩
  onto := by rintro ⟨_,d,rfl⟩; exact ⟨d,rfl⟩
  left a g h e := by
    have he : conjugate D ρ t g = conjugate D ρ t h := congrArg Subtype.val e
    have E (d : D) : conjugate D ρ t (a*d) = ρ a * conjugate D ρ t d * (ρ a)⁻¹ := by
      simp only [conjugate,Subgroup.coe_mul,map_mul,mul_inv_rev,mul_assoc]
    exact Subtype.ext (by change conjugate _ _ _ _ = conjugate _ _ _ _; rw [E,E,he])

def hits [Fintype Q] (x : Fin n) : Finset (Class D ρ t) :=
  univ.filter fun y => ∃ d : D, π d x = x ∧ ρ d * ρ t = y.val

theorem mem_hits [Fintype Q] (x : Fin n) (y : Class D ρ t)
    (h : ∃ d : D, π d x = x ∧ ρ d * ρ t = y.val) : y ∈ hits π D ρ t x :=
  mem_filter.mpr ⟨mem_univ _,h⟩

def twist (norm : D.Normal) (d : D) : D :=
  ⟨t * d * t⁻¹,norm.conj_mem _ d.property _⟩

theorem stabilizes (norm : D.Normal) {x : Fin n} (hx : π t x = x)
    (d : D) (hd : π t (π d x) = π d x) :
    π ((d⁻¹ * twist D t norm d : D) : G) x = x := by
  have he : (π t)⁻¹ x = x := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hx.symm
  simp only [twist,Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,
    Equiv.Perm.mul_apply,he,hd,Equiv.Perm.inv_apply_self]

/-- The order and centralizer estimates can be taken in the image S,
even when the sampled group D is a nontrivial extension. -/
theorem class_size [Fintype Q] (S : Subgroup Q) (onto : S ≤ D.map ρ)
    (size : q * (q-1) * (q+1) ≤ 2 * Fintype.card S)
    (cen : (univ.filter fun s : S => (s : Q) * ρ t = ρ t * s).card ≤ q+1) :
    q * (q-1) ≤ 2 * Fintype.card (Class D ρ t) := by
  let c := conjugates S (MonoidHom.id Q) (ρ t)
  have hc : Fintype.card (Fibre c.read) ≤ q+1 := by
    refine le_trans ?_ cen
    rw [← Fintype.card_coe]
    let f : Fibre c.read → ↥(univ.filter fun s : S => (s : Q) * ρ t = ρ t * s) :=
      fun z => ⟨z.val,mem_filter.mpr ⟨mem_univ _, by
        have h : (z.val : Q) * ρ t * (z.val : Q)⁻¹ = (↑(1 : S) : Q) * ρ t * (↑(1 : S) : Q)⁻¹ :=
          congrArg Subtype.val z.property
        simpa using mul_inv_eq_iff_eq_mul.mp h⟩⟩
    exact Fintype.card_le_of_injective f (fun a b e => Subtype.ext (Subtype.mk.inj e))
  have hs : Class S (MonoidHom.id Q) (ρ t) ⊆ Class D ρ t := by
    rintro _ ⟨s,rfl⟩
    obtain ⟨d,hd,he⟩ := onto s.property
    exact ⟨⟨d,hd⟩,by simp [conjugate,he]⟩
  have he := Fintype.card_le_of_injective (Set.inclusion hs) (Set.inclusion_injective hs)
  rw [← Fintype.card_congr c.uniform,Fintype.card_prod] at size
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos q)
  rw [mul_assoc 2]
  exact size.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul he hc))

/-- The data needed at the stabilizer of one fixed letter. -/
inductive Stabilizer (q : ℕ) (π : G →* Equiv.Perm (Fin n)) (D : Subgroup G)
    (t : G) (x : Fin n) : Prop
  | point {Q : Type} [Group Q] (ρ : G →* Q) (L : ProjectiveLine Q q) (ne : ρ t ≠ 1)
      (y : Fin (q+1)) (fixed : L.act (ρ t) y = y)
      (onto : ∀ z, ∃ d : D, L.act (ρ d) y = z)
      (stab : ∀ d : D, π d x = x → L.act (ρ d) y = y)
  | proper {Q : Type} [Group Q] [Fintype Q] (ρ : G →* Q)
      (S : Subgroup Q) (onto : S ≤ D.map ρ)
      (size : q * (q-1) * (q+1) ≤ 2 * Fintype.card S)
      (cen : (univ.filter fun s : S => (s : Q) * ρ t = ρ t * s).card ≤ q+1)
      (hit : Intersection q (hits π D ρ t x).card)
  | sectionOf {K A W : Type} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
      [AddCommGroup A] [Fintype A] (N : Subgroup G) (le : N ≤ D) (norm : N.Normal)
      (reach : ∀ d : D, ∃ u : N, π u x = π d x)
      (φ : N → A) (add : ∀ a b, φ (a*b) = φ a + φ b) (onto : Function.Surjective φ)
      (ann : ∀ n : N, π n x = x → φ n = 0)
      (T : A →+ A) (equiv : ∀ n, φ (twist N t norm n) = T (φ n))
      (size : Fintype.card K = q) (H : AddSubgroup A) (p : H →+ W)
      (surj : Function.Surjective p) (L : W →ₗ[K] W) (moves : ∃ w, L w ≠ w)
      (inter : ∀ x : H, T x = x → L (p x) = p x)

variable {π D t}

/-- Use a fixed letter as the origin of its orbit. -/
theorem Stabilizer.test [Fintype G] (norm : D.Normal) {i : O π D} (x : Letters π D i)
    (hx : π t x = x) (h : Stabilizer q π D t x) :
    Test q (univ.filter fun z : Letters π D i => π t z = z) := by
  let o := fullOrbit π D x
  have move (z : Letters π D i) (u : Fibre o.read) : π (o.uniform (z,u)) x = z :=
    congrArg Subtype.val (o.uniform_read z u)
  cases h with
  | point ρ L ne y fixed onto stab =>
    let s : Sample D _ := ⟨fun d => L.act (ρ d) y,onto, by
      intro a g h e
      simp only [Subgroup.coe_mul,map_mul,Equiv.Perm.mul_apply,e]⟩
    refine Test.line (o.uniform.trans s.uniform.symm) (Fintype.card_fin _)
      _ (L.at_most_two ne) ?_
    intro z hz u
    let d := o.uniform (z,u)
    have hd : π t (π d x) = π d x := by rw [move]; exact (mem_filter.mp hz).2
    have e := stab _ (stabilizes π D t norm hx d hd)
    simp only [twist,Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,
      Equiv.Perm.mul_apply,Equiv.Perm.inv_eq_iff_eq.mpr fixed.symm] at e
    exact mem_filter.mpr ⟨mem_univ _,Equiv.Perm.inv_eq_iff_eq.mp e⟩
  | proper ρ S onto size cen hit =>
    let s := conjugates D ρ t
    refine Test.classTest (o.uniform.trans ((Equiv.inv D).trans s.uniform.symm))
      (class_size D ρ t S onto size cen) _ hit ?_
    intro z hz u
    let d := o.uniform (z,u)
    have hd : π t (π d x) = π d x := by rw [move]; exact (mem_filter.mp hz).2
    refine mem_hits π D ρ t _ _ ⟨_,stabilizes π D t norm hx d hd,?_⟩
    change ρ _ * ρ t = conjugate D ρ t d⁻¹
    simp [conjugate,twist,mul_assoc]
  | sectionOf N le norm' reach φ add onto ann T equiv size H p surj L moves inter =>
    let a := orbitSample π D x N le reach
    let b : Sample N _ := ⟨φ,onto,by intro u v w e; rw [add,add,e]⟩
    refine Test.sectionTest (a.uniform.trans b.uniform.symm) size T H p surj L moves inter ?_
    intro z hz u
    let d := a.uniform (z,u)
    have e : π d x = z := congrArg Subtype.val (a.uniform_read z u)
    have hd : π t (π d x) = π d x := by rw [e]; exact (mem_filter.mp hz).2
    have he := ann _ (stabilizes π N t norm' hx d hd)
    have he' : φ (d⁻¹*d) = 0 := ann _ (by simp)
    rw [add,equiv] at he
    rw [add] at he'
    exact add_left_cancel (he.trans he'.symm)

theorem partition [Fintype G] (norm : D.Normal)
    (h : ∀ x, π t x = x → Stabilizer q π D t x) : Partition q (π t) := by
  letI : Fintype (O π D) := Quotient.fintype (orbit π D)
  refine Partition.tests (Letters π D) (Equiv.sigmaFiberEquiv (proj π D)).symm ?_
  intro i
  by_cases e : ∃ x : Letters π D i, π t x = x
  · obtain ⟨x,hx⟩ := e
    exact Stabilizer.test norm x hx (h x hx)
  · apply Test.empty
    apply eq_empty_of_forall_notMem
    intro x hx
    exact e ⟨x,(mem_filter.mp hx).2⟩

open Reduction Retained

variable {ι : Type} [Fintype ι] {R : ι → Type} [∀ j, Group (R j)] {c : Cover}

/-- Small projective groups may use any faithful projective line on
at most 49 points. A larger line must have size bounded by q+1. -/
structure Blocks (P : Presentation c G R) (q : ℕ) : Prop where
  lines : ∀ j, ¬ P.R.visible P.π.ker j →
    ∃ r, 2 ≤ r ∧ r ≤ max 48 q ∧ Nonempty (ProjectiveLine (R j) r)
  moving : 49 ≤ q → ∃ D : Subgroup G, D.Normal ∧
    ∀ t, (∀ j, P.R.ρ j t ≠ 1) → ∀ x, P.π t x = x → Stabilizer q P.π D t x

theorem Blocks.model [Finite G] {P : Presentation c G R} (B : Blocks P q) : Model q c := by
  letI := Fintype.ofFinite G
  refine Model.present P ?_ ?_
  · intro j hj i
    obtain ⟨r,hr,hr',⟨L⟩⟩ := B.lines j hj
    rw [← P.residue j i]
    exact (L.period hr _).trans (by omega)
  · intro hq i a ha hb
    obtain ⟨D,norm,H⟩ := B.moving hq
    have ne (j) : P.R.ρ j (P.gen i ^ a) ≠ 1 := by
      rw [map_pow]
      intro he
      have h := Nat.le_of_dvd ha (orderOf_dvd_iff_pow_eq_one.mpr he)
      rw [P.residue] at h
      omega
    rw [← P.mark, ← map_pow]
    exact partition norm (H _ ne)

end
end TriangularFiniteness.Moving
