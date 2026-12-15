import TriangularFiniteness.Retained
import TriangularFiniteness.Recurring
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.OrderOfElement

/-!
The kernel of an intermediate action, §§7, 9 and 15.
Keep one projective residue per distinct kernel. We derive simultaneous
adjustment in the kernel of the action, without choosing diagonal isomorphisms.
-/
namespace TriangularFiniteness.Reduction
open Finset
variable {G Y ι : Type*} [Group G] [Group Y] {Q : ι → Type*} [∀ i, Group (Q i)]

/-- A projective residue has a normal simple subgroup, trivial projective
centralizer and an involution in each coset of the simple subgroup. -/
structure Residues (G : Type*) [Group G] (Q : ι → Type*) [∀ i, Group (Q i)] where
  ρ : ∀ i, G →* Q i
  onto : ∀ i, Function.Surjective (ρ i)
  S : ∀ i, Subgroup (Q i)
  simple : ∀ i, IsSimpleGroup (S i)
  normal : ∀ i, (S i).Normal
  moves : ∀ i (x : Q i), x ≠ 1 → ∃ s ∈ S i, x * s ≠ s * x
  involution : ∀ i (x : Q i), ∃ s ∈ S i, s*x ≠ 1 ∧ (s*x)^2 = 1
  separate : ∀ i j, i ≠ j → ∃ g, ρ i g ≠ 1 ∧ ρ j g = 1

namespace Residues
variable (R : Residues G Q)

def visible (K : Subgroup G) (i : ι) := ∃ x ∈ K, R.ρ i x ≠ 1

/-- A normal subgroup visible at one coordinate contains the simple
subgroup in its projection there. -/
theorem projects (K : Subgroup G) (hK : K.Normal) (i : ι) (h : R.visible K i) :
    R.S i ≤ K.map (R.ρ i) := by
  obtain ⟨x,hx,hx'⟩ := h
  obtain ⟨s,hs,hne⟩ := R.moves i _ hx'
  let H := K.map (R.ρ i)
  have hn : H.Normal := hK.map _ (R.onto i)
  let a := R.ρ i x
  have ha : a ∈ H := Subgroup.mem_map.mpr ⟨x,hx,rfl⟩
  have hc : a*s*a⁻¹*s⁻¹ ∈ R.S i :=
    (R.S i).mul_mem ((R.normal i).conj_mem _ hs _) ((R.S i).inv_mem hs)
  have hd : a*s*a⁻¹*s⁻¹ ∈ H := by
    rw [mul_assoc, mul_assoc]
    exact H.mul_mem ha (by rw [← mul_assoc]; exact hn.conj_mem _ (H.inv_mem ha) _)
  let D := H.comap (R.S i).subtype
  haveI := R.simple i
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D (hn.comap _) with e|e
  · have hh : (⟨_,hc⟩ : R.S i) ∈ D := hd
    rw [e, Subgroup.mem_bot] at hh
    have eq : a*s*a⁻¹*s⁻¹ = 1 := congrArg Subtype.val hh
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at eq
    exact (hne eq).elim
  · intro y hy
    have hh : (⟨y,hy⟩ : R.S i) ∈ D := e.symm ▸ Subgroup.mem_top _
    exact hh

/-- Kill other coordinates one at a time by taking commutators. -/
theorem isolate (K : Subgroup G) (hK : K.Normal) (i : ι) (h : R.visible K i)
    (J : Finset ι) (hi : i ∉ J) :
    ∃ x ∈ K, R.ρ i x ≠ 1 ∧ ∀ j ∈ J, R.ρ j x = 1 := by
  classical
  induction J using Finset.induction_on with
  | empty => obtain ⟨x,hx,hv⟩ := h; exact ⟨x,hx,hv,by simp⟩
  | @insert j J hj ih =>
    obtain ⟨hne,hout⟩ := not_or.mp (mt mem_insert.mpr hi)
    obtain ⟨x,hx,hv,hJ⟩ := ih hout
    obtain ⟨s,hs,hs'⟩ := R.moves i _ hv
    obtain ⟨z,hz,hz'⟩ := R.separate i j hne
    obtain ⟨y,hy,hy'⟩ := Subgroup.mem_map.mp
      (R.projects (R.ρ j).ker inferInstance i ⟨z,hz',hz⟩ hs)
    change R.ρ j y = 1 at hy
    refine ⟨x * y * x⁻¹ * y⁻¹, ?_, ?_, ?_⟩
    · rw [mul_assoc, mul_assoc]
      exact K.mul_mem hx (by rw [← mul_assoc]; exact hK.conj_mem _ (K.inv_mem hx) _)
    · simp only [map_mul,map_inv,hy']
      intro e
      rw [mul_inv_eq_one,mul_inv_eq_iff_eq_mul] at e
      exact hs' e
    · intro l hl
      rcases mem_insert.mp hl with rfl|hl
      · simp [hy]
      · simp [hJ _ hl]

theorem supported [Fintype ι] (K : Subgroup G) (hK : K.Normal)
    (i : ι) (h : R.visible K i) (s : Q i) (hs : s ∈ R.S i) :
    ∃ x ∈ K, R.ρ i x = s ∧ ∀ j, j ≠ i → R.ρ j x = 1 := by
  classical
  let L : Subgroup G := K ⊓ ⨅ j, ⨅ (_ : j ≠ i), (R.ρ j).ker
  haveI : K.Normal := hK
  obtain ⟨x,hx,hv,hJ⟩ := R.isolate K hK i h (univ.erase i) (notMem_erase _ _)
  have hL : x ∈ L := ⟨hx,Subgroup.mem_iInf.mpr fun j =>
    Subgroup.mem_iInf.mpr fun hj => hJ _ (mem_erase.mpr ⟨hj,mem_univ _⟩)⟩
  have hn : L.Normal := by
    constructor
    intro a ha b
    refine ⟨hK.conj_mem _ ha.1 _,Subgroup.mem_iInf.mpr fun j =>
      Subgroup.mem_iInf.mpr fun hj => ?_⟩
    have hh : R.ρ j a = 1 := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp ha.2 j) hj
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hh, mul_one, mul_inv_cancel]
  obtain ⟨y,hy,hy'⟩ := Subgroup.mem_map.mp (R.projects L hn i
    ⟨x,hL,hv⟩ hs)
  exact ⟨y,hy.1,hy',fun j hj => Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hy.2 j) hj⟩

theorem adjust [Fintype ι] (K : Subgroup G) (hK : K.Normal) (h : ∀ i, R.visible K i)
    (g : G) : ∃ k ∈ K, ∀ i, R.ρ i (k*g) ≠ 1 ∧ (R.ρ i (k*g))^2 = 1 := by
  classical
  suffices ∀ J : Finset ι, ∃ k ∈ K, ∀ i ∈ J, R.ρ i (k*g) ≠ 1 ∧ (R.ρ i (k*g))^2 = 1 by
    obtain ⟨k,hk,h'⟩ := this univ
    exact ⟨k,hk,fun i => h' i (mem_univ _)⟩
  intro J
  induction J using Finset.induction_on with
  | empty => exact ⟨1,K.one_mem,by simp⟩
  | @insert i J hi ih =>
    obtain ⟨k,hk,hs⟩ := ih
    obtain ⟨s,hs',hs''⟩ := R.involution i (R.ρ i (k*g))
    obtain ⟨u,hu,hu',hu''⟩ := R.supported K hK i (h i) s hs'
    refine ⟨u*k,K.mul_mem hu hk,?_⟩
    intro j hj
    rw [mul_assoc, map_mul]
    rcases mem_insert.mp hj with rfl|hmem
    · rwa [hu']
    · rw [hu'' j (by rintro rfl; exact hi hmem),one_mul]
      exact hs j hmem

end Residues

/-- The two projective half-turns on a principal layer. -/
structure Turns (M : Type*) [AddCommGroup M] where
  a : M →+ M
  b : M →+ M
  aa : ∀ x, a (a x) = x
  bb : ∀ x, b (b x) = x
  ab : ∀ x, a (b x) = b (a x)
  separate : ∀ x, a x = x → b x = x → x = 0

theorem Turns.sum_zero {M : Type*} [AddCommGroup M] (V : Turns M) (x : M) :
    (x + V.a x) + (V.b x + V.a (V.b x)) = 0 := by
  apply V.separate
  · simp only [map_add,V.aa]
    ac_rfl
  · simp only [map_add,← V.ab,V.bb]
    ac_rfl

/-- At two each layer is killed by squaring. At odd places the two
half-turns act by conjugation on the leading coefficient. -/
inductive Step (R : Residues G Q) (N L : Subgroup G) : Prop
  | two (square : ∀ x ∈ N, x^2 ∈ L)
  | odd {M : Type} [AddCommGroup M] (i : ι) (s t : Q i)
      (hs : s ∈ R.S i) (ht : t ∈ R.S i)
      (f : G → M) (V : Turns M)
      (normal : N.Normal)
      (mul : ∀ x ∈ N, ∀ y ∈ N, f (x*y) = f x + f y)
      (ker : ∀ x ∈ N, f x = 0 → x ∈ L)
      (ca : ∀ g, R.ρ i g = s → ∀ x ∈ N, f (g*x*g⁻¹) = V.a (f x))
      (cb : ∀ g, R.ρ i g = t → ∀ x ∈ N, f (g*x*g⁻¹) = V.b (f x))

theorem Step.fourth {R : Residues G Q} {N L : Subgroup G} (st : Step R N L)
    (π : G →* Y) (seen : ∀ i, R.visible π.ker i)
    (x : G) (hx : x ∈ N) : ∃ y ∈ L, π y = (π x)^4 := by
  cases st with
  | two sq =>
    exact ⟨x^4,by rw [show (4 : ℕ) = 2*2 by decide,pow_mul]; exact L.pow_mem (sq x hx) _,
      map_pow π x _⟩
  | odd i s t hs ht f V norm mul ker ca cb =>
    obtain ⟨u,hu,eu⟩ := Subgroup.mem_map.mp
      (R.projects π.ker inferInstance i (seen i) hs)
    obtain ⟨v,hv,ev⟩ := Subgroup.mem_map.mp
      (R.projects π.ker inferInstance i (seen i) ht)
    change π u = 1 at hu
    change π v = 1 at hv
    let a := u*x*u⁻¹
    let b := v*x*v⁻¹
    let c := u*b*u⁻¹
    have ha : a ∈ N := norm.conj_mem _ hx _
    have hb : b ∈ N := norm.conj_mem _ hx _
    have hc : c ∈ N := norm.conj_mem _ hb _
    refine ⟨(x*a)*(b*c),ker _ (N.mul_mem (N.mul_mem hx ha) (N.mul_mem hb hc)) ?_,?_⟩
    · rw [mul _ (N.mul_mem hx ha) _ (N.mul_mem hb hc),mul _ hx _ ha,mul _ hb _ hc]
      change f x + f (u*x*u⁻¹) + (f (v*x*v⁻¹) + f (u*b*u⁻¹)) = 0
      rw [ca u eu _ hx,ca u eu _ hb,show f b = _ from cb v ev x hx]
      exact V.sum_zero _
    · simp [c,a,b,hu,hv]
      rw [show (4 : ℕ) = 2*2 by decide,pow_mul,pow_two,pow_two]

structure Layers (R : Residues G Q) where
  N : ℕ → Subgroup G
  length : ℕ
  last : N length = ⊥
  step : ∀ i, i < length → Step R (N i) (N (i+1))

namespace Layers
variable {R : Residues G Q} (L : Layers R) (π : G →* Y)
include L

theorem exp_two (seen : ∀ i, R.visible π.ker i) (x : G) (hx : x ∈ L.N 0) :
    (π x)^(2^(2*L.length)) = 1 := by
  have claim (j : ℕ) (hj : j ≤ L.length) :
      ∃ y ∈ L.N j, π y = π x ^ (4^j : ℕ) := by
    induction j with
    | zero => exact ⟨x,hx,by simp⟩
    | succ i ih =>
      obtain ⟨z,hz,hπ⟩ := ih (by omega)
      obtain ⟨y,hy,eq⟩ := (L.step i hj).fourth π seen z hz
      exact ⟨y,hy,by rw [eq,hπ,pow_succ (4 : ℕ),pow_mul]⟩
  obtain ⟨y,hy,hπ⟩ := claim _ le_rfl
  rw [L.last,Subgroup.mem_bot] at hy
  rw [pow_mul (2 : ℕ), show (2:ℕ)^2 = 4 by decide, ← hπ,hy,map_one]

theorem odd_killed (seen : ∀ i, R.visible π.ker i) (x : G) (hx : x ∈ L.N 0)
    (odd : Odd (orderOf x)) : π x = 1 := by
  have ha := orderOf_dvd_iff_pow_eq_one.mpr (L.exp_two π seen x hx)
  have hb : orderOf (π x) ∣ orderOf x := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [← map_pow,pow_orderOf_eq_one,map_one])
  exact orderOf_eq_one_iff.mp
    ((((Nat.coprime_two_left.mpr odd).pow_left _).of_dvd_left ha).eq_one_of_dvd hb)

end Layers

/-- The arithmetic data at a set of places. For odd residue characteristic
the ordinary principal group has odd order. In the presence of a place
above two at most one period is even. A projective involution in the
chosen coordinates squares to the common sign in ordinary reduction. -/
structure Lift (R : Residues G Q) (s : Fin 3 → ℕ) where
  layers : Layers R
  z : G
  sign : z^2 = 1
  square : ∀ g, (∀ i, R.ρ i g ≠ 1 ∧ (R.ρ i g)^2 = 1) → g^2*z⁻¹ ∈ layers.N 0
  parity : (∀ x ∈ layers.N 0, Odd (orderOf x)) ∨
    (Odd (s 0) ∧ Odd (s 1)) ∨ (Odd (s 0) ∧ Odd (s 2)) ∨ (Odd (s 1) ∧ Odd (s 2))

namespace Lift
variable [Fintype ι] {R : Residues G Q} {s : Fin 3 → ℕ} (L : Lift R s) (π : G →* Y)

/-- After the action kills the common sign, each element maps to an
element of 2-power order. In odd residue characteristics its square is one. -/
theorem square_image (sign : π L.z = 1) (seen : ∀ i, R.visible π.ker i) (x : G) :
    ∃ y ∈ L.layers.N 0, π y = (π x)^2 := by
  obtain ⟨k,hk,h⟩ := R.adjust _ (inferInstance : π.ker.Normal) seen x
  exact ⟨_,L.square _ h,by simp [map_mul,MonoidHom.mem_ker.mp hk,sign]⟩

theorem odd_generator (sign : π L.z = 1) (seen : ∀ i, R.visible π.ker i) (x : G)
    {r : ℕ} (ord : π x ^ r = 1) (odd : Odd r) : π x = 1 := by
  obtain ⟨y,hy,eq⟩ := L.square_image π sign seen x
  have hp := L.layers.exp_two π seen y hy
  rw [eq,← pow_mul, ← pow_succ'] at hp
  have cop := (Nat.coprime_two_left.mpr odd).pow_left (2*L.layers.length+1)
  exact orderOf_eq_one_iff.mp
    ((cop.of_dvd_left (orderOf_dvd_iff_pow_eq_one.mpr hp)).eq_one_of_dvd
      (orderOf_dvd_iff_pow_eq_one.mpr ord))

theorem generators (sign : π L.z = 1) (seen : ∀ i, R.visible π.ker i) (x : Fin 3 → G)
    (ord : ∀ i, π (x i) ^ s i = 1) (prod : π (x 0) * π (x 1) * π (x 2) = 1) :
    ∀ i, π (x i)^2 = 1 := by
  have oddkill (i) := L.odd_generator π sign seen (x i) (ord i)
  rcases L.parity with h|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · intro i
    obtain ⟨y,hy,eq⟩ := L.square_image π sign seen (x i)
    exact eq.symm.trans (L.layers.odd_killed π seen y hy (h y hy))
  · have h₀ := oddkill 0 a
    have h₁ := oddkill 1 b
    simp only [h₀,h₁,one_mul] at prod
    intro i; fin_cases i <;> simp [h₀,h₁,prod]
  · have h₀ := oddkill 0 a
    have h₂ := oddkill 2 b
    simp only [h₀,h₂,one_mul,mul_one] at prod
    intro i; fin_cases i <;> simp [h₀,h₂,prod]
  · have h₁ := oddkill 1 a
    have h₂ := oddkill 2 b
    simp only [h₁,h₂,mul_one] at prod
    intro i; fin_cases i <;> simp [h₁,h₂,prod]

end Lift


open Recurring Recurring.Label Retained

def marked {X : Type*} (t : Fin 3 → Equiv.Perm X) : Label → X → X
  | .e => id
  | .x => t 0
  | .y => t 1
  | .z => t 2

def Connected {X : Type*} (t : Fin 3 → Equiv.Perm X) :=
  ∀ S : Set X, S.Nonempty → (∀ i a, a ∈ S → t i a ∈ S) → ∀ a, a ∈ S

def Small {X : Type*} (t : Fin 3 → Equiv.Perm X) : Prop :=
  ∃! s : Shape, ∃ f : X ≃ s.Letters, ∀ i a, f (marked t i a) = s.model.t i (f a)

/-- This applies also to the regular action of the residual quotient
after removal of the simple blocks and the common sign. -/
theorem five {X : Type*} [Nonempty X] [Fintype X] (t : Fin 3 → Equiv.Perm X)
    (connected : Connected t) (prod : t 0 * t 1 * t 2 = 1) (sq : ∀ i, t i ^ 2 = 1) :
    Small t ∧ Fintype.card X ≤ 4 := by
  let T : Triple X := {
    t := marked t
    identity := fun _ => rfl
    square := by
      have hh (i : Fin 3) (a : X) : t i (t i a) = a := by
        have h := sq i
        rw [pow_two] at h
        exact DFunLike.congr_fun h a
      intro i a
      cases i
      · rfl
      · exact hh 0 a
      · exact hh 1 a
      · exact hh 2 a
    product := fun a => DFunLike.congr_fun prod a
    transitive := fun S h f => connected S h (by
      intro i; fin_cases i
      · exact f .x
      · exact f .y
      · exact f .z)
  }
  exact ⟨T.classification,by have := T.degrees; omega⟩

/-- The projective residues and the action are marked by the same lifts.
No order-preservation hypothesis is imposed on the permutation triple. -/
structure Presentation (C : Cover) (G : Type*) [Group G] (Q : ι → Type*) [∀ i, Group (Q i)] where
  R : Residues G Q
  L : Lift R C.s
  π : G →* Equiv.Perm (Fin C.n)
  gen : Fin 3 → G
  sign : π L.z = 1
  mark : ∀ i, π (gen i) = C.t i
  residue : ∀ j i, orderOf (R.ρ j (gen i)) = C.s i
  prod : C.t 0 * C.t 1 * C.t 2 = 1
  transitive : Connected C.t

namespace Presentation
variable {C : Cover} (P : Presentation C G Q) [Fintype ι]
include P

theorem of_visible (seen : ∀ j, P.R.visible P.π.ker j) : Small C.t ∧ C.n ≤ 4 := by
  have sq := P.L.generators P.π P.sign seen P.gen (by simpa only [P.mark] using C.power)
    (by simpa only [P.mark] using P.prod)
  simp only [P.mark] at sq
  haveI : Nonempty (Fin C.n) := ⟨⟨0,C.pos⟩⟩
  simpa only [Fintype.card_fin] using five C.t P.transitive P.prod sq

theorem lost_power (i : Fin 3) {a : ℕ} (ha : 0 < a) (hlt : a < C.s i)
    (loss : C.t i ^ a = 1) : Small C.t ∧ C.n ≤ 4 := by
  have seen (j) : P.R.visible P.π.ker j := by
    refine ⟨(P.gen i)^a, by rw [MonoidHom.mem_ker,map_pow,P.mark,loss], ?_⟩
    rw [map_pow]
    intro h
    have d := orderOf_dvd_iff_pow_eq_one.mpr h
    rw [P.residue] at d
    exact hlt.not_ge (Nat.le_of_dvd ha d)
  exact P.of_visible seen

/-- Every intermediate map outside the five models determines all three
periods. This holds for a single presentation, however small its signature. -/
theorem dichotomy :
    (∀ i, orderOf (C.t i) = C.s i) ∨ (Small C.t ∧ C.n ≤ 4) := by
  by_cases h : ∀ i, orderOf (C.t i) = C.s i
  · exact .inl h
  push_neg at h
  obtain ⟨i,hi⟩ := h
  have hs : 0 < C.s i := lt_of_lt_of_le (by decide : 0 < 2) (C.lower i)
  exact .inr (P.lost_power i (orderOf_pos _)
    (lt_of_le_of_ne (Nat.le_of_dvd hs (orderOf_dvd_iff_pow_eq_one.mpr (C.power i))) hi)
    (pow_orderOf_eq_one _))

theorem signature {C' : Cover} {G' ι' : Type*} [Group G'] [Fintype ι']
    {Q' : ι' → Type*} [∀ i, Group (Q' i)] (P' : Presentation C' G' Q')
    (outside : ¬Small C.t) (f : Fin C.n ≃ Fin C'.n)
    (same : ∀ i x, f (C.t i x) = C'.t i (f x)) : C.s = C'.s := by
  have h (i) := P.dichotomy.resolve_right (fun k => outside k.1) i
  have h' : ¬ Small C'.t := by
    intro hs
    apply outside
    have eq (i x) : f (marked C.t i x) = marked C'.t i (f x) := by
      cases i
      · rfl
      · exact same 0 x
      · exact same 1 x
      · exact same 2 x
    obtain ⟨s,⟨g,hg⟩,hu⟩ := hs
    refine ⟨s,⟨f.trans g,fun i x => by simp only [Equiv.trans_apply,eq,hg]⟩,?_⟩
    rintro u ⟨l,hl⟩
    apply hu
    refine ⟨f.symm.trans l,?_⟩
    intro i x
    obtain ⟨y,rfl⟩ := f.surjective x
    simp only [Equiv.trans_apply,← eq,Equiv.symm_apply_apply,hl]
  have h₂ (i) := P'.dichotomy.resolve_right (fun k => h' k.1) i
  funext i
  rw [← h i,← h₂ i]
  have he : Equiv.permCongr f (C.t i) = C'.t i := by
    apply Equiv.ext
    intro x
    obtain ⟨y,rfl⟩ := f.surjective x
    simpa using same i y
  rw [← he]
  exact (MulEquiv.orderOf_eq (Equiv.permCongrHom f) _).symm

end Presentation
end TriangularFiniteness.Reduction
