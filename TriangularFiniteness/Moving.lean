import TriangularFiniteness.Reduction
import TriangularFiniteness.FixedPlace
import Mathlib.LinearAlgebra.Basis.Defs

/-! The three moving-block tests in §8. The carrier of an orbit need
not be a product of the other local components. -/
namespace TriangularFiniteness.Moving
open Finset
open scoped Classical
noncomputable section

/-- Count by two uniform maps on the same sample space. For the
conjugacy-class test the samples are the elements of the moving block. -/
theorem compare {X Y U V : Type*} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [Nonempty U] [Nonempty Y] (e : X × U ≃ Y × V)
    (F : Finset X) (B : Finset Y) (send : ∀ x ∈ F, ∀ u, (e (x,u)).1 ∈ B)
    {q b : ℕ} (h : q * B.card ≤ b * Fintype.card Y) :
    q * F.card ≤ b * Fintype.card X := by
  have cmp : (F ×ˢ (univ : Finset U)).card ≤ (B ×ˢ (univ : Finset V)).card :=
    card_le_card_of_injOn e (fun x hx =>
      mem_product.mpr ⟨send _ (mem_product.mp hx).1 _,mem_univ _⟩) e.injective.injOn
  rw [card_product,card_product,card_univ,card_univ] at cmp
  have sizes := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_prod] at sizes
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := U))
  calc
    _ = q * (F.card * Fintype.card U) := mul_assoc _ _ _
    _ ≤ q * (B.card * Fintype.card V) := Nat.mul_le_mul_left _ cmp
    _ = q * B.card * Fintype.card V := (mul_assoc _ _ _).symm
    _ ≤ b * Fintype.card Y * Fintype.card V := Nat.mul_le_mul_right _ h
    _ = _ := by rw [mul_assoc, ← sizes,mul_assoc]

/-- A nontrivial linear section gives q disjoint translates of the
fixed subgroup. The projection from H only has to be additive. -/
theorem linear_section {K A W : Type*} [Field K] [Fintype K] [AddCommGroup W]
    [Module K W] [AddCommGroup A] [Fintype A]
    (T : A →+ A) (H : AddSubgroup A) (p : H →+ W) (surj : Function.Surjective p)
    (L : W →ₗ[K] W) (moves : ∃ w, L w ≠ w)
    (inter : ∀ x : H, T x = x → L (p x) = p x) :
    Fintype.card K * (univ.filter fun a => T a = a).card ≤ Fintype.card A := by
  obtain ⟨w, hw⟩ := moves
  choose v hv using fun r : K => surj (r • w)
  let F := univ.filter fun a => T a = a
  let f : K × ↥F → A := fun x => (v x.1 : A) + x.2.val
  have hf : Function.Injective f := by
    rintro ⟨r,a⟩ ⟨s,b⟩ e
    change (v r : A) + a.val = (v s : A) + b.val at e
    have eq : ((v r - v s : H) : A) = b.val - a.val := by
      rw [AddSubgroup.coe_sub,sub_eq_sub_iff_add_eq_add, add_comm b.val]
      exact e
    have he := inter (v r - v s) (by
      rw [eq,map_sub,(mem_filter.mp b.property).2,(mem_filter.mp a.property).2])
    rw [map_sub,hv,hv,← sub_smul,map_smul] at he
    have z : (r-s) • (L w - w) = 0 := by rw [smul_sub,he,sub_self]
    have hrs : r = s :=
      sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr hw))
    subst s
    exact Prod.ext rfl (Subtype.ext (add_left_cancel e))
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem class_bound {q a c : ℕ} (hq : 49 ≤ q)
    (size : q * (q-1) ≤ 2*c) (hit : 7*a ≤ 8*q) : 3*q*a ≤ 7*c := by
  have ho : q*(q-1)+q = q*q := by
    rw [← Nat.mul_succ, show (q-1).succ = q by omega]
  nlinarith [Nat.mul_le_mul_left q hit,Nat.mul_le_mul_left q hq]

/-- The non-point alternatives in Dickson's list. -/
inductive Intersection (q a : ℕ) : Prop
  | torus (h : a ≤ q+2)
  | exceptional (h : a ≤ 24)
  | subfield (s : ℕ) (small : s*s ≤ q) (count : a ≤ s*(s+1))

theorem Intersection.bound {q a : ℕ} (h : Intersection q a) (hq : 49 ≤ q) :
    7*a ≤ 8*q := by
  cases h with
  | torus h => omega
  | exceptional h => omega
  | subfield s hs ha =>
    by_cases h : s ≤ 7
    · nlinarith
    · nlinarith

/-- A witness for one orbit: project to the line, sample a conjugacy
class, or project to an abelian quotient with a moving linear section. -/
inductive Test (q : ℕ) {X : Type} [Fintype X] (F : Finset X) : Prop
  | empty (h : F = ∅)
  | line {Y U V : Type} [Fintype Y] [Fintype U] [Fintype V] [Nonempty U] [Nonempty Y]
      (e : X × U ≃ Y × V) (size : Fintype.card Y = q+1)
      (B : Finset Y) (two : B.card ≤ 2) (send : ∀ x ∈ F, ∀ u, (e (x,u)).1 ∈ B)
  | classTest {Y U V : Type} [Fintype Y] [Fintype U] [Fintype V] [Nonempty U] [Nonempty Y]
      (e : X × U ≃ Y × V) (size : q * (q-1) ≤ 2 * Fintype.card Y)
      (B : Finset Y) (hit : Intersection q B.card) (send : ∀ x ∈ F, ∀ u, (e (x,u)).1 ∈ B)
  | sectionTest {K A W U V : Type} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
      [AddCommGroup A] [Fintype A] [Fintype U] [Fintype V] [Nonempty U]
      (e : X × U ≃ A × V) (size : Fintype.card K = q)
      (T : A →+ A) (H : AddSubgroup A) (p : H →+ W) (surj : Function.Surjective p)
      (L : W →ₗ[K] W) (moves : ∃ w, L w ≠ w)
      (inter : ∀ x : H, T x = x → L (p x) = p x)
      (send : ∀ x ∈ F, ∀ u, T (e (x,u)).1 = (e (x,u)).1)

theorem Test.bound {q : ℕ} {X : Type} [Fintype X] {F : Finset X}
    (test : Test q F) (hq : 49 ≤ q) :
    3 * q * F.card ≤ 7 * Fintype.card X := by
  cases test with
  | empty h => simp [h]
  | line e size B two send =>
    apply compare e F B send
    rw [size]
    have := Nat.mul_le_mul_left q two
    nlinarith
  | classTest e size B hit send =>
    exact compare e F B send (class_bound (by omega) size (hit.bound hq))
  | sectionTest e size T H p surj L moves inter send =>
    have h := linear_section T H p surj L moves inter
    rw [size] at h
    exact compare e F (univ.filter fun a => T a = a) (fun x hx u => mem_filter.mpr ⟨mem_univ _,send x hx u⟩)
      (by rw [mul_assoc]; omega)

open Retained Reduction

/-- Decompose the letters into orbits. Empty fixed sets are allowed,
so this also includes orbits exchanged by the word. -/
inductive Partition (q : ℕ) {n : ℕ} (u : Equiv.Perm (Fin n)) : Prop
  | tests {I : Type} [Fintype I] (X : I → Type) [∀ i, Fintype (X i)]
      (e : Fin n ≃ Σ i, X i)
      (test : ∀ i, Test q (univ.filter fun x : X i => u (e.symm ⟨i,x⟩) = e.symm ⟨i,x⟩))

theorem Partition.bound {q n a : ℕ} {u : Equiv.Perm (Fin n)}
    (p : Partition q (u ^ a)) (hq : 49 ≤ q) :
    fixedCount u a ≤ (n : ℝ) * (7 / (3*q)) := by
  cases p with
  | @tests I _ X _ e test =>
    let f (z : Fin n) : ℝ := if (u^a) z = z then 1 else 0
    have h := Finset.sum_le_sum (s := univ) (fun i _ => (test i).bound hq)
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Fintype.card_sigma,
        ← Fintype.card_congr e, Fintype.card_fin] at h
    change (∑ z, f z) ≤ _
    rw [← Equiv.sum_comp e.symm f, Fintype.sum_sigma, ← mul_div_assoc,
      le_div_iff₀ (by positivity : (0 : ℝ) < 3*q), mul_comm, mul_comm (n : ℝ)]
    simp only [f,Finset.sum_boole]
    exact_mod_cast h

def Tests (q : ℕ) (c : Cover) : Prop :=
  ∀ i a, 0 < a → a < c.s i → Partition q (c.t i ^ a)

theorem estimate {q : ℕ} {c : Cover} (tests : Tests q c) (hq : 49 ≤ q) :
    0 ≤ c.defect - c.ratio ∧ c.defect - c.ratio ≤ 7 / q := by
  have he := cycle_squeeze c (by positivity : 0 ≤ (7 : ℝ) / (3*q))
    (fun i a ha hb => (tests i a ha hb).bound hq)
  rwa [show (3 : ℝ) * (7 / (3*q)) = 7 / q by ring] at he

/-- q is zero or the largest size of a moving large block. A residue
which kills the action kernel is either small or belongs to a moving
block. The test data are supplied only in the latter range. -/
inductive Model (q : ℕ) (c : Cover) : Prop
  | present {G ι : Type} [Group G] [Fintype ι] {Q : ι → Type} [∀ j, Group (Q j)]
      (P : Presentation c G Q)
      (sizes : ∀ j, ¬ P.R.visible P.π.ker j → ∀ i, c.s i ≤ max 49 (q+1))
      (tests : 49 ≤ q → Tests q c)

theorem Model.alternatives {q : ℕ} {c : Cover} (h : Model q c) :
    (∀ i, c.s i ≤ max 49 (q+1)) ∨ (Small c.t ∧ c.n ≤ 4) := by
  cases h with
  | present P sizes _ =>
    by_cases h : ∀ j, P.R.visible P.π.ker j
    · exact .inr (P.of_visible h)
    push_neg at h
    obtain ⟨j,hj⟩ := h
    exact .inl (sizes j hj)

theorem Model.tests {q : ℕ} {c : Cover} (h : Model q c) (hq : 49 ≤ q) :
    Tests q c := by
  cases h with
  | present _ _ tests => exact tests hq

/-- An effective error for a single large period, independent of the level. -/
theorem Model.large_period {q : ℕ} {c : Cover} (h : Model q c) (i : Fin 3)
    (hi : 50 ≤ c.s i) (outside : ¬Small c.t) :
    0 ≤ c.defect - c.ratio ∧ c.defect - c.ratio ≤ 7 / ((c.s i : ℝ) - 1) := by
  have b := h.alternatives.resolve_right (fun k => outside k.1) i
  have hq : 49 ≤ q := by omega
  have s : 50 ≤ (c.s i : ℝ) := by exact_mod_cast hi
  have d : (c.s i : ℝ) ≤ q + 1 := by exact_mod_cast (show c.s i ≤ q + 1 by omega)
  obtain ⟨lo,up⟩ := estimate (h.tests hq) hq
  exact ⟨lo, up.trans (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))⟩

/-- The nonidentity terms have weight (s−1)/s. Keeping this factor
makes the large-period genus estimate effective at s = 50. -/
theorem short_cycles {n b : ℕ} (u : Equiv.Perm (Fin n)) (hb : 0 < b)
    (h : ∀ a, 0 < a → a < b → fixedCount u a ≤ (n : ℝ) / 21) :
    cycleCount u ≤ (n : ℝ) * (1/21 + 20/21 * (1/(b : ℝ))) := by
  have pos : (0 : ℝ) < b := by exact_mod_cast hb
  apply le_of_mul_le_mul_left _ pos
  refine (cycles_le_average u hb).trans ?_
  calc
    _ ≤ ∑ a ∈ range b, ((if a = 0 then (n : ℝ)*20/21 else 0) + n/21) := by
      apply sum_le_sum
      intro a ha
      by_cases hz : a = 0
      · subst a
        simp [fixedCount]
        linarith
      · rw [if_neg hz,zero_add]
        exact h a (Nat.pos_of_ne_zero hz) (mem_range.mp ha)
    _ = _ := by
      simp [sum_add_distrib,hb]
      field_simp
      ring

theorem large_defect (c : Cover) (i : Fin 3) (hi : 50 ≤ c.s i) :
    (∑ j, 1 / (c.s j : ℝ)) ≤ 64/75 := by
  have one (j : Fin 3) (b : ℕ) (hb : 0 < b) (le : b ≤ c.s j) :
      1 / (c.s j : ℝ) ≤ 1 / (b : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hb) (by exact_mod_cast le)
  have pair (j k : Fin 3) (le : 1 / (c.s j : ℝ) + 1 / (c.s k : ℝ) < 1) :
      1 / (c.s j : ℝ) + 1 / (c.s k : ℝ) ≤ 5/6 := by
    have lj := c.lower j
    have lk := c.lower k
    by_cases hj : 3 ≤ c.s j
    · linarith [one j 3 (by decide) hj,one k 2 (by decide) lk]
    by_cases hk : 3 ≤ c.s k
    · linarith [one j 2 (by decide) lj,one k 3 (by decide) hk]
    norm_num [show c.s j = 2 by omega,show c.s k = 2 by omega] at le
  have pos : 0 ≤ 1 / (c.s i : ℝ) := by positivity
  have lim := one i 50 (by decide) hi
  have hyp := c.hyp
  rw [Fin.sum_univ_three] at hyp ⊢
  rw [Nat.cast_ofNat] at lim
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · linarith [pair 1 2 (by linarith)]
  · linarith [pair 0 2 (by linarith)]
  · linarith [pair 0 1 (by linarith)]

theorem Model.large_degree {q : ℕ} {c : Cover} (h : Model q c) (i : Fin 3)
    (hi : 50 ≤ c.s i) (outside : ¬Small c.t) :
    2 ≤ c.g ∧ c.n ≤ 45 * (c.g - 1) := by
  have b := h.alternatives.resolve_right (fun k => outside k.1) i
  have hq : 49 ≤ q := by omega
  have hq' : (49 : ℝ) ≤ q := by exact_mod_cast hq
  have bound : 7 / (3*(q : ℝ)) ≤ 1/21 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have f (j : Fin 3) (a : ℕ) (ha : 0 < a) (hb : a < c.s j) : fixedCount (c.t j) a ≤ c.n / 21 :=
    ((h.tests hq j a ha hb).bound hq).trans (by
      rw [div_eq_mul_one_div (c.n : ℝ)]
      exact mul_le_mul_of_nonneg_left bound (by positivity))
  have g : (c.n : ℝ) ≤ 45 * ((c.g : ℝ) - 1) := by
    have tot := Finset.sum_le_sum (s := univ) (fun j _ =>
      short_cycles (c.t j) ((show 0 < 2 by decide).trans_le (c.lower j)) (f j))
    rw [← mul_sum,sum_add_distrib,sum_const,← mul_sum] at tot
    simp only [card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at tot
    linarith [c.rh,mul_le_mul_of_nonneg_left (large_defect c i hi) (Nat.cast_nonneg (α := ℝ) c.n)]
  have gp : 1 < c.g := by
    have hn : (0 : ℝ) < c.n := by exact_mod_cast c.pos
    exact_mod_cast (show (1 : ℝ) < c.g by linarith)
  refine ⟨gp,?_⟩
  have : (c.n : ℝ) ≤ 45 * ↑(c.g - 1) := by rw [Nat.cast_sub gp.le,Nat.cast_one]; exact g
  exact_mod_cast this

variable {I : Type*} {q : I → ℕ} {C : I → Cover}

def inputs (h : ∀ j, Model (q j) (C j)) (p : FixedPlace.Presentations q C) :
    Inputs I C := by
  refine FixedPlace.inputs q ?_ ?_ p
  · intro ε he
    obtain ⟨m,hm⟩ := exists_nat_gt (7 / ε)
    refine ⟨max 48 m, fun j hj i a ha hb => ?_⟩
    have hq : 49 ≤ q j := by omega
    have mq : (m : ℝ) < q j := by exact_mod_cast (show m < q j by omega)
    have hpos : (0 : ℝ) < q j := by positivity
    have le : 7 / (3 * (q j : ℝ)) ≤ ε := by
      refine le_trans (div_le_div_of_nonneg_left (by norm_num) hpos (by linarith : (q j : ℝ) ≤ 3*q j)) ?_
      rw [div_le_iff₀ hpos,mul_comm]
      exact ((div_lt_iff₀ he).mp (hm.trans mq)).le
    exact ((h j).tests hq i a ha hb).bound hq |>.trans
      (mul_le_mul_of_nonneg_left le (by positivity))
  · intro Q
    refine ⟨5,max 49 (Q+1),fun j hj hd i => ?_⟩
    have b := (h j).alternatives.resolve_right (fun k => by have := k.2; omega) i
    omega

theorem asymptotic (h : ∀ j, Model (q j) (C j)) (p : FixedPlace.Presentations q C)
    (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ j, N ≤ (C j).n → |(C j).defect - (C j).ratio| < ε :=
  Retained.asymptotic (inputs h p) ε he

theorem finite_markings (h : ∀ j, Model (q j) (C j)) (p : FixedPlace.Presentations q C)
    (g : ℕ) : Set.Finite {x : Labelled | ∃ j, (C j).g ≤ g ∧ (C j).marking = x} :=
  Retained.finite_markings (inputs h p) g
end
end TriangularFiniteness.Moving
