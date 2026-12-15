import FourteenCovers.VoltageCover
import Mathlib.Tactic.LinearCombination
import TriangularFiniteness.Spherical

/-!
## Cyclic lifts of the Klein dessin

The difference of two cyclic lifts with the same peripheral translations
is unramified. Its image has at most sixty elements by the spherical
triangle bound. Transitivity downstairs then gives a section, which is
the change of fibre coordinates between the two lifts.
-/
namespace FourteenCovers.Cyclic
open Voltage
open scoped Classical
noncomputable section

def a := r.base 1 (fun i => congrArg Prod.fst (returns i).1)
def b := s.base 2 (fun i => congrArg Prod.fst (returns i).2.1)
def c := t.base 4 (fun i => congrArg Prod.fst (returns i).2.2.1)

theorem base_product : a * b * c = 1 := Equiv.ext fun i => (relation i).1

variable {p : ℕ}

def shift (u : Equiv.Perm Flag) (f : Flag → ZMod p) : Equiv.Perm (Sheet p) where
  toFun x := (u x.1,x.2 + f x.1)
  invFun y := (u.symm y.1,y.2 - f (u.symm y.1))
  left_inv := by intro x; simp
  right_inv := by intro x; simp

structure Data (p : ℕ) where
  r : Flag → ZMod p
  s : Flag → ZMod p
  t : Flag → ZMod p

namespace Data
variable (D : Data p)

def A := shift a D.r
def B := shift b D.s
def C := shift c D.t

def boundary (i : Flag) := D.t i + D.t (c i) + D.t (c (c i)) +
  D.t (c (c (c i))) + D.t (c (c (c (c i))))

structure Laws : Prop where
  half : ∀ i, D.r i + D.r (a i) = 0
  third : ∀ i, D.s i + D.s (b i) + D.s (b (b i)) = 0
  product : ∀ i, D.t i + D.s (c i) + D.r (b (c i)) = 0

theorem relations (h : D.Laws) :
    D.A ^ 2 = 1 ∧ D.B ^ 3 = 1 ∧ D.A * D.B * D.C = 1 := by
  refine ⟨?_,?_,?_⟩ <;> apply Equiv.ext <;> rintro ⟨i,z⟩ <;> apply Prod.ext
  · have h₀ := congrArg Prod.fst (returns i).1
    exact h₀
  · change z + D.r i + D.r (a i) = z
    rw [add_assoc,h.half,add_zero]
  · have h₀ := congrArg Prod.fst (returns i).2.1
    exact h₀
  · change z + D.s i + D.s (b i) + D.s (b (b i)) = z
    rw [add_assoc,add_assoc,← add_assoc (D.s i),h.third,add_zero]
  · exact (relation i).1
  · change z + D.t i + D.s (c i) + D.r (b (c i)) = z
    rw [add_assoc,add_assoc,← add_assoc (D.t i),h.product,add_zero]

theorem fifth (i : Flag) (z : ZMod p) :
    (D.C^5) (i,z) = (i,z + D.boundary i) := by
  apply Prod.ext
  · have h₀ := congrArg Prod.fst (returns i).2.2.1
    exact h₀
  · change z + D.t i + D.t (c i) + D.t (c (c i)) +
      D.t (c (c (c i))) + D.t (c (c (c (c i)))) = z + D.boundary i
    simp only [boundary,add_assoc]

def group : Subgroup (Equiv.Perm (Sheet p)) := Subgroup.closure {D.A,D.B}

theorem memC (h : D.Laws) : D.C ∈ D.group := by
  rw [eq_inv_of_mul_eq_one_right (D.relations h).2.2]
  exact D.group.inv_mem (D.group.mul_mem (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp)))

def project (g : D.group) : Flag := (g.val (0,0)).1

theorem onto (h : D.Laws) : Function.Surjective D.project := by
  have aux (n k : ℕ) : ∃ g : D.group, D.project g = walk n k := by
    induction n generalizing k with
    | zero => exact ⟨1,rfl⟩
    | succ n ih =>
      rw [walk]
      split
      · exact ⟨1,rfl⟩
      obtain ⟨g,e⟩ := ih (k/2)
      split
      · exact ⟨(⟨D.A,Subgroup.subset_closure (by simp)⟩ : D.group) * g,congrArg a e⟩
      exact ⟨(⟨D.C,D.memC h⟩ : D.group) * g,congrArg c e⟩
  intro i
  obtain ⟨g,hg⟩ := aux 10 (path i)
  exact ⟨g,hg.trans (spanning i)⟩

theorem generated :
    Subgroup.closure ({(⟨D.A,Subgroup.subset_closure (by simp)⟩ : D.group),
      ⟨D.B,Subgroup.subset_closure (by simp)⟩} : Set D.group) = ⊤ := by
  apply top_unique
  intro g _
  let H := Subgroup.closure ({(⟨D.A,Subgroup.subset_closure (by simp)⟩ : D.group),
    ⟨D.B,Subgroup.subset_closure (by simp)⟩} : Set D.group)
  have he : D.group ≤ H.map D.group.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases (show x = D.A ∨ x = D.B from hx) with rfl|rfl
    · exact ⟨_,Subgroup.subset_closure (Set.mem_insert _ _),rfl⟩
    exact ⟨_,Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)),rfl⟩
  obtain ⟨y,hy,ey⟩ := he g.2
  exact (show y = g from Subtype.ext ey) ▸ hy

variable [NeZero p]

theorem regular (h : D.Laws) (hz : ∀ i, D.boundary i = 0) :
    Function.Bijective D.project := by
  have hC : D.C^5 = 1 := by
    apply Equiv.ext
    rintro ⟨i,z⟩
    rw [D.fifth,hz,add_zero]
    rfl
  obtain ⟨hr,hs,eq⟩ := D.relations h
  have hm := TriangularFiniteness.ProductAction.spherical _ _ D.generated
    ⟨Subtype.ext hr,Subtype.ext hs,.inr (.inr (Subtype.ext (show (D.A*D.B)^5 = 1 by
      rw [eq_inv_of_mul_eq_one_left eq,inv_pow,hC,inv_one])))⟩
  have hcard : Fintype.card D.group = Fintype.card Voltage.Flag := by
    refine le_antisymm ?_ (Fintype.card_le_of_surjective _ (D.onto h))
    simpa [Nat.card_eq_fintype_card,Voltage.Flag] using hm
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨D.onto h,hcard⟩

/-- An unramified lift has a global section through a chosen letter. -/
theorem potential (h : D.Laws) (hz : ∀ i, D.boundary i = 0) :
    ∃ d : Voltage.Flag → ZMod p, (∀ i, d (a i) = d i + D.r i) ∧
      (∀ i, d (b i) = d i + D.s i) ∧ (∀ i, d (c i) = d i + D.t i) := by
  let e := Equiv.ofBijective D.project (D.regular h hz)
  let d := fun i => ((e.symm i).val (0,0)).2
  have act (u : Equiv.Perm Voltage.Flag) (f : Voltage.Flag → ZMod p)
      (hm : shift u f ∈ D.group) (i : Voltage.Flag) : d (u i) = d i + f i := by
    let g : D.group := ⟨shift u f,hm⟩
    have hi : ((e.symm i).val (0,0)).1 = i := e.apply_symm_apply i
    have he : e.symm (u i) = g * e.symm i := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact congrArg u hi.symm
    unfold d
    rw [he]
    change _ + f (((e.symm i).val (0,0)).1) = _
    rw [hi]
  exact ⟨d,act a D.r (Subgroup.subset_closure (by simp [A,B])),
    act b D.s (Subgroup.subset_closure (by simp [A,B])),act c D.t (D.memC h)⟩

omit [NeZero p] in
def model (p : ℕ) : Data p := ⟨fun i => (Voltage.r.add i : ZMod p),
  fun i => (Voltage.s.add i : ZMod p),fun i => (Voltage.t.add i : ZMod p)⟩

omit [NeZero p] in
theorem laws_of_relations (hr : D.A^2 = 1) (hs : D.B^3 = 1) (h : D.A*D.B*D.C = 1) :
    D.Laws := by
  constructor <;> intro i
  · have e := congrArg (fun u : Equiv.Perm (Sheet p) => (u (i,0)).2) hr
    change 0 + D.r i + D.r (a i) = 0 at e
    rwa [zero_add] at e
  · have e := congrArg (fun u : Equiv.Perm (Sheet p) => (u (i,0)).2) hs
    change 0 + D.s i + D.s (b i) + D.s (b (b i)) = 0 at e
    rwa [zero_add] at e
  · have e := congrArg (fun u : Equiv.Perm (Sheet p) => (u (i,0)).2) h
    change 0 + D.t i + D.s (c i) + D.r (b (c i)) = 0 at e
    rwa [zero_add] at e

omit [NeZero p] in
theorem model_laws : (model p).Laws :=
  (model p).laws_of_relations (square p) (cube p) (product_one p)

omit [NeZero p] in
theorem model_boundary (i : Voltage.Flag) : (model p).boundary i = (poleStep i : ZMod p) := by
  have h := (model p).fifth i 0
  change (T p ^ 5) (i,0) = _ at h
  rw [fifth_power] at h
  simpa using (congrArg Prod.snd h).symm

def difference (k : ZMod p) : Data p :=
  ⟨fun i => D.r i - k*(model p).r i, fun i => D.s i - k*(model p).s i,
    fun i => D.t i - k*(model p).t i⟩

omit [NeZero p] in
theorem difference_laws (h : D.Laws) (k : ZMod p) : (D.difference k).Laws := by
  constructor <;> intro i <;> simp only [difference]
  · linear_combination h.half i - k * (model_laws (p := p)).half i
  · linear_combination h.third i - k * (model_laws (p := p)).third i
  · linear_combination h.product i - k * (model_laws (p := p)).product i

omit [NeZero p] in
theorem difference_boundary (k : ZMod p) (i : Voltage.Flag) :
    (D.difference k).boundary i = D.boundary i - k * (poleStep i : ZMod p) := by
  rw [← model_boundary]
  simp only [difference,boundary]
  ring

end Data

/-- Isomorphism over the marked flags, allowing a change of generator
of the cyclic deck group. -/
structure OverFlags (p : ℕ) (D : Data p) where
  e : Sheet p ≃ Sheet p
  base : ∀ x, (e x).1 = x.1
  half : ∀ x, e (R p x) = D.A (e x)
  third : ∀ x, e (S p x) = D.B (e x)
  fifth : ∀ x, e (T p x) = D.C (e x)

variable [Fact p.Prime] (D : Data p)

theorem isomorphic (h : D.Laws) (k : ZMod p) (hk : k ≠ 0)
    (hb : ∀ i, D.boundary i = k * (poleStep i : ZMod p)) :
    Nonempty (OverFlags p D) := by
  obtain ⟨d,hr,hs,ht⟩ := (D.difference k).potential (D.difference_laws h k)
    (fun i => by rw [D.difference_boundary,hb,sub_self])
  let e : Sheet p ≃ Sheet p := {
    toFun x := (x.1,k*x.2 + d x.1)
    invFun y := (y.1,(y.2-d y.1)/k)
    left_inv := by intro x; simp [hk]
    right_inv := by
      rintro ⟨i,z⟩
      change (i,k*((z-d i)/k) + d i) = (i,z)
      rw [mul_comm k,div_mul_cancel₀ _ hk,sub_add_cancel] }
  have step (u : Equiv.Perm Voltage.Flag) (f g : Voltage.Flag → ZMod p)
      (hd : ∀ i, d (u i) = d i + (g i - k*f i)) :
      ∀ x, e (shift u f x) = shift u g (e x) := by
    rintro ⟨i,z⟩
    refine Prod.ext rfl ?_
    change k*(z + f i) + d (u i) = k*z + d i + g i
    rw [hd]
    ring
  exact ⟨e,fun _ => rfl,step a (Data.model p).r D.r hr,
    step b (Data.model p).s D.s hs,step c (Data.model p).t D.t ht⟩

theorem balance (hp : 5 < p) (h : D.Laws) :
    ∑ i, D.boundary i = 0 := by
  have two : (2 : ZMod p) ≠ 0 := by
    have := ZMod.natCast_eq_zero_iff 2 p
    have hn : ¬ p ∣ 2 := fun hd => (Nat.le_of_dvd (by decide : 0 < 2) hd).not_gt (by omega)
    exact_mod_cast mt this.mp hn
  have three : (3 : ZMod p) ≠ 0 := by
    have := ZMod.natCast_eq_zero_iff 3 p
    have hn : ¬ p ∣ 3 := fun hd => (Nat.le_of_dvd (by decide : 0 < 3) hd).not_gt (by omega)
    exact_mod_cast mt this.mp hn
  have hr : ∑ i, D.r i = 0 := by
    have hh := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => h.half i)
    rw [Finset.sum_add_distrib,Equiv.sum_comp a D.r,← two_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left two
  have hs : ∑ i, D.s i = 0 := by
    have hh := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => h.third i)
    simp only [Finset.sum_add_distrib,Equiv.sum_comp b (fun j => D.s (b j)),Equiv.sum_comp b D.s] at hh
    apply (mul_eq_zero.mp (show (3 : ZMod p) * ∑ i, D.s i = 0 by linear_combination hh)).resolve_left
    exact three
  have ht := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => h.product i)
  simp only [Finset.sum_add_distrib,Equiv.sum_comp c (fun j => D.r (b j)),Equiv.sum_comp b D.r,
    Equiv.sum_comp c D.s,hr,hs,add_zero] at ht
  simp only [Data.boundary,Finset.sum_add_distrib,
    Equiv.sum_comp c (fun j => D.t (c (c (c j)))),Equiv.sum_comp c (fun j => D.t (c (c j))),
    Equiv.sum_comp c (fun j => D.t (c j)),Equiv.sum_comp c D.t,ht,add_zero]

omit [Fact p.Prime] in
theorem turn (i : Voltage.Flag) : D.boundary (c i) = D.boundary i := by
  have h : c (c (c (c (c i)))) = i := by
    have e := congrArg Prod.fst (returns i).2.2.1
    exact e
  simp only [Data.boundary,h]
  abel

abbrev north (i : Voltage.Flag) := i.val < 5
abbrev south (i : Voltage.Flag) := 30 ≤ i.val ∧ i.val < 35

omit [Fact p.Prime] in
theorem poles (i : Voltage.Flag) (hi : north i ∨ south i) :
    D.boundary i = if north i then D.boundary 0 else D.boundary 30 := by
  have covers : ∀ i : Voltage.Flag, (north i ∨ south i) →
      let j : Voltage.Flag := if north i then 0 else 30
      i = j ∨ i = c j ∨ i = c (c j) ∨ i = c (c (c j)) ∨ i = c (c (c (c j))) := by
    decide +kernel
  have e := covers i hi
  let j : Voltage.Flag := if north i then 0 else 30
  rw [← apply_ite D.boundary]
  change D.boundary i = D.boundary j
  rcases e with e|e|e|e|e <;> rw [e] <;> simp only [turn,j]

theorem opposite (hp : 5 < p) (h : D.Laws)
    (single : ∀ i, ¬ north i → ¬ south i → D.boundary i = 0) :
    D.boundary 30 = - D.boundary 0 := by
  have e (i : Voltage.Flag) : D.boundary i =
      (if north i then D.boundary 0 else 0) + (if south i then D.boundary 30 else 0) := by
    by_cases hn : north i
    · have hs : ¬ south i := by unfold north at hn; unfold south; omega
      rw [poles D i (.inl hn),if_pos hn,if_pos hn,if_neg hs,add_zero]
    by_cases hs : south i
    · rw [poles D i (.inr hs),if_neg hn,if_neg hn,if_pos hs,zero_add]
    rw [single i hn hs,if_neg hn,if_neg hs,zero_add]
  have en : (Finset.univ.filter north).card = 5 := by decide +kernel
  have es : (Finset.univ.filter south).card = 5 := by decide +kernel
  have he := balance D hp h
  rw [Finset.sum_congr rfl (fun i _ => e i)] at he
  simp only [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,en,es,nsmul_eq_mul,
    Nat.cast_ofNat,← mul_add] at he
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans
    ((mul_eq_zero.mp he).resolve_left (five_ne_zero hp)))

/-- The nonzero displacement at one pole fixes the scale. Both its
opposite and the global change of coordinates are consequences. -/
theorem uniqueness (hp : 5 < p) (h : D.Laws) (pole : D.boundary 0 ≠ 0)
    (single : ∀ i, ¬ north i → ¬ south i → D.boundary i = 0) :
    Nonempty (OverFlags p D) := by
  refine isomorphic D h _ (div_ne_zero pole (five_ne_zero hp)) ?_
  intro i
  unfold poleStep
  by_cases hn : north i
  · rw [poles D i (.inl hn),if_pos hn,if_pos (show i.val < 5 from hn),
      Int.cast_ofNat,div_mul_cancel₀ _ (five_ne_zero hp)]
  rw [if_neg (show ¬ i.val < 5 from hn)]
  by_cases hs : south i
  · rw [poles D i (.inr hs),if_neg hn,opposite D hp h single,
      if_pos (show 30 ≤ i.val ∧ i.val < 35 from hs),Int.cast_neg,Int.cast_ofNat,
      mul_neg,div_mul_cancel₀ _ (five_ne_zero hp)]
  rw [single i hn hs,if_neg (show ¬ (30 ≤ i.val ∧ i.val < 35) from hs),Int.cast_zero,mul_zero]

end
end FourteenCovers.Cyclic
