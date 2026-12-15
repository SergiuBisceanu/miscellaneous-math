import TriangularFiniteness.MatrixQuotient
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Residue rings from the truncated valuation. The ball bound already
    used in §4 and an element at depth one suffice to recover the size
    of the residue field. -/
namespace TriangularFiniteness.Local.Depth
noncomputable section
open scoped Classical
open Finset

variable {R : Type} [CommRing R] (V : Depth R)

def level (d : ℕ) : Ideal R where
  carrier := {x | min d V.e ≤ V.v x}
  zero_mem' := by change _ ≤ V.v 0; rw [V.zero]; exact min_le_right _ _
  add_mem' := by
    intro x y hx hy
    change min d V.e ≤ V.v x at hx
    change min d V.e ≤ V.v y at hy
    change min d V.e ≤ V.v (x+y)
    have h := V.sub x (0-y)
    rw [zero_sub,sub_neg_eq_add] at h
    have h' := V.sub 0 y
    rw [V.zero,zero_sub] at h'
    omega
  smul_mem' := by
    intro a x hx
    change min d V.e ≤ V.v x at hx
    change min d V.e ≤ V.v (a*x)
    rw [V.mul]; omega

variable [Fintype R] [Nontrivial R]

omit [Fintype R] in
theorem length_pos : 0 < V.e := by
  by_contra hn
  exact one_ne_zero (V.end_depth 1 (by omega))

omit [Fintype R] in
theorem mem_first (x : R) : x ∈ V.level 1 ↔ 1 ≤ V.v x := by
  change min 1 V.e ≤ V.v x ↔ _
  rw [min_eq_left V.length_pos]

instance maximal_first : (V.level 1).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  constructor
  · rw [V.mem_first,(V.isUnit_iff_zero _).mp isUnit_one]; omega
  intro I x _ hx hi
  rw [V.mem_first] at hx
  obtain ⟨y,hy⟩ := ((V.isUnit_iff_zero x).mpr (by omega)).exists_right_inv
  rw [← hy,mul_comm]
  exact I.mul_mem_left y hi

/-- A uniformizer maps to zero at length one. -/
def Uniform : Prop := ∃ π, V.v π = 1

theorem top_element (h : V.Uniform) : ∃ t, V.v t + 1 = V.e := by
  obtain ⟨π,hπ⟩ := h
  have hp (n : ℕ) (hn : n < V.e) : V.v (π^n) = n := by
    induction n with
    | zero => rw [pow_zero,(V.isUnit_iff_zero _).mp isUnit_one]
    | succ n ih =>
      rw [pow_succ,V.mul,ih (by omega),hπ]
      omega
  have := V.length_pos
  exact ⟨π^(V.e-1),by rw [hp _ (by omega)]; omega⟩

private theorem residue_le (h : V.Uniform) : Nat.card (R ⧸ V.level 1) ≤ V.q := by
  obtain ⟨t,ht⟩ := V.top_element h
  let S := univ.filter (fun x => V.e-1 ≤ V.v (x-0))
  have hs : S.card ≤ V.q := by
    have he : V.e - (V.e-1) = 1 := by omega
    simpa [he] using V.ball 0 (V.e-1) S (fun x hx => (mem_filter.mp hx).2)
  let f := Ideal.Quotient.mk (V.level 1)
  have ho : Function.Surjective f := Ideal.Quotient.mk_surjective
  let x := Function.surjInv ho
  have hx : Function.RightInverse x f := Function.rightInverse_surjInv ho
  let g (a : R ⧸ V.level 1) : S := ⟨t*x a,by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [sub_zero,V.mul]; omega⟩
  have hi : Function.Injective g := by
    intro a b hab
    have he : t*x a = t*x b := congrArg Subtype.val hab
    have hz : t*(x a - x b) = 0 := by rw [mul_sub,he,sub_self]
    have hn : 1 ≤ V.v (x a - x b) := by
      have hh := congrArg V.v hz
      rw [V.mul,V.zero] at hh
      omega
    exact (hx a).symm.trans ((Ideal.Quotient.eq.mpr ((V.mem_first _).mpr hn)).trans (hx b))
  exact (Nat.card_le_card_of_injective g hi).trans (by simpa using hs)

theorem residue_size (size : Fintype.card R = V.q ^ V.e) (h : V.Uniform) :
    Nat.card (R ⧸ V.level 1) = V.q := by
  refine Nat.le_antisymm (V.residue_le h) ?_
  have hi : Nat.card (V.level 1) ≤ V.q ^ (V.e - 1) := by
    let S := univ.filter fun x => x ∈ V.level 1
    have hs := V.ball 0 1 S (fun x hx => by
      rw [sub_zero]; exact (V.mem_first _).mp (mem_filter.mp hx).2)
    let g (x : V.level 1) : S := ⟨x,mem_filter.mpr ⟨mem_univ _,x.property⟩⟩
    have hg : Function.Injective g := fun _ _ he => Subtype.ext (congrArg (fun z : S => z.val) he)
    exact (Nat.card_le_card_of_injective g hg).trans (by simpa using hs)
  have hp : 0 < V.q := lt_of_lt_of_le (by decide : 0 < 2) V.hq
  apply Nat.le_of_mul_le_mul_left _ (show 0 < V.q ^ (V.e-1) by positivity)
  calc
    _ = Nat.card R := by
      rw [← pow_succ,Nat.sub_add_cancel V.length_pos,Nat.card_eq_fintype_card,size]
    _ = _ := Submodule.card_eq_card_quotient_mul_card (V.level 1)
    _ ≤ _ := Nat.mul_le_mul_right _ hi

/-- A single field can serve every place of the same residue size. -/
theorem onto_field (size : Fintype.card R = V.q ^ V.e) (h : V.Uniform)
    (K : Type) [Field K] [Fintype K] (hk : Fintype.card K = V.q) :
    ∃ f : R →+* K, Function.Surjective f := by
  letI := Ideal.Quotient.field (V.level 1)
  letI : Fintype (R ⧸ V.level 1) := Fintype.ofFinite _
  let e : (R ⧸ V.level 1) ≃+* K :=
    FiniteField.ringEquivOfCardEq (by rw [hk,← Nat.card_eq_fintype_card,V.residue_size size h])
  exact ⟨e.toRingHom.comp (Ideal.Quotient.mk _),e.surjective.comp Ideal.Quotient.mk_surjective⟩

end
end TriangularFiniteness.Local.Depth
