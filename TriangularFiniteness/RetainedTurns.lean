import TriangularFiniteness.HalfTurns
import TriangularFiniteness.TestImage

/-! The two commuting projective involutions of §9. The calculation
    works in the given residue basis, without adjoining a square root of −1. -/
namespace TriangularFiniteness.Reduction
noncomputable section
open Local ProductAction ProductAction.MatrixTools ProductAction.TestImage

namespace Adjoint

variable {K : Type} [Field K]

def negId (R : Type) [CommRing R] : SL R :=
  ⟨⟨-1,0,0,-1⟩,by simp [Mat.det]⟩

theorem neg_sq (R : Type) [CommRing R] : negId R ^ 2 = 1 := by
  rw [sq]
  apply SL.inj
  change (negId R).val.mul (negId R).val = idm
  simp [Mat.mul,negId,SL.val,idm]

theorem scalar (A : SL K) :
    rep K A = 1 ↔ A.val.b = 0 ∧ A.val.c = 0 ∧ A.val.a = A.val.d :=
  Projective.trivial_iff (Linear.special A)

theorem trace_zero (A : SL K) (hn : rep K A ≠ 1) (hs : rep K A ^ 2 = 1) :
    tr A.val = 0 := by
  rw [ne_eq,scalar] at hn
  rw [sq,← map_mul,scalar] at hs
  push Not at hn
  exact tr_zero_of_involution A.val (by tauto) hs.1 hs.2.1 hs.2.2

theorem square_neg (A : SL K) (ht : tr A.val = 0) : A^2 = negId K := by
  have hd := A.det
  rw [sq]
  apply SL.inj
  change A.val.mul A.val = Mat.mk (-1) 0 0 (-1)
  simp only [Mat.mul,Mat.mk.injEq,Mat.det,tr] at *
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination A.val.a * ht - hd
  · linear_combination A.val.b * ht
  · linear_combination A.val.c * ht
  · linear_combination A.val.d * ht - hd

def conj (A : SL K) (X : Mat K) : Mat K :=
  (A.val.mul X).mul A.val.adj

def entries (X : Mat K) : Tangent K := (X.a,X.b,X.c)

def act (A : SL K) : Tangent K →+ Tangent K where
  toFun x := entries (conj A (traceless x))
  map_zero' := by simp [entries,conj,traceless,Mat.mul,Mat.adj]
  map_add' x y := by
    simp [entries,conj,traceless,Mat.mul,Mat.adj]
    exact ⟨by ring,by ring,by ring⟩

theorem conj_act (A : SL K) (x : Tangent K) :
    traceless (act A x) = conj A (traceless x) := by
  simp [act,entries,conj,traceless,Mat.mul,Mat.adj]
  ring

theorem left (A : SL K) : A.val.adj.mul A.val = idm := congrArg SL.val (inv_mul_cancel A)

theorem right (A : SL K) : A.val.mul A.val.adj = idm := congrArg SL.val (mul_inv_cancel A)

theorem mul (A B : SL K) (x : Tangent K) : act (A*B) x = act A (act B x) := by
  have hi : (A*B).val.adj = B.val.adj.mul A.val.adj := congrArg SL.val (mul_inv_rev A B)
  change entries (((A*B).val.mul (traceless x)).mul (A*B).val.adj) =
    entries ((A.val.mul (traceless (act B x))).mul A.val.adj)
  rw [hi,conj_act]
  change entries (((A.val.mul B.val).mul (traceless x)).mul _) = _
  simp only [conj,assoc]

theorem id (A : SL K) (h : rep K A = 1) (x : Tangent K) : act A x = x := by
  obtain ⟨hb,hc,ha⟩ := (scalar A).mp h
  have hm : A.val.mul (traceless x) = (traceless x).mul A.val := by
    simp [Mat.mul,hb,hc,ha,mul_comm]
  change entries ((A.val.mul (traceless x)).mul A.val.adj) = x
  rw [hm,assoc,right,id_right]
  rfl

theorem compatible (A B : SL K) (h : rep K A = rep K B) (x : Tangent K) :
    act A x = act B x := by
  have he : rep K (B⁻¹*A) = 1 := by rw [map_mul,map_inv,h,inv_mul_cancel]
  have hc := id _ he x
  rw [mul] at hc
  calc
    _ = act B (act B⁻¹ (act A x)) := by
      rw [← mul,mul_inv_cancel,id _ (map_one _)]
    _ = _ := by rw [hc]
private theorem proportional (odd : (2 : K) ≠ 0) (A : SL K) (ha : tr A.val = 0)
    (x : Tangent K) (hx : x ≠ 0) (h : act A x = x) :
    ∃ r : K, A.val = scale r (traceless x) := by
  have hc : A.val.mul (traceless x) = (traceless x).mul A.val := by
    have hh := conj_act A x
    rw [h] at hh
    calc
      _ = (conj A (traceless x)).mul A.val := by rw [conj,assoc _ A.val.adj,left,id_right]
      _ = _ := by rw [← hh]
  rcases x with ⟨u,v,w⟩
  generalize A.val = M at *
  obtain ⟨a,b,c,d⟩ := M
  simp only [Mat.mul,traceless,Mat.mk.injEq,tr] at hc ha
  have h₁ : a*v = b*u := by
    apply mul_left_cancel₀ odd
    linear_combination hc.2.1 + v*ha
  have h₂ : a*w = c*u := by
    apply mul_left_cancel₀ odd
    linear_combination -hc.2.2.1 + w*ha
  have h₃ : b*w = c*v := by linear_combination hc.1
  have hd : d = -a := by linear_combination ha
  subst d
  by_cases hu : u ≠ 0
  · refine ⟨a/u,?_⟩
    simp only [scale,traceless,Mat.mk.injEq,mul_neg,div_mul_cancel₀ _ hu,div_mul_eq_mul_div]
    exact ⟨trivial,(eq_div_iff hu).mpr h₁.symm,(eq_div_iff hu).mpr h₂.symm,trivial⟩
  by_cases hv : v ≠ 0
  · refine ⟨b/v,?_⟩
    simp only [scale,traceless,Mat.mk.injEq,mul_neg,div_mul_cancel₀ _ hv,div_mul_eq_mul_div]
    exact ⟨(eq_div_iff hv).mpr h₁,trivial,(eq_div_iff hv).mpr h₃.symm,
      congrArg Neg.neg ((eq_div_iff hv).mpr h₁)⟩
  have hw : w ≠ 0 := by
    intro he
    exact hx (Prod.ext (not_ne_iff.mp hu) (Prod.ext (not_ne_iff.mp hv) he))
  refine ⟨c/w,?_⟩
  simp only [scale,traceless,Mat.mk.injEq,mul_neg,div_mul_cancel₀ _ hw,div_mul_eq_mul_div]
  exact ⟨(eq_div_iff hw).mpr h₂,(eq_div_iff hw).mpr h₃,trivial,
    congrArg Neg.neg ((eq_div_iff hw).mpr h₂)⟩

/-- Two distinct projective involutions cannot both centralize the same
    nonzero traceless matrix, since that would make their lifts proportional. -/
theorem separate (odd : (2 : K) ≠ 0) (A B : SL K)
    (ha : tr A.val = 0) (hb : tr B.val = 0) (hne : rep K A ≠ rep K B)
    (x : Tangent K) (hx : act A x = x) (hy : act B x = x) : x = 0 := by
  by_contra hn
  obtain ⟨u,hu⟩ := proportional odd A ha x hn hx
  obtain ⟨v,hv⟩ := proportional odd B hb x hn hy
  apply hne
  rw [← mul_inv_eq_one,← map_inv,← map_mul,scalar]
  change ((A.val.mul B.val.adj).b = 0 ∧ (A.val.mul B.val.adj).c = 0 ∧
    (A.val.mul B.val.adj).a = (A.val.mul B.val.adj).d)
  rw [hu,hv]
  simp only [Mat.mul,Mat.adj,scale]
  exact ⟨by ring,by ring,by ring⟩

def turns (odd : (2 : K) ≠ 0) (A B : SL K)
    (ha : rep K A ≠ 1) (ha₂ : rep K A ^ 2 = 1)
    (hb : rep K B ≠ 1) (hb₂ : rep K B ^ 2 = 1)
    (hne : rep K A ≠ rep K B) (hc : rep K A * rep K B = rep K B * rep K A) :
    Turns (Tangent K) where
  a := act A
  b := act B
  aa x := by rw [← mul,id _ (by rw [← sq,map_pow,ha₂])]
  bb x := by rw [← mul,id _ (by rw [← sq,map_pow,hb₂])]
  ab x := by rw [← mul,← mul]; exact compatible _ _ (by rw [map_mul,map_mul,hc]) x
  separate := separate odd A B (trace_zero A ha ha₂) (trace_zero B hb hb₂) hne

end Adjoint
end
end TriangularFiniteness.Reduction

namespace TriangularFiniteness.Reduction.Adjoint
noncomputable section
open Local ProductAction ProductAction.TestImage
variable {K : Type} [Field K]

/-- At two an element commuting with a nonidentity projective involution
    has trace zero. In particular its own square is scalar. -/
theorem dyadic_commuting (two : (2 : K) = 0) (A B : SL K)
    (comm : A*B = B*A) (hne : rep K B ≠ 1) (hsq : rep K B ^ 2 = 1) : tr A.val = 0 := by
  have ht := trace_zero B hne hsq
  have hd : B.val.a = B.val.d := by
    unfold tr at ht
    linear_combination ht - B.val.d * two
  have he : A.val.mul B.val = B.val.mul A.val := congrArg SL.val comm
  simp only [Mat.mul,Mat.mk.injEq,hd] at he
  by_cases hb : B.val.b = 0
  · have hc : B.val.c ≠ 0 := fun h => hne ((scalar B).mpr ⟨hb,h,hd⟩)
    apply mul_left_cancel₀ hc
    rw [mul_zero]
    unfold tr
    linear_combination he.2.2.1 + (B.val.c*A.val.a)*two
  apply mul_left_cancel₀ hb
  rw [mul_zero]
  unfold tr
  linear_combination he.2.1 + (B.val.b*A.val.d)*two

theorem dyadic_order (two : (2 : K) = 0) (A : SL K) {n : ℕ} (hn : 2 ≤ n)
    (ho : orderOf (rep K A) = n) (even : Even n) : n = 2 := by
  obtain ⟨k,rfl⟩ := even
  have hne : rep K (A^k) ≠ 1 := by
    rw [map_pow]
    intro h
    have hh := Nat.le_of_dvd (by omega : 0 < k) (orderOf_dvd_iff_pow_eq_one.mpr h)
    omega
  have hs : rep K (A^k) ^ 2 = 1 := by
    rw [map_pow,sq,← pow_add,← ho,pow_orderOf_eq_one]
  have ht := dyadic_commuting two A (A^k) ((Commute.refl A).pow_right k).eq hne hs
  have hh : rep K A ^ 2 = 1 := by
    rw [← map_pow,square_neg A ht,scalar]
    exact ⟨rfl,rfl,rfl⟩
  have := Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_iff_pow_eq_one.mpr hh)
  omega

end
end TriangularFiniteness.Reduction.Adjoint
