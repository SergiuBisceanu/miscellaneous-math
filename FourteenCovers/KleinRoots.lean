import FourteenCovers.KleinMap
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The power map on actual geometric fibres. -/
namespace FourteenCovers.Klein
open Polynomial
noncomputable section

variable {K : Type*} [Field K] {p : ℕ} {t : K}

abbrev Roots (m : ℕ) (t : K) := ↥((fibre m t).rootSet K)

theorem criterion {m : ℕ} (hm : 0 < m) (z : K) :
    z ∈ (fibre m t).rootSet K ↔ aeval (z^(5*m)) (F t) = 0 := by
  have hn : fibre m t ≠ 0 := by
    intro he
    have e : aeval (0 : K) (fibre m t) = 0 := by rw [he,map_zero]
    rw [substitution,expand_aeval,zero_pow (by omega : 5*m ≠ 0)] at e
    simp [F,D,H] at e
  rw [mem_rootSet_of_ne hn,substitution,expand_aeval]

theorem nonzero {m : ℕ} (hm : 0 < m) (x : Roots m t) : x.val ≠ 0 := by
  intro h
  have e := (criterion hm _).mp x.property
  rw [h,zero_pow (by omega : 5*m ≠ 0)] at e
  simp [F,D,H] at e

theorem regular_count [CharZero K] [IsAlgClosed K] (h : t ≠ 0) (h' : t ≠ 1) :
    Fintype.card (Roots 1 t) = 60 := by
  obtain ⟨g,e,_,hg⟩ := finite_regular (by decide : 0 < 1) t h h'
  simp only [pow_one] at e
  unfold Roots
  rw [e,hg]

variable [NeZero p]

theorem projects (z : K) :
    z^p ∈ (fibre 1 t).rootSet K ↔ z ∈ (fibre p t).rootSet K := by
  rw [criterion (by decide),criterion (NeZero.pos _),← pow_mul,mul_one,mul_comm p]

def power (x : Roots p t) : Roots 1 t := ⟨x.val^p,(projects _).mpr x.property⟩

theorem power_onto [IsAlgClosed K] :
    Function.Surjective (power (p := p) (t := t)) := by
  intro y
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq y.val (NeZero.pos p)
  exact ⟨⟨z,(projects z).mp (by rw [hz]; exact y.property)⟩,Subtype.ext hz⟩

variable {ζ : K} (h : IsPrimitiveRoot ζ p)

def action : AddAction (ZMod p) (Roots p t) where
  vadd u x := ⟨ζ^u.val*x.val,(projects _).mp (by
    rw [mul_pow,← pow_mul,mul_comm _ p,pow_mul,h.pow_eq_one,one_pow,one_mul]
    exact (projects _).mpr x.property)⟩
  zero_vadd x := Subtype.ext (by change ζ^(0 : ZMod p).val*x.val = x.val; simp)
  add_vadd a b x := Subtype.ext (by
    change ζ^(a+b).val*x.val = ζ^a.val*(ζ^b.val*x.val)
    have he := congrArg (fun j : ℕ => ζ^j) (Nat.mod_add_div (a.val+b.val) p)
    simp only [pow_add,pow_mul,h.pow_eq_one,one_pow,mul_one] at he
    rw [ZMod.val_add,he,mul_assoc])

include h in
theorem deck (u : ZMod p) (x : Roots p t) :
    letI := action (t := t) h
    power (u +ᵥ x) = power x := by
  apply Subtype.ext
  change (ζ^u.val*x.val)^p = x.val^p
  rw [mul_pow,← pow_mul,mul_comm _ p,pow_mul,h.pow_eq_one,one_pow,one_mul]

include h in
theorem torsor (x y : Roots p t) (e : power x = power y) :
    letI := action (t := t) h
    ∃! u : ZMod p, u +ᵥ x = y := by
  letI := action (t := t) h
  have hn := nonzero (NeZero.pos p) x
  have he : x.val^p = y.val^p := congrArg Subtype.val e
  have ht : (y.val/x.val)^p = 1 := by rw [div_pow,← he,div_self (pow_ne_zero _ hn)]
  obtain ⟨k,hk,hz⟩ := h.eq_pow_of_pow_eq_one ht
  have hv : ζ^(k : ZMod p).val*x.val = y.val := by rw [ZMod.val_natCast_of_lt hk,hz,div_mul_cancel₀ _ hn]
  refine ⟨k,Subtype.ext hv,?_⟩
  intro u hu
  have he' : ζ^u.val*x.val = y.val := congrArg Subtype.val hu
  exact ZMod.val_injective p (h.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    (mul_right_cancel₀ hn (he'.trans hv.symm)))

def rotate {ω : K} (hω : IsPrimitiveRoot ω 5) (x : Roots 1 t) : Roots 1 t :=
  ⟨ω*x.val,by
    rw [criterion (by decide),mul_one,mul_pow,hω.pow_eq_one,one_mul]
    simpa only [mul_one] using (criterion (by decide : 0 < 1) _).mp x.property⟩

theorem free {ω : K} (hω : IsPrimitiveRoot ω 5) (x : Roots 1 t) : rotate hω x ≠ x := by
  intro e
  have he : ω*x.val = x.val := congrArg Subtype.val e
  exact hω.ne_one (by decide) (mul_right_cancel₀ (nonzero (by decide) x)
    (he.trans (one_mul _).symm))

end
end FourteenCovers.Klein
