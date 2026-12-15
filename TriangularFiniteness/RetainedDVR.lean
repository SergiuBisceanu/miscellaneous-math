import TriangularFiniteness.RetainedCoefficients
import TriangularFiniteness.DVRTheorem

/-! Ordinary (determinant-one) reductions and their principal kernels.
    The same argument applies to every positive length and arbitrary
    ramification, including in residue characteristic two. -/
namespace TriangularFiniteness.Reduction
noncomputable section
open scoped Classical
open Local ProductAction ProductAction.DVR IsDiscreteValuationRing IsLocalRing

namespace Parameter
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

abbrev Residue (R : Type) [CommRing R] [IsLocalRing R] := R ⧸ maximalIdeal R

local instance residueField : Field (Residue R) := Ideal.Quotient.field _

def reduction {e : ℕ} (h : 0 < e) : RingAt R e →+* Residue R :=
  Ideal.Quotient.factor (Ideal.pow_le_self h.ne')

def ofDVR {e : ℕ} (h : 0 < e) : Parameter (RingAt R e) (Residue R) := by
  let ϖ := (exists_irreducible R).choose
  have hirr : Irreducible ϖ := (exists_irreducible R).choose_spec
  let π := DVR.mk e ϖ
  have hr (a : R) : reduction h (DVR.mk e a) = 0 ↔ ϖ ∣ a := by
    change Ideal.Quotient.mk (maximalIdeal R) a = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,hirr.maximalIdeal_eq,Ideal.mem_span_singleton]
  refine {
    e := e
    positive := h
    π := π
    res := reduction h
    vanish := ?_
    ker := ?_
    cancel := ?_ }
  · rw [show π = DVR.mk e ϖ from rfl,← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hirr.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  · intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨fun ha => map_dvd (DVR.mk e) ((hr a).mp ha),?_⟩
    rintro ⟨b,hb⟩
    have hz : reduction h π = 0 := (hr ϖ).mpr dvd_rfl
    rw [hb,map_mul,hz,zero_mul]
  · intro n hn x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    change (DVR.mk e ϖ)^n * DVR.mk e a = 0 → _
    rw [← map_pow,← map_mul]
    intro hx
    apply (hr a).mpr
    have hm : ϖ^n*a ∈ maximalIdeal R ^ (n+1) :=
      Ideal.pow_le_pow_right hn (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    rw [hirr.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton,pow_succ] at hm
    exact (mul_dvd_mul_iff_left (pow_ne_zero n hirr.ne_zero)).mp hm

end Parameter

namespace Parameter
variable {R K : Type} [CommRing R] [Field K] (P : Parameter R K)

theorem coeff_one {n : ℕ} (hpos : 0 < n) (hn : n < P.e) : P.coeff n 1 = 0 := by
  have he := P.coeff_mul hpos hn (P.principal n).one_mem (P.principal n).one_mem
  rw [one_mul] at he
  exact (add_right_inj (a := P.coeff n 1)).mp (he.symm.trans (add_zero _).symm)

theorem square_deeper (two : (2 : K) = 0) {n : ℕ} (hpos : 0 < n) (hn : n < P.e)
    {x : SL R} (hx : x ∈ P.principal n) : x^2 ∈ P.principal (n+1) := by
  have h (u : K) : u+u = 0 := by rw [← two_mul,two,zero_mul]
  rw [sq]
  apply P.deeper hpos hn ((P.principal n).mul_mem hx hx)
  rw [P.coeff_mul hpos hn hx hx]
  exact Prod.ext (h _) (Prod.ext (h _) (h _))

/-- Over an odd residue field the principal group has no involution. -/
theorem square_one (odd : (2 : K) ≠ 0) {x : SL R} (hx : x ∈ P.principal 1)
    (hs : x^2 = 1) : x = 1 := by
  have h (u : K) (hu : u+u = 0) : u = 0 :=
    (mul_eq_zero.mp (by rw [two_mul,hu] : 2*u = 0)).resolve_left odd
  suffices ∀ n, 1 ≤ n → n ≤ P.e → x ∈ P.principal n from P.last x (this _ P.positive le_rfl)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ => hx
  | succ n hn ih =>
    intro he
    have hm := ih (by omega)
    apply P.deeper hn he hm
    have hh := P.coeff_mul hn he hm hm
    rw [← sq,hs,P.coeff_one hn he] at hh
    have hz := hh.symm
    rw [Prod.mk.injEq,Prod.mk.injEq] at hz
    exact Prod.ext (h _ hz.1) (Prod.ext (h _ hz.2.1) (h _ hz.2.2))

end Parameter
end
end TriangularFiniteness.Reduction
