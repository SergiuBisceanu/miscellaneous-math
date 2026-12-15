import FourteenCovers.RealCongruence

/-!
## A family over the real trace order

The level is the square of the radical of (p). The order tests use the
same two integral matrices for the composite level and all residue primes.
No assumption on the splitting of the rational prime is required.
-/
namespace FourteenCovers.CyclotomicSquare
open FlagTable Voltage AxisMatrices
noncomputable section
open scoped Classical

def level (p : ℕ) := (realPrime p).radical ^ 2

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem nonzero_level (hp : 5 < p) : level p ≠ ⊥ := by
  have hd : (Polynomial.cyclotomic (10*p) ℤ).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < 10*p)).ne'
  have h : (p : RealOrder p)^2 ∈ level p :=
    Ideal.pow_mem_pow (Ideal.le_radical (Ideal.subset_span (by simp))) 2
  intro e
  rw [e,Ideal.mem_bot] at h
  have he := congrArg (realOrder p).val h
  rw [map_pow,map_natCast,map_zero] at he
  have h₀ : (p : ℤ)^2 = 0 := by
    apply AdjoinRoot.of.injective_of_degree_ne_zero hd
    simpa only [map_pow,map_natCast,map_zero] using he
  exact (pow_ne_zero 2 (by omega : (p : ℤ) ≠ 0)) h₀

theorem proper_radical (hp : 5 < p) : (realPrime p).radical ≠ ⊤ := by
  intro h
  have hs : (standard p).scalar ((realPrime p).radical^2) ((standard p).T^1) := by
    refine ⟨0,?_⟩
    have hu : (1 : RealOrder p) ∈ (realPrime p).radical^2 := by rw [h,Ideal.top_pow]; trivial
    simpa [Lifts.word] using (standard p).term 1 hu [false]
  have e := ((standard p).square_period hp 1).mp hs
  have := Nat.le_of_dvd (by decide : 0 < 1) e
  omega

theorem proper_level (hp : 5 < p) : level p ≠ ⊤ :=
  fun h => proper_radical hp (top_unique (h ▸ Ideal.pow_le_self (by decide : 2 ≠ 0)))

theorem exists_prime (hp : 5 < p) :
    ∃ J : Ideal (RealOrder p), J.IsPrime ∧ realPrime p ≤ J := by
  obtain ⟨J,hJ,h⟩ := Ideal.exists_le_maximal _ (proper_radical hp)
  exact ⟨J,hJ.isPrime,Ideal.le_radical.trans h⟩

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1200000 in
theorem discriminant (hp : 5 < p) :
    IsUnit (Ideal.Quotient.mk (level p) (realTrace p ^ 2 - 3)) := by
  let x := realTrace p
  let g := x^2-x-1
  have hg : g ∈ (realPrime p).radical := by
    have hu : IsUnit ((z p)^2) := (primitive.isUnit (by omega : 10*p ≠ 0)).pow 2
    have e : Polynomial.aeval (z p) (Polynomial.cyclotomic 10 ℤ) = (z p)^2*g.val :=
      tenth_eval _ _ (root_inverse p)
    rw [← radical_contraction,radical hp,← (m p).unit_mul_mem_iff_mem hu,← e]
    exact Ideal.subset_span (by simp)
  let q := Ideal.Quotient.mk (level p)
  let b := (-x-1)*(1+(x+2)*g)
  have he : (x^2-3)*b = 1 - (x+2)^2*g^2 := by unfold b g; ring
  have hz : q (g^2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hg 2)
  exact isUnit_of_mul_eq_one _ (q b) (by
    change q (x^2-3)*q b = 1
    rw [← map_mul,he,map_sub,map_one,map_mul,hz,mul_zero,sub_zero])

namespace Lifts
variable (L : Lifts p)

theorem power_test (hp : 5 < p) (w : Word) (n : ℕ) :
    L.scalar (level p) ((L.word w)^n) ↔ orderOf (perm p w) ∣ n := by
  have prod (u v : Word) : L.word (u ++ v) = L.word u * L.word v := by
    induction u with
    | nil => simp [word]
    | cons b u ih => simp only [List.cons_append,word,ih,mul_assoc]
  have rep (k : ℕ) : ∃ v, L.word v = L.word w ^ k ∧ perm p v = perm p w ^ k := by
    induction k with
    | zero => exact ⟨[],by simp [word,perm]⟩
    | succ k ih =>
      obtain ⟨v,hv,hv'⟩ := ih
      exact ⟨v ++ w,by rw [prod,hv,pow_succ],by rw [perm_append,hv',pow_succ]⟩
  obtain ⟨v,hv,hv'⟩ := rep n
  rw [← hv,orderOf_dvd_iff_pow_eq_one,← hv']
  exact (L.real_square hp v).2.symm

theorem periods (hp : 5 < p) (n : ℕ) :
    (L.scalar (level p) (L.R^n) ↔ 2 ∣ n) ∧
    (L.scalar (level p) ((L.R*L.T)^n) ↔ 3 ∣ n) ∧
    (L.scalar (level p) (L.T^n) ↔ 5*p ∣ n) := by
  have eq : orderOf (Voltage.R p * Voltage.T p) = 3 := by
    have h : Voltage.T p * Voltage.R p = (S p)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← mul_assoc]
      have hh := product_one p
      rw [mul_assoc] at hh
      rw [eq_inv_of_mul_eq_one_right hh,inv_mul_cancel]
    have e := SemiconjBy.orderOf_eq (Voltage.R p) (x := Voltage.T p * Voltage.R p) (y := Voltage.R p * Voltage.T p)
      (mul_assoc _ _ _).symm
    rw [← e,h,orderOf_inv,(orders hp).2.1]
  exact ⟨by simpa [word,perm,(orders hp).1] using L.power_test hp [true] n,
    by simpa [word,perm,eq] using L.power_test hp [true,false] n,L.square_period hp n⟩

end Lifts

set_option synthInstance.maxHeartbeats 150000 in
/-- The levels, signed and scalar relations, and the two different tests
on the third order in one statement. The permutation part records all
cycle lengths and the Euler characteristic. -/
structure WholeIdeal (p : ℕ) [Fact p.Prime] (L : Lifts p) : Prop where
  nonzero : level p ≠ ⊥
  proper : level p ≠ ⊤
  good : IsUnit (Ideal.Quotient.mk (level p) (realTrace p ^ 2 - 3))
  passport : Passport p
  cardinal : Fintype.card (monodromy p) = 60 * p^6
  relations : ∀ w, (perm p w = 1 ↔ L.signed (level p) (L.word w)) ∧
    (perm p w = 1 ↔ L.scalar (level p) (L.word w))
  periods : ∀ n, (L.scalar (level p) (L.R^n) ↔ 2 ∣ n) ∧
    (L.scalar (level p) ((L.R*L.T)^n) ↔ 3 ∣ n) ∧ (L.scalar (level p) (L.T^n) ↔ 5*p ∣ n)
  prime_exists : ∃ J : Ideal (RealOrder p), J.IsPrime ∧ realPrime p ≤ J
  residue : ∀ J : Ideal (RealOrder p), J.IsPrime → realPrime p ≤ J →
    ∀ n, L.scalar J (L.T^n) ↔ 5 ∣ n

theorem whole (hp : 5 < p) (L : Lifts p) : WholeIdeal p L where
  nonzero := nonzero_level hp
  proper := proper_level hp
  good := discriminant hp
  passport := Voltage.family hp
  cardinal := Voltage.monodromy_order hp
  relations := L.real_square hp
  periods := L.periods hp
  prime_exists := exists_prime hp
  residue _ _ h := L.residue_period hp _ h

/-- No generator, reduction, trace, or local hypotheses remain. -/
theorem unbounded (N : ℕ) : ∃ p : ℕ, ∃ h : Fact p.Prime,
    5 < p ∧ N < 60*p ∧ @WholeIdeal p h (@standard p h) := by
  obtain ⟨q,h,hq⟩ := Nat.exists_infinite_primes (N+6)
  haveI : Fact q.Prime := ⟨hq⟩
  exact ⟨q,inferInstance,by omega,by omega,whole (by omega) (standard q)⟩

end
end FourteenCovers.CyclotomicSquare
