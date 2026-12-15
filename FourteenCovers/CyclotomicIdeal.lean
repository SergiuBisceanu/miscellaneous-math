import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! The radical of the rational prime and its square in the integral
    cyclotomic algebra of order 10p. The ideal m collects all the primes
    above p. There is no assumption that the tenth cyclotomic polynomial
    remains irreducible modulo p. -/
namespace FourteenCovers.CyclotomicSquare
noncomputable section
open Polynomial Finset

abbrev Ring (p : ℕ) := AdjoinRoot (cyclotomic (10*p) ℤ)

def z (p : ℕ) : Ring p := AdjoinRoot.root _

def prime (p : ℕ) : Ideal (Ring p) := Ideal.span {(p : Ring p)}

def m (p : ℕ) : Ideal (Ring p) :=
  Ideal.span {(p : Ring p), aeval (z p) (cyclotomic 10 ℤ)}

variable {p : ℕ} [Fact p.Prime]

theorem not_dvd_ten (hp : 5 < p) : ¬ p ∣ 10 := by
  intro hd
  rcases (Fact.out : p.Prime).dvd_mul.mp (show p ∣ 2*5 from hd) with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have := Nat.le_of_dvd (by decide : 0 < 5) h; omega

theorem primitive : IsPrimitiveRoot (z p) (10*p) := by
  have h : 0 < 10*p := Nat.mul_pos (by decide) (Fact.out : p.Prime).pos
  have hd : (cyclotomic (10*p) ℤ).degree ≠ 0 := by
    rw [degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr h).ne'
  letI : IsDomain (Ring p) := AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible h).prime
  letI : CharZero (Ring p) := by
    constructor
    intro i j he
    apply Nat.cast_injective (R := ℤ)
    apply AdjoinRoot.of.injective_of_degree_ne_zero hd
    simpa only [_root_.map_natCast] using he
  apply (isRoot_cyclotomic_iff_charZero h).mp
  have hr := AdjoinRoot.isRoot_root (cyclotomic (10*p) ℤ)
  rw [map_cyclotomic] at hr
  exact hr

omit [Fact p.Prime] in
theorem tenth_sub_one : z p ^ 10 - 1 ∈ m p := by
  obtain ⟨f,hf⟩ := cyclotomic.dvd_X_pow_sub_one 10 ℤ
  have he := congrArg (aeval (z p)) hf
  rw [_root_.map_sub,_root_.map_pow,aeval_X,_root_.map_one,_root_.map_mul,mul_comm (aeval (z p) (cyclotomic 10 ℤ))] at he
  rw [he]
  exact (m p).mul_mem_left _ (Ideal.subset_span (by simp))

private theorem odd_sum {S : Type} [CommRing S] (hp : 5 < p)
    (d : S) (hd : d*d = 0) (hpd : (p : S)*d = 0) :
    ∑ i ∈ range p, (1+d)^i = (p : S) := by
  have ht (i : ℕ) : (1+d)^i = 1 + (i : S)*d := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,ih,Nat.cast_succ]
      calc
        _ = 1 + ((i : S)+1)*d + (i : S)*(d*d) := by ring
        _ = _ := by rw [hd,mul_zero,add_zero]
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have he : ∑ i ∈ range p, i = p*k := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [sum_range_id_mul_two,show p-1 = k*2 by omega,mul_assoc]
  simp_rw [ht]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
    ← sum_mul,← Nat.cast_sum,he,Nat.cast_mul,mul_comm (p : S),mul_assoc,hpd,mul_zero,add_zero]

/-- In the square quotient, d = ζ¹⁰ − 1 has d² = pd = 0. Its geometric
    sum at 1+d is both p and zero. -/
theorem p_mem (hp : 5 < p) : (p : Ring p) ∈ (m p)^2 := by
  letI : IsDomain (Ring p) :=
    AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible (by omega : 0 < 10*p)).prime
  have hr : IsPrimitiveRoot (z p ^ 10) p := by
    have h := (primitive (p := p)).pow_of_dvd (by decide : 10 ≠ 0) (dvd_mul_right _ _)
    rw [Nat.mul_div_cancel_left p (by decide : 0 < 10)] at h
    exact h
  let f := Ideal.Quotient.mk ((m p)^2)
  let d := f (z p ^ 10 - 1)
  have kill (a b : Ring p) (ha : a ∈ m p) (hb : b ∈ m p) : f a * f b = 0 := by
    rw [← _root_.map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [sq]; exact Ideal.mul_mem_mul ha hb)
  have hd : d*d = 0 := kill _ _ tenth_sub_one tenth_sub_one
  have hp' : (p : Ring p) ∈ m p := Ideal.subset_span (by simp)
  have hpd : (p : Ring p ⧸ (m p)^2)*d = 0 := by
    rw [← _root_.map_natCast f p]
    exact kill _ _ hp' tenth_sub_one
  have h : f (z p ^ 10) = 1 + d := by
    unfold d
    rw [_root_.map_sub,_root_.map_one,add_sub_cancel]
  have hs := congrArg f (hr.geom_sum_eq_zero (by omega))
  rw [_root_.map_sum,_root_.map_zero] at hs
  simp_rw [_root_.map_pow f (z p ^ 10),h] at hs
  rw [odd_sum hp d hd hpd] at hs
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [_root_.map_natCast]
  exact hs

/-- Divisibility after reduction lifts to a congruence with an integral
    polynomial quotient. -/
private theorem lift_dvd {f g : ℤ[X]}
    (h : f.map (Int.castRingHom (ZMod p)) ∣ g.map (Int.castRingHom (ZMod p))) :
    ∃ t, (p : ℤ[X]) ∣ g - f*t := by
  let ρ := Int.castRingHom (ZMod p)
  obtain ⟨b,hb⟩ := h
  obtain ⟨t,rfl⟩ := Polynomial.map_surjective ρ ZMod.intCast_surjective b
  have he : (g-f*t).map ρ = 0 := by
    rw [Polynomial.map_sub,Polynomial.map_mul]
    exact sub_eq_zero.mpr hb
  refine ⟨t,?_⟩
  rw [← C_eq_natCast,C_dvd_iff_dvd_coeff]
  intro i
  have hc := congrArg (fun q => coeff q i) he
  dsimp only at hc
  rw [coeff_map,coeff_zero] at hc
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc

/-- This describes reduction modulo p in the full cyclotomic algebra,
    before taking its radical. -/
theorem mem_prime_iff (hp : 5 < p) (g : ℤ[X]) :
    AdjoinRoot.mk (cyclotomic (10*p) ℤ) g ∈ prime p ↔
      cyclotomic 10 (ZMod p) ^ (p-1) ∣ g.map (Int.castRingHom (ZMod p)) := by
  let ρ := Int.castRingHom (ZMod p)
  let F := cyclotomic (10*p) ℤ
  let π := AdjoinRoot.mk F
  have he : F.map ρ = cyclotomic 10 (ZMod p) ^ (p-1) := by
    rw [show F = cyclotomic (10*p) ℤ from rfl,map_cyclotomic,
      cyclotomic_mul_prime_eq_pow_of_not_dvd _ (not_dvd_ten hp)]
  rw [← he,prime,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨t,rfl⟩ := AdjoinRoot.mk_surjective x
    have hh : π g = π ((p : ℤ[X])*t) := by
      rw [_root_.map_mul,_root_.map_natCast]
      exact hx
    have hd := Polynomial.map_dvd ρ (AdjoinRoot.mk_eq_mk.mp hh)
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_natCast,
      ← C_eq_natCast,ZMod.natCast_self,C_0,zero_mul,sub_zero] at hd
    exact hd
  intro hd
  obtain ⟨t,ht⟩ := lift_dvd hd
  have hh := _root_.map_dvd π ht
  rw [_root_.map_natCast,_root_.map_sub,_root_.map_mul,
    show π F = 0 from AdjoinRoot.mk_self,zero_mul,sub_zero] at hh
  exact hh

theorem tenth_squarefree (hp : 5 < p) : Squarefree (cyclotomic 10 (ZMod p)) := by
  have h := separable_X_pow_sub_C' p 10 (1 : ZMod p) (not_dvd_ten hp) one_ne_zero
  rw [C_1] at h
  exact (h.of_dvd (cyclotomic.dvd_X_pow_sub_one _ _)).squarefree

theorem mem_radical_iff (hp : 5 < p) (g : ℤ[X]) :
    AdjoinRoot.mk (cyclotomic (10*p) ℤ) g ∈ (prime p).radical ↔
      cyclotomic 10 (ZMod p) ∣ g.map (Int.castRingHom (ZMod p)) := by
  rw [Ideal.mem_radical_iff]
  constructor
  · rintro ⟨n,hn⟩
    rw [← _root_.map_pow,mem_prime_iff hp,Polynomial.map_pow] at hn
    exact (tenth_squarefree hp).isRadical n _
      ((dvd_pow_self _ (by omega : p-1 ≠ 0)).trans hn)
  intro h
  exact ⟨p-1,by rw [← _root_.map_pow,mem_prime_iff hp,Polynomial.map_pow]; exact pow_dvd_pow_of_dvd h _⟩

/-- The reduction of Φ₁₀ₚ is Φ₁₀ to the power p−1, while Φ₁₀ itself
    is separable. Taking the radical therefore removes the exponent. -/
theorem radical (hp : 5 < p) : (prime p).radical = m p := by
  let F := cyclotomic (10*p) ℤ
  let π := AdjoinRoot.mk F
  have he : aeval (z p) (cyclotomic 10 ℤ) = π (cyclotomic 10 ℤ) := AdjoinRoot.aeval_eq _
  apply le_antisymm
  · intro x hx
    obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective x
    rw [mem_radical_iff hp] at hx
    rw [← map_cyclotomic 10 (Int.castRingHom (ZMod p))] at hx
    obtain ⟨t,u,hu⟩ := lift_dvd hx
    have hh := congrArg π (sub_eq_iff_eq_add.mp hu)
    rw [_root_.map_add,_root_.map_mul,_root_.map_natCast,_root_.map_mul] at hh
    rw [m,he]
    apply Ideal.mem_span_pair.mpr
    exact ⟨π u,π t,by rw [mul_comm (π u),mul_comm (π t)]; exact hh.symm⟩
  apply Ideal.span_le.mpr
  rw [Set.pair_subset_iff]
  refine ⟨Ideal.le_radical (Ideal.subset_span (by simp)),?_⟩
  rw [he]
  exact (mem_radical_iff hp _).mpr (by rw [map_cyclotomic])

/-- The extra generator p in the square follows from the geometric sum. -/
theorem square_eq (hp : 5 < p) :
    (m p)^2 = Ideal.span {(p : Ring p), (aeval (z p) (cyclotomic 10 ℤ))^2} := by
  let v := aeval (z p) (cyclotomic 10 ℤ)
  apply le_antisymm
  · rw [sq,Ideal.mul_le]
    intro x hx y hy
    obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hx
    obtain ⟨c,d,rfl⟩ := Ideal.mem_span_pair.mp hy
    apply Ideal.mem_span_pair.mpr
    exact ⟨a*c*p + (a*d+b*c)*v,b*d,by unfold v; ring⟩
  apply Ideal.span_le.mpr
  rw [Set.pair_subset_iff]
  refine ⟨p_mem hp,?_⟩
  have h : v ∈ m p := Ideal.subset_span (by simp [v])
  rw [sq,sq]
  exact Ideal.mul_mem_mul h h

/-- Polynomial membership test for the square, requiring only reduction
    of the coefficients modulo p. -/
theorem mem_square_iff (hp : 5 < p) (g : ℤ[X]) :
    AdjoinRoot.mk (cyclotomic (10*p) ℤ) g ∈ (m p)^2 ↔
      cyclotomic 10 (ZMod p)^2 ∣ g.map (Int.castRingHom (ZMod p)) := by
  let π := AdjoinRoot.mk (cyclotomic (10*p) ℤ)
  let f := cyclotomic 10 ℤ
  have he : aeval (z p) f = π f := AdjoinRoot.aeval_eq _
  rw [square_eq hp,he,Ideal.mem_span_pair]
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨t,rfl⟩ := AdjoinRoot.mk_surjective y
    have hh : π (g - t*f^2) ∈ prime p := by
      rw [_root_.map_sub,_root_.map_mul,_root_.map_pow,← h,add_sub_cancel_right]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
    rw [mem_prime_iff hp,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
      show f = cyclotomic 10 ℤ from rfl,map_cyclotomic] at hh
    exact (dvd_sub_left (dvd_mul_left _ _)).mp
      ((pow_dvd_pow _ (by omega : 2 ≤ p-1)).trans hh)
  intro h
  rw [← map_cyclotomic 10 (Int.castRingHom (ZMod p)),← Polynomial.map_pow] at h
  obtain ⟨t,u,hu⟩ := lift_dvd h
  have hh := congrArg π (sub_eq_iff_eq_add.mp hu)
  rw [_root_.map_add,_root_.map_mul,_root_.map_natCast,_root_.map_mul,_root_.map_pow] at hh
  exact ⟨π u,π t,by rw [mul_comm (π u),mul_comm (π t)]; exact hh.symm⟩

end
end FourteenCovers.CyclotomicSquare
