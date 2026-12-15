import FourteenCovers.ArithmeticRing

/-! The residue of the real trace order is precisely the golden
quadratic algebra. A constant-term map from the square realizes the
two residue characters together. -/
namespace FourteenCovers.CyclotomicSquare.Arithmetic

open GoldenSquare Congruence
open scoped QuadraticAlgebra
noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000

variable {p : ℕ} [Fact p.Prime]

private theorem no_eigenvalue (hp : 5 < p) (a : RealOrder p) :
    (reduction hp a.val).im = 0 := by
  have h (x : Ring p) (hx : x ∈ realOrder p) : (reduction hp x).im = 0 := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl : x = z p + inverseRoot p := hx
      rw [trace_reduction hp]
      simp [GoldenSquare.x, e]
    | algebraMap r => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | mul x y _ _ hx hy => simp [hx, hy]
  exact h _ a.property

def residue (hp : 5 < p) : RealOrder p →+* B p where
  toFun a := (reduction hp a.val).re.re
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp
  map_mul' a b := by
    rw [Subalgebra.coe_mul, map_mul]
    simp [no_eigenvalue hp]

theorem residue_trace (hp : 5 < p) : residue hp (realTrace p) = root p := by
  change (reduction hp (z p + inverseRoot p)).re.re = root p
  rw [trace_reduction hp]
  simp [x,e]

theorem root_eq (p : ℕ) : (root p)^2 = root p + 1 := by
  rw [sq]
  ext <;> simp [root]

theorem residue_error (hp : 5 < p) : residue hp (error p) = 0 := by
  rw [error, map_sub, map_sub, map_pow, residue_trace, map_one, root_eq]
  ring

theorem residue_parameter (hp : 5 < p) : residue hp (parameter p) = 0 := by
  rw [factor, map_mul, residue_error, zero_mul]

theorem residue_expand (p : ℕ) (u : B p) :
    ∃ a b : ZMod p, u = algebraMap (ZMod p) (B p) a + root p * algebraMap (ZMod p) (B p) b := by
  refine ⟨u.re, u.im, ?_⟩
  ext <;> simp [root]

theorem residue_surjective (hp : 5 < p) : Function.Surjective (residue hp) := by
  intro u
  obtain ⟨a,b,e⟩ := residue_expand _ u
  refine ⟨a.val + realTrace p * b.val, ?_⟩
  have he (v : ZMod p) : (v.val : B p) = algebraMap (ZMod p) (B p) v := by
    simpa only [map_natCast] using congrArg (algebraMap (ZMod p) (B p)) (ZMod.natCast_zmod_val v)
  rw [map_add, map_mul, map_natCast, map_natCast, residue_trace, he, he, ← e]

omit [Fact p.Prime] in
private theorem real_ext {C : Type*} [CommRing C] (f g : RealOrder p →+* C)
    (h : f (realTrace p) = g (realTrace p)) (u : RealOrder p) : f u = g u := by
  have eq (x : Ring p) (hx : x ∈ realOrder p) : f ⟨x,hx⟩ = g ⟨x,hx⟩ := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl : x = z p + inverseRoot p := hx
      exact h
    | algebraMap r =>
      change f (r : RealOrder p) = g (r : RealOrder p)
      rw [map_intCast, map_intCast]
    | add x y hx hy ex ey =>
      change f (⟨x,hx⟩ + ⟨y,hy⟩) = g (⟨x,hx⟩ + ⟨y,hy⟩)
      rw [map_add, map_add, ex, ey]
    | mul x y hx hy ex ey =>
      change f (⟨x,hx⟩ * ⟨y,hy⟩) = g (⟨x,hx⟩ * ⟨y,hy⟩)
      rw [map_mul, map_mul, ex, ey]
  exact eq _ u.property

variable {C : Type*} [CommRing C]

def goldenEval (j : ZMod p →+* C) (X : C) (h : X^2 = X+1) : B p →+* C where
  toFun a := j a.re + X * j a.im
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp; ring
  map_mul' a b := by
    simp
    linear_combination -(j a.im * j b.im) * h

theorem residue_factor (hp : 5 < p) (f : RealOrder p →+* C)
    (hp0 : f (p : RealOrder p) = 0) (hg : f (error p) = 0) :
    ∃ g : B p →+* C, ∀ a, g (residue hp a) = f a := by
  rw [map_natCast] at hp0
  let j := ZMod.castHom (ringChar.dvd hp0) C
  have hx : (f (realTrace p))^2 = f (realTrace p) + 1 := by
    rw [error, map_sub, map_sub, map_pow, map_one] at hg
    linear_combination hg
  let g := goldenEval j (f (realTrace p)) hx
  refine ⟨g, real_ext (g.comp (residue hp)) f ?_⟩
  rw [RingHom.comp_apply, residue_trace]
  simp [g,goldenEval,root]

theorem residue_kernel (hp : 5 < p) (a : RealOrder p) :
    residue hp a = 0 ↔ parameter p ∣ a := by
  constructor
  · intro h
    let f := Ideal.Quotient.mk (Ideal.span {parameter p})
    obtain ⟨g, hg⟩ := residue_factor hp f
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (parameter_dvd_p hp)))
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (parameter_dvd_error hp)))
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (show f a = 0 by rw [← hg, h, map_zero]))
  · rintro ⟨b, rfl⟩
    rw [map_mul, residue_parameter, zero_mul]


section Quotients

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Make a filtration ring from a parameter and a concrete residue map. -/
def truncation [IsDomain R] (u : R) (hu : u ≠ 0) (f : R →+* S)
    (ker : ∀ a, f a = 0 ↔ u ∣ a) (odd : (2 : S) ≠ 0)
    (n : ℕ) (hn : 2 ≤ n) : RingData (R ⧸ Ideal.span {u^n}) S where
  π := Ideal.Quotient.mk _ u
  e := n
  length := hn
  red := Ideal.Quotient.lift _ f (fun a ha =>
    (ker a).mpr ((dvd_pow_self u (by omega : n ≠ 0)).trans (Ideal.mem_span_singleton.mp ha)))
  nil := by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  ker := by
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    constructor
    · rw [Ideal.Quotient.lift_mk, ker]
      rintro ⟨y, rfl⟩
      exact ⟨Ideal.Quotient.mk _ y, map_mul _ _ _⟩
    · rintro ⟨z, hz⟩
      rw [hz, map_mul, Ideal.Quotient.lift_mk, (ker u).mpr dvd_rfl, zero_mul]
  ann := by
    intro a ha
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at ha
    rw [Ideal.Quotient.lift_mk, ker]
    obtain ⟨y, hy⟩ := ha
    refine ⟨y, mul_left_cancel₀ (pow_ne_zero (n-1) hu) ?_⟩
    rw [hy, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  odd := odd

end Quotients

/-- The order modulo the nth power of the parameter. -/
abbrev Local (p n : ℕ) := RealOrder p ⧸ Ideal.span {(parameter p)^n}

def truncate (p n : ℕ) : RealOrder p →+* Local p n := Ideal.Quotient.mk _

theorem truncate_kernel (hp : 5 < p) (n : ℕ) :
    RingHom.ker (truncate p n) = (realPrime p).radical^n := by
  rw [radical_eq hp, Ideal.span_singleton_pow]
  ext a
  exact Ideal.Quotient.eq_zero_iff_mem

theorem residue_odd (hp : 5 < p) : (2 : B p) ≠ 0 := by
  intro h
  have he := congrArg (fun z : B p => z.re) h
  rw [← one_add_one_eq_two] at he
  exact two_ne hp (by simpa [one_add_one_eq_two] using he)

def data (hp : 5 < p) {n : ℕ} (hn : 2 ≤ n) : RingData (Local p n) (B p) := by
  letI := real_domain p
  exact truncation (parameter p) (parameter_ne_zero hp) (residue hp)
    (residue_kernel hp) (residue_odd hp) n hn

theorem data_red (hp : 5 < p) {n : ℕ} (hn : 2 ≤ n) (a : RealOrder p) :
    (data hp hn).red (truncate p n a) = residue hp a := rfl

theorem data_trace (hp : 5 < p) {n : ℕ} (hn : 2 ≤ n) :
    (data hp hn).red (truncate p n (realTrace p)) = root p :=
  (data_red hp hn _).trans (residue_trace hp)

theorem data_parameter (hp : 5 < p) {n : ℕ} (hn : 2 ≤ n) :
    let X := truncate p n (realTrace p)
    (data hp hn).π = (X^2-2)^2 + (X^2-2) - 1 := by
  have e : truncate p n (parameter p) =
      ((truncate p n (realTrace p))^2-2)^2 + ((truncate p n (realTrace p))^2-2) - 1 := by
    simp only [parameter, map_sub, map_add, map_pow, map_ofNat, map_one]
  exact e

def shorter (p : ℕ) {n i : ℕ} (h : i ≤ n) : Local p n →+* Local p i :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h))

theorem shorter_kernel (hp : 5 < p) {n i : ℕ} (hn : 2 ≤ n) (h : i ≤ n) (a : Local p n) :
    shorter p h a = 0 ↔ ∃ z, a = (data hp hn).π^i * z :=
  RingData.principal_kernel (parameter p) n i h a

end
end FourteenCovers.CyclotomicSquare.Arithmetic
