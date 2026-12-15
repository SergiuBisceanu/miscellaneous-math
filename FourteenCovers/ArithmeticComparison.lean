import FourteenCovers.ArithmeticWords

/-!
# Comparing the real matrix image with the original trace order

The conic lift can be chosen separately at each length. This comparison
at every shorter depth proves that its word tests are independent of all
choices and agree with the integral order in the eigenvalue model.
-/
namespace FourteenCovers.CyclotomicSquare.Arithmetic

open AxisMatrices FlagTable Congruence
noncomputable section

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000

variable {p n i : ℕ} [Fact p.Prime]

private theorem disc {A : Type*} [CommRing A] (x : A) (hn : IsNilpotent (x^2-x-1)) :
    IsUnit (x^2-3) := by
  have hn' : IsNilpotent ((x+2)*(x^2-x-1)) := by
    obtain ⟨k,hk⟩ := hn
    exact ⟨k,by rw [mul_pow,hk,mul_zero]⟩
  have e : (x^2-3)*(-(x+1)) = 1 - (x+2)*(x^2-x-1) := by ring
  exact isUnit_of_mul_isUnit_left (e.symm ▸ hn'.isUnit_one_sub)

theorem local_disc (hp : 5 < p) (i : ℕ) :
    IsUnit ((truncate p i (realTrace p))^2-3) := by
  apply disc
  refine ⟨i, ?_⟩
  have h : (error p)^i ∈ RingHom.ker (truncate p i) := by
    rw [truncate_kernel hp]
    exact Ideal.pow_mem_pow (error_mem hp) _
  rw [RingHom.mem_ker, map_pow, error, map_sub, map_sub, map_pow, map_one] at h
  exact h

theorem extended_disc (hp : 5 < p) (i : ℕ) :
    IsUnit (((Ideal.Quotient.mk (Ideal.map (realOrder p).val ((realPrime p).radical^i)))
      (realTrace p).val)^2-3) := by
  apply disc
  refine ⟨i, ?_⟩
  let f := Ideal.Quotient.mk (Ideal.map (realOrder p).val ((realPrime p).radical^i))
  have hh : f ((error p).val^i) = 0 := by
    rw [← Subalgebra.coe_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem (realOrder p).val (Ideal.pow_mem_pow (error_mem hp) i))
  rw [map_pow, error, Subalgebra.coe_sub, Subalgebra.coe_sub, Subalgebra.coe_pow,
    Subalgebra.coe_one, map_sub, map_sub, map_pow, map_one] at hh
  exact hh

theorem integral_test (hp : 5 < p) (L : Lifts p) (i : ℕ) (a b c d : RealOrder p) :
    (original L).combine a.val b.val c.val d.val ∈ L.part ((realPrime p).radical^i) ↔
      a ∈ (realPrime p).radical^i ∧ b ∈ (realPrime p).radical^i ∧
      c ∈ (realPrime p).radical^i ∧ d ∈ (realPrime p).radical^i := by
  let I := (realPrime p).radical^i
  let f := Ideal.Quotient.mk (Ideal.map (realOrder p).val I)
  constructor
  · intro hm
    have hz : f.mapMatrix ((original L).combine a.val b.val c.val d.val) = 0 := by
      exact Matrix.ext fun j k => Ideal.Quotient.eq_zero_iff_mem.mpr (L.entries hm j k)
    rw [TracePair.map_combine] at hz
    obtain ⟨ha,hb,hc,hd⟩ := ((original L).baseChange f).independent (extended_disc hp i) hz
    have back (x : RealOrder p) (h : f x.val = 0) : x ∈ I :=
      (contract_extended _ _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    exact ⟨back a ha,back b hb,back c hc,back d hd⟩
  · rintro ⟨ha,hb,hc,hd⟩
    have ha' := L.term a ha []
    have hb' := L.term b hb [true]
    have hc' := L.term c hc [false]
    have hd' := L.term d hd [true,false]
    simp [Lifts.word] at ha' hb' hc' hd'
    exact add_mem (add_mem (add_mem ha' hb') hc') hd'

omit [Fact p.Prime] in
theorem shorten (h : i ≤ n) (x : RealOrder p) :
    shorter p h (truncate p n x) = truncate p i x := rfl

theorem local_test (hp : 5 < p) (hn : 2 ≤ n) (h : i ≤ n) (a b c d : RealOrder p) :
    let F := pair hp hn
    let j := truncate p n
    (shorter p h).mapMatrix (F.combine (j a) (j b) (j c) (j d)) = 0 ↔
      a ∈ (realPrime p).radical^i ∧ b ∈ (realPrime p).radical^i ∧
      c ∈ (realPrime p).radical^i ∧ d ∈ (realPrime p).radical^i := by
  have ker (x : RealOrder p) : truncate p i x = 0 ↔ x ∈ (realPrime p).radical^i := by
    rw [← RingHom.mem_ker, truncate_kernel hp]
  dsimp only
  rw [TracePair.map_combine, TracePair.combine_zero _ (local_disc hp i)]
  simp only [shorten,ker]

private theorem map_scalar {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (x : A) :
    f.mapMatrix (x • (1 : Mat A)) = f x • (1 : Mat B) := by
  ext j k
  by_cases hj : j = k <;> simp [hj]

theorem comparison (hp : 5 < p) (hn : 2 ≤ n) (h : i ≤ n) (L : Lifts p) (w : Word)
    (s : RealOrder p) :
    L.word w - s.val • (1 : Mat (Ring p)) ∈ L.part ((realPrime p).radical^i) ↔
      (shorter p h).mapMatrix ((pair hp hn).rep (letters w)) =
        truncate p i s • (1 : Mat (Local p i)) := by
  have hw := original_expansion L w
  have hw' := (pair hp hn).expansion (truncate p n) (realTrace p) rfl w
  obtain ⟨a,b,c,d,e⟩ : ∃ a b c d, coords (realTrace p) w = (a,b,c,d) := ⟨_,_,_,_,rfl⟩
  rw [e] at hw hw'
  dsimp only at hw hw'
  have sm : (shorter p h).mapMatrix (truncate p n s • (1 : Mat (Local p n))) =
      truncate p i s • (1 : Mat (Local p i)) := by
    exact map_scalar _ _
  rw [hw,hw',TracePair.combine_sub,← Subalgebra.coe_sub,integral_test hp,← sm,
    ← sub_eq_zero,← map_sub,TracePair.combine_sub,← map_sub]
  exact (local_test hp hn h (a-s) b c d).symm


def projection (hp : 5 < p) (hn : 2 ≤ n) (h : i ≤ n) :=
  (pair hp hn).realization.pgl (shorter p h)

theorem scalar_test (hp : 5 < p) (hn : 2 ≤ n) (h : i ≤ n) (L : Lifts p) (w : Word) :
    L.scalar ((realPrime p).radical^i) (L.word w) ↔ projection hp hn h (letters w) = 1 := by
  rw [projection, Realization.pgl_one]
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨truncate p i s,(comparison hp hn h L w s).mp hs⟩
  · rintro ⟨v,hv⟩
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨s,(comparison hp hn h L w s).mpr hv⟩

theorem signed_test (hp : 5 < p) (hn : 2 ≤ n) (hi : 1 ≤ i) (h : i ≤ n)
    (L : Lifts p) (w : Word) :
    L.signed ((realPrime p).radical^i) (L.word w) ↔ projection hp hn h (letters w) = 1 := by
  rw [projection, ← MonoidHom.mem_ker, (projective_order hp hn hi h).1]
  change _ ↔
    (shorter p h).mapMatrix ((pair hp hn).rep (letters w)) = 1 ∨
    (shorter p h).mapMatrix ((pair hp hn).rep (letters w)) = -1
  have pos := comparison hp hn h L w 1
  have neg := comparison hp hn h L w (-1)
  rw [Subalgebra.coe_one,one_smul,map_one,one_smul] at pos
  rw [Subalgebra.coe_neg,Subalgebra.coe_one,neg_smul,one_smul,map_neg,map_one,neg_smul,one_smul] at neg
  exact or_congr pos neg

theorem level_test (hp : 5 < p) (hn : 2 ≤ n) (hi : 1 ≤ i) (h : i ≤ n)
    (L : Lifts p) (w : Word) :
    L.scalar ((realPrime p).radical^i) (L.word w) ↔
    (pair hp hn).realization.q (letters w) ∈ level (data hp hn) (pair hp hn).realization i := by
  rw [scalar_test hp hn h, projection, ← MonoidHom.mem_ker,
    (generators hp hn).pgl_kernel _ (pair hp hn).sign (generated hp hn) hi
      (shorter_kernel hp hn h)]
  rfl

theorem scalar_iff_signed (hp : 5 < p) (hi : 1 ≤ i) (L : Lifts p) (w : Word) :
    L.scalar ((realPrime p).radical^i) (L.word w) ↔
      L.signed ((realPrime p).radical^i) (L.word w) :=
  (scalar_test hp (show 2 ≤ i+1 by omega) (by omega : i ≤ i+1) L w).trans
    (signed_test hp (by omega : 2 ≤ i+1) hi (by omega) L w).symm


/-- The projective matrix image counts reductions of the original
integral order, with exactly the same marked relations. -/
theorem all_levels (hp : 5 < p) (hn : 2 ≤ n) (hi : 1 ≤ i) (h : i ≤ n)
    (L : Lifts p) :
    Nat.card (projection hp hn h).range = 60 * p^(6*(i-1)) ∧
    ∀ w : Word,
      (L.signed ((realPrime p).radical^i) (L.word w) ↔ projection hp hn h (letters w) = 1) ∧
      (L.scalar ((realPrime p).radical^i) (L.word w) ↔ projection hp hn h (letters w) = 1) :=
  ⟨(projective_order hp hn hi h).2,
    fun w => ⟨signed_test hp hn hi h L w, scalar_test hp hn h L w⟩⟩

end
end FourteenCovers.CyclotomicSquare.Arithmetic
