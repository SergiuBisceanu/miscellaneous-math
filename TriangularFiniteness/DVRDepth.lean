import TriangularFiniteness.ProductTheorem
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! The depth laws for quotients of discrete valuation rings.
    Use divisibility by powers of a uniformizer, including in the ball
    count, which also works in unequal characteristics. -/
namespace TriangularFiniteness.ProductAction.DVR
noncomputable section
open scoped Classical
open Local IsDiscreteValuationRing IsLocalRing

def clip (e : ℕ) (n : ℕ∞) := (min (e : ℕ∞) n).toNat

theorem clip_coe (e n : ℕ) : clip e n = min e n := by
  by_cases h : e ≤ n
  · rw [clip,min_eq_left (ENat.coe_le_coe.mpr h),ENat.toNat_coe,min_eq_left h]
  rw [clip,min_eq_right (ENat.coe_le_coe.mpr (le_of_not_ge h)),ENat.toNat_coe,
    min_eq_right (le_of_not_ge h)]

theorem clip_top (e : ℕ) : clip e ⊤ = e := by simp [clip]

theorem clip_le (e : ℕ) (n : ℕ∞) : clip e n ≤ e := by
  cases n using ENat.recTopCoe with
  | top => simp [clip]
  | coe k => rw [clip_coe]; exact min_le_left _ _

theorem le_clip (e i : ℕ) (n : ℕ∞) : i ≤ clip e n ↔ i ≤ e ∧ (i : ℕ∞) ≤ n := by
  cases n using ENat.recTopCoe with
  | top => simp [clip]
  | coe k => rw [clip_coe,le_min_iff,ENat.coe_le_coe]

theorem clip_add (e : ℕ) (n m : ℕ∞) :
    clip e (n+m) = min e (clip e n + clip e m) := by
  cases n using ENat.recTopCoe <;> cases m using ENat.recTopCoe <;>
    simp only [top_add,add_top,← ENat.coe_add,clip_coe,clip_top] <;> omega

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

abbrev RingAt (R : Type) [CommRing R] [IsLocalRing R] (e : ℕ) := R ⧸ maximalIdeal R ^ e

def mk (e : ℕ) : R →+* RingAt R e := Ideal.Quotient.mk _

def lift {e : ℕ} (x : RingAt R e) : R := (Ideal.Quotient.mk_surjective x).choose

theorem mk_lift {e : ℕ} (x : RingAt R e) : mk e (lift x) = x :=
  (Ideal.Quotient.mk_surjective x).choose_spec

def v {e : ℕ} (x : RingAt R e) : ℕ := clip e (addVal R (lift x))

theorem mem_pow (n : ℕ) (x : R) :
    x ∈ maximalIdeal R ^ n ↔ (n : ℕ∞) ≤ addVal R x := by
  obtain ⟨π,hπ⟩ := exists_irreducible R
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton,
    ← addVal_le_iff_dvd,hπ.addVal_pow]

theorem v_mk (e : ℕ) (x : R) : v (mk e x) = clip e (addVal R x) := by
  let y := lift (mk e x)
  have he : y - x ∈ maximalIdeal R ^ e := Ideal.Quotient.eq.mp (mk_lift (mk e x))
  have eq (n) : n ≤ v (mk e x) ↔ n ≤ clip e (addVal R x) := by
    change n ≤ clip e (addVal R y) ↔ _
    rw [le_clip,le_clip,← mem_pow,← mem_pow]
    constructor
    · rintro ⟨hn,hy⟩
      exact ⟨hn,by simpa using (maximalIdeal R ^ n).sub_mem hy (Ideal.pow_le_pow_right hn he)⟩
    rintro ⟨hn,hx⟩
    exact ⟨hn,by simpa using (maximalIdeal R ^ n).add_mem (Ideal.pow_le_pow_right hn he) hx⟩
  exact Nat.le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

theorem v_sub {e : ℕ} (x y : RingAt R e) : min (v x) (v y) ≤ v (x-y) := by
  obtain ⟨a,rfl⟩ := (show Function.Surjective (mk (R := R) e) from Ideal.Quotient.mk_surjective) x
  obtain ⟨b,rfl⟩ := (show Function.Surjective (mk (R := R) e) from Ideal.Quotient.mk_surjective) y
  rw [← map_sub,v_mk,v_mk,v_mk]
  let n := min (clip e (addVal R a)) (clip e (addVal R b))
  have ha := (le_clip e n (addVal R a)).mp (min_le_left _ _)
  have hb := (le_clip e n (addVal R b)).mp (min_le_right _ _)
  apply (le_clip _ _ _).mpr
  exact ⟨ha.1,(mem_pow n _).mp ((maximalIdeal R ^ n).sub_mem
    ((mem_pow n _).mpr ha.2) ((mem_pow n _).mpr hb.2))⟩

def q (R : Type) [CommRing R] [IsLocalRing R] := Nat.card (R ⧸ maximalIdeal R)

theorem card (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (e : ℕ) :
    Nat.card (RingAt R e) = q R ^ e := cardQuot_pow_of_prime (not_a_field R)

variable [Finite (R ⧸ maximalIdeal R)]

theorem q_two (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (R ⧸ maximalIdeal R)] : 2 ≤ q R := by
  letI : Fintype (R ⧸ maximalIdeal R) := Fintype.ofFinite _
  unfold q
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

theorem finite_at (e : ℕ) : Finite (RingAt R e) := by
  have hp := q_two R
  apply Nat.finite_of_card_ne_zero
  rw [card]; positivity

theorem ball {e : ℕ} (a : RingAt R e) (i : ℕ) (s : Finset (RingAt R e))
    (h : ∀ x ∈ s, i ≤ v (x-a)) : s.card ≤ q R ^ (e-i) := by
  obtain ⟨π,hπ⟩ := exists_irreducible R
  have hf (x : s) : ∃ t, lift (x.val-a) = π^i * t := by
    have hm := (mem_pow i _).mpr ((le_clip _ _ _).mp (h x x.property)).2
    have hh (z : R) (hz : z ∈ maximalIdeal R ^ i) : π^i ∣ z := by
      rwa [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hz
    exact hh _ hm
  let f (x : s) := (hf x).choose
  let g (x : s) := mk (e-i) (f x)
  have hg : Function.Injective g := by
    intro x y he
    have hy : f x - f y ∈ maximalIdeal R ^ (e-i) := Ideal.Quotient.eq.mp he
    have hi := ((le_clip _ _ _).mp (h x x.property)).1
    have hh : lift (x.val-a) - lift (y.val-a) ∈ maximalIdeal R ^ e := by
      rw [(hf x).choose_spec,(hf y).choose_spec,← mul_sub]
      have hp : π^i ∈ maximalIdeal R ^ i :=
        (mem_pow _ _).mpr (hπ.addVal_pow i).symm.le
      have hh := Ideal.mul_mem_mul hp hy
      rw [← pow_add,Nat.add_sub_of_le hi] at hh
      exact hh
    have he : mk e (lift (x.val-a)) = mk e (lift (y.val-a)) := Ideal.Quotient.eq.mpr hh
    rw [mk_lift,mk_lift] at he
    exact Subtype.ext (sub_left_inj.mp he)
  letI := finite_at (R := R) (e-i)
  have H := Nat.card_le_card_of_injective g hg
  rw [card] at H
  simpa using H

def valuation (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (R ⧸ maximalIdeal R)] (e : ℕ) : Depth (RingAt R e) where
  q := q R
  e := e
  v := v
  hq := q_two R
  zero := by rw [← map_zero (mk (R := R) e),v_mk,addVal_zero,clip_top]
  le _ := clip_le _ _
  mul x y := by
    rw [← mk_lift x,← mk_lift y,← map_mul,v_mk,v_mk,v_mk,addVal_mul,clip_add]
  sub := v_sub
  ball := ball

theorem uniform {e : ℕ} (he : 0 < e) : (valuation R e).Uniform := by
  obtain ⟨π,hπ⟩ := exists_irreducible R
  refine ⟨mk e π,?_⟩
  change v _ = 1
  rw [v_mk,addVal_uniformizer hπ,← Nat.cast_one,clip_coe,min_eq_right he]

/-- Supply only the DVR, its finite residue field, the positive length
    and a projective projection at that length. -/
def coordinate {G : Type} [Group G] {e : ℕ} (he : 0 < e)
    (ρ : G →* Projective (RingAt R e)) : Truncated G := by
  letI := finite_at (R := R) e
  letI : Fintype (RingAt R e) := Fintype.ofFinite _
  have hs : Fintype.card (RingAt R e) = q R ^ e := by
    rw [← Nat.card_eq_fintype_card,card]
  letI : Nontrivial (RingAt R e) :=
    Fintype.one_lt_card_iff_nontrivial.mp (hs.symm ▸ one_lt_pow₀ (q_two R) he.ne')
  exact {
    R := RingAt R e
    V := valuation R e
    size := hs
    uniform := uniform he
    proj := ρ }

end
end TriangularFiniteness.ProductAction.DVR
