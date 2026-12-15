import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
## Klein's rational function after a power substitution

Use u = z^(5m). The fibre equation over t is H³ + 1728t u V⁵.
A differential identity proves separability for every t other than 0
and 1, without finding any roots of the polynomials.
-/
namespace FourteenCovers.Klein
open Polynomial
noncomputable section

variable {K : Type*} [Field K]

def V : K[X] := X^2 + 11*X - 1
def H : K[X] := X^4 - 228*X^3 + 494*X^2 + 228*X + 1
def Q : K[X] := X^6 + 522*X^5 - 10005*X^4 - 10005*X^2 - 522*X + 1
def D : K[X] := 1728*X*V^5
def F (t : K) := H^3 + C t * D
def B : K[X] := V + 5*X*derivative V

theorem identity : (Q : K[X])^2 = H^3 + D := by
  unfold Q H D V
  ring

theorem first : 3*X*V*derivative (H : K[X]) = Q + B*H := by
  simp [H,V,B,Q,derivative_mul,derivative_pow,map_ofNat]
  ring

theorem second : 2*X*V*derivative (Q : K[X]) = H^2 + B*Q := by
  simp [H,V,B,Q,derivative_mul,derivative_pow,map_ofNat]
  ring

theorem differential (t : K) : X*V*derivative (F t) = B*F t + H^2*Q := by
  have hd : X*V*derivative (D : K[X]) = B*D := by
    simp [D,B,derivative_mul,derivative_pow,map_ofNat]
    ring
  simp only [F,map_add,derivative_pow,derivative_C_mul,map_ofNat,Nat.cast_ofNat]
  linear_combination H^2 * first (K := K) + C t * hd

variable [CharZero K]

theorem disjoint (z : K) (h : aeval z (H : K[X]) = 0) : aeval z (D : K[X]) ≠ 0 := by
  have hv : aeval z (V : K[X]) ≠ 0 := by
    intro e
    have bez : (11*X+122)*(H : K[X]) + (-11*X^3+2507*X^2-5206*X-3003)*V = 3125 := by
      unfold H V
      ring
    have r := congrArg (aeval z) bez
    rw [map_add,map_mul,h,mul_zero,map_mul,e,mul_zero,zero_add,map_ofNat] at r
    norm_num at r
  have hz : z ≠ 0 := by rintro rfl; norm_num [H] at h
  simpa [D,hz] using hv

theorem coprime (z : K) (h : aeval z (H : K[X]) = 0) : aeval z (Q : K[X]) ≠ 0 := by
  have eq := congrArg (aeval z) (identity (K := K))
  rw [map_pow,map_add,map_pow,h,zero_pow (by decide : 3 ≠ 0),zero_add] at eq
  exact fun e => disjoint z h (by rw [← eq,e]; norm_num)

variable [IsAlgClosed K]

theorem simple_H : (H : K[X]).Separable := by
  rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro z
  refine or_iff_not_imp_left.mpr fun h e => ?_
  have hz := not_ne_iff.mp h
  have r := congrArg (aeval z) (first (K := K))
  rw [map_mul,e,mul_zero,map_add,map_mul,hz,mul_zero,add_zero] at r
  exact coprime z hz r.symm

theorem simple_Q : (Q : K[X]).Separable := by
  rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro z
  refine or_iff_not_imp_left.mpr fun h e => ?_
  have hz := not_ne_iff.mp h
  have r := congrArg (aeval z) (second (K := K))
  rw [map_mul,e,mul_zero,map_add,map_mul,hz,mul_zero,add_zero,map_pow] at r
  exact coprime z (pow_eq_zero r.symm) hz

theorem simple_V : (V : K[X]).Separable := by
  rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro z
  have bez : -4*(V : K[X]) + (2*X+11)*derivative V = 125 := by
    simp [V,derivative_mul,derivative_pow,map_ofNat]
    ring
  by_contra! h
  have r := congrArg (aeval z) bez
  rw [map_add,map_mul,h.1,mul_zero,map_mul,h.2,mul_zero,zero_add,map_ofNat] at r
  norm_num at r

theorem simple_F {t : K} (h0 : t ≠ 0) (h1 : t ≠ 1) : (F t).Separable := by
  rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro z
  by_contra! h
  have r := congrArg (aeval z) (differential t)
  rw [map_mul,h.2,mul_zero,map_add,map_mul,h.1,mul_zero,zero_add,map_mul,map_pow] at r
  have eq := h.1
  simp only [F,map_add,map_mul,map_pow,aeval_C,Algebra.algebraMap_self_apply] at eq
  have hd : aeval z (D : K[X]) ≠ 0 := by
    intro e
    rw [e,mul_zero,add_zero] at eq
    exact disjoint z (pow_eq_zero eq) e
  rcases mul_eq_zero.mp r.symm with hh|hq
  · rw [pow_eq_zero hh,zero_pow (by decide : 3 ≠ 0),zero_add] at eq
    exact mul_ne_zero h0 hd eq
  have r' := congrArg (aeval z) (identity (K := K))
  rw [map_pow,hq,zero_pow (by decide : 2 ≠ 0),map_add,map_pow] at r'
  exact mul_ne_zero (sub_ne_zero.mpr h1) hd (by linear_combination eq + r')

omit [IsAlgClosed K] [CharZero K] in
theorem degree_H : (H : K[X]).natDegree = 4 := by unfold H; compute_degree!

omit [IsAlgClosed K] [CharZero K] in
theorem degree_Q : (Q : K[X]).natDegree = 6 := by unfold Q; compute_degree!

omit [IsAlgClosed K] [CharZero K] in
theorem degree_V : (V : K[X]).natDegree = 2 := by unfold V; compute_degree!

omit [IsAlgClosed K] [CharZero K] in
theorem degree_F (t : K) : (F t).natDegree = 12 := by
  have h : (C t * D).natDegree ≤ 11 := by unfold D V; compute_degree!
  rw [F,natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_pow,degree_H]; omega),
    natDegree_pow,degree_H]

omit [IsAlgClosed K] in
theorem degree_D : (D : K[X]).natDegree = 11 := by
  unfold D V
  compute_degree!

theorem simple_expand {f : K[X]} (hs : f.Separable) (h0 : aeval (0 : K) f ≠ 0)
    {n : ℕ} (hn : 0 < n) : (expand K n f).Separable := by
  rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro z
  rw [expand_aeval,derivative_expand,map_mul,expand_aeval,map_mul,map_natCast,map_pow,aeval_X]
  by_cases hz : z = 0
  · rw [hz,zero_pow hn.ne']
    exact .inl h0
  rcases (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mp hs (z^n) with h|h
  · exact .inl h
  exact .inr (mul_ne_zero h (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hz)))

theorem fibre_size {f : K[X]} (hs : f.Separable) (h0 : aeval (0 : K) f ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    Fintype.card ((expand K n f).rootSet K) = f.natDegree*n := by
  rw [card_rootSet_eq_natDegree (simple_expand hs h0 hn) (IsAlgClosed.splits _),natDegree_expand]


/-- The rational function is N/P. The affine equation above t is
N − tP. A unit multiple of a power of a separable polynomial records
both the number of points and their exact local degrees. -/
def N (K : Type*) [Field K] (m : ℕ) : K[X] := expand K (5*m) (H^3)
def P (K : Type*) [Field K] (m : ℕ) : K[X] := -expand K (5*m) D
def fibre (m : ℕ) (t : K) := N K m - C t * P K m

def Uniform (f : K[X]) (count ram : ℕ) : Prop :=
  ∃ g : K[X], f = g^ram ∧ g.Separable ∧ Fintype.card (g.rootSet K) = count

omit [CharZero K] [IsAlgClosed K] in
theorem substitution (m : ℕ) (t : K) : fibre m t = expand K (5*m) (F t) := by
  simp [fibre,N,P,F]

theorem finite_regular {m : ℕ} (hm : 0 < m) (t : K) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    Uniform (fibre m t) (60*m) 1 := by
  have he : aeval (0 : K) (F t) ≠ 0 := by simp [F,D,H]
  rw [substitution]
  refine ⟨_,(pow_one _).symm,simple_expand (simple_F h0 h1) he (by omega),?_⟩
  rw [fibre_size (simple_F h0 h1) he (by omega),degree_F]
  omega

theorem finite_zero {m : ℕ} (hm : 0 < m) : Uniform (fibre m (0 : K)) (20*m) 3 := by
  have he : aeval (0 : K) (H : K[X]) ≠ 0 := by simp [H]
  simp only [fibre,map_zero,zero_mul,sub_zero,N,map_pow]
  refine ⟨_,rfl,simple_expand simple_H he (by omega),?_⟩
  rw [fibre_size simple_H he (by omega),degree_H]
  omega

theorem finite_one {m : ℕ} (hm : 0 < m) : Uniform (fibre m (1 : K)) (30*m) 2 := by
  have he : aeval (0 : K) (Q : K[X]) ≠ 0 := by simp [Q]
  rw [substitution,F,map_one,one_mul,← identity,map_pow]
  refine ⟨_,rfl,simple_expand simple_Q he (by omega),?_⟩
  rw [fibre_size simple_Q he (by omega),degree_Q]
  omega

theorem poles {m : ℕ} (hm : 0 < m) :
    ∃ g : K[X], P K m = -1728*X^(5*m)*g^5 ∧ aeval (0 : K) g ≠ 0 ∧ g.Separable ∧
      Fintype.card (g.rootSet K) = 10*m := by
  have he : aeval (0 : K) (V : K[X]) ≠ 0 := by simp [V]
  refine ⟨expand K (5*m) V,by simp [P,D,map_ofNat],?_,simple_expand simple_V he (by omega),?_⟩
  · rw [expand_aeval,zero_pow (by omega : 5*m ≠ 0)]
    exact he
  rw [fibre_size simple_V he (by omega),degree_V]
  omega

theorem reduced (m : ℕ) : IsCoprime (N K m) (P K m) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro z
  rw [N,P,map_neg,expand_aeval,expand_aeval,map_pow]
  by_cases hh : aeval (z^(5*m)) (H : K[X]) = 0
  · exact .inr (neg_ne_zero.mpr (disjoint _ hh))
  exact .inl (pow_ne_zero _ hh)

omit [IsAlgClosed K] in
theorem degrees (m : ℕ) :
    (N K m).natDegree = 60*m ∧ (P K m).natDegree = 55*m ∧
      (N K m).natDegree - (P K m).natDegree = 5*m := by
  simp only [N,P,natDegree_neg,natDegree_expand,natDegree_pow,degree_H,degree_D]
  omega

/-- At the vertex value, the missing degree of the denominator is the
multiplicity at infinity in the degree 60m homogenization. -/
structure Passport (K : Type*) [Field K] (m : ℕ) : Prop where
  reduced : IsCoprime (N K m) (P K m)
  degree : (N K m).natDegree = 60*m
  infinity : (N K m).natDegree - (P K m).natDegree = 5*m
  edges : Uniform (fibre m (1 : K)) (30*m) 2
  faces : Uniform (fibre m (0 : K)) (20*m) 3
  vertices : ∃ g : K[X], P K m = -1728*X^(5*m)*g^5 ∧ aeval (0 : K) g ≠ 0 ∧
      g.Separable ∧ Fintype.card (g.rootSet K) = 10*m
  other : ∀ t : K, t ≠ 0 → t ≠ 1 → Uniform (fibre m t) (60*m) 1

theorem passport {m : ℕ} (hm : 0 < m) : Passport K m :=
  ⟨reduced _,(degrees _).1,(degrees _).2.2,finite_one hm,finite_zero hm,poles hm,finite_regular hm⟩

end
end FourteenCovers.Klein
