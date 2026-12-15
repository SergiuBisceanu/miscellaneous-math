import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-! Local proof for the three-conjugate estimate (§4).
All computations use the adjugate so no cancellation of a nonunit is needed. -/
namespace TriangularFiniteness.Local
open Finset
variable {R : Type*} [CommRing R]

structure Mat (R : Type*) where
  a : R
  b : R
  c : R
  d : R

namespace Mat
def mul (X Y : Mat R) : Mat R :=
  ⟨X.a*Y.a+X.b*Y.c, X.a*Y.b+X.b*Y.d, X.c*Y.a+X.d*Y.c, X.c*Y.b+X.d*Y.d⟩
def adj (X : Mat R) : Mat R := ⟨X.d,-X.b,-X.c,X.a⟩
def det (X : Mat R) := X.a*X.d-X.b*X.c
def u (z : R) : Mat R := ⟨1,z,0,1⟩
def M (A : Mat R) (z : R) := ((u z).mul A).mul (u (-z))
end Mat

structure Triple (R : Type*) where
  x : R
  y : R
  z : R

namespace Triple
def r (t : Triple R) := t.x-t.y
def s (t : Triple R) := t.z-t.y
def P (t : Triple R) := t.r*t.s
def diff (t : Triple R) := t.r-t.s
def D (A : Mat R) (t : Triple R) := A.det + A.c^2 * t.P
def F (A : Mat R) (t : Triple R) := ((A.M t.x).mul (A.M t.y).adj).mul (A.M t.z)

theorem entries (A : Mat R) (t : Triple R) :
    (F A t).c = A.c * D A t ∧
    (F A t).a + (F A t).d = (A.a+A.d)* D A t + A.c^3*t.P*t.diff ∧
    (F A t).a = A.a * D A t + A.c * (t.x * D A t + t.s * A.det) := by
  simp only [F, Mat.M, Mat.u, Mat.mul, Mat.adj, D, Mat.det, P, diff, r, s]
  constructor
  · ring
  constructor <;> ring

theorem product_eq (A : Mat R) {t w : Triple R} (h : F A t = F A w) :
    A.c^3 * (t.P - w.P) = 0 := by
  have hc := (entries A t).1.symm.trans ((congrArg Mat.c h).trans (entries A w).1)
  unfold D at hc
  linear_combination hc

theorem diff_eq (A : Mat R) {t w : Triple R} (h : F A t = F A w) (hp : t.P = w.P) :
    (A.c^3*t.P) * (t.diff - w.diff) = 0 := by
  have ht := (entries A t).2.1.symm.trans
    ((congrArg (fun x => x.a+x.d) h).trans (entries A w).2.1)
  simp only [D, ← hp] at ht
  linear_combination ht

theorem quadratic {t w : Triple R} (hp : t.P = w.P) (hd : t.diff = w.diff) :
    (t.r - w.r) * (t.r + w.s) = 0 := by
  unfold P at hp
  unfold diff at hd
  linear_combination hp + t.r * hd

theorem x_eq (A : Mat R) {t w : Triple R} (h : F A t = F A w)
    (hp : t.P = w.P) (hd : t.diff = w.diff) (hr : t.r = w.r) :
    (A.c * D A w) * (t.x - w.x) = 0 := by
  have ha := (entries A t).2.2.symm.trans ((congrArg Mat.a h).trans (entries A w).2.2)
  have hs : t.s = w.s := by unfold diff at hd; exact sub_right_inj.mp (hr ▸ hd : w.r - t.s = w.r - w.s)
  simp only [D, hp, hs] at ha
  unfold D
  linear_combination ha

theorem recover {t w : Triple R} (hd : t.diff = w.diff) (hr : t.r = w.r) (hx : t.x = w.x) :
    t = w := by
  have hs : t.s = w.s := by unfold diff at hd; rw [hr] at hd; exact sub_right_inj.mp hd
  cases t; cases w
  simp only [r,s] at hx hr hs
  rw [hx,sub_right_inj] at hr
  rw [hr,sub_left_inj] at hs
  simp [hx,hr,hs]

end Triple

/-- The properties of the truncated valuation used below. The bound on a
ball is its usual size in a quotient of a DVR. -/
structure Depth (R : Type*) [CommRing R] where
  q : ℕ
  e : ℕ
  v : R → ℕ
  hq : 2 ≤ q
  zero : v 0 = e
  le : ∀ a, v a ≤ e
  mul : ∀ a b, v (a*b) = min e (v a + v b)
  sub : ∀ a b, min (v a) (v b) ≤ v (a-b)
  ball : ∀ (a : R) (i : ℕ) (s : Finset R), (∀ x ∈ s, i ≤ v (x-a)) → s.card ≤ q^(e-i)

namespace Depth

variable (V : Depth R)

theorem close {a b d : R} {n : ℕ} (h : d * (a-b) = 0) (hd : V.v d ≤ n) :
    V.e - n ≤ V.v (a-b) := by
  have ht := congrArg V.v h
  rw [V.mul,V.zero] at ht
  omega

theorem two_balls {s : Finset R} (a b : R) (i : ℕ)
    (hs : ∀ x ∈ s, i ≤ V.v (x-a) ∨ i ≤ V.v (x-b)) :
    s.card ≤ 2 * V.q^(V.e-i) := by
  classical
  have h1 := V.ball a i (s.filter fun x => i ≤ V.v (x-a))
    (fun x hx => (mem_filter.mp hx).2)
  have h2 := V.ball b i (s.filter fun x => ¬ i ≤ V.v (x-a))
    (fun x hx => (hs _ (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2)
  rw [two_mul, ← filter_card_add_filter_neg_card_eq_card (s := s) (p := fun x => i ≤ V.v (x-a))]
  exact Nat.add_le_add h1 h2

/-- Root bound for squares in the presence of zero divisors, even over two. -/
theorem square_roots {s : Finset R} (a : R) (τ : ℕ)
    (hs : ∀ x ∈ s, τ ≤ V.v (x^2-a^2)) :
    s.card ≤ 2 * V.q^(V.e-((τ+1)/2)) := by
  apply V.two_balls a (-a)
  intro x hx
  have ht := hs x hx
  rw [show x^2-a^2 = (x-a)*(x+a) by ring, V.mul] at ht
  rw [sub_neg_eq_add]
  omega

theorem separated {x a b : R} {k : ℕ} (h : (x-a)*(x+b) = 0)
    (hs : V.v (a+b) ≤ k) :
    V.e-k ≤ V.v (x-a) ∨ V.e-k ≤ V.v (x- -b) := by
  have ht := congrArg V.v h
  rw [V.mul,V.zero] at ht
  have hu := V.sub (x+b) (x-a)
  rw [show x+b-(x-a) = a+b by ring] at hu
  rw [sub_neg_eq_add]
  omega

omit [CommRing R] in
private theorem split_count {α : Type*} (s : Finset α) (f : α → R) [DecidableEq R]
    (m n : ℕ) (hm : (s.image f).card ≤ m)
    (hn : ∀ r, (s.filter fun a => f a = r).card ≤ n) : s.card ≤ m*n := by
  calc
    _ = _ := card_eq_sum_card_image f s
    _ ≤ ∑ _i ∈ s.image f, n := sum_le_sum (fun i _ => hn i)
    _ = (s.image f).card * n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hm

open Triple

/-- Count a single value of F and a fixed unit. Here l is k−1,
τ is the truncated valuation of P, and j bounds the valuation of D. -/
theorem fixed_fibre (A : Mat R) (S : Finset (Triple R)) (h l τ j : ℕ)
    (hc : V.v A.c = h) (he : ∀ t ∈ S, ∀ w ∈ S, F A t = F A w)
    (hd : ∀ t ∈ S, V.v (D A t) ≤ j)
    (ht : ∀ t ∈ S, min (V.v t.P) (V.e-h) = τ)
    (hsep : ∀ t ∈ S, V.v (t.r+t.s) ≤ l) :
    S.card ≤ 2 * V.q^(7*h+τ+l+j) := by
  classical
  have qpos : 1 ≤ V.q := le_trans (by decide) V.hq
  have cp : V.v (A.c^3) ≤ 3*h := by
    rw [pow_succ,pow_two,V.mul,V.mul,hc]; omega
  have count {s : Finset (Triple R)} {f : Triple R → R} {n : ℕ}
      (near : ∀ t ∈ s, ∀ w ∈ s, V.e - n ≤ V.v (f t - f w)) :
      (s.image f).card ≤ V.q^n := by
    rcases s.eq_empty_or_nonempty with h0 | ⟨w,hw⟩
    · simp [h0]
    refine le_trans (V.ball (f w) (V.e-n) _ ?_) (Nat.pow_le_pow_right qpos (by omega))
    intro x hx
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hx
    exact near t ht' w hw
  have c1 : (S.image P).card ≤ V.q^(3*h) :=
    count fun t ht' w hw => V.close (product_eq A (he t ht' w hw)) cp
  rw [show 2 * V.q^(7*h+τ+l+j) =
    V.q^(3*h) * (V.q^(3*h+τ) * ((2*V.q^l) * V.q^(h+j))) by
      simp only [pow_add, pow_mul]; ring]
  refine split_count S P _ _ c1 (fun p => ?_)
  let S₁ := S.filter fun t => t.P = p
  have s1 (t) (ht' : t ∈ S₁) := mem_filter.mp ht'
  have c2 : (S₁.image diff).card ≤ V.q^(3*h+τ) := by
    apply count
    intro t ht' w hw
    obtain ⟨a,b⟩ := s1 t ht'
    obtain ⟨d,f⟩ := s1 w hw
    apply V.close (diff_eq A (he t a w d) (b.trans f.symm))
    rw [V.mul]
    have := ht t a
    omega
  refine split_count S₁ diff _ _ c2 (fun d => ?_)
  let S₂ := S₁.filter fun t => t.diff = d
  have s2 (t) (hx : t ∈ S₂) : t ∈ S ∧ t.P = p ∧ t.diff = d := by
    obtain ⟨g,b⟩ := mem_filter.mp hx
    exact ⟨(s1 _ g).1,(s1 _ g).2,b⟩
  have c3 : (S₂.image r).card ≤ 2 * V.q^l := by
    rcases S₂.eq_empty_or_nonempty with h0 | ⟨w,hw⟩
    · simp [h0]
    refine le_trans (V.two_balls w.r (-w.s) (V.e-l) ?_)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right qpos (by omega)))
    intro x hx
    obtain ⟨t,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨_,b,f⟩ := s2 t ha
    obtain ⟨a,b',f'⟩ := s2 w hw
    exact V.separated (quadratic (b.trans b'.symm) (f.trans f'.symm)) (hsep w a)
  refine split_count S₂ r _ _ c3 (fun b => ?_)
  let S₃ := S₂.filter fun t => t.r = b
  have s3 (t) (hx : t ∈ S₃) : t ∈ S ∧ t.P = p ∧ t.diff = d ∧ t.r = b := by
    obtain ⟨g,e⟩ := mem_filter.mp hx
    obtain ⟨a,c,f⟩ := s2 _ g
    exact ⟨a,c,f,e⟩
  have inj : Set.InjOn (Triple.x : Triple R → R) S₃.toSet := by
    intro t ha w hb hx
    obtain ⟨_,_,f,g⟩ := s3 t ha
    obtain ⟨_,_,f',g'⟩ := s3 w hb
    exact recover (f.trans f'.symm) (g.trans g'.symm) hx
  change S₃.card ≤ _
  rw [← card_image_of_injOn inj]
  apply count
  intro t ha w hb
  obtain ⟨u,i,f,g⟩ := s3 t ha
  obtain ⟨v,i',f',g'⟩ := s3 w hb
  apply V.close (x_eq A (he t u w v) (i.trans i'.symm) (f.trans f'.symm) (g.trans g'.symm))
  rw [V.mul,hc]
  exact (min_le_right _ _).trans (Nat.add_le_add_left (hd w v) _)

/-- The extra diagonal parameter can be taken to be the inverse unit.
The output F is the product with the adjugate in the middle. -/
theorem unit_precision (A : Mat R) (t : Triple R) (c u : R) (τ : ℕ)
    (hu : A.c = c*u^2) (hp : τ ≤ V.v t.P) (hd : V.v A.c + τ ≤ V.e) :
    V.v A.c + τ ≤ V.v ((F A t).c - c*u^2*A.det) := by
  rw [← hu, (entries A t).1, D,
      show A.c*(A.det+A.c^2*t.P)-A.c*A.det = A.c*(A.c^2*t.P) by ring, V.mul, V.mul]
  omega

theorem unit_count (S : Finset R) (c d f : R) (τ : ℕ) (hd : V.v d = 0)
    (h : ∀ u ∈ S, V.v c + τ ≤ V.v (f - c*u^2*d)) :
    S.card ≤ 2 * V.q^(V.e-((τ+1)/2)) := by
  rcases S.eq_empty_or_nonempty with h0 | ⟨a,ha⟩
  · simp [h0]
  apply V.square_roots a
  intro u hu
  have hh := (le_min (h a ha) (h u hu)).trans (V.sub _ _)
  rw [show (f-c*a^2*d) - (f-c*u^2*d) = c*(u^2-a^2)*d by ring,V.mul,V.mul,hd] at hh
  omega

theorem unit_D (A : Mat R) (t : Triple R) (hd : V.v A.det = 0) (hp : 0 < V.v t.P) :
    V.v (D A t) = 0 := by
  have ht := V.sub (D A t) (A.c^2*t.P)
  rw [show D A t - A.c^2*t.P = A.det by unfold D; ring, hd, V.mul] at ht
  have := V.le t.P
  omega


theorem strata (A : Mat R) (S : Finset (Triple R)) (h l τ : ℕ)
    (hc : V.v A.c = h) (hd : V.v A.det = 0) (he : ∀ t ∈ S, ∀ w ∈ S, F A t = F A w)
    (ht : ∀ t ∈ S, min (V.v t.P) (V.e-h) = τ)
    (good : ∀ t ∈ S, V.v t.r ≤ l ∧ V.v t.s ≤ l ∧ V.v (t.r+t.s) ≤ l ∧ V.v (D A t) ≤ l) :
    (S.Nonempty → τ ≤ 2*l) ∧ S.card ≤ 2 * V.q^(7*h+τ+l+(if τ = 0 then l else 0)) := by
  constructor
  · rintro ⟨t,ht'⟩
    rw [← ht t ht', P, V.mul]
    obtain ⟨a,b,_⟩ := good t ht'
    omega
  apply V.fixed_fibre A S h l τ _ hc he _ ht (fun t h' => (good t h').2.2.1)
  intro t hx
  split
  · exact (good t hx).2.2.2
  · have := ht t hx
    exact (V.unit_D A t hd (by omega)).le

end Depth
end TriangularFiniteness.Local
