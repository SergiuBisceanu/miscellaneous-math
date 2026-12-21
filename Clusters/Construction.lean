import Mathlib

namespace Clusters

/-- The first four points are the origin and the three pairwise sums. -/
noncomputable def construction (a b c : ℂ) : Fin 7 → ℂ :=
  let u := a + b
  let v := a + c
  let w := b + c
  ![0, u, v, w, v*w/(2*c), u*w/(2*b), u*v/(2*a)]

/-- Factorizations of the 21 differences, with the larger index first.
The entries on and above the diagonal are unused. -/
noncomputable def constructionFactor (a b c : ℂ) (i j : Fin 7) : ℂ :=
  let u := a + b
  let v := a + c
  let w := b + c
  match i.val, j.val with
  | 1, 0 => u
  | 2, 0 => v
  | 2, 1 => c - b
  | 3, 0 => w
  | 3, 1 => c - a
  | 3, 2 => b - a
  | 4, 0 => v*w/(2*c)
  | 4, 1 => (a-c)*(b-c)/(2*c)
  | 4, 2 => v*(b-c)/(2*c)
  | 4, 3 => w*(a-c)/(2*c)
  | 5, 0 => u*w/(2*b)
  | 5, 1 => u*(c-b)/(2*b)
  | 5, 2 => (a-b)*(c-b)/(2*b)
  | 5, 3 => w*(a-b)/(2*b)
  | 5, 4 => a*w*(c-b)/(2*b*c)
  | 6, 0 => u*v/(2*a)
  | 6, 1 => u*(c-a)/(2*a)
  | 6, 2 => v*(b-a)/(2*a)
  | 6, 3 => (b-a)*(c-a)/(2*a)
  | 6, 4 => b*v*(c-a)/(2*a*c)
  | 6, 5 => c*u*(b-a)/(2*a*b)
  | _, _ => 0

theorem construction_sub {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {i j : Fin 7} (hij : j < i) :
    construction a b c i - construction a b c j = constructionFactor a b c i j := by
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  all_goals simp [construction, constructionFactor]
  all_goals try field_simp
  all_goals ring

def RationalNorm (z : ℂ) : Prop := ∃ r : ℚ, ‖z‖ = (r : ℝ)

theorem RationalNorm.mul {x y : ℂ} (hx : RationalNorm x) (hy : RationalNorm y) :
    RationalNorm (x * y) := by
  obtain ⟨r, hr⟩ := hx
  obtain ⟨s, hs⟩ := hy
  exact ⟨r * s, by rw [norm_mul, hr, hs, Rat.cast_mul]⟩

theorem RationalNorm.div {x y : ℂ} (hx : RationalNorm x) (hy : RationalNorm y) :
    RationalNorm (x / y) := by
  obtain ⟨r, hr⟩ := hx
  obtain ⟨s, hs⟩ := hy
  exact ⟨r / s, by rw [norm_div, hr, hs, Rat.cast_div]⟩

theorem RationalNorm.reverse {x y : ℂ} (h : RationalNorm (x - y)) :
    RationalNorm (y - x) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, by rw [norm_sub_rev, hr]⟩

/-- Nine rational lengths suffice for all pairwise distances. The construction
does not require distinct points or any general position assumption. -/
theorem construction_rational_distances {a b c : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ra : RationalNorm a) (rb : RationalNorm b) (rc : RationalNorm c)
    (ru : RationalNorm (a + b)) (rv : RationalNorm (a + c)) (rw' : RationalNorm (b + c))
    (rab : RationalNorm (a - b)) (rac : RationalNorm (a - c)) (rbc : RationalNorm (b - c))
    (i j : Fin 7) : ∃ d : ℚ, dist (construction a b c i) (construction a b c j) = (d : ℝ) := by
  have lower : ∀ i j : Fin 7, j < i →
      RationalNorm (construction a b c i - construction a b c j) := by
    intro p q hpq
    rw [construction_sub ha hb hc hpq]
    have rtwo : RationalNorm 2 := ⟨2, by norm_num⟩
    have rba := rab.reverse
    have rca := rac.reverse
    have rcb := rbc.reverse
    fin_cases p <;> fin_cases q <;> try exact absurd hpq (by decide)
    all_goals simp [constructionFactor]
    exacts [ru, rv, rcb, rw', rca, rba,
      (rv.mul rw').div (rtwo.mul rc),
      (rac.mul rbc).div (rtwo.mul rc),
      (rv.mul rbc).div (rtwo.mul rc),
      (rw'.mul rac).div (rtwo.mul rc),
      (ru.mul rw').div (rtwo.mul rb),
      (ru.mul rcb).div (rtwo.mul rb),
      (rab.mul rcb).div (rtwo.mul rb),
      (rw'.mul rab).div (rtwo.mul rb),
      ((ra.mul rw').mul rcb).div ((rtwo.mul rb).mul rc),
      (ru.mul rv).div (rtwo.mul ra),
      (ru.mul rca).div (rtwo.mul ra),
      (rv.mul rba).div (rtwo.mul ra),
      (rba.mul rca).div (rtwo.mul ra),
      ((rb.mul rv).mul rca).div ((rtwo.mul ra).mul rc),
      ((rc.mul ru).mul rba).div ((rtwo.mul ra).mul rb)]
  rw [dist_eq_norm]
  rcases lt_trichotomy i j with h | h | h
  · exact (lower j i h).reverse
  · exact ⟨0, by simp [h]⟩
  · exact lower i j h

end Clusters
