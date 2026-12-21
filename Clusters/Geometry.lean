import Mathlib

namespace Clusters

structure Point where
  x : ℤ
  y : ℤ
  deriving DecidableEq, Repr

def sq (p q : Point) : ℤ :=
  (p.x - q.x)^2 + (p.y - q.y)^2

/-- Twice the signed area of the triangle. -/
def area (p q r : Point) : ℤ :=
  (q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)

/-- The determinant with rows (x, y, x²+y²) after translating p to the origin. -/
def cyclic (p q r s : Point) : ℤ :=
  area p q r * sq p s - area p q s * sq p r + area p r s * sq p q

def OnLine (a b c : ℝ) (p : Point) : Prop :=
  a * p.x + b * p.y = c

def OnCircle (x y r : ℝ) (p : Point) : Prop :=
  ((p.x : ℝ) - x)^2 + ((p.y : ℝ) - y)^2 = r^2

theorem not_onLine {p q r : Point} (h : area p q r ≠ 0)
    {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ¬ (OnLine a b c p ∧ OnLine a b c q ∧ OnLine a b c r) := by
  rintro ⟨hp, hq, hr⟩
  unfold OnLine at hp hq hr
  have h' : (area p q r : ℝ) ≠ 0 := by exact_mod_cast h
  rcases hab with ha | hb
  · apply mul_ne_zero ha h'
    unfold area
    push_cast
    linear_combination ((r.y : ℝ) - p.y) * (hq - hp) - ((q.y : ℝ) - p.y) * (hr - hp)
  · apply mul_ne_zero hb h'
    unfold area
    push_cast
    linear_combination ((q.x : ℝ) - p.x) * (hr - hp) - ((r.x : ℝ) - p.x) * (hq - hp)

theorem not_onCircle {p q r s : Point} (h : cyclic p q r s ≠ 0) {x y ρ : ℝ} :
    ¬ (OnCircle x y ρ p ∧ OnCircle x y ρ q ∧ OnCircle x y ρ r ∧ OnCircle x y ρ s) := by
  rintro ⟨hp, hq, hr, hs⟩
  unfold OnCircle at hp hq hr hs
  have h' : (cyclic p q r s : ℝ) ≠ 0 := by exact_mod_cast h
  apply h'
  unfold cyclic area sq
  push_cast
  linear_combination
      (((q.x : ℝ) - p.x) * ((r.y : ℝ) - p.y) - ((q.y : ℝ) - p.y) * ((r.x : ℝ) - p.x)) *
        (hs - hp)
    - (((q.x : ℝ) - p.x) * ((s.y : ℝ) - p.y) - ((q.y : ℝ) - p.y) * ((s.x : ℝ) - p.x)) *
        (hr - hp)
    + (((r.x : ℝ) - p.x) * ((s.y : ℝ) - p.y) - ((r.y : ℝ) - p.y) * ((s.x : ℝ) - p.x)) *
        (hq - hp)

theorem sqrt_sq_eq {p q : Point} {d : ℕ} (h : sq p q = (d : ℤ)^2) :
    Real.sqrt (sq p q : ℝ) = d := by
  rw [h]
  push_cast
  exact Real.sqrt_sq (Nat.cast_nonneg d)

end Clusters
