import Mathlib

/-!
Right triangles of equal area up to a square yield points at rational
distance from -1, 0, and 1. The identities also explain the second
choice of parameters and the sorting step used in the search.
-/
namespace Clusters

section Polynomial
variable {R : Type*} [CommRing R]

/-- Area of the right triangle with legs 2pq and p² - q², for p > q > 0. -/
def rightArea (p q : R) : R := p * q * (p^2 - q^2)

theorem right_triangle (p q : R) :
    (2*p*q)^2 + (p^2-q^2)^2 = (p^2+q^2)^2 ∧
    2*p*q * (p^2-q^2) = 2 * rightArea p q := by
  unfold rightArea
  constructor <;> ring

/-- Two representations of one sum of squares. Their squared products
differ by four times the product of the two right-triangle areas. -/
theorem collision_identity (p q r s : R) :
    let a := p*r - q*s
    let b := q*r + p*s
    let u := p*r + q*s
    let v := q*r - p*s
    a^2 + b^2 = u^2 + v^2 ∧
    a^2*b^2 - (u*v)^2 = 4 * rightArea p q * rightArea r s := by
  dsimp only [rightArea]
  constructor <;> ring

theorem rightArea_transform (r s : R) :
    rightArea (r+s) (r-s) = 4 * rightArea r s := by
  unfold rightArea
  ring

/-- The area factors need only have a common square class. -/
theorem collision_square {p q r s d m n : R}
    (h₁ : rightArea p q = d * m^2) (h₂ : rightArea r s = d * n^2) :
    rightArea p q * rightArea r s = (d*m*n)^2 ∧
    rightArea p q * rightArea (r+s) (r-s) = (2*d*m*n)^2 := by
  rw [rightArea_transform, h₁, h₂]
  constructor <;> ring

/-- The parametrization of the equal sums of squares has a projective
inverse whenever the common scale 2(A+u) is nonzero. -/
theorem collision_inverse {A B u v : R} (h : A^2 + B^2 = u^2 + v^2) :
    let p := A + u
    let q := B + v
    let r := A + u
    let s := B - v
    let k := 2 * (A + u)
    p*r - q*s = k*A ∧ q*r + p*s = k*B ∧
    p*r + q*s = k*u ∧ q*r - p*s = k*v := by
  dsimp only
  refine ⟨?_, by ring, ?_, by ring⟩
  · linear_combination -h
  · linear_combination h

/-- For side lengths 2A, u+v, u-v, the median to the first side is B,
and Heron's polynomial is 16 Y². -/
theorem seed_heron {A B u v Y : R} (hs : A^2+B^2 = u^2+v^2)
    (hy : Y^2 = A^2*B^2 - (u*v)^2) :
    let a := 2*A
    let b := u+v
    let c := u-v
    2*b^2 + 2*c^2 - a^2 = (2*B)^2 ∧
    (a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c) = 16*Y^2 := by
  dsimp only
  constructor
  · linear_combination -4 * hs
  · rw [hy]
    linear_combination -16 * A^2 * hs

end Polynomial

/-- The apex over the base [-1,1]. -/
noncomputable def seed (A X Y : ℝ) : ℂ := ⟨X/A^2, Y/A^2⟩

theorem seed_norm_sq {A B u v X Y : ℝ} (ha : A ≠ 0)
    (hs : A^2+B^2 = u^2+v^2) (hx : X = u*v) (hy : Y^2 = A^2*B^2 - X^2) :
    let z := seed A X Y
    ‖z‖^2 = (B/A)^2 ∧ ‖1+z‖^2 = ((u+v)/A)^2 ∧ ‖1-z‖^2 = ((u-v)/A)^2 := by
  subst X
  simp only [seed, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination hy
  · field_simp
    linear_combination hy + A^2 * hs
  · field_simp
    linear_combination hy + A^2 * hs

/-- The sorted parameters produce the same identities, including at a tie. -/
theorem collision_seed {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {p q r s t : R} (h : rightArea p q * rightArea r s = t^2) :
    let a := p*r - q*s
    let b := q*r + p*s
    let A := max a b
    let B := min a b
    let u := p*r + q*s
    let v := |q*r - p*s|
    let Y := |2*t|
    A^2 + B^2 = u^2 + v^2 ∧ Y^2 = A^2*B^2 - (u*v)^2 := by
  dsimp only
  obtain ⟨h₁, h₂⟩ := collision_identity p q r s
  rw [mul_pow, sq_abs, sq_abs, ← mul_pow (max _ _) (min _ _), max_mul_min,
    mul_pow (p*r - q*s) (q*r + p*s), ← mul_pow (p*r + q*s) (q*r - p*s), h₂]
  constructor
  · rcases le_total (p*r-q*s) (q*r+p*s) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, add_comm]
      exact h₁
    · rw [max_eq_left hle, min_eq_right hle]
      exact h₁
  · rw [mul_assoc, h]
    ring

/-- For rational parameters the three norms are rational, with signs
handled independently of the order of the legs. -/
theorem seed_norm_rat {A B u v Y : ℚ} (ha : A ≠ 0)
    (hs : A^2+B^2 = u^2+v^2) (hy : Y^2 = A^2*B^2 - (u*v)^2) :
    let z := seed A ((u:ℝ)*(v:ℝ)) Y
    ‖z‖ = ((|B/A| : ℚ) : ℝ) ∧ ‖1+z‖ = ((|(u+v)/A| : ℚ) : ℝ) ∧
      ‖1-z‖ = ((|(u-v)/A| : ℚ) : ℝ) := by
  obtain ⟨h₁, h₂, h₃⟩ := seed_norm_sq (A := (A:ℝ)) (B := (B:ℝ)) (u := (u:ℝ))
    (v := (v:ℝ)) (Y := (Y:ℝ)) (by exact_mod_cast ha) (by exact_mod_cast hs)
    rfl (by exact_mod_cast hy)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Rat.cast_abs, Rat.cast_div]
      using congrArg Real.sqrt h₁
  · simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Rat.cast_abs, Rat.cast_div, Rat.cast_add]
      using congrArg Real.sqrt h₂
  · simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Rat.cast_abs, Rat.cast_div, Rat.cast_sub]
      using congrArg Real.sqrt h₃

/-- Nonzero area puts the half-base strictly between v and u.
Consequently 2A, u+v, u-v satisfy the strict triangle inequalities. -/
theorem seed_triangle {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {A B u v Y : R} (ha : 0 < A) (hv : 0 ≤ v) (hu : v ≤ u)
    (hs : A^2+B^2 = u^2+v^2) (hy : Y^2 = A^2*B^2 - (u*v)^2) (hn : Y ≠ 0) :
    v < A ∧ A < u ∧ 2*A < u+v + (u-v) ∧ u+v < 2*A + (u-v) ∧ u-v < 2*A + (u+v) := by
  have h : 0 < (u^2-A^2)*(A^2-v^2) := by
    have e : (u^2-A^2)*(A^2-v^2) = Y^2 := by
      linear_combination -hy - A^2 * hs
    rw [e]
    exact sq_pos_of_ne_zero hn
  have h' : v < A ∧ A < u := by
    rcases mul_pos_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨lt_of_pow_lt_pow_left₀ 2 ha.le (sub_pos.mp h₂),
        lt_of_pow_lt_pow_left₀ 2 (hv.trans hu) (sub_pos.mp h₁)⟩
    · linarith [pow_le_pow_left₀ hv hu 2]
  exact ⟨h'.1, h'.2, by linarith, by linarith, by linarith⟩

/-- Both right-triangle parameter pairs in the inverse construction
can be taken positive and decreasing. Their area product is a square. -/
theorem seed_inverse {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {A B u v Y : R} (ha : 0 < A) (hb : 0 < B) (hv : 0 ≤ v) (hu : v ≤ u)
    (hs : A^2+B^2 = u^2+v^2) (hy : Y^2 = A^2*B^2 - (u*v)^2) (hn : Y ≠ 0) :
    let p := A + u
    let q := B + v
    let s := B - v
    0 < s ∧ s ≤ q ∧ q < p ∧ rightArea p q * rightArea p s = (2*p^2*Y)^2 := by
  obtain ⟨h₁, h₂, _⟩ := seed_triangle ha hv hu hs hy hn
  have hvb : v < B := by
    apply lt_of_pow_lt_pow_left₀ 2 hb.le
    linarith [pow_lt_pow_left₀ h₂ ha.le (by decide : 2 ≠ (0:ℕ))]
  have hbu : B < u := by
    apply lt_of_pow_lt_pow_left₀ 2 (hv.trans hu)
    linarith [pow_lt_pow_left₀ h₁ hv (by decide : 2 ≠ (0:ℕ))]
  dsimp only
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  obtain ⟨e₁, e₂, e₃, e₄⟩ := collision_inverse hs
  obtain ⟨_, e⟩ := collision_identity (A+u) (B+v) (A+u) (B-v)
  apply mul_left_cancel₀ (show (4:R) ≠ 0 by positivity)
  rw [← mul_assoc, ← e, e₁, e₂, e₃, e₄, mul_pow (2*(A+u)^2) Y, hy]
  ring

/-- Rational input from a pair of triangles of the same area square class
gives three rational lengths, in exactly the sorted order of the search. -/
theorem collision_norm_rat {p q r s t : ℚ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hs : 0 < s) (h : rightArea p q * rightArea r s = t^2) :
    let A := max (p*r - q*s) (q*r + p*s)
    let B := min (p*r - q*s) (q*r + p*s)
    let u := p*r + q*s
    let v := |q*r - p*s|
    let z := seed A ((u*v : ℚ) : ℝ) |2*t|
    ‖z‖ = ((|B/A| : ℚ) : ℝ) ∧ ‖1+z‖ = ((|(u+v)/A| : ℚ) : ℝ) ∧
      ‖1-z‖ = ((|(u-v)/A| : ℚ) : ℝ) := by
  have ha : 0 < max (p*r - q*s) (q*r + p*s) :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨h₁, h₂⟩ := collision_seed h
  simpa only [Rat.cast_mul, Rat.cast_abs, Rat.cast_ofNat] using seed_norm_rat ha.ne' h₁ h₂

/-- For a triangle with base a, remaining sides b and c, area K and
twice-median m, these are the parameters for the inverse theorem. -/
theorem heron_parameters {R : Type*} [CommRing R] {a b c m K : R}
    (hm : m^2 = 2*b^2 + 2*c^2 - a^2)
    (hk : (a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c) = 16*K^2) :
    a^2 + m^2 = (b+c)^2 + (b-c)^2 ∧
    (4*K)^2 = a^2*m^2 - ((b+c)*(b-c))^2 ∧
    (b+c)*(b-c) = b^2-c^2 := by
  refine ⟨by rw [hm]; ring, ?_, by ring⟩
  rw [hm]
  linear_combination -hk

/-- If b > c and the median is shorter than half the base, the inverse
gives two distinct ratios, even after swapping a right triangle's legs.
The resulting parameters recover the sorted data up to scale. -/
theorem heron_collision {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {a b c m K : R} (ham : m < a) (hm : 0 < m) (hbc : c < b) (hc : 0 < c) (hk : 0 < K)
    (hmed : m^2 = 2*b^2 + 2*c^2 - a^2)
    (harea : (a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c) = 16*K^2) :
    let p := a + (b+c)
    let q := m + (b-c)
    let s := m - (b-c)
    let k := 2*p
    let t := 2*p^2*(4*K)
    0 < s ∧ s < q ∧ q < p ∧ q*(p+s) < p*(p-s) ∧
    rightArea p q * rightArea p s = t^2 ∧
    p*p - q*s = k*a ∧ q*p + p*s = k*m ∧
    p*p + q*s = k*(b+c) ∧ q*p - p*s = k*(b-c) ∧ 2*t = k^2*(4*K) := by
  obtain ⟨hs, hy, _⟩ := heron_parameters hmed harea
  obtain ⟨hs₀, _, hqp, hprod⟩ := seed_inverse (hm.trans ham) hm (sub_pos.mpr hbc).le
    (by linarith : b-c ≤ b+c) hs hy (by positivity)
  obtain ⟨e₁, e₂, e₃, e₄⟩ := collision_inverse hs
  have hlt : 2*(a+(b+c))*m < 2*(a+(b+c))*a :=
    mul_lt_mul_of_pos_left ham (by linarith)
  dsimp only
  exact ⟨hs₀, by linarith, hqp, by linarith, hprod, e₁, e₂, e₃, e₄, by ring⟩

/-- The projective rescaling in the inverse leaves the apex unchanged. -/
theorem seed_scale {k : ℝ} (hk : k ≠ 0) (A X Y : ℝ) :
    seed (k*A) (k^2*X) (k^2*Y) = seed A X Y := by
  apply Complex.ext <;> simp only [seed, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hk)]

end Clusters
