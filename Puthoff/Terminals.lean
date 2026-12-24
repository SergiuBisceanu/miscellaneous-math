import Mathlib

/-!
Two-terminal reduction for electrostatic polarizable vacuum.

The elliptic input in the paper is uniqueness for the weighted harmonic problem.
Here we prove the resulting algebra, the sharp obstruction on connected spaces,
and invertibility of the scalar quadrature. No elliptic regularity is assumed of
the abstract connected space.
-/

noncomputable section

open Set intervalIntegral MeasureTheory

namespace Puthoff.Terminals

/-- Squared reciprocal index along the weighted harmonic interpolation. -/
def poly (a b d t : ℝ) : ℝ :=
  (1 - t) * a ^ 2 + t * b ^ 2 - d ^ 2 * t * (1 - t)

theorem interpolate {a b u v t y φ : ℝ}
    (hφ : φ = (1 - t) * u + t * v)
    (h : y ^ 2 - φ ^ 2 = (1 - t) * (a ^ 2 - u ^ 2) + t * (b ^ 2 - v ^ 2)) :
    y ^ 2 = poly a b (v - u) t := by
  rw [hφ] at h
  unfold poly
  linarith only [h]

theorem complete_square (a b d t : ℝ) :
    poly a b d t = ((1 - t) * a - t * b) ^ 2 +
      ((a + b) ^ 2 - d ^ 2) * t * (1 - t) := by
  unfold poly
  ring

theorem positive_iff {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < poly a b d t) ↔ |d| < a + b := by
  have hp : 0 < a + b := add_pos ha hb
  constructor
  · intro h
    let t := a / (a + b)
    have ht : 0 < t := div_pos ha hp
    have hu : t < 1 := (div_lt_one hp).mpr (by linarith)
    have heq : (1 - t) * a - t * b = 0 := by
      dsimp [t]
      field_simp
      ring
    have hpos := h t ⟨ht.le,hu.le⟩
    rw [complete_square, heq, zero_pow (by decide : 2 ≠ 0), zero_add] at hpos
    have hdisc : 0 < (a + b) ^ 2 - d ^ 2 :=
      pos_of_mul_pos_left (pos_of_mul_pos_left hpos (by linarith)) ht.le
    nlinarith [sq_abs d, abs_nonneg d]
  · intro h t ht
    rcases ht.1.eq_or_lt with h0 | h0
    · subst t
      simpa [poly] using (sq_pos_of_pos ha)
    rcases ht.2.eq_or_lt with h1 | h1
    · subst t
      simpa [poly] using (sq_pos_of_pos hb)
    have hdisc : 0 < (a + b) ^ 2 - d ^ 2 := by
      nlinarith [sq_abs d, abs_nonneg d]
    rw [complete_square]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (mul_pos hdisc h0) (sub_pos.mpr h1))

/-- If the two weighted harmonic interpolations hold, no positive field
on a connected cell can reach or exceed the voltage threshold. -/
theorem voltage_bound {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    {t y φ : X → ℝ} {left right : X} (ht : Continuous t)
    (hl : t left = 0) (hr : t right = 1) (hy : ∀ x, 0 < y x)
    (hφ : ∀ x, φ x = (1 - t x) * u + t x * v)
    (hs : ∀ x, y x ^ 2 - φ x ^ 2 = (1 - t x) * (a ^ 2 - u ^ 2) +
      t x * (b ^ 2 - v ^ 2)) :
    |v - u| < a + b := by
  apply (positive_iff ha hb).mp
  intro s h
  have hi := intermediate_value_univ left right ht
  rw [hl, hr] at hi
  obtain ⟨x, rfl⟩ := hi h
  rw [← interpolate (hφ x) (hs x)]
  exact sq_pos_of_pos (hy x)


/-- The electrode intervals have a common reference potential exactly below the cutoff. -/
theorem common_potential {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∃ w : ℝ, |u - w| < a ∧ |v - w| < b) ↔ |v - u| < a + b := by
  simp only [abs_lt]
  constructor
  · rintro ⟨w, ⟨h₁,h₂⟩, h₃,h₄⟩
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    have hm : max (u - a) (v - b) < min (u + a) (v + b) := by
      exact max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    obtain ⟨w, hw, hw'⟩ := exists_between hm
    rw [max_lt_iff] at hw
    rw [lt_min_iff] at hw'
    exact ⟨w, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The bilinear pairing of the two unit vectors in the ambient quadric. -/
def pairing (a b d : ℝ) : ℝ := (a ^ 2 + b ^ 2 - d ^ 2) / (2 * a * b)

theorem pairing_iff {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -1 < pairing a b d ↔ |d| < a + b := by
  unfold pairing
  rw [lt_div_iff₀ (by positivity)]
  have hp := abs_nonneg d
  constructor <;> intro h <;> nlinarith [sq_abs d]

/-- The scalar integral whose composition with the interpolant is ordinary harmonic. -/
def J (a b d t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (poly a b d s)⁻¹

@[simp] theorem J_zero (a b d : ℝ) : J a b d 0 = 0 := by
  exact intervalIntegral.integral_same

theorem J_derivative {a b d t : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : |d| < a + b)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (J a b d) (poly a b d t)⁻¹ t := by
  have hp := (positive_iff ha hb).mpr hd
  have hc : Continuous (poly a b d) := by unfold poly; fun_prop
  have hI : ContinuousOn (fun s => (poly a b d s)⁻¹) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact hc.continuousOn.inv₀ (fun s hs => (hp s ⟨hs.1, hs.2.trans ht.2⟩).ne')
  have hm : Measurable (fun s => (poly a b d s)⁻¹) := hc.measurable.inv
  exact intervalIntegral.integral_hasDerivAt_right hI.intervalIntegrable
    hm.stronglyMeasurable.stronglyMeasurableAtFilter (hc.continuousAt.inv₀ (hp t ht).ne')

theorem J_continuous {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : |d| < a + b) :
    ContinuousOn (J a b d) (Icc 0 1) :=
  fun _ ht => (J_derivative ha hb hd ht).continuousAt.continuousWithinAt

theorem J_strictMono {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : |d| < a + b) :
    StrictMonoOn (J a b d) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) (J_continuous ha hb hd)
  intro x hx
  have h := interior_subset hx
  rw [(J_derivative ha hb hd h).deriv]
  exact inv_pos.mpr ((positive_iff ha hb).mpr hd x h)

/-- Every value of the ordinary harmonic coordinate has a unique admissible preimage. -/
theorem unique_preimage {a b d H : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : |d| < a + b)
    (hH : H ∈ Icc (0 : ℝ) 1) :
    ∃! t, t ∈ Icc (0 : ℝ) 1 ∧ J a b d t = J a b d 1 * H := by
  have hm := J_strictMono ha hb hd
  have hj : 0 < J a b d 1 := by
    simpa only [J_zero] using hm (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_lt_one
  have hx : J a b d 1 * H ∈ Icc (J a b d 0) (J a b d 1) :=
    ⟨by rw [J_zero]; exact mul_nonneg hj.le hH.1, mul_le_of_le_one_right hj.le hH.2⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one (J_continuous ha hb hd) hx
  exact ⟨t, ⟨ht, he⟩, fun s hs => hm.injOn hs.1 ht (hs.2.trans he.symm)⟩

/-- Differential response for any differentiable scalar interpolation along a path. -/
theorem flux {a b d x dT dH : ℝ} {T H : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : |d| < a + b)
    (h : ∀ s, J a b d (T s) = J a b d 1 * H s)
    (ht : T x ∈ Icc (0 : ℝ) 1) (hj : HasDerivAt T dT x) (hk : HasDerivAt H dH x) :
    (poly a b d (T x))⁻¹ * (d * dT) = d * J a b d 1 * dH := by
  have hj' : HasDerivAt (fun s => J a b d (T s)) ((poly a b d (T x))⁻¹ * dT) x :=
    (J_derivative ha hb hd ht).comp x hj
  rw [funext h] at hj'
  have he := hj'.unique (hk.const_mul (J a b d 1))
  linear_combination d * he

/-- Weighted Dirichlet uniqueness as the single elliptic input.  The functions
represented by W may include an insulating condition along any remaining walls. -/
theorem voltage_of_dirichlet_uniqueness
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {L R : Set X} (hL : L.Nonempty) (hR : R.Nonempty)
    {W : (X → ℝ) → Prop}
    (unique : ∀ f g : X → ℝ, W f → W g → EqOn f g (L ∪ R) → f = g)
    {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    {t y φ : X → ℝ} (ht : Continuous t) (hy : ∀ x, 0 < y x)
    (hl : ∀ x ∈ L, t x = 0 ∧ y x = a ∧ φ x = u)
    (hr : ∀ x ∈ R, t x = 1 ∧ y x = b ∧ φ x = v)
    (hw : ∀ i j : ℝ, W (fun x => (1 - t x) * i + t x * j))
    (hφ : W φ) (hs : W (fun x => y x ^ 2 - φ x ^ 2)) :
    |v - u| < a + b := by
  obtain ⟨l,h₀⟩ := hL
  obtain ⟨r,h₁⟩ := hR
  apply voltage_bound ha hb ht (hl l h₀).1 (hr r h₁).1 hy (φ := φ)
  · apply congrFun (unique _ _ hφ (hw u v) ?_)
    rintro x (hx | hx)
    · simp [(hl x hx).1, (hl x hx).2.2]
    · simp [(hr x hx).1, (hr x hx).2.2]
  · apply congrFun (unique _ _ hs (hw (a ^ 2 - u ^ 2) (b ^ 2 - v ^ 2)) ?_)
    rintro x (hx | hx)
    · simp [(hl x hx).1, (hl x hx).2.1, (hl x hx).2.2]
    · simp [(hr x hx).1, (hr x hx).2.1, (hr x hx).2.2]

/-- Chain rule algebra for the weighted harmonicity of y² − φ².
Here yy, yz and zz denote the three gradient inner products, ly and lz
are the Laplacians of y and φ. -/
theorem weighted_cancellation {y φ yy yz zz ly lz : ℝ}
    (hy : y * ly = yy + zz) (hφ : y * lz = 2 * yz) :
    y * (2 * y * ly + 2 * yy - 2 * φ * lz - 2 * zz) -
      2 * (2 * y * yy - 2 * φ * yz) = 0 := by
  linear_combination 2 * y * hy - 2 * φ * hφ

/-- Symmetric voltages ±sin α on electrodes with y = 1.
Here w is the ordinary harmonic coordinate normalized to ±1. -/
def secant (α w : ℝ) : ℝ := Real.cos α / Real.cos (α * w)

def potential (α w : ℝ) : ℝ := Real.cos α * Real.tan (α * w)

theorem endpoints {α : ℝ} (h : Real.cos α ≠ 0) :
    secant α (-1) = 1 ∧ secant α 1 = 1 ∧ potential α (-1) = -Real.sin α ∧
      potential α 1 = Real.sin α := by
  simp [secant, potential, Real.tan_eq_sin_div_cos, h]
  constructor <;> field_simp

theorem secant_pos {α w : ℝ} (ha : |α| < Real.pi / 2) (hw : |w| ≤ 1) :
    0 < secant α w := by
  have ht : |α * w| < Real.pi / 2 :=
    (abs_mul α w).trans_lt ((mul_le_of_le_one_right (abs_nonneg α) hw).trans_lt ha)
  exact div_pos (Real.cos_pos_of_mem_Ioo (abs_lt.mp ha))
    (Real.cos_pos_of_mem_Ioo (abs_lt.mp ht))

theorem secant_identity {α w : ℝ} (h : Real.cos (α * w) ≠ 0) :
    secant α w ^ 2 - potential α w ^ 2 = Real.cos α ^ 2 := by
  unfold secant potential
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  linear_combination -(Real.cos α ^ 2) * Real.sin_sq_add_cos_sq (α * w)

/-- The scaled derivative of the electric potential is constant. -/
theorem secant_response {α w : ℝ} (ha : Real.cos α ≠ 0) (h : Real.cos (α * w) ≠ 0) :
    deriv (potential α) w / secant α w ^ 2 = α / Real.cos α := by
  have ht : HasDerivAt (fun z : ℝ => α * z) α w := by
    simpa using (hasDerivAt_id' w).const_mul α
  have hp := ((Real.hasDerivAt_tan h).comp w ht).const_mul (Real.cos α)
  unfold secant
  change deriv (fun z => Real.cos α * (Real.tan ∘ fun r : ℝ => α * r) z) w / _ = _
  rw [hp.deriv]
  field_simp

/-- In a finite family a single common potential exists exactly when every
pair passes the two-terminal test. This is the interval case of Helly's theorem. -/
theorem finite_common_potential {ι : Type*} [Fintype ι] [Nonempty ι]
    (a u : ι → ℝ) :
    (∃ w : ℝ, ∀ i, |u i - w| < a i) ↔
      ∀ i j, |u j - u i| < a i + a j := by
  simp only [abs_lt]
  constructor
  · rintro ⟨w, hw⟩ i j
    constructor <;> linarith [hw i, hw j]
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun i => u i - a i) Finset.univ_nonempty
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
      (fun j => u j + a j) Finset.univ_nonempty
    have hij : u i - a i < u j + a j := by linarith [h i j]
    obtain ⟨w, hw, hw'⟩ := exists_between hij
    refine ⟨w, fun k => ?_⟩
    constructor <;> linarith [hi k (Finset.mem_univ _), hj k (Finset.mem_univ _)]

/-- Infinitesimal change of variables to the ambient pairing kernel.
The variable r = t b / ((1-t)a) maps the open interval onto the positive ray. -/
theorem kernel_substitution {a b d t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t < 1) :
    let r := t * b / ((1 - t) * a)
    let dr := b / ((1 - t) ^ 2 * a)
    dr * poly a b d t = a * b * (r ^ 2 + 2 * pairing a b d * r + 1) := by
  have hp : 0 < 1 - t := sub_pos.mpr ht
  dsimp [poly, pairing]
  field_simp
  ring

end Puthoff.Terminals
