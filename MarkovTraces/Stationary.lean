import MarkovTraces.Blocks
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Stationary rows of two overlapping traces. The weights on their common
states are kept at the same scale until the last normalization. -/

namespace MarkovTraces.Blocks

open scoped Matrix

variable {O X Y : Type*} [Fintype O] [Fintype X] [Fintype Y]

/-- Row stationarity, with no normalization of the two weights. -/
def View.Stationary (K : View O X) (o : O → ℝ) (x : X → ℝ) : Prop :=
  o ᵥ* K.D + x ᵥ* K.E = o ∧ o ᵥ* K.C + x ᵥ* K.A = x

/-- The three block coordinates of row stationarity. -/
def Extension.Stationary (M : Extension O X Y) (o : O → ℝ) (x : X → ℝ) (y : Y → ℝ) : Prop :=
  o ᵥ* M.d + x ᵥ* M.e + y ᵥ* M.g = o ∧
  o ᵥ* M.p + x ᵥ* M.a + y ᵥ* M.w = x ∧
  o ᵥ* M.q + x ᵥ* M.z + y ᵥ* M.b = y

private lemma balance [DecidableEq X] (A : Matrix X X ℝ) (h : IsUnit (1 - A).det)
    (b x : X → ℝ) : b + x ᵥ* A = x ↔ b ᵥ* (1 - A)⁻¹ = x := by
  have eq : b + x ᵥ* A = x ↔ b = x ᵥ* (1 - A) := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, eq_sub_iff_add_eq]
  rw [eq]
  constructor
  · intro hb
    rw [hb, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ h, Matrix.vecMul_one]
  · intro hb
    rw [← hb, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ h, Matrix.vecMul_one]

variable [DecidableEq X] [DecidableEq Y]
    {K : View O X} {L : View O Y} {M : Extension O X Y}
    {R : Matrix X Y ℝ} {S : Matrix Y X ℝ} {o : O → ℝ} {x : X → ℝ} {y : Y → ℝ}

/-- Restriction to one view loses no information about a stationary row.
The omitted weights are recovered by its private resolvent. -/
theorem HasTraces.stationary_left_iff (h : HasTraces K L M R S) :
    M.Stationary o x y ↔ K.Stationary o x ∧
      (o ᵥ* M.q + x ᵥ* M.z) ᵥ* (1 - M.b)⁻¹ = y := by
  rw [Extension.Stationary, balance M.b h.invY, ← and_assoc]
  apply and_congr_left
  intro hy
  rw [← hy, View.Stationary, h.dx, h.ex, h.cx, h.ax, h.exitY]
  simp only [Matrix.vecMul_add, Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]
  apply and_congr <;> apply iff_of_eq <;> congr 1 <;> abel

theorem HasTraces.stationary_right_iff (h : HasTraces K L M R S) :
    M.Stationary o x y ↔ L.Stationary o y ∧
      (o ᵥ* M.p + y ᵥ* M.w) ᵥ* (1 - M.a)⁻¹ = x := by
  rw [Extension.Stationary, add_right_comm (o ᵥ* M.p), balance M.a h.invX,
    ← and_assoc, and_right_comm]
  apply and_congr_left
  intro hx
  rw [← hx, View.Stationary, h.dy, h.ey, h.cy, h.ay, h.exitX]
  simp only [Matrix.vecMul_add, Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]
  apply and_congr <;> apply iff_of_eq <;> congr 1 <;> abel

/-- Stationary weights restrict to stationary weights on both labelled views. -/
theorem HasTraces.stationary_restrict (h : HasTraces K L M R S) (hm : M.Stationary o x y) :
    K.Stationary o x ∧ L.Stationary o y :=
  ⟨(h.stationary_left_iff.mp hm).1, (h.stationary_right_iff.mp hm).1⟩

/-- For the converse it is enough that the second input's private
resolvent exists. Its shared weights then determine the remaining ones. -/
theorem HasTraces.stationary_iff (h : HasTraces K L M R S) (hl : IsUnit (1 - L.A).det) :
    M.Stationary o x y ↔ K.Stationary o x ∧ L.Stationary o y := by
  refine ⟨h.stationary_restrict, ?_⟩
  rintro ⟨hk, hL⟩
  let z := (o ᵥ* M.q + x ᵥ* M.z) ᵥ* (1 - M.b)⁻¹
  have hz : M.Stationary o x z := h.stationary_left_iff.mpr ⟨hk, rfl⟩
  have h₁ := (balance L.A hl _ _).mp (h.stationary_restrict hz).2.2
  have h₂ := (balance L.A hl _ _).mp hL.2
  exact (h₁.symm.trans h₂) ▸ hz

/-- If the retained sets have masses p and q, and their overlap has
conditional masses a and b, its original mass is determined. -/
theorem overlap_mass {a b m p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hp : m = a*p) (hq : m = b*q) (hunion : 1 = p + q - m) :
    m = a*b / (a + b - a*b) := by
  have he : m * (a + b - a*b) = a*b := by
    linear_combination b * hp + a * hq - a * b * hunion
  have hd : 0 < a + b - a*b := pos_of_mul_pos_right (he.symm ▸ mul_pos ha hb) hm.le
  exact (eq_div_iff hd.ne').mpr he

omit [DecidableEq X] in
theorem View.Stationary.scale (h : K.Stationary o x) (t : ℝ) :
    K.Stationary (t • o) (t • x) := by
  simp only [View.Stationary, Matrix.smul_vecMul, ← smul_add, h.1, h.2, and_self]

/-- Glue two stationary probability rows whose conditional distributions agree
on the overlap. The result is stationary for every completion of the views. -/
theorem HasTraces.stationary_glue (h : HasTraces K L M R S) (hl : IsUnit (1 - L.A).det)
    {t : O → ℝ} {a b : ℝ} (hk : K.Stationary o x) (hL : L.Stationary t y)
    (ho : 0 ≤ o) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 < a) (hb : 0 < b) (ha' : ∑ i, o i = a) (hb' : ∑ i, t i = b)
    (hp : (∑ i, o i) + (∑ i, x i) = 1) (hq : (∑ i, t i) + (∑ i, y i) = 1)
    (agree : b • o = a • t) :
    let p := b / (a + b - a*b)
    let q := a / (a + b - a*b)
    M.Stationary (p • o) (p • x) (q • y) ∧
      0 ≤ p • o ∧ 0 ≤ p • x ∧ 0 ≤ q • y ∧
      ((∑ i, (p • o) i) + (∑ i, (p • x) i) + (∑ i, (q • y) i) = 1) ∧
      ∑ i, (p • o) i = a*b / (a + b - a*b) := by
  intro p q
  have hd : 0 < a + b - a*b := by
    have hu : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
    linarith [mul_nonneg (show 0 ≤ 1 - a by linarith) hb.le]
  have h₁ : 0 < p := div_pos hb hd
  have h₂ : 0 < q := div_pos ha hd
  have eq : p • o = q • t := by
    unfold p q
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, agree]
  refine ⟨(h.stationary_iff hl).mpr ⟨hk.scale p, eq.symm ▸ hL.scale q⟩,
    smul_nonneg h₁.le ho, smul_nonneg h₁.le hx, smul_nonneg h₂.le hy, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← mul_add, hp, mul_one]
    rw [hb'] at hq
    unfold p q
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']
    linear_combination a * hq
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha']
    unfold p
    rw [div_mul_eq_mul_div, mul_comm b a]

end MarkovTraces.Blocks
