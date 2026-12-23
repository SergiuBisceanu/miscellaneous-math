import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Abel

/-!
# Reconstructing a matrix from two overlapping traces

The visible sets are `O ⊔ X` and `O ⊔ Y`. The two additional parameters are
the exit blocks from `X` into `Y` and from `Y` into `X`, before hitting `O`.
All results here are algebraic. Nonnegativity of the reconstructed entries
is a separate condition.
-/

namespace MarkovTraces.Blocks

/-- A trace on the common set and one private set, in that order. -/
structure View (O X : Type*) where
  D : Matrix O O ℝ
  C : Matrix O X ℝ
  E : Matrix X O ℝ
  A : Matrix X X ℝ

/-- A candidate common extension in the order `O, X, Y`. -/
@[ext]
structure Extension (O X Y : Type*) where
  d : Matrix O O ℝ
  p : Matrix O X ℝ
  q : Matrix O Y ℝ
  e : Matrix X O ℝ
  a : Matrix X X ℝ
  z : Matrix X Y ℝ
  g : Matrix Y O ℝ
  w : Matrix Y X ℝ
  b : Matrix Y Y ℝ

variable {O X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- First-hit data for two prescribed views, with the same trace `T` on `O`. -/
structure Compatible (K : View O X) (L : View O Y)
    (u : Matrix X O ℝ) (v : Matrix Y O ℝ) (T : Matrix O O ℝ) : Prop where
  invX : IsUnit (1 - K.A).det
  invY : IsUnit (1 - L.A).det
  hitX : K.E = (1 - K.A) * u
  hitY : L.E = (1 - L.A) * v
  commonX : T = K.D + K.C * u
  commonY : T = L.D + L.C * v

/-- The two Schur trace equations, written one block at a time. The cross
parameters `R, S` are the actual exit blocks of the candidate. -/
structure HasTraces (K : View O X) (L : View O Y) (M : Extension O X Y)
    (R : Matrix X Y ℝ) (S : Matrix Y X ℝ) : Prop where
  invX : IsUnit (1 - M.a).det
  invY : IsUnit (1 - M.b).det
  exitX : R = (1 - M.a)⁻¹ * M.z
  exitY : S = (1 - M.b)⁻¹ * M.w
  dx : K.D = M.d + M.q * ((1 - M.b)⁻¹ * M.g)
  cx : K.C = M.p + M.q * S
  ex : K.E = M.e + M.z * ((1 - M.b)⁻¹ * M.g)
  ax : K.A = M.a + M.z * S
  dy : L.D = M.d + M.p * ((1 - M.a)⁻¹ * M.e)
  cy : L.C = M.q + M.p * R
  ey : L.E = M.g + M.w * ((1 - M.a)⁻¹ * M.e)
  ay : L.A = M.b + M.w * R

/-- Nine reconstruction equations, with no inverses of unknown blocks. -/
structure Reconstructs (K : View O X) (L : View O Y)
    (u : Matrix X O ℝ) (v : Matrix Y O ℝ) (T : Matrix O O ℝ)
    (M : Extension O X Y) (R : Matrix X Y ℝ) (S : Matrix Y X ℝ) : Prop where
  cx : K.C = M.p + M.q * S
  cy : L.C = M.q + M.p * R
  ax : 1 - K.A = (1 - M.a) * (1 - R * S)
  ay : 1 - L.A = (1 - M.b) * (1 - S * R)
  d : M.d = T - M.p * u - M.q * v
  e : M.e = (1 - M.a) * (u - R * v)
  g : M.g = (1 - M.b) * (v - S * u)
  z : M.z = (1 - M.a) * R
  w : M.w = (1 - M.b) * S

variable {K : View O X} {L : View O Y} {M : Extension O X Y}
  {R : Matrix X Y ℝ} {S : Matrix Y X ℝ}
  {u : Matrix X O ℝ} {v : Matrix Y O ℝ} {T : Matrix O O ℝ}

omit [Fintype Y] [DecidableEq Y] in
private lemma units_of_factor {A B C : Matrix X X ℝ}
    (h : IsUnit A.det) (hf : A = B * C) : IsUnit B.det ∧ IsUnit C.det := by
  rwa [hf, Matrix.det_mul, IsUnit.mul_iff] at h

omit [Fintype Y] [DecidableEq Y] in
private lemma cancel_left {J : Matrix X X ℝ} {x y : Matrix X O ℝ}
    (h : IsUnit J.det) (he : J * x = J * y) : x = y := by
  have hh := congrArg (fun t => J⁻¹ * t) he
  simpa only [Matrix.nonsing_inv_mul_cancel_left J _ h] using hh

omit [DecidableEq Y] in
private lemma factor_iff {A a : Matrix X X ℝ} :
    A = a + (1 - a) * R * S ↔ 1 - A = (1 - a) * (1 - R * S) := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← sub_add_eq_sub_sub]
  exact (sub_right_inj).symm

omit [DecidableEq Y] in
private lemma first_step {J : Matrix X X ℝ} {e x : Matrix X O ℝ} {y : Matrix Y O ℝ}
    (hJ : IsUnit J.det) (hx : x = J⁻¹ * e)
    (he : J * (1 - R * S) * u = e + J * R * y) :
    x + R * y = (1 - R * S) * u := by
  apply cancel_left hJ
  rw [Matrix.mul_add, hx, Matrix.mul_nonsing_inv_cancel_left _ _ hJ,
    ← Matrix.mul_assoc J, ← Matrix.mul_assoc J, he]

private lemma solve_exits {x : Matrix X O ℝ} {y : Matrix Y O ℝ}
    (h : IsUnit (1 - R * S).det)
    (hx : x + R * y = (1 - R * S) * u)
    (hy : y + S * x = (1 - S * R) * v) :
    x = u - R * v := by
  apply cancel_left h
  calc
    _ = (x + R * y) - R * (y + S * x) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_add]
      abel
    _ = _ := by
      rw [hx, hy]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]

/-- A version using only first-step equations. Here `x,y` describe exits
directly into the overlap, while `R,S` describe exits into the other private
set. The definition has no implicit nonsingularity requirement. -/
structure ExitEquations (K : View O X) (L : View O Y) (M : Extension O X Y)
    (R : Matrix X Y ℝ) (S : Matrix Y X ℝ) (x : Matrix X O ℝ) (y : Matrix Y O ℝ) : Prop where
  z : M.z = (1 - M.a) * R
  w : M.w = (1 - M.b) * S
  e : M.e = (1 - M.a) * x
  g : M.g = (1 - M.b) * y
  dx : K.D = M.d + M.q * y
  cx : K.C = M.p + M.q * S
  ex : K.E = M.e + M.z * y
  ax : K.A = M.a + M.z * S
  dy : L.D = M.d + M.p * x
  cy : L.C = M.q + M.p * R
  ey : L.E = M.g + M.w * x
  ay : L.A = M.b + M.w * R

/-- Both factorizations hold even when the matrices are singular. -/
theorem ExitEquations.factors {x : Matrix X O ℝ} {y : Matrix Y O ℝ}
    (h : ExitEquations K L M R S x y) :
    1 - K.A = (1 - M.a) * (1 - R * S) ∧
    1 - L.A = (1 - M.b) * (1 - S * R) :=
  ⟨factor_iff.mp (h.ax.trans (by rw [h.z])), factor_iff.mp (h.ay.trans (by rw [h.w]))⟩

/-- Invertibility for the two input traces alone forces invertibility for
the candidate and the round-trip factors. -/
theorem exitEquations_iff_hasTraces (hK : IsUnit (1 - K.A).det)
    (hL : IsUnit (1 - L.A).det) :
    (∃ x y, ExitEquations K L M R S x y) ↔ HasTraces K L M R S := by
  constructor
  · rintro ⟨x, y, h⟩
    have ha := (units_of_factor hK h.factors.1).1
    have hb := (units_of_factor hL h.factors.2).1
    have hx : (1 - M.a)⁻¹ * M.e = x := by
      rw [h.e, Matrix.nonsing_inv_mul_cancel_left _ _ ha]
    have hy : (1 - M.b)⁻¹ * M.g = y := by
      rw [h.g, Matrix.nonsing_inv_mul_cancel_left _ _ hb]
    refine ⟨ha, hb, ?_, ?_, ?_, h.cx, ?_, h.ax, ?_, h.cy, ?_, h.ay⟩
    · rw [h.z, Matrix.nonsing_inv_mul_cancel_left _ _ ha]
    · rw [h.w, Matrix.nonsing_inv_mul_cancel_left _ _ hb]
    · rw [hy, h.dx]
    · rw [hy, h.ex]
    · rw [hx, h.dy]
    · rw [hx, h.ey]
  · intro h
    refine ⟨(1 - M.a)⁻¹ * M.e, (1 - M.b)⁻¹ * M.g, ?_, ?_, ?_, ?_,
      h.dx, h.cx, h.ex, h.ax, h.dy, h.cy, h.ey, h.ay⟩
    · rw [h.exitX, Matrix.mul_nonsing_inv_cancel_left _ _ h.invX]
    · rw [h.exitY, Matrix.mul_nonsing_inv_cancel_left _ _ h.invY]
    · rw [Matrix.mul_nonsing_inv_cancel_left _ _ h.invX]
    · rw [Matrix.mul_nonsing_inv_cancel_left _ _ h.invY]

/-- If the entrance laws satisfy the first-exit identities, reconstruction
uses only addition and multiplication. No determinant assumptions are needed. -/
theorem exitEquations_iff_reconstructs_of_hits {x : Matrix X O ℝ} {y : Matrix Y O ℝ}
    (hx : u = x + R * v) (hy : v = y + S * u)
    (he : K.E = (1 - K.A) * u) (hg : L.E = (1 - L.A) * v)
    (ht : T = K.D + K.C * u) (ht' : T = L.D + L.C * v) :
    ExitEquations K L M R S x y ↔ Reconstructs K L u v T M R S := by
  have hu : x = u - R * v := eq_sub_iff_add_eq.mpr hx.symm
  have hv : y = v - S * u := eq_sub_iff_add_eq.mpr hy.symm
  constructor
  · intro h
    refine ⟨h.cx, h.cy, h.factors.1, h.factors.2, ?_, ?_, ?_, h.z, h.w⟩
    · rw [ht, h.dx, h.cx, hv, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]
      abel
    · rw [h.e, hu]
    · rw [h.g, hv]
  · intro h
    refine ⟨h.z, h.w, by rw [hu, h.e], by rw [hv, h.g], ?_, h.cx, ?_, ?_, ?_, h.cy, ?_, ?_⟩
    · rw [hv, h.d, ht, h.cx, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]
      abel
    · rw [hv, he, h.ax, h.e, h.z]
      simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul]
      abel
    · rw [h.z]
      exact factor_iff.mpr h.ax
    · rw [hu, h.d, ht', h.cy, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]
      abel
    · rw [hu, hg, h.ay, h.g, h.w]
      simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul]
      abel
    · rw [h.w]
      exact factor_iff.mpr h.ay

theorem HasTraces.reconstructs (hc : Compatible K L u v T) (h : HasTraces K L M R S) :
    Reconstructs K L u v T M R S := by
  have hz : M.z = (1 - M.a) * R := by
    rw [h.exitX, Matrix.mul_nonsing_inv_cancel_left _ _ h.invX]
  have hw : M.w = (1 - M.b) * S := by
    rw [h.exitY, Matrix.mul_nonsing_inv_cancel_left _ _ h.invY]
  have hax := factor_iff.mp (h.ax.trans (by rw [hz]))
  have hay := factor_iff.mp (h.ay.trans (by rw [hw]))
  have hx := first_step h.invX (R := R) (S := S) (u := u)
    (y := (1 - M.b)⁻¹ * M.g) (e := M.e) rfl (by rw [← hax, ← hc.hitX, ← hz, h.ex])
  have hy := first_step h.invY (R := S) (S := R) (u := v)
    (y := (1 - M.a)⁻¹ * M.e) (e := M.g) rfl (by rw [← hay, ← hc.hitY, ← hw, h.ey])
  have hu := solve_exits (units_of_factor hc.invX hax).2 hx hy
  have hv := solve_exits (units_of_factor hc.invY hay).2 hy hx
  refine ⟨h.cx, h.cy, hax, hay, ?_, ?_, ?_, hz, hw⟩
  · rw [hc.commonX, h.dx, h.cx, hv, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]
    abel
  · rw [← hu, Matrix.mul_nonsing_inv_cancel_left _ _ h.invX]
  · rw [← hv, Matrix.mul_nonsing_inv_cancel_left _ _ h.invY]

theorem Reconstructs.hasTraces (hc : Compatible K L u v T)
    (h : Reconstructs K L u v T M R S) : HasTraces K L M R S := by
  apply (exitEquations_iff_hasTraces hc.invX hc.invY).mp
  refine ⟨u - R * v, v - S * u, ?_⟩
  exact (exitEquations_iff_reconstructs_of_hits (sub_add_cancel _ _).symm
    (sub_add_cancel _ _).symm hc.hitX hc.hitY hc.commonX hc.commonY).mpr h

/-- The trace and reconstruction systems are equivalent for arbitrary block sizes. -/
theorem hasTraces_iff_reconstructs (hc : Compatible K L u v T) :
    HasTraces K L M R S ↔ Reconstructs K L u v T M R S :=
  ⟨HasTraces.reconstructs hc, Reconstructs.hasTraces hc⟩

/-- The explicit candidate for prescribed cross exits. -/
noncomputable def assemble (K : View O X) (L : View O Y)
    (u : Matrix X O ℝ) (v : Matrix Y O ℝ) (T : Matrix O O ℝ)
    (R : Matrix X Y ℝ) (S : Matrix Y X ℝ) : Extension O X Y :=
  let U := (1 - R * S)⁻¹
  let V := (1 - S * R)⁻¹
  let J := (1 - K.A) * U
  let B := (1 - L.A) * V
  let p := (K.C - L.C * S) * U
  let q := (L.C - K.C * R) * V
  ⟨T - p * u - q * v, p, q, J * (u - R * v), 1 - J, J * R,
    B * (v - S * u), B * S, 1 - B⟩

omit [Fintype Y] [DecidableEq Y] in
private lemma cancel_right {J : Matrix X X ℝ} {x y : Matrix O X ℝ}
    (h : IsUnit J.det) (he : x * J = y * J) : x = y := by
  have hh := congrArg (fun t => t * J⁻¹) he
  simpa only [Matrix.mul_nonsing_inv_cancel_right J _ h] using hh

private lemma recover_row {C : Matrix O X ℝ} {F : Matrix O Y ℝ}
    {p : Matrix O X ℝ} {q : Matrix O Y ℝ}
    (h : IsUnit (1 - R * S).det)
    (hp : p * (1 - R * S) = C - F * S)
    (hq : q * (1 - S * R) = F - C * R) :
    C = p + q * S := by
  apply cancel_right h
  have hs : S * (1 - R * S) = (1 - S * R) * S := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  rw [Matrix.add_mul, hp, Matrix.mul_assoc q, hs, ← Matrix.mul_assoc q, hq,
    Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
  abel

theorem assemble_reconstructs (K : View O X) (L : View O Y)
    (u : Matrix X O ℝ) (v : Matrix Y O ℝ) (T : Matrix O O ℝ)
    (h : IsUnit (1 - R * S).det) :
    Reconstructs K L u v T (assemble K L u v T R S) R S := by
  have h' : IsUnit (1 - S * R).det := by rwa [Matrix.det_one_sub_mul_comm]
  have hp := Matrix.nonsing_inv_mul_cancel_right _ (K.C - L.C * S) h
  have hq := Matrix.nonsing_inv_mul_cancel_right _ (L.C - K.C * R) h'
  refine ⟨recover_row h hp hq, recover_row h' hq hp, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [assemble, sub_sub_cancel, Matrix.nonsing_inv_mul_cancel_right _ _ h]
  · simp only [assemble, sub_sub_cancel, Matrix.nonsing_inv_mul_cancel_right _ _ h']
  all_goals simp only [assemble, sub_sub_cancel]

omit [DecidableEq Y] in
private lemma solve_row {C : Matrix O X ℝ} {F : Matrix O Y ℝ}
    {p : Matrix O X ℝ} {q : Matrix O Y ℝ}
    (h : IsUnit (1 - R * S).det)
    (hc : C = p + q * S) (hf : F = q + p * R) :
    p = (C - F * S) * (1 - R * S)⁻¹ := by
  have he : C - F * S = p * (1 - R * S) := by
    rw [hc, hf, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [he, Matrix.mul_nonsing_inv_cancel_right _ _ h]

omit [Fintype Y] [DecidableEq Y] in
private lemma solve_factor {A J B : Matrix X X ℝ}
    (h : IsUnit B.det) (hf : A = J * B) : J = A * B⁻¹ := by
  rw [hf, Matrix.mul_nonsing_inv_cancel_right _ _ h]

theorem Reconstructs.eq_assemble (hc : Compatible K L u v T)
    (h : Reconstructs K L u v T M R S) : M = assemble K L u v T R S := by
  have hx := (units_of_factor hc.invX h.ax).2
  have hy := (units_of_factor hc.invY h.ay).2
  have hp := solve_row hx h.cx h.cy
  have hq := solve_row hy h.cy h.cx
  have hJ := solve_factor hx h.ax
  have hB := solve_factor hy h.ay
  apply Extension.ext
  · rw [h.d, hp, hq]
    rfl
  · exact hp
  · exact hq
  · rw [h.e, hJ]
    rfl
  · exact sub_right_inj.mp (hJ.trans (sub_sub_cancel 1 _).symm)
  · rw [h.z, hJ]
    rfl
  · rw [h.g, hB]
    rfl
  · rw [h.w, hB]
    rfl
  · exact sub_right_inj.mp (hB.trans (sub_sub_cancel 1 _).symm)

/-- No regularity assumption on the exit parameters is needed in the forward
direction. A solution forces the two resolvents to exist. -/
theorem hasTraces_iff_eq_assemble (hc : Compatible K L u v T) :
    HasTraces K L M R S ↔
      IsUnit (1 - R * S).det ∧ M = assemble K L u v T R S := by
  rw [hasTraces_iff_reconstructs hc]
  constructor
  · intro h
    exact ⟨(units_of_factor hc.invX h.ax).2, h.eq_assemble hc⟩
  · rintro ⟨hx, rfl⟩
    exact assemble_reconstructs K L u v T hx

/-- At fixed exit parameters there is exactly one algebraic solution if and
only if the round-trip resolvent exists. -/
theorem existsUnique_extension_iff (hc : Compatible K L u v T) :
    (∃! N, HasTraces K L N R S) ↔ IsUnit (1 - R * S).det := by
  constructor
  · rintro ⟨N, hN, _⟩
    exact ((hasTraces_iff_eq_assemble hc).mp hN).1
  · intro hx
    refine ⟨assemble K L u v T R S, (hasTraces_iff_eq_assemble hc).mpr ⟨hx, rfl⟩, ?_⟩
    intro N hN
    exact ((hasTraces_iff_eq_assemble hc).mp hN).2

/-- Entrywise nonnegativity on the nine blocks. -/
def Extension.Nonneg (N : Extension O X Y) : Prop :=
  (∀ i j, 0 ≤ N.d i j) ∧ (∀ i j, 0 ≤ N.p i j) ∧ (∀ i j, 0 ≤ N.q i j) ∧
  (∀ i j, 0 ≤ N.e i j) ∧ (∀ i j, 0 ≤ N.a i j) ∧ (∀ i j, 0 ≤ N.z i j) ∧
  (∀ i j, 0 ≤ N.g i j) ∧ (∀ i j, 0 ≤ N.w i j) ∧ (∀ i j, 0 ≤ N.b i j)

open scoped Matrix

variable [Fintype O]

/-- Both block rows have sum one. -/
def View.Normalized (P : View O X) : Prop :=
  P.D *ᵥ 1 + P.C *ᵥ 1 = 1 ∧ P.E *ᵥ 1 + P.A *ᵥ 1 = 1

/-- All three block rows have sum one. -/
def Extension.Normalized (N : Extension O X Y) : Prop :=
  N.d *ᵥ 1 + N.p *ᵥ 1 + N.q *ᵥ 1 = 1 ∧
  N.e *ᵥ 1 + N.a *ᵥ 1 + N.z *ᵥ 1 = 1 ∧
  N.g *ᵥ 1 + N.w *ᵥ 1 + N.b *ᵥ 1 = 1

omit [Fintype Y] [DecidableEq Y] in
private lemma hit_normalized (hk : K.Normalized) (hi : IsUnit (1 - K.A).det)
    (he : K.E = (1 - K.A) * u) : u *ᵥ 1 = 1 := by
  apply Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_iff_isUnit_det _ |>.mpr hi)
  rw [Matrix.mulVec_mulVec, ← he, Matrix.sub_mulVec, Matrix.one_mulVec]
  exact eq_sub_iff_add_eq.mpr hk.2

omit [DecidableEq Y] in
private lemma private_normalized {a : Matrix X X ℝ}
    (hu : u *ᵥ 1 = 1) (hv : v *ᵥ 1 = 1) :
    ((1 - a) * (u - R * v)) *ᵥ 1 + a *ᵥ 1 + ((1 - a) * R) *ᵥ 1 = 1 := by
  simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, hu, hv, Matrix.one_mulVec,
    Matrix.mulVec_sub]
  abel

/-- Row sums need no separate test on the reconstructed matrix. -/
theorem Reconstructs.normalized (hc : Compatible K L u v T)
    (hk : K.Normalized) (hl : L.Normalized) (h : Reconstructs K L u v T M R S) :
    M.Normalized := by
  have hu := hit_normalized hk hc.invX hc.hitX
  have hv := hit_normalized hl hc.invY hc.hitY
  have ht : T *ᵥ 1 = 1 := by
    rw [hc.commonX, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hu, hk.1]
  refine ⟨?_, ?_, ?_⟩
  · rw [h.d, Matrix.sub_mulVec, Matrix.sub_mulVec, ht, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hu, hv]
    abel
  · rw [h.e, h.z]
    exact private_normalized hu hv
  · rw [h.g, h.w]
    rw [add_right_comm]
    exact private_normalized hv hu

/-- At fixed exit parameters, a stochastic solution of the first-step
equations exists exactly when the explicit candidate is defined and nonnegative. -/
theorem stochastic_extension_iff (hc : Compatible K L u v T)
    (hk : K.Normalized) (hl : L.Normalized) :
    (∃ N : Extension O X Y, N.Nonneg ∧ N.Normalized ∧
      ∃ x y, ExitEquations K L N R S x y) ↔
    IsUnit (1 - R * S).det ∧ (assemble K L u v T R S).Nonneg := by
  constructor
  · rintro ⟨N, hn, _, hex⟩
    have h := (exitEquations_iff_hasTraces hc.invX hc.invY).mp hex
    obtain ⟨hx, rfl⟩ := (hasTraces_iff_eq_assemble hc).mp h
    exact ⟨hx, hn⟩
  · rintro ⟨hx, hn⟩
    have h := assemble_reconstructs K L u v T hx
    exact ⟨_, hn, h.normalized hc hk hl,
      (exitEquations_iff_hasTraces hc.invX hc.invY).mpr (h.hasTraces hc)⟩

end MarkovTraces.Blocks
