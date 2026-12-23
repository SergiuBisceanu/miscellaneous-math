import MarkovTraces.Exit
import MarkovTraces.Blocks

/-! The inverse-free test, with first exits interpreted as sums of paths.
The residual matrices describe exits directly to the shared set. -/
namespace MarkovTraces.Blocks

variable {X Y O : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype O]

/-- Every column gives the probability of exiting through that state, including
the possibility of arbitrarily long or nonterminating private excursions. -/
def Sums {J : Type} (A : Matrix X X ℝ) (B Z : Matrix X J ℝ) : Prop :=
  ∀ j i, HasSum (fun n => Exit.term A (fun k => B k j) n i) (Z i j)

def Vanishes {J : Type} (A : Matrix X X ℝ) (Z : Matrix X J ℝ) : Prop :=
  ∀ j, Exit.TrapRule A (fun k => Z k j)

omit [DecidableEq X] in
theorem sums_iff {J : Type} {A : Matrix X X ℝ} {B Z : Matrix X J ℝ}
    (hn : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (hs : ∀ i j, B i j + ∑ k, A i k ≤ 1) :
    Sums A B Z ↔ (∀ i j, Z i j = B i j + ∑ k, A i k * Z k j) ∧ Vanishes A Z := by
  constructor
  · intro h
    have facts (j : J) : (∀ i, Z i j = B i j + ∑ k, A i k * Z k j) ∧
        Exit.TrapRule A (fun k => Z k j) := by
      obtain ⟨x, ⟨hx, tx, sx⟩, _⟩ := Exit.exit_series hn
        (fun i => hb i j) (fun i => hs i j)
      have ex : (fun k => Z k j) = x := funext fun i => (h j i).unique (sx i)
      subst x
      exact ⟨hx, tx⟩
    exact ⟨fun i j => (facts j).1 i, fun j => (facts j).2⟩
  · rintro ⟨eq, z⟩ j i
    exact Exit.hasSum_of_trap_rule hn (fun i => hb i j) (fun i => hs i j)
      (fun i => eq i j) (z j) i

private theorem sums_of_eq {J : Type} {A : Matrix X X ℝ} {B Z : Matrix X J ℝ}
    (hn : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (hs : ∀ i j, B i j + ∑ k, A i k ≤ 1) (he : B = (1 - A) * Z) :
    Sums A B Z ↔ Vanishes A Z := by
  rw [sums_iff hn hb hs, and_iff_right_iff_imp]
  intro _ i j
  rw [he, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, sub_add_cancel]

open scoped Matrix

omit [DecidableEq X] [DecidableEq Y] in
private theorem entry_sum {A : Matrix X X ℝ} {B : Matrix X O ℝ} {C : Matrix X Y ℝ}
    (hb : ∀ i j, 0 ≤ B i j) (hc : ∀ i j, 0 ≤ C i j)
    (hs : B *ᵥ 1 + A *ᵥ 1 + C *ᵥ 1 ≤ 1) :
    (∀ i j, B i j + ∑ k, A i k ≤ 1) ∧ (∀ i j, C i j + ∑ k, A i k ≤ 1) := by
  have e (i : X) := hs i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at e
  constructor
  · intro i j
    have h := Finset.single_le_sum (f := B i) (fun k _ => hb i k) (Finset.mem_univ j)
    linarith [e i, show 0 ≤ ∑ k, C i k from Finset.sum_nonneg fun k _ => hc i k]
  · intro i j
    have h := Finset.single_le_sum (f := C i) (fun k _ => hc i k) (Finset.mem_univ j)
    linarith [e i, show 0 ≤ ∑ k, B i k from Finset.sum_nonneg fun k _ => hb i k]

/-- With the two direct exit laws fixed by first entrance into the shared
set, the reconstruction test works even when either private block is singular. -/
theorem reconstruction_with_returns {K : View O X} {L : View O Y} {M : Extension O X Y}
    {R : Matrix X Y ℝ} {S : Matrix Y X ℝ} {T : Matrix O O ℝ}
    {u : Matrix X O ℝ} {v : Matrix Y O ℝ} (hn : M.Nonneg) (hs : M.Normalized)
    (he : K.E = (1 - K.A) * u) (hg : L.E = (1 - L.A) * v)
    (ht : T = K.D + K.C * u) (ht' : T = L.D + L.C * v) :
    (ExitEquations K L M R S (u - R * v) (v - S * u) ∧
      Sums M.a M.e (u - R * v) ∧ Sums M.a M.z R ∧
      Sums M.b M.g (v - S * u) ∧ Sums M.b M.w S) ↔
    (Reconstructs K L u v T M R S ∧
      Vanishes M.a (u - R * v) ∧ Vanishes M.a R ∧
      Vanishes M.b (v - S * u) ∧ Vanishes M.b S) := by
  obtain ⟨_, _, _, ee, aa, zz, gg, ww, bb⟩ := hn
  have x := entry_sum ee zz hs.2.1.le
  have y := entry_sum (A := M.b) gg ww (by rw [add_right_comm]; exact hs.2.2.le)
  rw [exitEquations_iff_reconstructs_of_hits (sub_add_cancel _ _).symm
    (sub_add_cancel _ _).symm he hg ht ht']
  apply and_congr_right
  intro h
  rw [sums_of_eq aa ee x.1 h.e, sums_of_eq aa zz x.2 h.z,
    sums_of_eq bb gg y.1 h.g, sums_of_eq bb ww y.2 h.w]

/-- A missing first return has zero mass. A substochastic kernel can also
lose mass on the very first step. -/
def Extension.Subnormalized (N : Extension O X Y) : Prop :=
  N.d *ᵥ 1 + N.p *ᵥ 1 + N.q *ᵥ 1 ≤ 1 ∧
  N.e *ᵥ 1 + N.a *ᵥ 1 + N.z *ᵥ 1 ≤ 1 ∧
  N.g *ᵥ 1 + N.w *ᵥ 1 + N.b *ᵥ 1 ≤ 1

variable {K : View O X} {L : View O Y} {M : Extension O X Y}
  {R : Matrix X Y ℝ} {S : Matrix Y X ℝ}

/-- The two prescribed records, defined by sums over private excursions.
No assumptions on the overlap or on the exit laws enter the definition. -/
def PathTraces (K : View O X) (L : View O Y) (M : Extension O X Y)
    (R : Matrix X Y ℝ) (S : Matrix Y X ℝ) : Prop :=
  ∃ (x : Matrix X O ℝ) (y : Matrix Y O ℝ),
    Sums M.a M.e x ∧ Sums M.a M.z R ∧ Sums M.b M.g y ∧ Sums M.b M.w S ∧
    K.D = M.d + M.q * y ∧ K.C = M.p + M.q * S ∧
    K.E = M.e + M.z * y ∧ K.A = M.a + M.z * S ∧
    L.D = M.d + M.p * x ∧ L.C = M.q + M.p * R ∧
    L.E = M.g + M.w * x ∧ L.A = M.b + M.w * R

private theorem series_test {J : Type} {A : Matrix X X ℝ} {B Z : Matrix X J ℝ}
    (hn : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (hs : ∀ i j, B i j + ∑ k, A i k ≤ 1) :
    Sums A B Z ↔ B = (1 - A) * Z ∧ Vanishes A Z := by
  rw [sums_iff hn hb hs, Matrix.sub_mul, Matrix.one_mul]
  apply and_congr_left
  intro _
  constructor
  · intro h
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, h i j, add_sub_cancel_right]
  · intro h i j
    rw [h, Matrix.sub_apply, Matrix.mul_apply, sub_add_cancel]

/-- A finite system for arbitrary prescribed records. Each of the four
vanishing conditions ranges only over subsets of a finite private set. -/
theorem finite_return_test (hn : M.Nonneg) (hs : M.Subnormalized) :
    PathTraces K L M R S ↔
      ∃ x y, ExitEquations K L M R S x y ∧
        Vanishes M.a x ∧ Vanishes M.a R ∧ Vanishes M.b y ∧ Vanishes M.b S := by
  obtain ⟨_, _, _, ee, aa, zz, gg, ww, bb⟩ := hn
  have hx := entry_sum ee zz hs.2.1
  have hy := entry_sum (A := M.b) gg ww (by rw [add_right_comm]; exact hs.2.2)
  unfold PathTraces
  apply exists_congr
  intro x
  apply exists_congr
  intro y
  rw [series_test aa ee hx.1, series_test aa zz hx.2, series_test bb gg hy.1,
    series_test bb ww hy.2]
  constructor
  · rintro ⟨⟨e, te⟩, ⟨z, tz⟩, ⟨g, tg⟩, ⟨w, tw⟩, dx, cx, ex, ax, dy, cy, ey, ay⟩
    exact ⟨⟨z, w, e, g, dx, cx, ex, ax, dy, cy, ey, ay⟩, te, tz, tg, tw⟩
  · rintro ⟨h, te, tz, tg, tw⟩
    exact ⟨⟨h.e, te⟩, ⟨h.z, tz⟩, ⟨h.g, tg⟩, ⟨h.w, tw⟩,
      h.dx, h.cx, h.ex, h.ax, h.dy, h.cy, h.ey, h.ay⟩

private theorem vanishes_of_unit {J : Type} {A : Matrix X X ℝ} {B Z : Matrix X J ℝ}
    (hn : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (hs : ∀ i j, B i j + ∑ k, A i k ≤ 1)
    (hi : IsUnit (1 - A).det) (he : B = (1 - A) * Z) : Vanishes A Z := by
  intro j
  obtain ⟨f, ⟨hf, tf, _⟩, _⟩ :=
    Exit.exit_series hn (fun i => hb i j) (fun i => hs i j)
  have h : (fun i => Z i j) = f := by
    apply Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_iff_isUnit_det _ |>.mpr hi)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    funext i
    rw [Matrix.sub_mul, Matrix.one_mul] at he
    have e := congrArg (fun D : Matrix X J ℝ => D i j) he
    simp only [Matrix.sub_apply, Matrix.mul_apply] at e
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
    exact e.symm.trans (eq_sub_of_add_eq (hf i).symm)
  rw [h]
  exact tf

/-- Theorem 2 starting with the return series, without prescribing either
of the direct exits from a private set to the overlap. -/
theorem path_traces_iff_assemble {u : Matrix X O ℝ} {v : Matrix Y O ℝ} {T : Matrix O O ℝ}
    (hc : Compatible K L u v T) (hn : M.Nonneg) (hs : M.Subnormalized) :
    PathTraces K L M R S ↔ IsUnit (1 - R * S).det ∧ M = assemble K L u v T R S := by
  rw [finite_return_test hn hs, ← hasTraces_iff_eq_assemble hc]
  constructor
  · rintro ⟨x, y, h, _⟩
    exact (exitEquations_iff_hasTraces hc.invX hc.invY).mp ⟨x, y, h⟩
  · intro ht
    obtain ⟨x, y, h⟩ := (exitEquations_iff_hasTraces hc.invX hc.invY).mpr ht
    obtain ⟨_, _, _, ee, aa, zz, gg, ww, bb⟩ := hn
    have hx := entry_sum ee zz hs.2.1
    have hy := entry_sum (A := M.b) gg ww (by rw [add_right_comm]; exact hs.2.2)
    exact ⟨x, y, h, vanishes_of_unit aa ee hx.1 ht.invX h.e,
      vanishes_of_unit aa zz hx.2 ht.invX h.z, vanishes_of_unit bb gg hy.1 ht.invY h.g,
      vanishes_of_unit bb ww hy.2 ht.invY h.w⟩

/-- Nonnegativity of the explicit formula is the only entrywise check. -/
theorem path_extension_iff {u : Matrix X O ℝ} {v : Matrix Y O ℝ} {T : Matrix O O ℝ}
    (hc : Compatible K L u v T) (hk : K.Normalized) (hl : L.Normalized) :
    (∃ N : Extension O X Y, N.Nonneg ∧ N.Normalized ∧ PathTraces K L N R S) ↔
    IsUnit (1 - R * S).det ∧ (assemble K L u v T R S).Nonneg := by
  constructor
  · rintro ⟨N, hn, hs, h⟩
    obtain ⟨hd, rfl⟩ := (path_traces_iff_assemble hc hn
      ⟨hs.1.le, hs.2.1.le, hs.2.2.le⟩).mp h
    exact ⟨hd, hn⟩
  · rintro ⟨hd, hn⟩
    have hs := (assemble_reconstructs K L u v T hd).normalized hc hk hl
    exact ⟨_, hn, hs, (path_traces_iff_assemble hc hn
      ⟨hs.1.le, hs.2.1.le, hs.2.2.le⟩).mpr ⟨hd, rfl⟩⟩

end MarkovTraces.Blocks
