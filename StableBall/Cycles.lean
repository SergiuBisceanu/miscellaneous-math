import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! # The stable cost of finite real cycles

A cycle is a finite list of weighted loops. Its class sums the weighted loop
classes, while its mass charges absolute coefficients. The cost of a class is
the infimum of the masses of all its representatives.
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace StableBall

universe u

structure LoopData (E : Type u) where
  Loop : Type u
  length : Loop → ℝ
  loopClass : Loop → E
  length_nonneg : ∀ γ, 0 ≤ length γ

namespace LoopData

variable {E : Type u} (C : LoopData E)

abbrev Cycle := List (ℝ × C.Loop)

def mass (l : C.Cycle) : ℝ := (l.map (fun p => |p.1| * C.length p.2)).sum

def scale (r : ℝ) (l : C.Cycle) : C.Cycle := l.map (fun p => (r*p.1, p.2))

/-- The projectively scaled integral cycle appearing in a level set. -/
def scaledIntegral (r : ℝ) (l : List (ℤ × C.Loop)) : C.Cycle :=
  l.map (fun p => (r*(p.1:ℝ), p.2))

theorem mass_nonneg (l : C.Cycle) : 0 ≤ C.mass l := by
  induction l with
  | nil => simp [mass]
  | cons p l ih => exact add_nonneg (mul_nonneg (abs_nonneg _) (C.length_nonneg _)) ih

section Algebra

variable [AddCommGroup E] [Module ℝ E]

def classOf (l : C.Cycle) : E := (l.map (fun p => p.1 • C.loopClass p.2)).sum

def masses (z : E) : Set ℝ := {m | ∃ l : C.Cycle, C.classOf l = z ∧ C.mass l = m}

def norm (z : E) : ℝ := sInf (C.masses z)

/-- Every homology class admits a finite real cycle. -/
def Spans : Prop := ∀ z : E, ∃ l : C.Cycle, C.classOf l = z

theorem norm_nonneg (z : E) : 0 ≤ C.norm z := by
  apply Real.sInf_nonneg
  rintro m ⟨l, _, rfl⟩
  exact C.mass_nonneg l

theorem norm_le_mass {z : E} (l : C.Cycle) (h : C.classOf l = z) : C.norm z ≤ C.mass l := by
  change sInf (C.masses z) ≤ C.mass l
  apply csInf_le (s := C.masses z) _ ⟨l, h, rfl⟩
  exact ⟨0, fun _ ⟨p, _, hp⟩ => hp ▸ C.mass_nonneg p⟩

@[simp] theorem norm_zero : C.norm 0 = 0 := by
  exact le_antisymm (C.norm_le_mass [] (by simp [classOf])) (C.norm_nonneg _)

private theorem class_append (l k : C.Cycle) : C.classOf (l++k) = C.classOf l + C.classOf k := by
  simp [classOf]

omit [AddCommGroup E] [Module ℝ E] in
private theorem mass_append (l k : C.Cycle) : C.mass (l++k) = C.mass l + C.mass k := by simp [mass]

private theorem class_scale (r : ℝ) (l : C.Cycle) : C.classOf (C.scale r l) = r • C.classOf l := by
  induction l with
  | nil => simp [scale, classOf]
  | cons p l ih =>
    change (r*p.1) • C.loopClass p.2 + C.classOf (C.scale r l) = r • (p.1 • C.loopClass p.2 + C.classOf l)
    rw [ih, smul_add, mul_smul]

omit [AddCommGroup E] [Module ℝ E] in
private theorem mass_scale (r : ℝ) (l : C.Cycle) : C.mass (C.scale r l) = |r| * C.mass l := by
  induction l with
  | nil => simp [scale, mass]
  | cons p l ih =>
    change |r*p.1| * C.length p.2 + C.mass (C.scale r l) = |r| * (|p.1| * C.length p.2 + C.mass l)
    rw [ih, abs_mul]; ring

/-- The finite-cycle representation condition is equivalent to ordinary algebraic spanning. -/
theorem spans_iff : C.Spans ↔ Submodule.span ℝ (range C.loopClass) = ⊤ := by
  let S : Submodule ℝ E :=
    { carrier := {z | ∃ l : C.Cycle, C.classOf l = z}
      zero_mem' := ⟨[], by simp [classOf]⟩
      add_mem' := by
        rintro x y ⟨l, rfl⟩ ⟨k, rfl⟩
        exact ⟨l++k, C.class_append l k⟩
      smul_mem' := by
        rintro r x ⟨l, rfl⟩
        exact ⟨C.scale r l, C.class_scale r l⟩ }
  have he : Submodule.span ℝ (range C.loopClass) = S := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨γ, rfl⟩
      exact ⟨[(1,γ)], by simp [classOf]⟩
    · rintro x ⟨l, rfl⟩
      induction l with
      | nil => exact (Submodule.span ℝ (range C.loopClass)).zero_mem
      | cons p l ih =>
        exact Submodule.add_mem _
          (Submodule.smul_mem _ p.1 (Submodule.subset_span (mem_range_self p.2))) ih
  rw [he, eq_top_iff]
  exact ⟨fun h z _ => h z, fun h z => h (show z ∈ (⊤ : Submodule ℝ E) from trivial)⟩

private theorem le_norm (hC : C.Spans) {z : E} {a : ℝ}
    (h : ∀ l : C.Cycle, C.classOf l = z → a ≤ C.mass l) : a ≤ C.norm z := by
  obtain ⟨l, hl⟩ := hC z
  change a ≤ sInf (C.masses z)
  apply le_csInf (s := C.masses z) ⟨C.mass l, l, hl, rfl⟩
  rintro _ ⟨p, hp, rfl⟩
  exact h p hp

theorem norm_add_le (hC : C.Spans) (x y : E) : C.norm (x+y) ≤ C.norm x + C.norm y := by
  apply sub_le_iff_le_add.mp
  apply C.le_norm hC
  intro l hl
  apply sub_le_iff_le_add.mpr
  rw [add_comm]
  apply sub_le_iff_le_add'.mp
  apply C.le_norm hC
  intro k hk
  apply sub_le_iff_le_add'.mpr
  have h := C.norm_le_mass (l++k) (by rw [C.class_append, hl, hk])
  simpa [C.mass_append, add_comm x y] using h

private theorem norm_smul_le (hC : C.Spans) (r : ℝ) (x : E) : C.norm (r • x) ≤ |r| * C.norm x := by
  by_cases hr : r = 0
  · simp [hr]
  have hpos : 0 < |r| := abs_pos.mpr hr
  rw [mul_comm, ← div_le_iff₀ hpos]
  apply C.le_norm hC
  intro l hl
  apply (div_le_iff₀ hpos).mpr
  have he := C.norm_le_mass (C.scale r l) (by rw [C.class_scale, hl])
  simpa [C.mass_scale, mul_comm] using he

/-- When loop classes span, the infimum is a seminorm. -/
def seminorm (hC : C.Spans) : Seminorm ℝ E :=
  Seminorm.ofSMulLE C.norm C.norm_zero (C.norm_add_le hC) (C.norm_smul_le hC)

@[simp] theorem norm_smul (hC : C.Spans) (r : ℝ) (x : E) : C.norm (r • x) = |r| * C.norm x :=
  map_smul_eq_mul (C.seminorm hC) r x

end Algebra

section Comparison

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A uniform length bound for the class of each loop controls the entire
infimum. In particular it separates nonzero classes when `K > 0`. -/
theorem ambient_norm_le (hC : C.Spans) {K : ℝ} (hK : 0 < K)
    (hloop : ∀ γ, ‖C.loopClass γ‖ ≤ K * C.length γ) (z : E) : ‖z‖ ≤ K * C.norm z := by
  have hmass (l : C.Cycle) : ‖C.classOf l‖ ≤ K * C.mass l := by
    induction l with
    | nil => simp [classOf, mass]
    | cons p l ih =>
      change ‖p.1 • C.loopClass p.2 + C.classOf l‖ ≤ K * (|p.1| * C.length p.2 + C.mass l)
      apply (_root_.norm_add_le _ _).trans
      rw [_root_.norm_smul, Real.norm_eq_abs]
      have hp := mul_le_mul_of_nonneg_left (hloop p.2) (abs_nonneg p.1)
      nlinarith only [ih, hp]
  rw [mul_comm, ← div_le_iff₀ hK]
  apply C.le_norm hC
  rintro l rfl
  exact (div_le_iff₀ hK).mpr (by simpa [mul_comm] using hmass l)

end Comparison

section Continuity

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite-valued convex function on a finite-dimensional space is continuous. -/
theorem continuous_norm (hC : C.Spans) : Continuous C.norm := by
  have hc : ConvexOn ℝ univ C.norm := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb _
    simpa [C.norm_smul hC, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul] using
      C.norm_add_le hC (a • x) (b • y)
  exact continuousOn_univ.mp (hc.continuousOn isOpen_univ)

end Continuity
end LoopData

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The geometric coarea input. Each approximating class has scaled integral
representatives on almost every level, whose mean masses approach the cost. -/
structure Fibers (C : LoopData E) (z : E) (cost : ℝ) : Prop where
  representatives : ∃ (classes : ℕ → E) (scale : ℕ → ℝ) (m : ℕ → ℝ → ℝ),
    Tendsto classes atTop (𝓝 z) ∧
    (∀ n, ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1), ∃ l : List (ℤ × C.Loop),
      C.classOf (C.scaledIntegral (scale n) l) = classes n ∧ C.mass (C.scaledIntegral (scale n) l) = m n t) ∧
    (∀ n, IntegrableOn (m n) (Icc (0:ℝ) 1)) ∧
    Tendsto (fun n => ∫ t in Icc (0:ℝ) 1, m n t) atTop (𝓝 cost)

/-- Applying the cycle infimum on each regular level and passing to the limit
gives the stable cost bound. -/
theorem Fibers.le {C : LoopData E} {z : E} {cost : ℝ} (D : Fibers C z cost)
    (hc : Continuous C.norm) : C.norm z ≤ cost := by
  obtain ⟨classes, r, m, hz, hrep, hi, hm⟩ := D.representatives
  apply le_of_tendsto_of_tendsto' (hc.continuousAt.tendsto.comp hz) hm
  intro n
  have hle : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1), C.norm (classes n) ≤ m n t := by
    filter_upwards [hrep n] with t ht
    obtain ⟨l, hl, hmass⟩ := ht
    exact (C.norm_le_mass _ hl).trans_eq hmass
  have hconst : IntegrableOn (fun _ : ℝ => C.norm (classes n)) (Icc (0:ℝ) 1) volume :=
    integrableOn_const (by simp [Real.volume_Icc])
  have h := setIntegral_mono_ae_restrict hconst (hi n) hle
  simpa [Real.volume_real_Icc] using h

/-- The continuity input to the coarea bound follows from ordinary spanning
of the loop classes in finite-dimensional homology. -/
theorem Fibers.le_of_span {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {C : LoopData V} {z : V} {cost : ℝ} (D : Fibers C z cost)
    (hspan : Submodule.span ℝ (range C.loopClass) = ⊤) : C.norm z ≤ cost :=
  D.le (C.continuous_norm (C.spans_iff.mpr hspan))

end StableBall
