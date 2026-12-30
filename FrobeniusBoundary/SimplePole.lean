import Interpolation.Whittaker
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Simple poles and the Whittaker phase

A local equation ξ identifies simple principal parts with numerators
modulo ξ. We compare the resulting phase with the phase on the divisor.
In a ring where ξ becomes invertible, conjugation by the diagonal with
entries ξ^i realizes the same class as a genuine fractional phase.
-/

namespace FrobeniusBoundary.SimplePole

open Interpolation.Whittaker Function

variable {A R L : Type*} [CommRing A] [CommRing R] [CommRing L] {n : ℕ}

/-- The ring structure here is that of numerators modulo ξ. Only its
additive group is used as a group of principal parts. -/
abbrev Pole (ξ : A) := A ⧸ Ideal.span {ξ}

def numerator (ξ : A) : A →+* Pole ξ := Ideal.Quotient.mk _

theorem numerator_eq_iff (ξ a b : A) :
    numerator ξ a = numerator ξ b ↔ ξ ∣ a - b :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

variable {ξ : A} {θ : A →+* R}

noncomputable def coordinate (hs : Surjective θ) (hk : RingHom.ker θ = Ideal.span {ξ}) :
    Pole ξ ≃+* R :=
  (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hs)

theorem coordinate_numerator (hs : Surjective θ) (hk : RingHom.ker θ = Ideal.span {ξ})
    (a : A) : coordinate hs hk (numerator ξ a) = θ a := by
  rw [coordinate, numerator, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

def polarPhase (ξ : A) (r : Fin n → A) (u : Mat n A) : Pole ξ :=
  numerator ξ (phase r u)

theorem map_unitriangular (θ : A →+* R) {u : Mat n A} (hu : Unitriangular u) :
    Unitriangular (u.map θ) := by
  constructor
  · intro i
    rw [Matrix.map_apply, hu.diag, map_one]
  · intro i j h
    rw [Matrix.map_apply, hu.lower _ _ h, map_zero]

theorem map_phase (θ : A →+* R) (r : Fin n → A) (u : Mat n A) :
    θ (phase r u) = phase (θ ∘ r) (u.map θ) := by
  simp only [phase, map_sum, map_mul, comp_apply, Matrix.map_apply]

/-- The polar class in divisor coordinates is exactly the earlier
Whittaker phase. This identity does not require triangularity. -/
theorem coordinate_phase (hs : Surjective θ) (hk : RingHom.ker θ = Ideal.span {ξ})
    (r : Fin n → A) (u : Mat n A) :
    coordinate hs hk (polarPhase ξ r u) = phase (θ ∘ r) (u.map θ) := by
  rw [polarPhase, coordinate_numerator, map_phase]

/-- Both the weights and the simple root entries may be lifted arbitrarily.
All other matrix entries are irrelevant. -/
theorem polarPhase_congr {r t : Fin n → A} {u v : Mat n A}
    (hr : ∀ i, ξ ∣ r i - t i)
    (hu : ∀ i : Fin n, ξ ∣ u i.castSucc i.succ - v i.castSucc i.succ) :
    polarPhase ξ r u = polarPhase ξ t v := by
  unfold polarPhase
  rw [map_phase, map_phase]
  apply Finset.sum_congr rfl
  intro i _
  simp only [comp_apply, Matrix.map_apply, (numerator_eq_iff _ _ _).mpr (hr i),
    (numerator_eq_iff _ _ _).mpr (hu i)]

theorem polarPhase_mul (ξ : A) (r : Fin n → A) {u v : Mat n A}
    (hu : Unitriangular u) (hv : Unitriangular v) :
    polarPhase ξ r (u * v) = polarPhase ξ r u + polarPhase ξ r v := by
  rw [polarPhase, phase_mul r hu hv, map_add]
  rfl

theorem polar_convolution (ξ : A) (r t : Fin n → A) {u v g : Mat n A}
    (hu : Unitriangular u) (hv : Unitriangular v) (hg : u * v = g) :
    polarPhase ξ r u + polarPhase ξ t v = polarPhase ξ t g + polarPhase ξ (r - t) u := by
  unfold polarPhase
  rw [← map_add, ← map_add, convolution_phase r t hu hv hg]

/-- The simple root subgroups detect exactly equality of the weights
modulo the divisor. -/
theorem polar_equalizer (ξ : A) (r t : Fin n → A) :
    (∀ u : Mat n A, Unitriangular u → polarPhase ξ r u = polarPhase ξ t u) ↔
      ∀ i, ξ ∣ r i - t i := by
  constructor
  · intro h i
    have e := h _ (root_mem i 1)
    rwa [polarPhase, polarPhase, phase_root, phase_root, mul_one, mul_one, numerator_eq_iff] at e
  · intro h u _
    exact polarPhase_congr h (by simp)

variable (ι : A →+* L) {s : L}

/-- Polar classes in the ring in which ξ has been inverted. -/
abbrev Parts := L ⧸ ι.toAddMonoidHom.range

def principal : L →+ Parts ι := QuotientAddGroup.mk' _

theorem principal_zero (x : L) : principal ι x = 0 ↔ ∃ a : A, ι a = x :=
  (QuotientAddGroup.eq_zero_iff x).trans AddMonoidHom.mem_range

/-- Send a numerator to its quotient by ξ, modulo regular elements. -/
def fraction (hs : ι ξ * s = 1) : Pole ξ →+ Parts ι :=
  QuotientAddGroup.lift (Ideal.span {ξ}).toAddSubgroup
    ((principal ι).comp ((AddMonoidHom.mulRight s).comp ι.toAddMonoidHom)) (by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
      change principal ι (ι (ξ * b) * s) = 0
      apply (principal_zero ι _).mpr
      exact ⟨b, by rw [map_mul, mul_right_comm, hs, one_mul]⟩)

theorem fraction_numerator (hs : ι ξ * s = 1) (a : A) :
    fraction ι hs (numerator ξ a) = principal ι (ι a * s) := rfl

theorem fraction_injective (hi : Injective ι) (hs : ι ξ * s = 1) :
    Injective (fraction ι hs) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨a, rfl⟩ := (show Surjective (numerator ξ) from Ideal.Quotient.mk_surjective) x
  rw [fraction_numerator, principal_zero]
  rintro ⟨b, hb⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton.mpr
  refine ⟨b, hi ?_⟩
  rw [map_mul, hb, mul_left_comm, hs, mul_one]

/-- For s inverse to ξ, this is diagonal conjugation by diag(1,ξ,…,ξ^n). -/
def scaled (ξ : A) (s : L) (u : Mat n A) : Mat n L :=
  Matrix.of fun i j => ι ξ ^ i.val * ι (u i j) * s ^ j.val

theorem scaled_unitriangular (hs : ι ξ * s = 1) {u : Mat n A} (hu : Unitriangular u) :
    Unitriangular (scaled ι ξ s u) := by
  constructor
  · intro i
    simp only [scaled, Matrix.of_apply, hu.diag, map_one, mul_one, ← mul_pow, hs, one_pow]
  · intro i j h
    simp [scaled, hu.lower i j h]

theorem scaled_mul (hs : ι ξ * s = 1) (u v : Mat n A) :
    scaled ι ξ s (u * v) = scaled ι ξ s u * scaled ι ξ s v := by
  ext i j
  simp only [scaled, Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul, Finset.mul_sum,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have he : ι ξ ^ k.val * s ^ k.val = 1 := by rw [← mul_pow, hs, one_pow]
  calc
    _ = ι ξ ^ i.val * (ι (u i k) * ι (v k j)) * s ^ j.val * (ι ξ ^ k.val * s ^ k.val) := by
      rw [he, mul_one]
    _ = _ := by ring

theorem scaled_superdiagonal (hs : ι ξ * s = 1) (u : Mat n A) (i : Fin n) :
    scaled ι ξ s u i.castSucc i.succ = ι (u i.castSucc i.succ) * s := by
  change ι ξ ^ i.val * ι (u i.castSucc i.succ) * s ^ (i.val + 1) = _
  rw [pow_succ, ← mul_assoc, mul_right_comm (ι ξ ^ i.val), ← mul_pow, hs, one_pow, one_mul]

theorem scaled_phase (hs : ι ξ * s = 1) (r : Fin n → A) (u : Mat n A) :
    phase (ι ∘ r) (scaled ι ξ s u) = ι (phase r u) * s := by
  simp only [phase, scaled_superdiagonal ι hs, comp_apply, map_sum, map_mul, Finset.sum_mul,
    mul_assoc]

/-- The polar phase agrees with taking the ordinary phase after scaling
and then passing to principal parts. -/
theorem fraction_phase (hs : ι ξ * s = 1) (r : Fin n → A) (u : Mat n A) :
    fraction ι hs (polarPhase ξ r u) = principal ι (phase (ι ∘ r) (scaled ι ξ s u)) := by
  rw [polarPhase, fraction_numerator, scaled_phase ι hs]

/-- In particular, the unweighted character on the scaled orbit
restricts to the unweighted simple-pole character. -/
theorem fraction_unweighted (hs : ι ξ * s = 1) (u : Mat n A) :
    fraction ι hs (polarPhase ξ (fun _ => 1) u) =
      principal ι (phase (fun _ => 1) (scaled ι ξ s u)) := by
  simpa only [Function.comp_def, map_one] using fraction_phase ι hs (fun _ => 1) u

/-- Comparison in the full group of principal parts. The right side
depends only on the data on the divisor. -/
theorem simple_pole_comparison (hs : Surjective θ) (hk : RingHom.ker θ = Ideal.span {ξ})
    (hinv : ι ξ * s = 1) (r : Fin n → A) (u : Mat n A) :
    principal ι (phase (ι ∘ r) (scaled ι ξ s u)) =
      fraction ι hinv ((coordinate hs hk).symm (phase (θ ∘ r) (u.map θ))) := by
  rw [← coordinate_phase hs hk, RingEquiv.symm_apply_apply, fraction_phase]

end FrobeniusBoundary.SimplePole
