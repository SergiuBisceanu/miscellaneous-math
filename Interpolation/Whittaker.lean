import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-!
# Simple root coordinates in Whittaker convolution

We index the first superdiagonal of a matrix of size n + 1 by Fin n.
These identities hold over every commutative ring, including on base change.
They concern the phases before applying a character and integrating.
-/

namespace Interpolation.Whittaker

variable {R : Type*} [CommRing R] {n : ℕ}

abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin (n + 1)) (Fin (n + 1)) R

structure Unitriangular (u : Mat n R) : Prop where
  diag : ∀ i, u i i = 1
  lower : ∀ i j, j < i → u i j = 0

def phase (r : Fin n → R) (u : Mat n R) : R :=
  ∑ i, r i * u i.castSucc i.succ

variable {u v : Mat n R}

theorem superdiagonal (hu : Unitriangular u) (hv : Unitriangular v) (i : Fin n) :
    (u * v) i.castSucc i.succ = u i.castSucc i.succ + v i.castSucc i.succ := by
  rw [Matrix.mul_apply, Finset.sum_eq_add i.castSucc i.succ (Fin.castSucc_lt_succ i).ne]
  · rw [hu.diag, hv.diag, one_mul, mul_one, add_comm]
  · rintro j _ ⟨hl, hr⟩
    have hs : i.succ.val = i.castSucc.val + 1 := rfl
    have e : j < i.castSucc ∨ i.succ < j := by omega
    rcases e with h | h
    · rw [hu.lower _ _ h, zero_mul]
    · rw [hv.lower _ _ h, mul_zero]
  · simp
  · simp

theorem phase_mul (r : Fin n → R) (hu : Unitriangular u) (hv : Unitriangular v) :
    phase r (u * v) = phase r u + phase r v := by
  simp only [phase, superdiagonal hu hv, mul_add, Finset.sum_add_distrib]

/-- On the fibre uv = g, separate the g and u terms. -/
theorem convolution_phase (r t : Fin n → R) (hu : Unitriangular u)
    (hv : Unitriangular v) {g : Mat n R} (hg : u * v = g) :
    phase r u + phase t v = phase t g + phase (r - t) u := by
  rw [← hg, phase_mul t hu hv]
  simp only [phase, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

def root (j : Fin n) (x : R) : Mat n R :=
  Matrix.of fun a b => if a = b then 1 else if a = j.castSucc ∧ b = j.succ then x else 0

theorem root_mem (j : Fin n) (x : R) : Unitriangular (root j x) := by
  constructor
  · intro i
    simp [root]
  · intro a b h
    have e : ¬(a = j.castSucc ∧ b = j.succ) := by
      rintro ⟨rfl, rfl⟩
      exact (Fin.castSucc_lt_succ j).not_gt h
    simp [root, h.ne', e]

theorem phase_root (r : Fin n → R) (j : Fin n) (x : R) :
    phase r (root j x) = r j * x := by
  unfold phase
  rw [Finset.sum_eq_single j]
  · simp [root, (Fin.castSucc_lt_succ j).ne]
  · intro i _ h
    have e : i.castSucc ≠ j.castSucc := fun he => h (Fin.castSucc_injective _ he)
    simp [root, (Fin.castSucc_lt_succ i).ne, e]
  · simp

/-- The diagonal of the parameter space is exactly the zero locus
of the difference of the phases, as a functor of the test ring. -/
theorem equalizer (r t : Fin n → R) :
    (∀ x : Mat n R, Unitriangular x → phase (r - t) x = 0) ↔ r = t := by
  constructor
  · intro h
    funext j
    have hz := h _ (root_mem j 1)
    rwa [phase_root, mul_one, Pi.sub_apply, sub_eq_zero] at hz
  · rintro rfl x _
    simp [phase]

/-- For size three the two sections in the example meet precisely at p = 0. -/
theorem example_locus (p : ℕ) :
    (∀ u : Mat 2 R, Unitriangular u →
      phase ((fun _ => 1) - (fun i : Fin 2 => if i = 0 then 1 + (p : R) else 1)) u = 0)
      ↔ (p : R) = 0 := by
  rw [equalizer]
  constructor
  · intro h
    simpa using (congrFun h 0).symm
  · intro h
    simp [h]

end Interpolation.Whittaker
