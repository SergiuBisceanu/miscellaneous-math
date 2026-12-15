import TriangularFiniteness.RetainedDickson

/-! The retained-order argument from the simultaneous determinant-one
    image. A block is a distinct projective residue kernel. Choosing any
    one place above each block suffices, even at mixed characteristics. -/
namespace TriangularFiniteness.Reduction
noncomputable section
open scoped Classical
open ProductAction Retained

/-- Arithmetic input for the simultaneous raw image. -/
structure Family (G J : Type) [Group G] where
  level : J → DVR.Level
  raw : ∀ j, G →* SL (level j).ringAt
  faithful : ∀ x, (∀ j, raw j x = 1) → x = 1
  z : G
  minus : ∀ j, raw j z = Adjoint.negId _
  q : J → ℕ
  classified : ∀ j, Classified (residueClass (level j) (raw j)).range (q j)

variable {G J : Type} [Group G] {C : Cover}

namespace Family
variable (F : Family G J)

abbrev proj (j : J) := residueClass (F.level j) (F.raw j)

abbrev Block := ↥(Set.range fun j => (F.proj j).ker)

instance [Fintype J] : Fintype F.Block := (Set.finite_range _).fintype

def place (i : F.Block) := i.property.choose

def block (j : J) : F.Block := ⟨(F.proj j).ker,j,rfl⟩

abbrev R (i : F.Block) := ↥(F.proj (F.place i)).range

def ρ (i : F.Block) : G →* F.R i := (F.proj (F.place i)).rangeRestrict

theorem onto (i : F.Block) : Function.Surjective (F.ρ i) :=
  (F.proj (F.place i)).rangeRestrict_surjective

theorem ker (i : F.Block) : (F.ρ i).ker = i.val := by
  rw [ρ,MonoidHom.ker_rangeRestrict]
  exact i.property.choose_spec

def core (i : F.Block) : Core (F.R i) := (F.classified (F.place i)).core

def residues : Residues G F.R where
  ρ := F.ρ
  onto := F.onto
  S i := (F.core i).S
  simple i := (F.core i).simple
  normal i := (F.core i).normal
  moves i := (F.core i).moves
  involution i := (F.core i).involution
  separate i j hn := (F.core i).separate (F.core j) _ (F.onto i) _ (F.onto j)
    (by rw [F.ker,F.ker]; exact fun e => hn (Subtype.ext e))

def joint : Joint F.residues J where
  P j := {
    level := F.level j
    raw := F.raw j
    block := F.block j
    kernel := (F.ker (F.block j)).symm }
  faithful := F.faithful
  z := F.z
  minus := F.minus

theorem order (i : F.Block) (x : G) :
    orderOf (F.residues.ρ i x) = orderOf (F.proj (F.place i) x) :=
  (orderOf_injective _ (F.proj (F.place i)).range.subtype_injective (F.ρ i x)).symm

theorem visible (K : Subgroup G) (j : J) :
    F.residues.visible K (F.block j) ↔ ∃ x ∈ K, F.proj j x ≠ 1 := by
  unfold Residues.visible
  exact exists_congr fun x => and_congr_right fun _ => ((F.joint.P j).eq_one x).not.symm

end Family

/-- Marked intermediate action. Retention is required in the projective
    residue fields only. -/
structure Arithmetic (C : Cover) (G J : Type) [Group G] extends Family G J where
  π : G →* Equiv.Perm (Fin C.n)
  gen : Fin 3 → G
  sign : π z = 1
  mark : ∀ i, π (gen i) = C.t i
  retained : ∀ j i, orderOf (toFamily.proj j (gen i)) = C.s i
  prod : C.t 0 * C.t 1 * C.t 2 = 1
  transitive : Connected C.t

namespace Arithmetic
variable (D : Arithmetic C G J)

theorem residue (j : D.Block) (i : Fin 3) : orderOf (D.residues.ρ j (D.gen i)) = C.s i :=
  (D.order j _).trans (D.retained _ i)

variable [Fintype J]

def presentation : Presentation C G D.R where
  R := D.residues
  L := D.joint.lift D.joint.four D.gen D.residue
  π := D.π
  gen := D.gen
  sign := D.sign
  mark := D.mark
  residue := D.residue
  prod := D.prod
  transitive := D.transitive

include D

theorem lost_power (i : Fin 3) {a : ℕ} (ha : 0 < a) (hlt : a < C.s i)
    (loss : C.t i ^ a = 1) : Small C.t ∧ C.n ≤ 4 :=
  D.presentation.lost_power i ha hlt loss

theorem dichotomy :
    (∀ i, orderOf (C.t i) = C.s i) ∨ (Small C.t ∧ C.n ≤ 4) :=
  D.presentation.dichotomy

theorem signature {C' : Cover} {G' J' : Type} [Group G'] [Fintype J']
    (D' : Arithmetic C' G' J') (outside : ¬Small C.t) (f : Fin C.n ≃ Fin C'.n)
    (same : ∀ i x, f (C.t i x) = C'.t i (f x)) : C.s = C'.s :=
  D.presentation.signature D'.presentation outside f same

end Arithmetic
end
end TriangularFiniteness.Reduction
