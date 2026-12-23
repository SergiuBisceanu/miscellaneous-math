import Mathlib.Algebra.Group.End
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finite.Prod

/-! # Exact first fixed points for the full multiplicative automorphism operation -/

namespace GridTower
noncomputable section

/-- At stage zero the group must be complete, have order m and be
isomorphic to T. At a positive
stage the current group must differ from its successor, which then has one
fewer step to go. No monotonicity of orders is required. -/
def StopsAt (G : Type) [g : Group G] (i m : ℕ) (T : Type) [Group T] : Prop :=
  Nat.rec (motive := fun _ => ∀ H : Type, [Group H] → Prop)
    (fun H _ => Function.Bijective (MulAut.conj : H → MulAut H) ∧ Nat.card H = m ∧
      Nonempty (H ≃* T))
    (fun _ prev H _ => (¬ Nonempty (H ≃* MulAut H)) ∧ prev (MulAut H)) i G

namespace StopsAt
variable {G H : Type} [Group G] [Group H] {i m : ℕ} {T : Type} [Group T]

theorem zero : StopsAt G 0 m T ↔
    Function.Bijective (MulAut.conj : G → MulAut G) ∧ Nat.card G = m ∧
      Nonempty (G ≃* T) := Iff.rfl

theorem succ : StopsAt G (i+1) m T ↔
    (¬ Nonempty (G ≃* MulAut G)) ∧ StopsAt (MulAut G) i m T := Iff.rfl

theorem transport (e : G ≃* H) (h : StopsAt H i m T) : StopsAt G i m T := by
  induction i generalizing G H with
  | zero =>
    rw [zero] at h ⊢
    refine ⟨?_, (Nat.card_congr e.toEquiv).trans h.2.1, ⟨e.trans h.2.2.some⟩⟩
    have hh : (MulAut.conj : G → MulAut G) =
        (MulAut.congr e).symm ∘ (MulAut.conj : H → MulAut H) ∘ e := by
      funext x
      apply MulEquiv.ext
      intro y
      change x * y * x⁻¹ = e.symm (e x * e y * (e x)⁻¹)
      rw [← map_inv, ← map_mul, ← map_mul, e.symm_apply_apply]
    rw [hh]
    exact (MulAut.congr e).symm.bijective.comp (h.1.comp e.bijective)
  | succ i ih =>
    rw [succ] at h ⊢
    refine ⟨?_, ih (MulAut.congr e) h.2⟩
    rintro ⟨f⟩
    exact h.1 ⟨e.symm.trans (f.trans (MulAut.congr e))⟩

/-- Only the last change needs to be strict by a separate argument. An earlier
fixed group would force its successor to be fixed too. -/
theorem step (e : MulAut G ≃* H) (h : StopsAt H (i+1) m T) : StopsAt G (i+2) m T := by
  have hn := transport e h
  rw [succ]
  refine ⟨?_, hn⟩
  rintro ⟨f⟩
  rw [succ] at hn
  exact hn.1 ⟨MulAut.congr f⟩

theorem last (e : MulAut G ≃* H)
    (f : Function.Bijective (MulAut.conj : H → MulAut H)) (he : Nat.card G ≠ Nat.card H)
    (hm : Nat.card H = m) (iso : H ≃* T) : StopsAt G 1 m T := by
  rw [succ]
  refine ⟨?_, transport e (by rw [zero]; exact ⟨f, hm, ⟨iso⟩⟩)⟩
  rintro ⟨g⟩
  exact he (Nat.card_congr (g.trans e).toEquiv)

end StopsAt
end
end GridTower
