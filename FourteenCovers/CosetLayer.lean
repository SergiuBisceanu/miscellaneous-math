import FourteenCovers.CosetGeometry

/-!
## The surviving translation quotient

For a stabilizer H in a filtered group, its attained first coefficients
form a subspace W over the prime field. At the square the test for
membership is exactly vanishing in V/W. All coefficients are taken in
the original stabilizer, before reduction to the square.
-/

namespace FourteenCovers.Coset
open Lifting AllLevels
noncomputable section

variable {G B : Type*} [Group G] [CommRing B]
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B]
  (F : Filtration G B) (e : 2 ≤ F.e) (H : Subgroup G)

private theorem hit_zero (e : 2 ≤ F.e) : F.Hit H 1 0 :=
  ⟨1,H.one_mem,(F.P 1).one_mem,
    (F.ker le_rfl e (F.P 1).one_mem).mpr (F.P 2).one_mem⟩

def firstImage (e : 2 ≤ F.e) : Submodule (ZMod p) (V B) where
  carrier := {x | F.Hit H 1 x}
  zero_mem' := hit_zero F H e
  add_mem' := F.hit_add H le_rfl e
  smul_mem' := by
    intro a v hv
    have hh (n : ℕ) : F.Hit H 1 (n • v) := by
      induction n with
      | zero => rw [zero_smul]; exact hit_zero F H e
      | succ n ih =>
        rw [succ_nsmul]
        exact F.hit_add H le_rfl e ih hv
    have ha := hh a.val
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] at ha
    exact ha

abbrev Survivors (e : 2 ≤ F.e) := V B ⧸ firstImage p F H e

def quotient (e : 2 ≤ F.e) : V B →ₗ[ZMod p] Survivors p F H e :=
  (firstImage p F H e).mkQ

theorem quotient_zero (x : V B) : quotient p F H e x = 0 ↔ F.Hit H 1 x :=
  Submodule.Quotient.mk_eq_zero _

theorem hit_iff (e : 2 ≤ F.e) (contain : F.P 2 ≤ H) (x : G) (hx : x ∈ F.P 1) :
    F.Hit H 1 (F.coeff 1 x) ↔ x ∈ H := by
  refine ⟨?_,fun h => ⟨x,h,hx,rfl⟩⟩
  rintro ⟨y,hy,hy',eq⟩
  have ha := (F.P 1).inv_mem hy'
  have hz : F.coeff 1 (y⁻¹*x) = 0 := by
    rw [F.mul le_rfl e ha hx, ← eq, ← F.mul le_rfl e ha hy', inv_mul_cancel]
    exact (F.ker le_rfl e (F.P 1).one_mem).mpr (F.P 2).one_mem
  have hh := contain ((F.ker le_rfl e ((F.P 1).mul_mem ha hx)).mp hz)
  simpa only [mul_inv_cancel_left] using H.mul_mem hy hh

/-- Equality of the leading coefficients in the original stabilizer and
its inverse image from the square. -/
theorem square_layer {Q : Type*} [Group Q] (red : G →* Q)
    (ker : red.ker = F.P 2) (down : F.P 2 ≤ F.P 1)
    (x : G) (hx : x ∈ F.P 1) :
    x ∈ (H.map red).comap red ↔ quotient p F H e (F.coeff 1 x) = 0 := by
  have h : F.P 2 ≤ (H.map red).comap red := by
    rw [← ker]
    exact fun y hy => Subgroup.mem_comap.mpr
      ((MonoidHom.mem_ker.mp hy).symm ▸ (H.map red).one_mem)
  rw [quotient_zero, ← hit_square F e red ker down H, hit_iff F _ e h x hx]

end
end FourteenCovers.Coset
