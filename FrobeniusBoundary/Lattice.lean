import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Recovering a lattice modulo a lower power

These are the two module calculations on a punctured neighbourhood in §21.
-/

namespace FrobeniusBoundary.Lattice

variable {R : Type*} [CommRing R]

/-- The submodule of scalar multiples `aM`. -/
def multiples (a : R) (M : Type*) [AddCommGroup M] [Module R M] : Submodule R M :=
  LinearMap.range (a • (LinearMap.id : M →ₗ[R] M))

variable {L M : Type*} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]

/-- If `α ∘ β = π^k id`, the quotient of the preimage by the kernel recovers
the submodule of multiples even when the ambient modules have torsion. -/
noncomputable def preimageQuotient (π : R) (k : ℕ) (α : L →ₗ[R] M) (β : M →ₗ[R] L)
    (h : α.comp β = π ^ k • LinearMap.id) :
    let P := (multiples (π ^ k) M).comap α
    (P ⧸ (LinearMap.ker α).comap P.subtype) ≃ₗ[R] multiples (π ^ k) M := by
  let S := multiples (π ^ k) M
  let P := S.comap α
  have hr : ∀ x ∈ P, α x ∈ S := fun _ hx => hx
  have hs : Function.Surjective (α.restrict hr) := by
    rintro ⟨y, x, rfl⟩
    have hx : α (β x) = π ^ k • x := LinearMap.congr_fun h x
    exact ⟨⟨β x, show α (β x) ∈ S from ⟨x, hx.symm⟩⟩, Subtype.ext hx⟩
  exact (Submodule.quotEquivOfEq _ _ (LinearMap.ker_restrict hr).symm).trans
    ((α.restrict hr).quotKerEquivOfSurjective hs)

/-- For an untruncated lattice on which `π^k` acts injectively, multiplication
identifies reduction modulo `π^n` with the multiples in level `n+k`. -/
noncomputable def reduction (π : R) (n k : ℕ)
    (hinj : Function.Injective (fun x : M => π ^ k • x)) :
    (M ⧸ multiples (π ^ n) M) ≃ₗ[R] multiples (π ^ k) (M ⧸ multiples (π ^ (n + k)) M) := by
  let S := multiples (π ^ (n + k)) M
  let T := multiples (π ^ k) (M ⧸ S)
  let f : M →ₗ[R] M ⧸ S := π ^ k • S.mkQ
  have hr : ∀ x, f x ∈ T := fun x => ⟨S.mkQ x, rfl⟩
  have hs : Function.Surjective (f.codRestrict T hr) := by
    rintro ⟨y, z, rfl⟩
    obtain ⟨x, rfl⟩ := S.mkQ_surjective z
    exact ⟨x, rfl⟩
  have hk : LinearMap.ker (f.codRestrict T hr) = multiples (π ^ n) M := by
    rw [LinearMap.ker_codRestrict]
    ext x
    rw [LinearMap.mem_ker]
    change π ^ k • S.mkQ x = 0 ↔ _
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change (∃ y : M, π ^ (n + k) • y = π ^ k • x) ↔ ∃ y : M, π ^ n • y = x
    simp only [Nat.add_comm n k, pow_add, mul_smul, hinj.eq_iff]
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans
    ((f.codRestrict T hr).quotKerEquivOfSurjective hs)

/-- In particular the cancellation hypothesis holds on a coordinate lattice
over an integral domain, in any finite rank. -/
noncomputable def coordinates [IsDomain R] (π : R) (hπ : π ≠ 0) (n k r : ℕ) :
    let M := Fin r → R
    multiples (π ^ k) (M ⧸ multiples (π ^ (n + k)) M) ≃ₗ[R] M ⧸ multiples (π ^ n) M :=
  (reduction (M := Fin r → R) π n k (by
    intro x y h
    funext i
    exact mul_left_cancel₀ (pow_ne_zero k hπ) (congrFun h i))).symm

end FrobeniusBoundary.Lattice
