import GridTower.Factors
import GridTower.Primary
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# An index-two group of inner automorphisms

Let G be a finite simple group with twice as many automorphisms as elements.
We identify its outer quotient with a cyclic group of order two. The quotient
controls maps to small groups and shows that every automorphism of Aut(G)
preserves the inner copy of G.
-/

namespace GridTower.Simple

open GridTower.Units

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
  {Y : Type*} [Group Y] [Finite Y]

omit [Finite G] in
/-- Every homomorphism to a smaller finite group is trivial. -/
theorem small (hy : Nat.card Y < Nat.card G) (χ : G →* Y) (k : G) : χ k = 1 := by
  rcases (MonoidHom.normal_ker χ).eq_bot_or_eq_top with h | h
  · exact False.elim (hy.not_ge (Nat.card_le_card_of_injective χ (χ.ker_eq_bot_iff.mp h)))
  · exact MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top k)

variable (h : Nat.card (MulAut G) = 2 * Nat.card G)

include h in
private theorem noncomm : ¬ ∀ x y : G, x * y = y * x := by
  intro he
  letI : CommGroup G := { ‹Group G› with mul_comm := he }
  obtain ⟨g, hg⟩ := exists_zpow_surjective G
  have hinj : Function.Injective (fun f : MulAut G => f g) := by
    intro f k e
    apply MulEquiv.ext
    intro x
    obtain ⟨n, rfl⟩ := hg x
    rw [map_zpow, map_zpow, show f g = k g from e]
  have hle := Nat.card_le_card_of_injective _ hinj
  have hn : 0 < Nat.card G := Nat.card_pos
  omega

include h in
theorem inner_injective : Function.Injective (MulAut.conj : G → MulAut G) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  refine (MonoidHom.normal_ker MulAut.conj).eq_bot_or_eq_top.resolve_right ?_
  intro he
  apply noncomm h
  intro x y
  have hx : MulAut.conj x = 1 := MonoidHom.mem_ker.mp (he.symm ▸ Subgroup.mem_top x)
  have hy : MulAut.conj x y = y := by rw [hx, MulAut.one_apply]
  exact mul_inv_eq_iff_eq_mul.mp hy

include h in
theorem centerless : Shears.Centerless G := by
  intro x hx
  apply inner_injective h
  apply MulEquiv.ext
  intro y
  simp [MulAut.conj_apply, hx y]

omit [Finite G] [IsSimpleGroup G] in
theorem conjugate_inner (a : MulAut G) (g : G) :
    a * MulAut.conj g * a⁻¹ = MulAut.conj (a g) := by
  apply MulEquiv.ext
  intro y
  rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_apply,
    map_mul, map_mul, map_inv, MulAut.apply_inv_self]

/-- The subgroup of inner automorphisms. -/
abbrev Inner (G : Type*) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj : G →* MulAut G).range

omit [Finite G] [IsSimpleGroup G] in
instance inner_normal : (Inner G).Normal where
  conj_mem := by
    rintro _ ⟨g, rfl⟩ a
    exact ⟨a g, (conjugate_inner a g).symm⟩

noncomputable def innerEquiv (h : Nat.card (MulAut G) = 2 * Nat.card G) :
    G ≃* Inner G :=
  MulEquiv.ofBijective MulAut.conj.rangeRestrict
    ⟨fun _ _ he => inner_injective h (congrArg Subtype.val he),
      MulAut.conj.rangeRestrict_surjective⟩

include h in
theorem outer_card : Nat.card (MulAut G ⧸ Inner G) = 2 := by
  rw [← Subgroup.index_eq_card]
  apply Nat.mul_right_cancel (Nat.card_pos (α := ↥(Inner G)))
  rw [Subgroup.index_mul_card, ← Nat.card_congr (innerEquiv h).toEquiv, h]

noncomputable def outerEquiv (h : Nat.card (MulAut G) = 2 * Nat.card G) :
    (MulAut G ⧸ Inner G) ≃* C 2 := by
  have he := outer_card h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc := isCyclic_of_prime_card he
  rw [← he]
  exact (zmodCyclicMulEquiv hc).symm

noncomputable def outer (h : Nat.card (MulAut G) = 2 * Nat.card G) :
    MulAut G →* C 2 :=
  (outerEquiv h).toMonoidHom.comp (QuotientGroup.mk' (Inner G))

theorem outer_surjective : Function.Surjective (outer h) :=
  (outerEquiv h).surjective.comp (QuotientGroup.mk'_surjective _)

theorem outer_eq_one (a : MulAut G) : outer h a = 1 ↔ a ∈ Inner G := by
  change outerEquiv h ((QuotientGroup.mk' (Inner G)) a) = 1 ↔ _
  rw [map_eq_one_iff _ (outerEquiv h).injective, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff]

include h in
theorem square_inner (a : MulAut G) : a ^ 2 ∈ Inner G := by
  rw [← outer_eq_one h, map_pow]
  simpa only [card_C] using (pow_card_eq_one' : outer h a ^ Nat.card (C 2) = 1)

include h in
theorem small_sq (hy : Nat.card Y < Nat.card G)
    (χ : MulAut G →* Y) (k : MulAut G) : χ k ^ 2 = 1 := by
  obtain ⟨g, he⟩ := square_inner h k
  rw [← map_pow, ← he]
  exact small hy (χ.comp MulAut.conj) g


/-! ## Completeness and normal subgroups of exponent two -/

include h in
theorem noTwo : Factors.NoTwo (MulAut G) := by
  intro P hn he
  have ht : P.comap MulAut.conj = (⊥ : Subgroup G) := by
    refine (hn.comap MulAut.conj).eq_bot_or_eq_top.resolve_right ?_
    intro hp
    have invol (x : G) : x⁻¹ = x := by
      have hx : MulAut.conj x ∈ P := Subgroup.mem_comap.mp (hp.symm ▸ Subgroup.mem_top x)
      have hs : x * x = 1 := by
        apply inner_injective h
        rw [map_mul, map_one, ← pow_two]
        exact he _ hx
      exact inv_eq_of_mul_eq_one_right hs
    apply noncomm h
    intro a b
    exact (invol (a * b)).symm.trans (by rw [mul_inv_rev, invol, invol])
  intro a ha
  apply MulEquiv.ext
  intro x
  have hm : a x * x⁻¹ ∈ P.comap MulAut.conj := by
    rw [Subgroup.mem_comap, map_mul, map_inv, ← conjugate_inner, mul_assoc, mul_assoc]
    exact P.mul_mem ha (by
      rw [← mul_assoc]
      exact hn.conj_mem _ (P.inv_mem ha) _)
  rw [ht, Subgroup.mem_bot] at hm
  exact mul_inv_eq_one.mp hm

include h in
private theorem aut_injective : Function.Injective (MulAut.conj : MulAut G → MulAut (MulAut G)) := by
  intro a b e
  apply MulEquiv.ext
  intro x
  apply inner_injective h
  rw [← conjugate_inner, ← conjugate_inner]
  exact congrArg (fun f : MulAut (MulAut G) => f (MulAut.conj x)) e

include h in
private theorem restrict_inner (hsize : 2 < Nat.card G) (e : MulAut (MulAut G)) :
    ∃ f : MulAut G, ∀ x : G, MulAut.conj (f x) = e (MulAut.conj x) := by
  have lift : ∀ x : G, ∃ y : G, MulAut.conj y = e (MulAut.conj x) := by
    intro x
    apply (outer_eq_one h _).mp
    exact small (by rw [card_C]; exact hsize)
      ((outer h).comp (e.toMonoidHom.comp MulAut.conj)) x
  choose f hf using lift
  let u : G →* G := MonoidHom.mk' f (by
    intro x y
    apply inner_injective h
    rw [hf, map_mul, map_mul, map_mul, hf, hf])
  have hu : Function.Injective u := by
    intro x y he
    apply inner_injective h
    apply e.injective
    rw [← hf, ← hf, show f x = f y from he]
  exact ⟨MulEquiv.ofBijective u (Finite.injective_iff_bijective.mp hu), hf⟩

include h in
/-- An automorphism of Aut(G) agrees on the inner subgroup with conjugation by
its restriction. Its values everywhere else follow by equivariance. -/
theorem complete (hsize : 2 < Nat.card G) :
    Function.Bijective (MulAut.conj : MulAut G → MulAut (MulAut G)) := by
  refine ⟨aut_injective h, fun e => ?_⟩
  obtain ⟨f, hf⟩ := restrict_inner h hsize e
  refine ⟨f, MulEquiv.ext (fun a => MulEquiv.ext (fun y => ?_))⟩
  obtain ⟨x, rfl⟩ := f.surjective y
  rw [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply_self, MulAut.mul_apply]
  apply inner_injective h
  rw [hf, ← conjugate_inner, map_mul, map_mul, map_inv, ← hf, conjugate_inner]

/-! ## The unique nontrivial binary character -/

private theorem two_cases (u v : C 2) (hu : u ≠ 1) : v = 1 ∨ v = u :=
  (by decide : ∀ a b : C 2, a ≠ 1 → b = 1 ∨ b = a) u v hu

include h in
private theorem same_coset (hsize : 2 < Nat.card G) (χ : MulAut G →* C 2)
    {x y : MulAut G} (he : outer h x = outer h y) : χ x = χ y := by
  have hm : x * y⁻¹ ∈ Inner G := by
    rw [← outer_eq_one h, map_mul, map_inv, he, mul_inv_cancel]
  obtain ⟨g, hg⟩ := hm
  apply mul_inv_eq_one.mp
  rw [← map_inv, ← map_mul, ← hg]
  exact small (by rw [card_C]; exact hsize) (χ.comp MulAut.conj) g

/-- Evaluation on any outer automorphism identifies the character group with C₂. -/
noncomputable def characters (h : Nat.card (MulAut G) = 2 * Nat.card G)
    (hsize : 2 < Nat.card G) : (MulAut G →* C 2) ≃* C 2 := by
  let u : C 2 := Multiplicative.ofAdd 1
  have hu : u ≠ 1 := by decide
  let x := Classical.choose (outer_surjective h u)
  have hx : outer h x = u := Classical.choose_spec (outer_surjective h u)
  let eval : (MulAut G →* C 2) →* C 2 := MonoidHom.mk' (fun χ => χ x) (fun _ _ => rfl)
  refine MulEquiv.ofBijective eval ⟨?_, ?_⟩
  · intro χ ψ he
    apply MonoidHom.ext
    intro y
    rcases two_cases u (outer h y) hu with h₀ | h₁
    · have h' : outer h y = outer h 1 := h₀.trans (map_one _).symm
      rw [same_coset h hsize χ h', same_coset h hsize ψ h', map_one, map_one]
    · have h' : outer h y = outer h x := h₁.trans hx.symm
      rw [same_coset h hsize χ h', same_coset h hsize ψ h']
      exact he
  · intro y
    rcases two_cases u y hu with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨outer h, hx⟩

end GridTower.Simple
