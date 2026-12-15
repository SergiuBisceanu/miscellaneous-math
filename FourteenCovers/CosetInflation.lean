import FourteenCovers.CosetGap

/-! Inflation along a surjection preserves letters and branch cycles.
The ordinary-block argument can therefore feed directly into the
arithmetic classification, without a separate geometry hypothesis
for a simultaneous level. -/

namespace FourteenCovers.Coset
open TriangularFiniteness.ProductAction AllLevels
noncomputable section

variable {G R : Type} [Group G] [Finite G] [Group R] [Finite R]
  {H : Subgroup G} {π : G →* R}

theorem coset_map (sub : π.ker ≤ H) (x y : G) :
    coset (H.map π) (π x) = coset (H.map π) (π y) ↔ coset H x = coset H y := by
  rw [coset_eq,coset_eq,← map_inv,← map_mul,← Subgroup.mem_comap,
    Subgroup.comap_map_eq_self sub]

def lettersOver (surj : Function.Surjective π) (sub : π.ker ≤ H) :
    Fin H.index ≃ Fin (H.map π).index := by
  let f := fun u => coset (H.map π) (π (Function.surjInv (onto H) u))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro u v h
    simpa [Function.surjInv_eq (onto H)] using (coset_map sub _ _).mp h
  · intro a
    obtain ⟨y,rfl⟩ := onto (H.map π) a
    obtain ⟨x,rfl⟩ := surj y
    exact ⟨coset H x,(coset_map sub _ _).mpr (Function.surjInv_eq _ _)⟩

theorem over_coset (surj : Function.Surjective π) (sub : π.ker ≤ H) (x : G) :
    lettersOver surj sub (coset H x) = coset (H.map π) (π x) :=
  (coset_map sub _ _).mpr (Function.surjInv_eq _ _)

theorem over_perm (surj : Function.Surjective π) (sub : π.ker ≤ H) (g : G) (x : Fin H.index) :
    lettersOver surj sub (perm H g x) = perm (H.map π) (π g) (lettersOver surj sub x) := by
  obtain ⟨x,rfl⟩ := onto H x
  rw [perm_coset,over_coset,over_coset,perm_coset,map_mul]

def inflate (surj : Function.Surjective π) (B : Action R) : Action G where
  n := B.n
  pos := B.pos
  act := B.act.comp π
  trans x y := by
    obtain ⟨g,hg⟩ := B.trans x y
    obtain ⟨z,rfl⟩ := surj g
    exact ⟨z,hg⟩

def toImage (surj : Function.Surjective π) (sub : π.ker ≤ H) :
    Projection (action H) (inflate surj (action (H.map π))) :=
  ⟨lettersOver surj sub,over_perm surj sub⟩

def ofImage (surj : Function.Surjective π) (sub : π.ker ≤ H) :
    Projection (inflate surj (action (H.map π))) (action H) where
  map := (lettersOver surj sub).symm
  act g x := by
    change (lettersOver surj sub).symm (perm (H.map π) (π g) x) =
      perm H g ((lettersOver surj sub).symm x)
    apply (lettersOver surj sub).injective
    rw [Equiv.apply_symm_apply,over_perm,Equiv.apply_symm_apply]

theorem genus_over (surj : Function.Surjective π) (sub : π.ker ≤ H) (t : Fin 3 → G) :
    genus t H = genus (π ∘ t) (H.map π) := by
  let A := action H
  let B := inflate surj (action (H.map π))
  let e : Points A t ≃ Points B t := {
    toFun := (toImage surj sub).onPoints t
    invFun := (ofImage surj sub).onPoints t
    left_inv := by
      intro y
      obtain ⟨i,x,rfl⟩ := point_surj y
      exact congrArg (point A t i) ((lettersOver surj sub).symm_apply_apply x)
    right_inv := by
      intro y
      obtain ⟨i,x,rfl⟩ := point_surj y
      exact congrArg (point B t i) ((lettersOver surj sub).apply_symm_apply x) }
  have hc := Nat.card_congr e
  rw [point_count,point_count] at hc
  have hn : A.n = B.n := by simpa [A,B,action,inflate] using Nat.card_congr (lettersOver surj sub)
  change (A.n + 2 - TheoremB.totalCycles (marked A t))/2 =
    (B.n + 2 - TheoremB.totalCycles (marked B t))/2
  rw [hn,hc]

section Mixed
open CyclotomicSquare.Arithmetic

variable {p n : ℕ} [Fact p.Prime] (hp : 5 < p) (hn : 2 ≤ n)
  {φ : G →* GroupAt hp hn} {t : Fin 3 → G}
  (proj : φ ∘ t = projTriple hp hn)
  (prod : t 0 * t 1 * t 2 = 1) (gen : Subgroup.closure (Set.range t) = ⊤)

omit [Finite G] in
include proj in
theorem onto_marked : Function.Surjective φ := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← projGen hp hn,← proj]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨t i,rfl⟩

include proj prod gen
attribute [local instance] rotation_normal

/-- It suffices to control the fixed fractions when the kernel of the
retained projection acts nontrivially. No split stabilizer is assumed. -/
theorem mixed_iff (bounds : ¬ φ.ker ≤ H → Test H t) :
    genus t H = 0 ↔ φ.ker ≤ H ∧ (F hp hn).P 2 ≤ H.map φ ∧
      ((F hp hn).P 1 ≤ H.map φ ∨ (signedAction hp hn (H.map φ)).reachesAxes) := by
  letI := finite_group hp hn
  by_cases h : φ.ker ≤ H
  · rw [and_iff_right h,genus_over (onto_marked hp hn proj) h,proj]
    exact arithmetic_iff hp hn _
  have he := positive_of_estimates (sheets H t prod gen) (bounds h)
  exact iff_of_false he.ne' (fun e => h e.1)

variable {I E : Type*} [Fintype I] [Group E] {B : I → Type*} [∀ i, Group (B i)]
  {K : I → Subgroup G} {π₀ : G →* E} {ψ : ∀ i, G →* B i}

/-- A simultaneous level before division by the sign. Ordinary blocks
need only the support and fixed-fraction hypotheses. The projection
to the retained coordinate may discard the common sign. -/
theorem mixed_blocks (blocks : Blocks K π₀ ψ)
    (bounds : ∀ i, ¬ K i ≤ H.normalCore → Test H t)
    (sign : ∀ g ∈ φ.ker, ∃ z ∈ H, π₀ z = π₀ g) :
    genus t H = 0 ↔ φ.ker ≤ H ∧ (F hp hn).P 2 ≤ H.map φ ∧
      ((F hp hn).P 1 ≤ H.map φ ∨ (signedAction hp hn (H.map φ)).reachesAxes) := by
  apply mixed_iff hp hn proj prod gen
  intro h
  by_contra ht
  have hk (i) : K i ≤ H.normalCore := by
    by_contra hi
    exact ht (bounds i hi)
  exact h (blocks.remove_sign (fun i => (hk i).trans H.normalCore_le)
    φ H le_rfl sign)

end Mixed
end
end FourteenCovers.Coset
