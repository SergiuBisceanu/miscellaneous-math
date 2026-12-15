import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
Two finite counting arguments for an orbit tower. The lower bound on
orbit size is proved directly on letters, without a representation over ℂ.
-/

namespace TriangularFiniteness

open Fintype

/-- Distinct simultaneous conjugacy orbits of generating pairs, each
    with trivial centralizer, occupy disjoint copies of the group. -/
theorem pair_count {G I : Type*} [Group G] [Fintype G] [Fintype I] (x y : I → G)
    (h : ∀ i j g, g * x i * g⁻¹ = x j → g * y i * g⁻¹ = y j → i = j ∧ g = 1) :
    card I ≤ card G := by
  let f : I × G → G × G := fun p =>
    (p.2 * x p.1 * p.2⁻¹, p.2 * y p.1 * p.2⁻¹)
  have hf : Function.Injective f := by
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    change (_, _) = (_, _) at he
    have hc (z : I → G) (hz : a * z i * a⁻¹ = b * z j * b⁻¹) :
        (b⁻¹ * a) * z i * (b⁻¹ * a)⁻¹ = z j := by
      calc
        _ = b⁻¹ * (a * z i * a⁻¹) * b := by simp [mul_assoc]
        _ = z j := by rw [hz]; simp [← mul_assoc]
    obtain ⟨rfl, e⟩ := h i j _ (hc x (congrArg Prod.fst he)) (hc y (congrArg Prod.snd he))
    exact Prod.ext rfl (inv_mul_eq_one.mp e).symm
  have hc := card_le_of_injective f hf
  rw [card_prod, card_prod] at hc
  exact Nat.le_of_mul_le_mul_right hc card_pos

private theorem finite_reflects {R : Type*} [Finite R] (s : Set R) (f : R → R)
    (hf : Function.Injective f) (hm : Set.MapsTo f s s) {x : R} (h : f x ∈ s) : x ∈ s := by
  have hb := ((Set.toFinite s).injOn_iff_bijOn_of_mapsTo hm).mp hf.injOn
  obtain ⟨y, hy, he⟩ := hb.surjOn h
  exact hf he ▸ hy

/-- The maps aᵢ are multiplication by lifts of distinct nonzero residual
    squares. Dᵢ is the corresponding diagonal action and U the additive
    unipotent action. Distinct residual squares have unit difference. -/
theorem orbit_size {R X I : Type*} [AddCommGroup R] [Finite R] [Fintype X]
    [Fintype I] [Nonempty I] (U : R → Equiv.Perm X) (D : I → Equiv.Perm X)
    (a : I → Equiv.Perm R)
    (h0 : ∀ x, U 0 x = x) (hadd : ∀ r s x, U (r + s) x = U r (U s x))
    (hD : ∀ i r x, U (a i r) (D i x) = D i (U r x))
    (hdiff : ∀ i j, i ≠ j → Function.Injective (fun r => a i r - a j r))
    (x : X) (t : R) (hm : U t x ≠ x) :
    card I < card X := by
  classical
  letI : Nonempty X := ⟨x⟩
  let S (z : X) : Set R := {r | U r z = z}
  let y (i : I) := Function.invFun S (S (D i x))
  have hy (i) : S (y i) = S (D i x) := Function.invFun_eq ⟨_, rfl⟩
  have hs (r z) : S (U r z) = S z := by
    ext s
    change U s (U r z) = U r z ↔ U s z = z
    rw [← hadd, add_comm, hadd, (U r).injective.eq_iff]
  have ha (i : I) (r : R) : a i r ∈ S (y i) ↔ r ∈ S x := by
    rw [hy]
    change U (a i r) (D i x) = D i x ↔ U r x = x
    rw [hD, (D i).injective.eq_iff]
  have hsub {r s : R} {z : X} (h : U r z = U s z) : r - s ∈ S z := by
    change U (r - s) z = z
    rw [sub_eq_neg_add, hadd, h, ← hadd, neg_add_cancel, h0]
  let f (i : I) := U (a i t) (y i)
  have hf (i) : S (f i) = S (D i x) := (hs _ _).trans (hy i)
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hij
    have heq : y i = y j := congrArg (Function.invFun S)
      ((hf i).symm.trans ((congrArg S he).trans (hf j)))
    have hd := hdiff i j hij
    let d (r : R) := (a i).symm (a i r - a j r)
    have hd' : Function.Injective d := (a i).symm.injective.comp hd
    have hmem (r : R) : d r ∈ S x ↔ a i r - a j r ∈ S (y i) := by
      rw [← ha i (d r)]
      simp [d]
    have hmaps : Set.MapsTo d (S x) (S x) := by
      intro r hr
      have h1 : U (a i r) (y i) = y i := (ha i r).mpr hr
      have h2 : U (a j r) (y j) = y j := (ha j r).mpr hr
      rw [← heq] at h2
      exact (hmem r).mpr (hsub (h1.trans h2.symm))
    apply hm
    apply finite_reflects (S x) d hd' hmaps (x := t)
    apply (hmem t).mpr
    change U (a i t) (y i) = U (a j t) (y j) at he
    rw [← heq] at he
    exact hsub he
  let j : I := Classical.arbitrary I
  apply card_lt_of_injective_of_notMem f hinj (b := y j)
  rintro ⟨i, hi⟩
  have heq : y i = y j := congrArg (Function.invFun S)
    ((hf i).symm.trans ((congrArg S hi).trans (hy j)))
  exact hm ((ha i t).mp (hi.trans heq.symm))

end TriangularFiniteness

namespace TriangularFiniteness

/-- Two generating words suffice. Distinct projections can be separated by
    a group element, since the special factors are supported individually. -/
theorem pair_count_of_projections {H G I : Type*} [Group H] [Group G] [Fintype G] [Fintype I]
    (x y : H) (hgen : Subgroup.closure ({x, y} : Set H) = ⊤)
    (p : I → H →* G)
    (sep : ∀ i j, i ≠ j → ∃ w, p i w = 1 ∧ p j w ≠ 1)
    (cent : ∀ i g, (∀ w, g * p i w * g⁻¹ = p i w) → g = 1) :
    Fintype.card I ≤ Fintype.card G := by
  apply pair_count (fun i => p i x) (fun i => p i y)
  intro i j g hx hy
  have he : (MulAut.conj g).toMonoidHom.comp (p i) = p j := by
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro w hw
    rcases (Set.mem_insert_iff.mp hw) with rfl | hw
    · exact hx
    · obtain rfl := Set.mem_singleton_iff.mp hw
      exact hy
  have hall (w : H) : g * p i w * g⁻¹ = p j w := DFunLike.congr_fun he w
  have hij : i = j := by
    by_contra hn
    obtain ⟨w, hw, hw'⟩ := sep i j hn
    exact hw' ((hall w).symm.trans (by simp [hw]))
  subst j
  exact ⟨rfl, cent i g hall⟩

end TriangularFiniteness
