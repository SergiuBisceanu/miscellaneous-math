import FourteenCovers.CosetClassification

/-!
## Fixed fractions from conjugacy classes

For a uniform group element the coset and conjugate are both uniform
on their images. One can thus establish the ordinary fixed-point test
in a smaller quotient as soon as the projection of the stabilizer lies
in a subgroup with the requisite class intersections.
-/

namespace FourteenCovers.Coset
open AllLevels
noncomputable section

section Count

variable {X Y : Type*} [Finite X] [Nonempty X] [Finite Y]

def Uniform (f : X → Y) : Prop :=
  ∀ y z : Y, ∃ e : Equiv.Perm X, ∀ x, f x = y ↔ f (e x) = z

theorem Uniform.count {f : X → Y} (h : Uniform f) (s : Y → Prop) :
    Nat.card {x : X // s (f x)} * Nat.card Y =
      Nat.card X * Nat.card {y : Y // s y} := by
  letI := Fintype.ofFinite Y
  letI := Fintype.ofFinite {y : Y // s y}
  let fibre := fun y => {x // f x = y}
  let z := f (Classical.arbitrary X)
  have hc (y) : Nat.card (fibre y) = Nat.card (fibre z) := by
    obtain ⟨e,he⟩ := h y z
    exact Nat.card_congr (Equiv.subtypeEquiv e he)
  have ht := Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
  rw [Nat.card_sigma, Finset.sum_const_nat (fun y _ => hc y),
    Finset.card_univ, ← Nat.card_eq_fintype_card] at ht
  let e : {x : X // s (f x)} ≃ Σ y : {y : Y // s y}, fibre y.val := {
    toFun x := ⟨⟨f x,x.property⟩,x.val,rfl⟩
    invFun u := ⟨u.2.val,by rw [u.2.property]; exact u.1.property⟩
    left_inv _ := rfl
    right_inv := by
      rintro ⟨⟨y,hy⟩,⟨x,hx⟩⟩
      change f x = y at hx
      subst y
      rfl }
  rw [Nat.card_congr e,Nat.card_sigma,Finset.sum_const_nat (fun y _ => hc y.val),
    Finset.card_univ,← Nat.card_eq_fintype_card, ht]
  ring

def Fraction (s : Y → Prop) (b : ℚ) : Prop :=
  (Nat.card {y : Y // s y} : ℚ) ≤ Nat.card Y * b

theorem Uniform.fraction {f : X → Y} (h : Uniform f) (s : Y → Prop) (b : ℚ) :
    Fraction (fun x => s (f x)) b ↔ Fraction s b := by
  letI : Nonempty Y := ⟨f (Classical.arbitrary X)⟩
  have hx : (0 : ℚ) < Nat.card X := by exact_mod_cast Nat.card_pos
  have hy : (0 : ℚ) < Nat.card Y := by exact_mod_cast Nat.card_pos
  unfold Fraction
  rw [← mul_le_mul_iff_left₀ hy]
  conv_rhs => rw [← mul_le_mul_iff_right₀ hx]
  have e := congrArg (Nat.cast : ℕ → ℚ) (h.count s)
  push_cast at e
  rw [e]
  ring_nf

end Count

variable {G : Type} [Group G] [Finite G] (H : Subgroup G)

theorem uniform_coset : Uniform (coset H) := by
  intro y z
  obtain ⟨d,rfl⟩ := (action H).trans y z
  refine ⟨Equiv.mulLeft d,fun x => ?_⟩
  change _ ↔ coset H (d*x) = perm H d y
  rw [← perm_coset, (perm H d).injective.eq_iff]

def Class (g : G) := Set.range fun x : G => x⁻¹*g*x

def conjugate (g x : G) : Class g := ⟨x⁻¹*g*x,x,rfl⟩

omit [Finite G] in
theorem uniform_conjugate (g : G) : Uniform (conjugate g) := by
  rintro ⟨_,u,rfl⟩ ⟨_,v,rfl⟩
  let d := u⁻¹*v
  refine ⟨Equiv.mulRight d,fun x => ?_⟩
  change conjugate g x = conjugate g u ↔ conjugate g (x*d) = conjugate g v
  have he (y) : (conjugate g (y*d)).val = d⁻¹ * (conjugate g y).val * d := by
    simp [conjugate,mul_assoc]
  have hv : conjugate g v = conjugate g (u*d) := by simp [d]
  rw [hv,Subtype.ext_iff,Subtype.ext_iff,he,he,mul_left_inj,mul_right_inj]

theorem fixed_iff (g : G) (a : ℕ) (b : ℚ) :
    fixed (perm H g) a ≤ H.index * b ↔
      Fraction (fun x : G => x⁻¹*g^a*x ∈ H) b := by
  let s := fun y => perm H (g^a) y = y
  have hs : (fun x => x⁻¹*g^a*x ∈ H) = fun x => s (coset H x) := by
    funext x
    apply propext
    unfold s
    rw [perm_coset,eq_comm (a := coset _ (_*_)),coset_eq,mul_assoc]
  rw [hs, (uniform_coset H).fraction s]
  classical
  simp [Fraction,fixed,s,Finset.sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]

def ClassBound (g : G) (n : ℕ) (b : ℚ) : Prop :=
  ∀ a, 0 < a → a < n → Fraction (fun x : Class (g^a) => x.val ∈ H) b

theorem classBound_iff (g : G) (n : ℕ) (b : ℚ) :
    ClassBound H g n b ↔ PowerBound (perm H g) n b := by
  unfold ClassBound PowerBound
  apply forall_congr'
  intro a
  rw [← (uniform_conjugate (g^a)).fraction, fixed_iff]
  rfl

variable {H} {Q : Type} [Group Q] [Finite Q] {φ : G →* Q} {W : Subgroup Q}

omit [Finite G] [Finite Q] in
theorem uniform_hom (onto : Function.Surjective φ) : Uniform φ := by
  intro u v
  obtain ⟨d,e⟩ := onto (v*u⁻¹)
  refine ⟨Equiv.mulLeft d,fun x => ?_⟩
  change _ ↔ φ (d*x) = v
  rw [map_mul,e,mul_assoc,mul_eq_left,inv_mul_eq_one,eq_comm]

theorem pull_power {g : G} {n : ℕ} {b : ℚ}
    (onto : Function.Surjective φ) (sub : H.map φ ≤ W)
    (test : ClassBound W (φ g) n b) : PowerBound (perm H g) n b := by
  intro a ha hn
  rw [fixed_iff]
  have h := (fixed_iff W (φ g) a b).mp ((classBound_iff _ _ _ _).mp test a ha hn)
  rw [← (uniform_hom onto).fraction] at h
  refine le_trans ?_ h
  apply Nat.cast_le.mpr
  let i : {x : G // x⁻¹*g^a*x ∈ H} → {x : G // (φ x)⁻¹*(φ g)^a*φ x ∈ W} :=
    fun x => ⟨x.val,sub (Subgroup.mem_map.mpr ⟨_,x.property,by
      rw [map_mul,map_mul,map_inv,map_pow]⟩)⟩
  exact Nat.card_le_card_of_injective i (fun _ _ he =>
    Subtype.ext (congrArg (fun y : {x : G // (φ x)⁻¹*(φ g)^a*φ x ∈ W} => y.val) he))

/-- The subgroup test in a quotient of the group of lifts. -/
theorem test_of_classes {t : Fin 3 → G} {q : ℚ} {r : ℕ} {u v w : ℚ}
    (onto : Function.Surjective φ) (sub : H.map φ ≤ W)
    (hr : 0 < r) (bounds : FixedBounds q r u v w)
    (hu : ClassBound W (φ (t 0)) 2 u) (hv : ClassBound W (φ (t 1)) 3 v)
    (hw : ClassBound W (φ (t 2)) r w) : Test H t :=
  ⟨q,r,u,v,w,hr,bounds,pull_power onto sub hu,pull_power onto sub hv,pull_power onto sub hw⟩

end
end FourteenCovers.Coset
