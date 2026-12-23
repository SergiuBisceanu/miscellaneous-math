import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Even

/-!
# Automorphisms of affine groups

Write the translation group multiplicatively, so that the action of the linear
part is a subgroup of `MulAut V`. In particular this covers elementary abelian
2-groups. A crossed homomorphism gives an affine action. When the translation
group has exponent two, multiplying the images of the identity over an
odd-order normal subgroup produces a point fixed by that subgroup. If its
linear action fixes only the identity, the entire group fixes this point.
-/

namespace GridTower.Affine

open SemidirectProduct

variable {V : Type*} [CommGroup V] {H : Subgroup (MulAut V)}

/-- The affine group with linear part `H`. -/
abbrev GroupOf (H : Subgroup (MulAut V)) := V ⋊[H.subtype] H

/-- Each affine action with this prescribed linear part has a fixed point. -/
def Principal (H : Subgroup (MulAut V)) : Prop :=
  ∀ d : H → V, (∀ g h, d (g * h) = d g * H.subtype g (d h)) →
    ∃ v, ∀ h, d h * H.subtype h v = v

/-- The given subgroup acts with no nonidentity common fixed element. -/
def TrivialFixed (H : Subgroup (MulAut V)) : Prop :=
  ∀ v : V, (∀ h : H, H.subtype h v = v) → v = 1

section Averaging

variable (Q : Subgroup H)
  (hQ : ∀ v : V, (∀ q : Q, H.subtype q.val v = v) → v = 1)

include hQ in
theorem trivialFixed_of_subgroup : TrivialFixed H :=
  fun v hv ↦ hQ v (fun q ↦ hv q.val)

include hQ in
theorem principal_of_odd_normal [Finite Q] [Q.Normal]
    (hodd : Odd (Nat.card Q)) (hexp : ∀ v : V, v ^ 2 = 1) : Principal H := by
  classical
  letI := Fintype.ofFinite Q
  intro d hd
  let v := ∏ q : Q, d q.val
  have fixQ (a : Q) : d a.val * H.subtype a.val v = v := by
    have hpow : d a.val ^ Fintype.card Q = d a.val := by
      rw [← Nat.card_eq_fintype_card]
      obtain ⟨k, hk⟩ := hodd
      rw [hk, pow_succ, pow_mul, hexp, one_pow, one_mul]
    have hperm := Equiv.prod_comp (Equiv.mulLeft a) (fun q : Q ↦ d q.val)
    change (∏ q : Q, d (a.val * q.val)) = v at hperm
    simp only [hd, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      hpow, ← map_prod] at hperm
    exact hperm
  have uniqueQ (w : V) (hw : ∀ a : Q, d a.val * H.subtype a.val w = w) : w = v := by
    apply div_eq_one.mp
    apply hQ
    intro a
    rw [map_div, ← mul_div_mul_left_eq_div _ _ (d a.val), hw, fixQ]
  refine ⟨v, fun h ↦ uniqueQ _ ?_⟩
  intro a
  let b : Q := ⟨h⁻¹ * a.val * h, by
    simpa using (inferInstance : Q.Normal).conj_mem a.val a.property h⁻¹⟩
  have hab : a.val * h = h * b.val := by simp [b, mul_assoc]
  calc
    _ = d (a.val * h) * H.subtype (a.val * h) v := by
      simp only [map_mul, hd, MulAut.mul_apply, mul_assoc]
    _ = d h * H.subtype h (d b.val * H.subtype b.val v) := by
      rw [hab]
      simp only [map_mul, hd, MulAut.mul_apply, mul_assoc]
    _ = _ := by rw [fixQ]

end Averaging

section Conjugation

/-- Linear conjugation by an element of the normalizer of the acting group. -/
def linear (H : Subgroup (MulAut V)) : H.normalizer →* MulAut (GroupOf H) where
  toFun a := SemidirectProduct.congr a.val (H.normalizerMonoidHom a) (by
    intro h
    apply MulEquiv.ext
    intro v
    change a.val (h.val v) = (a.val * h.val * a.val⁻¹) (a.val v)
    simp)
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply SemidirectProduct.ext
    · rfl
    · change H.normalizerMonoidHom 1 x.right = x.right
      rw [map_one, MulAut.one_apply]
  map_mul' := by
    intro a b
    apply MulEquiv.ext
    intro x
    apply SemidirectProduct.ext
    · rfl
    · change H.normalizerMonoidHom (a * b) x.right =
        H.normalizerMonoidHom a (H.normalizerMonoidHom b x.right)
      rw [map_mul, MulAut.mul_apply]

theorem linear_inl (a : H.normalizer) (v : V) :
    linear H a (inl v) = inl (a.val v) := by
  apply SemidirectProduct.ext
  · rfl
  · exact map_one (H.normalizerMonoidHom a)

/-- Affine conjugation with arbitrary translation and a normalizing linear part. -/
def conjugation (H : Subgroup (MulAut V)) : GroupOf H.normalizer →* MulAut (GroupOf H) :=
  SemidirectProduct.lift (MulAut.conj.comp inl) (linear H) (by
    intro a
    apply MonoidHom.ext
    intro v
    apply MulEquiv.ext
    intro x
    change MulAut.conj (inl (a.val v)) x =
      (linear H a * MulAut.conj (inl v : GroupOf H) * (linear H a)⁻¹ : MulAut (GroupOf H)) x
    simp [MulAut.conj_apply, linear_inl])

theorem conjugation_apply (a : GroupOf H.normalizer) (x : GroupOf H) :
    conjugation H a x = inl a.left * linear H a.right x * (inl a.left)⁻¹ := rfl

theorem conjugation_inl (a : GroupOf H.normalizer) (v : V) :
    conjugation H a (inl v) = inl (a.right.val v) := by
  rw [conjugation_apply, linear_inl, ← map_inv, ← map_mul, ← map_mul]
  simp [mul_comm a.left]

theorem conjugation_inr_right (a : GroupOf H.normalizer) (h : H) :
    (conjugation H a (inr h)).right = H.normalizerMonoidHom a.right h := by
  rw [conjugation_apply]
  simp only [mul_right, right_inl, inv_right, inv_one, mul_one, one_mul]
  rfl

theorem conjugation_inr_left (a : GroupOf H.normalizer) (h : H) :
    (conjugation H a (inr h)).left =
      a.left * (H.normalizerMonoidHom a.right h).val (a.left⁻¹) := by
  rw [conjugation_apply, ← map_inv]
  simp only [mul_left, mul_right, right_inl, left_inl, one_mul, map_one, MulAut.one_apply]
  change a.left * a.right.val 1 * _ = _
  rw [map_one, mul_one]
  rfl

theorem conjugation_injective (hfix : TrivialFixed H) :
    Function.Injective (conjugation H) := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  have ha₁ : a.right = 1 := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro v
    have hv := conjugation_inl a v
    rw [ha, MulAut.one_apply] at hv
    exact (inl_inj.mp hv).symm
  apply SemidirectProduct.ext _ ha₁
  apply hfix
  intro h
  have hh := conjugation_inr_left a h
  rw [ha, MulAut.one_apply, left_inr, ha₁, map_one, MulAut.one_apply, map_inv] at hh
  exact (mul_inv_eq_one.mp hh.symm).symm

end Conjugation

section Restriction

/-- Invariance of translations under *all* automorphisms of the affine group. -/
abbrev TranslationsCharacteristic (H : Subgroup (MulAut V)) :=
  (inl : V →* GroupOf H).range.Characteristic

variable (hchar : TranslationsCharacteristic H)

include hchar in
theorem map_inl (f : MulAut (GroupOf H)) (v : V) :
    f (inl v) = inl (f (inl v)).left := by
  have hv : f (inl v) ∈ (inl : V →* GroupOf H).range :=
    (Subgroup.characteristic_iff_le_comap.mp hchar f) ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := hv
  rw [← hw, left_inl]

/-- Restrict an abstract automorphism to the translations. -/
def restrict (f : MulAut (GroupOf H)) : MulAut V where
  toFun v := (f (inl v)).left
  invFun v := (f.symm (inl v)).left
  left_inv v := by
    change (f.symm (inl (f (inl v)).left)).left = v
    rw [← map_inl hchar f, MulEquiv.symm_apply_apply, left_inl]
  right_inv v := by
    change (f (inl (f.symm (inl v)).left)).left = v
    rw [← map_inl hchar f.symm, MulEquiv.apply_symm_apply, left_inl]
  map_mul' v w := by
    rw [map_mul, map_mul, map_inl hchar f v, map_inl hchar f w]
    simp

theorem restrict_inl (f : MulAut (GroupOf H)) (v : V) :
    f (inl v) = inl (restrict hchar f v) := map_inl hchar f v

theorem intertwines (f : MulAut (GroupOf H)) (h : H) (v : V) :
    restrict hchar f (h.val v) = (f (inr h)).right.val (restrict hchar f v) := by
  have hcomm : (inl (h.val v) : GroupOf H) * inr h = inr h * inl v := by
    apply SemidirectProduct.ext <;> simp
  have heq := congrArg f hcomm
  rw [map_mul, map_mul, restrict_inl hchar, restrict_inl hchar f v] at heq
  have hl := congrArg SemidirectProduct.left heq
  simp only [mul_left, right_inl, left_inl, map_one, MulAut.one_apply, Subgroup.subtype_apply] at hl
  rw [mul_comm] at hl
  exact mul_left_cancel hl

theorem restrict_conj (f : MulAut (GroupOf H)) (h : H) :
    restrict hchar f * h.val * (restrict hchar f)⁻¹ = (f (inr h)).right.val := by
  apply MulEquiv.ext
  intro v
  simp only [MulAut.mul_apply, intertwines hchar, MulAut.inv_apply, MulEquiv.apply_symm_apply]

theorem restrict_mem (f : MulAut (GroupOf H)) : restrict hchar f ∈ H.normalizer := by
  rw [Subgroup.mem_normalizer_iff]
  intro b
  constructor
  · intro hb
    rw [restrict_conj hchar f ⟨b, hb⟩]
    exact (f (inr _)).right.property
  · intro hb
    let c : H := ⟨_, hb⟩
    have heq := restrict_conj hchar f.symm c
    change (restrict hchar f)⁻¹ * (restrict hchar f * b * (restrict hchar f)⁻¹) *
        ((restrict hchar f)⁻¹)⁻¹ = _ at heq
    simp [mul_assoc] at heq
    rw [heq]
    exact (f.symm (inr c)).right.property

/-- The translational component of an automorphism, in the coordinates
defined by its restriction to translations. -/
def cocycle (f : MulAut (GroupOf H)) (h : H) : V :=
  (restrict hchar f).symm (f (inr h)).left

theorem cocycle_mul (f : MulAut (GroupOf H)) (g h : H) :
    cocycle hchar f (g * h) = cocycle hchar f g * H.subtype g (cocycle hchar f h) := by
  apply (restrict hchar f).injective
  simp only [cocycle, map_mul, MulEquiv.apply_symm_apply, mul_left, Subgroup.subtype_apply,
    intertwines hchar]

include hchar in
theorem conjugation_surjective (hprincipal : Principal H) :
    Function.Surjective (conjugation H) := by
  intro f
  obtain ⟨v, hv⟩ := hprincipal (cocycle hchar f) (cocycle_mul hchar f)
  let a : GroupOf H.normalizer :=
    ⟨restrict hchar f v, ⟨restrict hchar f, restrict_mem hchar f⟩⟩
  have hr (h : H) : H.normalizerMonoidHom a.right h = (f (inr h)).right :=
    Subtype.ext (restrict_conj hchar f h)
  have heq (h : H) : conjugation H a (inr h) = f (inr h) := by
    apply SemidirectProduct.ext
    · rw [conjugation_inr_left, hr, map_inv, mul_inv_eq_iff_eq_mul]
      have hp := congrArg (restrict hchar f) (hv h)
      simp only [cocycle, map_mul, MulEquiv.apply_symm_apply, Subgroup.subtype_apply,
        intertwines hchar] at hp
      exact hp.symm
    · rw [conjugation_inr_right, hr]
  refine ⟨a, MulEquiv.ext (fun x ↦ ?_)⟩
  rw [← inl_left_mul_inr_right x, map_mul, map_mul, heq, conjugation_inl, restrict_inl hchar f]

/-- All automorphisms come uniquely from affine conjugation. -/
noncomputable def normalizerEquiv (hfix : TrivialFixed H) (hprincipal : Principal H)
    (hc : TranslationsCharacteristic H) : GroupOf H.normalizer ≃* MulAut (GroupOf H) :=
  MulEquiv.ofBijective (conjugation H)
    ⟨conjugation_injective hfix, conjugation_surjective hc hprincipal⟩

end Restriction

section Characteristic

variable (Q : Subgroup H) [Q.Normal] (hodd : Odd (Nat.card Q))
  (hC : Subgroup.centralizer (Q : Set H) ≤ Q)

omit [Q.Normal] in
include hodd in
theorem odd_no_involution (h : H) (hh : h ∈ Q) (hpow : h ^ 2 = 1) : h = 1 := by
  let a : Q := ⟨h, hh⟩
  have ha : a ^ 2 = 1 := Subtype.ext hpow
  have hcard : a ^ Nat.card Q = 1 := pow_card_eq_one'
  obtain ⟨k, hk⟩ := hodd
  rw [hk, pow_succ, pow_mul, ha, one_pow, one_mul] at hcard
  exact congrArg Subtype.val hcard

include hodd hC in
/-- A normal subgroup of exponent two centralizes any normal odd-order
subgroup. If the latter contains its centralizer, the former is trivial. -/
theorem normal_exp_two_trivial (P : Subgroup H) (hP : P.Normal)
    (hexpP : ∀ p ∈ P, p ^ 2 = 1) (p : H) (hp : p ∈ P) : p = 1 := by
  apply odd_no_involution Q hodd p _ (hexpP p hp)
  apply hC
  rw [Subgroup.mem_centralizer_iff]
  intro q hq
  have hcomm : q * p * q⁻¹ * p⁻¹ = 1 := by
    have hP' : q * p * q⁻¹ * p⁻¹ ∈ P :=
      P.mul_mem (hP.conj_mem p hp q) (P.inv_mem hp)
    apply odd_no_involution Q hodd _ _ (hexpP _ hP')
    rw [mul_assoc, mul_assoc]
    exact Q.mul_mem hq ((inferInstance : Q.Normal).conj_mem _ (Q.inv_mem hq) p)
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hcomm)

omit [Q.Normal] in
/-- If the linear part has no nontrivial normal subgroup of exponent two,
projecting the image of the translations to it gives the trivial subgroup. -/
theorem translations_characteristic_of_noTwo
    (hn : ∀ P : Subgroup H, P.Normal → (∀ p ∈ P, p ^ 2 = 1) → ∀ p ∈ P, p = 1)
    (hexp : ∀ v : V, v ^ 2 = 1) : TranslationsCharacteristic H := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro f
  let t : V →* GroupOf H := inl
  have ht : t.range.Normal := by
    rw [show t.range = rightHom.ker from range_inl_eq_ker_rightHom]
    infer_instance
  let P := (t.range.map f.toMonoidHom).map rightHom
  have hP : P.Normal :=
    (ht.map f.toMonoidHom f.surjective).map rightHom rightHom_surjective
  have hexpP (p : H) (hp : p ∈ P) : p ^ 2 = 1 := by
    obtain ⟨x, ⟨y, ⟨v, rfl⟩, rfl⟩, rfl⟩ := hp
    rw [← map_pow, ← map_pow, ← map_pow, hexp, map_one, map_one, map_one]
  intro x hx
  rw [range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  exact hn P hP hexpP _ ⟨x, hx, rfl⟩

include hodd hC in
theorem translations_characteristic (hexp : ∀ v : V, v ^ 2 = 1) :
    TranslationsCharacteristic H :=
  translations_characteristic_of_noTwo (normal_exp_two_trivial Q hodd hC) hexp

/-- Under the odd normal subgroup criterion, the full abstract automorphism
group is the affine group with the same translations and with linear part
enlarged to its normalizer. -/
noncomputable def normalizerEquivOfOdd [Finite Q]
    (hexp : ∀ v : V, v ^ 2 = 1)
    (hQ : ∀ v : V, (∀ q : Q, H.subtype q.val v = v) → v = 1)
    (ho : Odd (Nat.card Q)) (hc : Subgroup.centralizer (Q : Set H) ≤ Q) :
    GroupOf H.normalizer ≃* MulAut (GroupOf H) :=
  normalizerEquiv (trivialFixed_of_subgroup Q hQ)
    (principal_of_odd_normal Q hQ ho hexp) (translations_characteristic Q ho hc hexp)

end Characteristic

section Inner

/-- The natural inclusion of affine groups. -/
def inclusion (H : Subgroup (MulAut V)) : GroupOf H →* GroupOf H.normalizer :=
  SemidirectProduct.map (MonoidHom.id V)
    (Subgroup.inclusion Subgroup.le_normalizer) (fun _ ↦ rfl)

theorem inclusion_injective (H : Subgroup (MulAut V)) :
    Function.Injective (inclusion H) := by
  intro a b hab
  have hl := congrArg SemidirectProduct.left hab
  have hr := congrArg SemidirectProduct.right hab
  exact SemidirectProduct.ext hl (Subgroup.inclusion_injective Subgroup.le_normalizer hr)

theorem inclusion_surjective_iff (H : Subgroup (MulAut V)) :
    Function.Surjective (inclusion H) ↔ H.normalizer = H := by
  constructor
  · intro hs
    apply le_antisymm _ Subgroup.le_normalizer
    intro a ha
    obtain ⟨x, hx⟩ := hs (inr ⟨a, ha⟩)
    have he : x.right.val = a :=
      congrArg (fun y : GroupOf H.normalizer ↦ y.right.val) hx
    exact he ▸ x.right.property
  · intro he a
    refine ⟨⟨a.left, ⟨a.right.val, ?_⟩⟩, rfl⟩
    exact (le_of_eq he) a.right.property

/-- Under the affine identification, the canonical inner automorphism map
is exactly the inclusion into the next affine group. -/
theorem conjugation_inclusion (a : GroupOf H) :
    conjugation H (inclusion H a) = MulAut.conj a := by
  have he : linear H (inclusion H a).right = MulAut.conj (inr a.right : GroupOf H) := by
    apply MulEquiv.ext
    intro x
    rw [MulAut.conj_apply, ← map_inv]
    apply SemidirectProduct.ext
    · simp only [mul_left, mul_right, left_inr, right_inr, map_one, one_mul, mul_one]
      rfl
    · rfl
  change MulAut.conj (inl a.left : GroupOf H) * linear H (inclusion H a).right = _
  rw [he, ← map_mul, inl_left_mul_inr_right]

/-- An affine group satisfying the two fixed-point hypotheses and the
characteristic condition is complete exactly when its linear part is
self-normalizing. -/
theorem complete_iff (hfix : TrivialFixed H) (hprincipal : Principal H)
    (hc : TranslationsCharacteristic H) :
    Function.Bijective (MulAut.conj : GroupOf H → MulAut (GroupOf H)) ↔ H.normalizer = H := by
  rw [← inclusion_surjective_iff]
  have hinj := conjugation_injective hfix
  constructor
  · intro hb x
    obtain ⟨a, ha⟩ := hb.surjective (conjugation H x)
    exact ⟨a, hinj ((conjugation_inclusion a).trans ha)⟩
  · intro hs
    have he : (MulAut.conj : GroupOf H → MulAut (GroupOf H)) =
        conjugation H ∘ inclusion H := funext (fun x ↦ (conjugation_inclusion x).symm)
    rw [he]
    exact Function.Bijective.comp ⟨hinj, conjugation_surjective hc hprincipal⟩
      ⟨inclusion_injective H, hs⟩

end Inner

end GridTower.Affine
