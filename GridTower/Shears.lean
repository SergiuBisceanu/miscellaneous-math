import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.Hom.End

/-!
# Shears of a central direct factor

For a centerless group K and an abelian group A, write an automorphism of
K × A in triangular form. When automorphisms of K fix all characters with
values in A (in particular, when they are inner), the K part splits off.
-/

namespace GridTower.Shears

variable {K A : Type*} [Group K] [CommGroup A]

def Centerless (K : Type*) [Group K] : Prop :=
  ∀ x : K, (∀ y : K, x * y = y * x) → x = 1

def Invariant (K A : Type*) [Group K] [CommGroup A] : Prop :=
  ∀ (χ : K →* A) (f : MulAut K) (x : K), χ (f x) = χ x

theorem inner_invariant
    (hi : Function.Surjective (MulAut.conj : K → MulAut K)) : Invariant K A := by
  intro χ f x
  obtain ⟨k, rfl⟩ := hi f
  simp [MulAut.conj_apply, mul_assoc]

def post (K A : Type*) [Group K] [CommGroup A] : MulAut A →* MulAut (K →* A) where
  toFun g :=
    { toFun := fun χ => g.toMonoidHom.comp χ
      invFun := fun χ => g.symm.toMonoidHom.comp χ
      left_inv := fun χ => MonoidHom.ext (fun x => g.symm_apply_apply (χ x))
      right_inv := fun χ => MonoidHom.ext (fun x => g.apply_symm_apply (χ x))
      map_mul' := fun χ ψ => MonoidHom.ext (fun x => map_mul g (χ x) (ψ x)) }
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev Block (K A : Type*) [Group K] [CommGroup A] :=
  MulAut K × ((K →* A) ⋊[post K A] MulAut A)

def triangular (f : MulAut K) (χ : K →* A) (g : MulAut A) : MulAut (K × A) where
  toFun x := (f x.1, χ x.1 * g x.2)
  invFun x := (f.symm x.1, g.symm ((χ (f.symm x.1))⁻¹ * x.2))
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by
    simp only [Prod.mk_mul_mk, Prod.fst_mul, Prod.snd_mul, map_mul]
    congr 1
    ac_rfl

def assemble (h : Invariant K A) : Block K A →* MulAut (K × A) :=
  MonoidHom.mk' (fun x => triangular x.1 x.2.left x.2.right) (by
    intro x y
    apply MulEquiv.ext
    rintro ⟨k, a⟩
    change (x.1 (y.1 k), (x.2.left k * x.2.right (y.2.left k)) *
      x.2.right (y.2.right a)) = (x.1 (y.1 k), x.2.left (y.1 k) *
      x.2.right (y.2.left k * y.2.right a))
    rw [h _ _ _, map_mul, mul_assoc])

private theorem zero_block (hc : Centerless K) (F : MulAut (K × A)) (a : A) :
    (F (1, a)).1 = 1 := by
  apply hc
  intro y
  obtain ⟨⟨k,b⟩, hy⟩ := F.surjective (y, 1)
  have he : F (1,a) * (y,1) = (y,1) * F (1,a) := by
    rw [← hy, ← map_mul, ← map_mul]
    simp [mul_comm a b]
  exact congrArg Prod.fst he

private theorem shape (hc : Centerless K) (F : MulAut (K × A)) (k : K) (a : A) :
    F (k,a) = ((F (k,1)).1, (F (k,1)).2 * (F (1,a)).2) := by
  have he := map_mul F (k,1) (1,a)
  simpa [Prod.ext_iff, zero_block hc F a] using he

theorem bijective (hc : Centerless K) (h : Invariant K A) :
    Function.Bijective (assemble h) := by
  constructor
  · intro x y he
    have hh (k : K) (a : A) : (x.1 k, x.2.left k * x.2.right a) =
        (y.1 k, y.2.left k * y.2.right a) :=
      congrArg (fun f : MulAut (K × A) => f (k,a)) he
    refine Prod.ext (MulEquiv.ext fun k => congrArg Prod.fst (hh k 1)) ?_
    apply SemidirectProduct.ext
    · exact MonoidHom.ext fun k => by simpa using congrArg Prod.snd (hh k 1)
    · exact MulEquiv.ext fun a => by simpa using congrArg Prod.snd (hh 1 a)
  · intro F
    let l (f : MulAut (K × A)) := (MonoidHom.fst K A).comp
      (f.toMonoidHom.comp (MonoidHom.inl K A))
    let r (f : MulAut (K × A)) := (MonoidHom.snd K A).comp
      (f.toMonoidHom.comp (MonoidHom.inr K A))
    have hl (f : MulAut (K × A)) (k : K) : l f.symm (l f k) = k := by
      have hh := congrArg Prod.fst (shape hc f.symm (f (k,1)).1 (f (k,1)).2)
      simpa [l] using hh.symm
    have hr (f : MulAut (K × A)) (a : A) : r f.symm (r f a) = a := by
      have he : (1, (f (1,a)).2) = f (1,a) := Prod.ext (zero_block hc f a).symm rfl
      change (f.symm (1, (f (1,a)).2)).2 = a
      rw [he, f.symm_apply_apply]
    let f := MulEquiv.ofBijective (l F)
      (Function.bijective_iff_has_inverse.mpr ⟨l F.symm, hl F, hl F.symm⟩)
    let g := MulEquiv.ofBijective (r F)
      (Function.bijective_iff_has_inverse.mpr ⟨r F.symm, hr F, hr F.symm⟩)
    let χ := (MonoidHom.snd K A).comp (F.toMonoidHom.comp (MonoidHom.inl K A))
    exact ⟨(f, ⟨χ,g⟩), MulEquiv.ext (fun x => (shape hc F x.1 x.2).symm)⟩

noncomputable def split (hc : Centerless K) (h : Invariant K A) :
    MulAut (K × A) ≃* Block K A :=
  (MulEquiv.ofBijective (assemble h) (bijective hc h)).symm

end GridTower.Shears
