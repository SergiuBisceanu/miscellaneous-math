import Interpolation.Tower

/-!
# Changing the power-lift equation

At a common starting level a group homomorphism carrying the right-hand
sides to each other sends lifts to lifts. The resulting pullback of lines
uses the character precomposed with the homomorphism on p-power roots.
-/

namespace Interpolation.Tower.System

variable {p : ℕ} {G H J R : Type*} [CommGroup G] [CommGroup H] [CommGroup J] [CommRing R]

/-- A map of the equations at every level of an overlap. -/
structure Change (B : System p G) (C : System p H) where
  hom : G →* H
  level : B.d = C.d
  rhs : ∀ n, hom (B.b n) = C.b n

namespace Change

variable {B : System p G} {C : System p H} {D : System p J}
variable (F : Change B C) (χ : roots p H →* Rˣ) {n m : ℕ}

/-- The induced homomorphism on the union of the finite kernels. -/
def onRoots : roots p G →* roots p H where
  toFun x := ⟨F.hom x.val, by
    obtain ⟨k, hk⟩ := x.property
    exact ⟨k, by rw [← map_pow, hk, map_one]⟩⟩
  map_one' := Subtype.ext (map_one F.hom)
  map_mul' x y := Subtype.ext (map_mul F.hom x.val y.val)

def onLifts (x : B.lifts n) : C.lifts n :=
  ⟨F.hom x.val, by rw [← F.level, ← map_pow, x.property, F.rhs]⟩

theorem onLifts_include (h : n ≤ m) (x : B.lifts n) :
    F.onLifts (B.includeLift h x) = C.includeLift h (F.onLifts x) := rfl

theorem onRoots_ratio (x y : B.lifts n) :
    F.onRoots (B.ratio x y) = C.ratio (F.onLifts x) (F.onLifts y) :=
  Subtype.ext (map_div F.hom x.val y.val)

/-- Precomposition of coordinates. No lift is chosen in this definition. -/
def pull (n : ℕ) : C.line χ n →ₗ[R] B.line (χ.comp F.onRoots) n where
  toFun s := ⟨fun x => s.val (F.onLifts x), by
    intro x y
    change s.val (F.onLifts y) = (χ (F.onRoots (B.ratio x y))).val * s.val (F.onLifts x)
    rw [F.onRoots_ratio]
    exact s.property _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- At corresponding lifts the pullback is the identity on coordinates. -/
theorem pull_atLift (x : B.lifts n) :
    F.pull χ n = ((C.atLift χ (F.onLifts x)).trans
      (B.atLift (χ.comp F.onRoots) x).symm).toLinearMap := by
  apply LinearMap.ext
  intro s
  apply (B.atLift (χ.comp F.onRoots) x).injective
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- An earlier lift in the source suffices. No bijectivity of the underlying
homomorphism or of the map on lifts is required. -/
theorem pull_bijective (h : n ≤ m) (x : B.lifts n) :
    Function.Bijective (F.pull χ m) := by
  rw [F.pull_atLift χ (B.includeLift h x)]
  exact LinearEquiv.bijective _

theorem pull_restrict (h : n ≤ m) :
    (B.restrict (χ.comp F.onRoots) h).comp (F.pull χ m) =
      (F.pull χ n).comp (C.restrict χ h) := rfl

def identity (B : System p G) : Change B B :=
  ⟨MonoidHom.id G, rfl, fun _ => rfl⟩

def trans (E : Change C D) : Change B D where
  hom := E.hom.comp F.hom
  level := F.level.trans E.level
  rhs i := by rw [MonoidHom.comp_apply, F.rhs, E.rhs]

theorem pull_identity (χ₀ : roots p G →* Rˣ) (n : ℕ) :
    (identity B).pull χ₀ n = LinearMap.id := rfl

theorem pull_trans (E : Change C D) (ψ : roots p J →* Rˣ) (n : ℕ) :
    (F.trans E).pull ψ n = (F.pull (ψ.comp E.onRoots) n).comp (E.pull ψ n) := rfl

/-- The integral power change sends a lift z to z raised to b. -/
def power {B' : System p G} (b : ℤ) (hd : B.d = B'.d)
    (hb : ∀ i, B.b i ^ b = B'.b i) : Change B B' :=
  ⟨zpowGroupHom b, hd, hb⟩

theorem power_character {B' : System p G} (b : ℤ) (hd : B.d = B'.d)
    (hb : ∀ i, B.b i ^ b = B'.b i) (ψ : roots p G →* Rˣ) (x : roots p G) :
    (ψ.comp (power b hd hb).onRoots) x = ψ x ^ b :=
  map_zpow ψ x b

end Change
end Interpolation.Tower.System
