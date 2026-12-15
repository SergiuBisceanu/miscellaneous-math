import TriangularFiniteness.FractionalLinear
import TriangularFiniteness.ResidueField

/-! The two local reductions of §§5–6. Starting with an actual
    homomorphism to a projective group over a truncated valuation ring,
    construct the line for each residue size and the quotients used
    to test orders. -/
namespace TriangularFiniteness.ProductAction
noncomputable section
open scoped Classical
open Local MatrixTools

variable {G J : Type} [Group G]

/-- A finite ring with the depth laws and a uniformizer, together with a
    projective representation. No residue field data are required. -/
structure Truncated (G : Type) [Group G] where
  R : Type
  [ring : CommRing R]
  [finite : Fintype R]
  [nontrivial : Nontrivial R]
  V : Depth R
  size : Fintype.card R = V.q ^ V.e
  uniform : V.Uniform
  proj : G →* Projective R

attribute [instance] Truncated.ring Truncated.finite Truncated.nontrivial

namespace Truncated

variable (A : Truncated G)

def lift (g : G) : Linear A.R := (Projective.onto (A.proj g)).choose

theorem lift_spec (g : G) : Projective.mk A.R (A.lift g) = A.proj g :=
  (Projective.onto (A.proj g)).choose_spec

def place : Place G where
  R := A.R
  V := A.V
  size := A.size
  P := Projective A.R
  cls := Projective.cls
  id := (Projective.cls_val (1 : Linear A.R)).trans (map_one _)
  mul X Y hx hy := by
    let x : Linear A.R := ⟨X,hx⟩
    let y : Linear A.R := ⟨Y,hy⟩
    change Projective.cls (x*y).val = Projective.cls x.val * Projective.cls y.val
    rw [Projective.cls_val,Projective.cls_val,Projective.cls_val,map_mul]
  scalar := Projective.cls_scalar
  proj := A.proj
  T g := (A.lift g).val
  unit g := (A.lift g).det
  rep g := (Projective.cls_val _).trans (A.lift_spec g)

/-- The special class attached to a determinant-one matrix. -/
def special (s : SL A.R) : Projective A.R := Projective.mk _ (Linear.special s)

theorem cls_special (s : SL A.R) : A.place.cls s.val = A.special s :=
  Projective.cls_val (Linear.special s)

variable (D : J → Truncated G)

def places (j : J) : Place G := (D j).place

private def lineOver (q : ℕ) (K : Type) [Field K] [Fintype K] (hk : Fintype.card K = q) :
    Line (places D) q := by
  let e : Option K ≃ Fin (q+1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_option,hk])
  have ho (j : J) (h : (places D j).V.q = q) :
      ∃ f : (D j).R →+* K, Function.Surjective f :=
    (D j).V.onto_field (D j).size (D j).uniform K (hk.trans h.symm)
  let f (j : J) (h : (places D j).V.q = q) := (ho j h).choose
  let a := (Equiv.permCongrHom e).toMonoidHom.comp (Fractional.action K)
  have he (g : Projective K) (x : Fin (q+1)) :
      a g x = e (Fractional.action K g (e.symm x)) := rfl
  have hs (j : J) (h : (places D j).V.q = q) (s : SL (D j).R) (x : Fin (q+1)) :
      a (Projective.reduce (f j h) ((D j).place.cls s.val)) x =
        e (Fractional.specialAction (f j h) s (e.symm x)) := by
    rw [cls_special]; rfl
  letI : Fintype (Projective K) := Fintype.ofFinite _
  refine {
    Q := Projective K
    act := a
    sharp := ?_
    reduce := fun j h => Projective.reduce (f j h)
    trans := ?_
    unipotent := ?_ }
  · intro g x y z hxy hxz hyz hx hy hz
    have hh (u) (hu : a g u = u) : Fractional.action K g (e.symm u) = e.symm u := by
      rw [he] at hu
      exact e.apply_eq_iff_eq_symm_apply.mp hu
    exact Fractional.sharp g (e.symm x) (e.symm y) (e.symm z)
      (e.symm.injective.ne hxy) (e.symm.injective.ne hxz) (e.symm.injective.ne hyz)
      (hh x hx) (hh y hy) (hh z hz)
  · intro j h x y
    obtain ⟨s,hxy⟩ := Fractional.trans (f j h) (ho j h).choose_spec (e.symm x) (e.symm y)
    exact ⟨s,(hs j h s x).trans ((congrArg e hxy).trans (e.apply_symm_apply y))⟩
  · intro j h
    refine ⟨SL.U 1,e none,fun y => ?_⟩
    exact (congrArg (· = y) (hs j h (SL.U 1) y)).to_iff.trans
      (e.apply_eq_iff_eq_symm_apply.trans ((Fractional.unique_fixed _ _).trans
        e.symm_apply_eq))

/-- Select one of the actual residue fields as a model for all the
    projections of the same size, even if the source rings differ. -/
def line (q : ℕ) (h : ∃ j, (places D j).V.q = q) : Line (places D) q := by
  let A := D h.choose
  let K := A.R ⧸ A.V.level 1
  letI : Field K := Ideal.Quotient.field _
  letI : Fintype K := Fintype.ofFinite _
  exact lineOver D q K ((Nat.card_eq_fintype_card (α := K)).symm.trans
    ((A.V.residue_size A.size A.uniform).trans h.choose_spec))

end Truncated
end
end TriangularFiniteness.ProductAction
