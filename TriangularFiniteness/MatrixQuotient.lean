import TriangularFiniteness.FullAction
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A concrete projective matrix quotient for Theorem B. All scalar
    units are killed, including in residue characteristic two. -/
namespace TriangularFiniteness.ProductAction
noncomputable section
open scoped Classical
open Local MatrixTools

def Linear (R : Type) [CommRing R] := {M : Mat R // IsUnit M.det}

namespace Linear

variable {R S : Type} [CommRing R] [CommRing S]

def val (g : Linear R) : Mat R := g.1
theorem det (g : Linear R) : IsUnit g.val.det := g.2
theorem inj : Function.Injective (val (R := R)) := fun _ _ h => Subtype.ext h

instance [Finite R] : Finite (Linear R) := by
  let f (g : Linear R) := (g.val.a,g.val.b,g.val.c,g.val.d)
  have hi : Function.Injective f := by
    rintro ⟨⟨a,b,c,d⟩,_⟩ ⟨⟨x,y,z,t⟩,_⟩ he
    simp [f,val] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    rfl
  exact Finite.of_injective f hi

private theorem inv_aux (A : Linear R) : ∃ B : Linear R, B.val.mul A.val = idm := by
  obtain ⟨B,h,h'⟩ := inv_exists A.val A.det
  have hd := congrArg Mat.det h
  rw [det_mul,show (idm : Mat R).det = 1 by simp [idm,Mat.det]] at hd
  have hu : IsUnit (A.val.det*B.det) := by rw [hd]; exact isUnit_one
  exact ⟨⟨B,(IsUnit.mul_iff.mp hu).2⟩,h'⟩

instance : Group (Linear R) where
  one := ⟨idm,by simp [idm,Mat.det]⟩
  mul x y := ⟨x.val.mul y.val, by rw [det_mul]; exact x.det.mul y.det⟩
  inv x := (inv_aux x).choose
  one_mul x := inj (id_left x.val)
  mul_one x := inj (id_right x.val)
  mul_assoc x y z := inj (assoc x.val y.val z.val)
  inv_mul_cancel x := inj (inv_aux x).choose_spec

def special (x : SL R) : Linear R := ⟨x.val,by rw [x.det]; exact isUnit_one⟩

def scalar (R : Type) [CommRing R] : Rˣ →* Linear R where
  toFun u := ⟨scale u idm,by simp [scale,idm,Mat.det]⟩
  map_one' := inj (by change scale _ idm = idm; simp [scale,idm])
  map_mul' u v := inj (by
    change scale (↑(u*v) : R) idm = (scale (u : R) idm).mul (scale (v : R) idm)
    simp [scale,idm,Mat.mul])

theorem scalar_mul (u : Rˣ) (A : Linear R) :
    (scalar R u * A).val = scale (u : R) A.val := by
  change (scale (u : R) idm).mul A.val = _
  simp [scale,idm,Mat.mul]

instance normal (R : Type) [CommRing R] : (scalar R).range.Normal := by
  constructor
  rintro _ ⟨u,rfl⟩ g
  refine ⟨u,?_⟩
  have h : g * scalar R u = scalar R u * g := by
    apply inj
    rw [scalar_mul]
    change g.val.mul (scale (u : R) idm) = _
    simp [scale,idm,Mat.mul,mul_comm]
  rw [h,mul_inv_cancel_right]

def mapMat (f : R →+* S) (A : Mat R) : Mat S := ⟨f A.a,f A.b,f A.c,f A.d⟩

def map (f : R →+* S) : Linear R →* Linear S where
  toFun g := ⟨mapMat f g.val,by simpa [mapMat,Mat.det] using g.det.map f⟩
  map_one' := inj (by change mapMat f idm = idm; simp [mapMat,idm])
  map_mul' g h := inj (by
    change mapMat f (g.val.mul h.val) = (mapMat f g.val).mul (mapMat f h.val)
    simp [mapMat,Mat.mul])

theorem map_scalar (f : R →+* S) :
    (scalar R).range ≤ (scalar S).range.comap (map f) := by
  rintro _ ⟨u,rfl⟩
  refine ⟨Units.map f.toMonoidHom u,inj ?_⟩
  change scale _ idm = mapMat f (scale (u : R) idm)
  simp [scale,mapMat,idm]

end Linear

abbrev Projective (R : Type) [CommRing R] := Linear R ⧸ (Linear.scalar R).range

namespace Projective

variable {R S : Type} [CommRing R] [CommRing S]

def mk (R : Type) [CommRing R] : Linear R →* Projective R :=
  QuotientGroup.mk' _

theorem onto : Function.Surjective (mk R) := QuotientGroup.mk_surjective

theorem scalar_trivial (u : Rˣ) : mk R (Linear.scalar R u) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩

def reduce (f : R →+* S) : Projective R →* Projective S :=
  QuotientGroup.map _ _ _ (Linear.map_scalar f)

theorem reduce_mk (f : R →+* S) (g : Linear R) :
    reduce f (mk R g) = mk S (Linear.map f g) := rfl

/-- Extend projectivization arbitrarily on singular matrices. -/
def cls (M : Mat R) : Projective R :=
  if h : IsUnit M.det then mk R ⟨M,h⟩ else 1

theorem cls_val (g : Linear R) : cls g.val = mk R g := dif_pos g.det

theorem cls_scalar (u : Rˣ) (M : Mat R) (h : IsUnit M.det) :
    cls (scale (u : R) M) = cls M := by
  let A : Linear R := ⟨M,h⟩
  change cls (scale (u : R) A.val) = cls A.val
  rw [← Linear.scalar_mul,cls_val,map_mul,scalar_trivial,one_mul,cls_val]

end Projective
end
end TriangularFiniteness.ProductAction
