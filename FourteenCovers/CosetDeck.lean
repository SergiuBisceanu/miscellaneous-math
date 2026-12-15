import FourteenCovers.CosetGeometry

/-! Regular projections for intermediate subgroups. The action on
letters is by inverse right multiplication, so that conjugating a
translation by a rotation uses the original left representation. -/

namespace FourteenCovers.Coset
open TriangularFiniteness.ProductAction
noncomputable section

variable {G : Type} [Group G] [Finite G] {X L S : Subgroup G} {D : Type*} [Group D]

theorem project_coset (h : L ≤ S) (x : G) : (projection h).map (coset L x) = coset S x := by
  change number S (forget h ((number L).symm (number L _))) = _
  rw [Equiv.symm_apply_apply]
  rfl

structure Right (L : Subgroup G) (δ : X →* D) : Prop where
  onto : Function.Surjective δ
  normal : ∀ (x : X) (z : G), z ∈ L → x.val * z * x.val⁻¹ ∈ L
  kernel : ∀ x : X, x.val ∈ L ↔ δ x = 1

namespace Right
variable {δ : X →* D} (R : Right L δ) (t : Fin 3 → G)

def slide (d : D) (u : Fin L.index) : Fin L.index :=
  coset L (Function.surjInv (Coset.onto L) u * (Function.surjInv R.onto d).val⁻¹)

theorem slide_coset (x : X) (g : G) :
    R.slide (δ x) (coset L g) = coset L (g*x.val⁻¹) := by
  let y := Function.surjInv R.onto (δ x)
  let a := Function.surjInv (Coset.onto L) (coset L g)
  have he : a⁻¹*g ∈ L := (coset_eq L a g).mp (Function.surjInv_eq _ _)
  have hh : y.val * x.val⁻¹ ∈ L := (R.kernel (y*x⁻¹)).mpr
    (by rw [map_mul,map_inv,show δ y = δ x from Function.surjInv_eq _ _,mul_inv_cancel])
  change coset L (a*y.val⁻¹) = _
  rw [coset_eq,mul_inv_rev,inv_inv]
  convert L.mul_mem (R.normal y _ he) hh using 1
  group

theorem slide_one (u : Fin L.index) : R.slide 1 u = u := by
  obtain ⟨g,rfl⟩ := Coset.onto L u
  rw [← map_one δ,R.slide_coset]
  simp

theorem slide_mul (d e : D) (u : Fin L.index) :
    R.slide (d*e) u = R.slide d (R.slide e u) := by
  obtain ⟨g,rfl⟩ := Coset.onto L u
  obtain ⟨x,rfl⟩ := R.onto d
  obtain ⟨y,rfl⟩ := R.onto e
  rw [← map_mul,R.slide_coset,R.slide_coset,R.slide_coset]
  simp [mul_assoc]

def move : D →* Equiv.Perm (Fin L.index) where
  toFun d := ⟨R.slide d,R.slide d⁻¹,fun x => by rw [← R.slide_mul,inv_mul_cancel,R.slide_one],
    fun x => by rw [← R.slide_mul,mul_inv_cancel,R.slide_one]⟩
  map_one' := Equiv.ext R.slide_one
  map_mul' d e := Equiv.ext (R.slide_mul d e)

theorem move_coset (x : X) (g : G) :
    R.move (δ x) (coset L g) = coset L (g*x.val⁻¹) := R.slide_coset _ _

theorem comm (d : D) (g : G) (u : Fin L.index) :
    R.move d (perm L g u) = perm L g (R.move d u) := by
  obtain ⟨x,rfl⟩ := R.onto d
  obtain ⟨a,rfl⟩ := Coset.onto L u
  rw [perm_coset,R.move_coset,R.move_coset,perm_coset,mul_assoc]

theorem free (u : Fin L.index) : Function.Injective (fun d => R.move d u) := by
  intro d e h
  change R.move d u = R.move e u at h
  obtain ⟨x,rfl⟩ := R.onto d
  obtain ⟨y,rfl⟩ := R.onto e
  obtain ⟨g,rfl⟩ := Coset.onto L u
  rw [R.move_coset,R.move_coset,coset_eq,mul_inv_rev,inv_inv,mul_assoc,
    inv_mul_cancel_left] at h
  have he := (R.kernel (x*y⁻¹)).mp h
  rwa [map_mul,map_inv,mul_inv_eq_one] at he

def onPoints : MulAction D (Points (action L) t) where
  smul d := (show Projection (action L) (action L) from ⟨R.move d,R.comm d⟩).onPoints t
  one_smul y := by
    obtain ⟨i,u,rfl⟩ := point_surj y
    change point (action L) t i (R.move 1 u) = _
    rw [map_one]; rfl
  mul_smul d e y := by
    obtain ⟨i,u,rfl⟩ := point_surj y
    change point (action L) t i (R.move (d*e) u) = _
    rw [map_mul]; rfl

def symmetry :
    letI := R.onPoints t
    Symmetry D (action L) t := by
  letI := R.onPoints t
  exact {
    move := R.move
    faithful := fun _ _ h => R.free (coset L 1) (congrArg (fun e => e (coset L 1)) h)
    comm := R.comm
    compatible := fun _ _ _ => rfl }

def deck (h : L ≤ S) (sub : X ≤ S)
    (split : ∀ a ∈ S, ∃ x : X, x.val⁻¹ * a ∈ L) :
    letI := R.onPoints t
    Deck D (action L) (action S) t := by
  letI := R.onPoints t
  refine {
    toProjection := projection h
    move := R.move
    compatible := fun _ _ _ => rfl
    free := R.free
    fibres := ?_ }
  intro u v
  obtain ⟨a,rfl⟩ := Coset.onto L u
  obtain ⟨b,rfl⟩ := Coset.onto L v
  rw [project_coset, project_coset,eq_comm,coset_eq]
  constructor
  · intro hm
    obtain ⟨x,hx⟩ := split _ hm
    refine ⟨δ x⁻¹,?_⟩
    change R.move (δ x⁻¹) (coset L b) = coset L a
    rw [R.move_coset,Subgroup.coe_inv,inv_inv,coset_eq,mul_inv_rev,mul_assoc]
    exact hx
  · rintro ⟨d,hd⟩
    obtain ⟨x,rfl⟩ := R.onto d
    change R.move (δ x) (coset L b) = coset L a at hd
    rw [R.move_coset,coset_eq,mul_inv_rev,inv_inv,mul_assoc] at hd
    exact (S.mul_mem_cancel_left (sub x.property)).mp (h hd)

end Right

def additivePoints {U Y : Type*} [AddCommGroup U]
    (M : MulAction (Multiplicative U) Y) : AddAction U Y where
  vadd u y := M.smul (Multiplicative.ofAdd u) y
  zero_vadd := M.one_smul
  add_vadd a b := M.mul_smul (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)

end
end FourteenCovers.Coset
