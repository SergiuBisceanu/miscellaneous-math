import FourteenCovers.ArithmeticTranslations
import FourteenCovers.CosetRotation
import FourteenCovers.CosetLayer

/-! The conjugation action on the first layer, followed by its faithful
action on the quotient by the first coefficients of a stabilizer. -/
namespace FourteenCovers.CyclotomicSquare.Arithmetic

open Lifting Coset Square
noncomputable section

namespace Layer
variable {G B : Type*} [Group G] [CommRing B]
  (f : Filtration G B) (e : 2 ≤ f.e) (full : ∀ v, f.Hit ⊤ 1 v)

def pick (v : V B) : G := (full v).choose

theorem pick_mem (v : V B) : pick f full v ∈ f.P 1 := (full v).choose_spec.2.1

theorem pick_coeff (v : V B) : f.coeff 1 (pick f full v) = v := (full v).choose_spec.2.2

include e in
theorem same {a b : G} (ha : a ∈ f.P 1) (hb : b ∈ f.P 1) :
    f.coeff 1 a = f.coeff 1 b ↔ a⁻¹*b ∈ f.P 2 := by
  have hi := (f.P 1).inv_mem ha
  have he : f.coeff 1 (a⁻¹) + f.coeff 1 a = 0 := by
    rw [← f.mul le_rfl e hi ha, inv_mul_cancel]
    exact (f.ker le_rfl e (f.P 1).one_mem).mpr (f.P 2).one_mem
  rw [← f.ker le_rfl e ((f.P 1).mul_mem hi hb), f.mul le_rfl e hi hb,
    ← neg_eq_iff_add_eq_zero, neg_eq_of_add_eq_zero_right he]

variable [norm1 : (f.P 1).Normal] [norm2 : (f.P 2).Normal]

def transport (g : G) (v : V B) := f.coeff 1 (g * pick f full v * g⁻¹)

include e in
theorem transport_coeff (g x : G) (hx : x ∈ f.P 1) :
    transport f full g (f.coeff 1 x) = f.coeff 1 (g*x*g⁻¹) := by
  have hy := pick_mem f full (f.coeff 1 x)
  rw [transport, same f e (norm1.conj_mem _ hy _) (norm1.conj_mem _ hx _)]
  have he := (same f e hy hx).mp (pick_coeff f full _)
  convert norm2.conj_mem _ he g using 1
  group

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B]

def linear (g : G) : Module.End (ZMod p) (V B) :=
  AddMonoidHom.toZModLinearMap p {
    toFun := transport f full g
    map_zero' := by
      have hz := (f.ker le_rfl e (f.P 1).one_mem).mpr (f.P 2).one_mem
      have h := transport_coeff f e full g 1 (f.P 1).one_mem
      simpa only [mul_one,mul_inv_cancel,hz] using h
    map_add' := by
      intro v w
      obtain ⟨x,_,hx,rfl⟩ := full v
      obtain ⟨y,_,hy,rfl⟩ := full w
      rw [← f.mul le_rfl e hx hy,transport_coeff f e full g _ ((f.P 1).mul_mem hx hy),
        transport_coeff f e full g _ hx,transport_coeff f e full g _ hy,
        ← f.mul le_rfl e (norm1.conj_mem _ hx _) (norm1.conj_mem _ hy _)]
      group
  }

theorem linear_coeff (g x : G) (hx : x ∈ f.P 1) :
    linear f e full p g (f.coeff 1 x) = f.coeff 1 (g*x*g⁻¹) :=
  transport_coeff f e full g x hx

def adjoint : G →* Module.End (ZMod p) (V B) where
  toFun := linear f e full p
  map_one' := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,_,hx,rfl⟩ := full v
    rw [linear_coeff f e full p _ x hx, one_mul, inv_one, mul_one, Module.End.one_apply]
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,_,hx,rfl⟩ := full v
    rw [Module.End.mul_apply,linear_coeff f e full p _ x hx,linear_coeff f e full p b x hx,
      linear_coeff f e full p a _ (norm1.conj_mem _ hx b)]
    group

def rotations : G ⧸ f.P 1 →* Module.End (ZMod p) (V B) :=
  QuotientGroup.lift _ (adjoint f e full p) (by
    intro g hg
    apply LinearMap.ext
    intro v
    obtain ⟨x,_,hx,rfl⟩ := full v
    change linear f e full p g (f.coeff 1 x) = f.coeff 1 x
    rw [linear_coeff f e full p g _ hx,
      f.mul le_rfl e ((f.P 1).mul_mem hg hx) ((f.P 1).inv_mem hg),
      f.mul le_rfl e hg hx,add_right_comm,← f.mul le_rfl e hg ((f.P 1).inv_mem hg),
      mul_inv_cancel, (f.ker le_rfl e (f.P 1).one_mem).mpr (f.P 2).one_mem,zero_add])

theorem rotations_coeff (g x : G) (hx : x ∈ f.P 1) :
    rotations f e full p (QuotientGroup.mk' _ g) (f.coeff 1 x) =
      f.coeff 1 (g*x*g⁻¹) := linear_coeff f e full p g x hx

end Layer


variable {p n : ℕ} [Fact p.Prime] (hp : 5 < p) (hn : 2 ≤ n)

abbrev Rot := GroupAt hp hn ⧸ (F hp hn).P 1

attribute [local instance] Coset.rotation_normal

theorem square_normal : ((F hp hn).P 2).Normal :=
  Congruence.normal (data hp hn) (pair hp hn).realization 2

attribute [local instance] square_normal

def project : GroupAt hp hn →* Rot hp hn := QuotientGroup.mk' _

theorem onto_project : Function.Surjective (project hp hn) :=
  QuotientGroup.mk'_surjective _

theorem full (v : V (GoldenSquare.B p)) : (F hp hn).Hit ⊤ 1 v :=
  (generators hp hn).full (pair hp hn).sign le_rfl (data hp hn).length v

def ad : Rot hp hn →* Module.End (ZMod p) (V (GoldenSquare.B p)) :=
  Layer.rotations (F hp hn) (data hp hn).length (full hp hn) p

theorem ad_coeff (g x : GroupAt hp hn) (hx : x ∈ (F hp hn).P 1) :
    ad hp hn (project hp hn g) ((F hp hn).coeff 1 x) = (F hp hn).coeff 1 (g*x*g⁻¹) :=
  Layer.rotations_coeff (F hp hn) (data hp hn).length (full hp hn) p _ _ hx

variable (H : Subgroup (GroupAt hp hn))

abbrev J := H.map (project hp hn)
abbrev W := Coset.firstImage p (F hp hn) H (data hp hn).length
abbrev U := Coset.Survivors p (F hp hn) H (data hp hn).length
abbrev projV := Coset.quotient p (F hp hn) H (data hp hn).length

theorem stable (j : J hp hn H) :
    W hp hn H ≤ (W hp hn H).comap (ad hp hn j.val) := by
  obtain ⟨j, x, hx, rfl⟩ := j
  rintro _ ⟨g,hg,hg',rfl⟩
  rw [Submodule.mem_comap,ad_coeff hp hn _ _ hg']
  exact ⟨x*g*x⁻¹,H.mul_mem (H.mul_mem hx hg) (H.inv_mem hx),
    (rotation_normal hp hn).conj_mem g hg' x,rfl⟩

def quotientAction : J hp hn H →* Module.End (ZMod p) (U hp hn H) where
  toFun j := (W hp hn H).mapQ (W hp hn H) (ad hp hn j.val) (stable hp hn H j)
  map_one' := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (W hp hn H) v
    rw [Submodule.mapQ_apply,Subgroup.coe_one,map_one,Module.End.one_apply,Module.End.one_apply]
  map_mul' j k := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (W hp hn H) v
    rw [Module.End.mul_apply,Submodule.mapQ_apply,Submodule.mapQ_apply,Submodule.mapQ_apply,
      Subgroup.coe_mul,map_mul,Module.End.mul_apply]

/-- Divide the projected stabilizer by the kernel on the surviving quotient. -/
abbrev Effective := J hp hn H ⧸ (quotientAction hp hn H).ker

def rotations : RotationImage (Rot hp hn) (Effective hp hn H) where
  size := rotation_size hp hn
  period := rotation_period hp hn
  J := J hp hn H
  π := QuotientGroup.mk' _
  onto := QuotientGroup.mk'_surjective _

def rho : Effective hp hn H →* Module.End (ZMod p) (U hp hn H) :=
  QuotientGroup.lift _ (quotientAction hp hn H) le_rfl

theorem rho_faithful : Function.Injective (rho hp hn H) := by
  intro u v h
  obtain ⟨a,rfl⟩ := (rotations hp hn H).onto u
  obtain ⟨b,rfl⟩ := (rotations hp hn H).onto v
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  change quotientAction hp hn H (a⁻¹*b) = 1
  change quotientAction hp hn H a = quotientAction hp hn H b at h
  rw [map_mul,← h,← map_mul,inv_mul_cancel,map_one]

theorem rho_apply (j : (rotations hp hn H).J) (v : V (GoldenSquare.B p)) :
    rho hp hn H ((rotations hp hn H).π j) (projV hp hn H v) =
      projV hp hn H (ad hp hn j.val v) := rfl

def projected (h : H) : (rotations hp hn H).J := ⟨project hp hn h.val,h.val,h.property,rfl⟩

theorem compatible (h : H) (x : GroupAt hp hn) (hx : x ∈ (F hp hn).P 1) :
    projV hp hn H ((F hp hn).coeff 1 (h.val * x * h.val⁻¹)) =
      rho hp hn H ((rotations hp hn H).π (projected hp hn H h))
        (projV hp hn H ((F hp hn).coeff 1 x)) := by
  rw [rho_apply,← ad_coeff hp hn _ _ hx]
  rfl

end
end FourteenCovers.CyclotomicSquare.Arithmetic
