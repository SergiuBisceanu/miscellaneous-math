import FourteenCovers.CosetDeck

/-! The two intermediate subgroups at the square. For a stabilizer H
with inverse image S from the square, N is the subgroup of S acting
trivially on the translation quotient. The second subgroup is generated
by N and the translations. Both deck actions come from these inclusions. -/

namespace FourteenCovers.Coset
open Square
noncomputable section

variable {G : Type} [Group G] {A D K U : Type*} [Group A] [Group D] [Field K]
  [AddCommGroup U] [Module K U]

structure Layer (q : RotationImage A D) (ρ : D →* Module.End K U) (H S : Subgroup G) where
  α : G →* A
  onto : Function.Surjective α
  J : H.map α = q.J
  hs : H ≤ S
  split : ∀ a ∈ S, ∃ h ∈ H, α h = α a
  μ : G → U
  full : ∀ v, ∃ x ∈ α.ker, μ x = v
  add : ∀ x ∈ α.ker, ∀ y ∈ α.ker, μ (x*y) = μ x + μ y
  ker : ∀ x ∈ α.ker, x ∈ S ↔ μ x = 0
  equiv : ∀ h ∈ H, ∀ j : q.J, j.val = α h → ∀ x ∈ α.ker,
    μ (h*x*h⁻¹) = ρ (q.π j) (μ x)

namespace Layer
variable {q : RotationImage A D} {ρ : D →* Module.End K U} {H S : Subgroup G}
  (M : Layer q ρ H S)

def V : Subgroup G := (q.π.ker.map q.J.subtype).comap M.α

def N : Subgroup G := S ⊓ M.V

theorem mem_V (g : G) : g ∈ M.V ↔ ∃ j : q.J, q.π j = 1 ∧ j.val = M.α g := Iff.rfl

theorem below : M.α.ker ≤ M.V := by
  intro g hg
  exact (M.mem_V _).mpr ⟨1,map_one _,(MonoidHom.mem_ker.mp hg).symm⟩

theorem zero : M.μ 1 = 0 := (M.ker _ (M.α.ker.one_mem)).mp S.one_mem

theorem inv {x} (hx : x ∈ M.α.ker) : M.μ x⁻¹ = -M.μ x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← M.add _ (M.α.ker.inv_mem hx) _ hx,inv_mul_cancel,M.zero]

theorem conj_mem {x} (hx : x ∈ M.α.ker) (g : G) : g*x*g⁻¹ ∈ M.α.ker :=
  M.α.normal_ker.conj_mem _ hx _

def j : H →* q.J :=
  (M.α.comp H.subtype).codRestrict q.J fun x =>
    M.J ▸ Subgroup.mem_map.mpr ⟨x.val,x.property,rfl⟩

def δ : H →* D := q.π.comp M.j

theorem onto_j : Function.Surjective M.j := by
  rintro ⟨a,ha⟩
  rw [← M.J] at ha
  obtain ⟨h,hh,rfl⟩ := Subgroup.mem_map.mp ha
  exact ⟨⟨h,hh⟩,rfl⟩

theorem onto_δ : Function.Surjective M.δ := q.onto.comp M.onto_j

theorem mem_δ (h : H) : h.val ∈ M.V ↔ M.δ h = 1 := by
  rw [M.mem_V]
  refine ⟨?_,fun he => ⟨M.j h,he,rfl⟩⟩
  rintro ⟨a,ha,e⟩
  have hh : a = M.j h := Subtype.ext e
  rw [hh] at ha
  exact ha

theorem v_normal (h : H) (z : G) (hz : z ∈ M.V) : h.val*z*h.val⁻¹ ∈ M.V := by
  obtain ⟨i,hi,he⟩ := (M.mem_V z).mp hz
  refine (M.mem_V _).mpr ⟨M.j h*i*(M.j h)⁻¹,by simp [hi],?_⟩
  rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,he,map_mul,map_mul,map_inv]
  rfl


theorem conj (z : G) (hz : z ∈ S) (i : q.J) (e : i.val = M.α z)
    (x : G) (hx : x ∈ M.α.ker) : M.μ (z*x*z⁻¹) = ρ (q.π i) (M.μ x) := by
  obtain ⟨h,hh,eq⟩ := M.split z hz
  have hk : z*h⁻¹ ∈ M.α.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,eq,mul_inv_cancel]
  have hm := M.add _ hk _ (M.conj_mem hx h)
  have he := M.add _ (M.α.ker.mul_mem hk (M.conj_mem hx h)) _ (M.α.ker.inv_mem hk)
  rw [hm,M.inv hk,M.equiv h hh i (e.trans eq.symm) x hx,add_comm (M.μ (z*h⁻¹)),
    add_neg_cancel_right] at he
  convert he using 2
  group

theorem fixed (z : G) (hz : z ∈ M.N) (x : G) (hx : x ∈ M.α.ker) :
    M.μ (z*x*z⁻¹) = M.μ x := by
  obtain ⟨j,hj,he⟩ := (M.mem_V z).mp hz.2
  rw [M.conj z hz.1 j he x hx,hj,map_one,Module.End.one_apply]

def μHom : M.α.ker →* Multiplicative U where
  toFun x := Multiplicative.ofAdd (M.μ x.val)
  map_one' := congrArg Multiplicative.ofAdd M.zero
  map_mul' x y := congrArg Multiplicative.ofAdd (M.add _ x.property _ y.property)

theorem translation : Right M.N M.μHom where
  onto v := by
    obtain ⟨x,hx,e⟩ := M.full v.toAdd
    exact ⟨⟨x,hx⟩,congrArg Multiplicative.ofAdd e⟩
  normal x z hz := by
    have hc := M.conj_mem (M.α.ker.inv_mem x.property) z
    have hs : x.val * (z*x.val⁻¹*z⁻¹) ∈ S := by
      rw [M.ker _ (M.α.ker.mul_mem x.property hc),M.add _ x.property _ hc,
        M.fixed _ hz _ (M.α.ker.inv_mem x.property),M.inv x.property,add_neg_cancel]
    refine ⟨?_,M.V.mul_mem (M.V.mul_mem (M.below x.property) hz.2)
      (M.V.inv_mem (M.below x.property))⟩
    simpa [mul_assoc] using S.mul_mem hs hz.1
  kernel x := by
    change x.val ∈ S ∧ x.val ∈ M.V ↔ M.μ x.val = 0
    rw [and_iff_left (M.below x.property), M.ker _ x.property]

theorem rotation : Right M.N M.δ where
  onto := M.onto_δ
  normal h z hz := ⟨S.mul_mem (S.mul_mem (M.hs h.property) hz.1) (S.inv_mem (M.hs h.property)),
    M.v_normal h z hz.2⟩
  kernel h := (and_iff_right (M.hs h.property)).trans (M.mem_δ h)

theorem base : Right M.V M.δ where
  onto := M.onto_δ
  normal := M.v_normal
  kernel := M.mem_δ

theorem translation_split (a : G) (ha : a ∈ M.V) :
    ∃ x : M.α.ker, x.val⁻¹*a ∈ M.N := by
  obtain ⟨j,_,hj⟩ := (M.mem_V a).mp ha
  obtain ⟨h,rfl⟩ := M.onto_j j
  have hh : M.α h.val = M.α a := hj
  have hk : a*h.val⁻¹ ∈ M.α.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,hh,mul_inv_cancel]
  refine ⟨⟨_,hk⟩,?_,M.V.mul_mem (M.V.inv_mem (M.below hk)) ha⟩
  change (a*h.val⁻¹)⁻¹*a ∈ S
  rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
  exact M.hs h.property

theorem rotation_split (a : G) (ha : a ∈ S) : ∃ h : H, h.val⁻¹*a ∈ M.N := by
  obtain ⟨h,hh,he⟩ := M.split a ha
  refine ⟨⟨h,hh⟩,S.mul_mem (S.inv_mem (M.hs hh)) ha, M.below ?_⟩
  rw [MonoidHom.mem_ker,map_mul,map_inv,show M.α (⟨h,hh⟩ : H).val = M.α a from he,
    inv_mul_cancel]


variable [Finite G]

theorem compatible (d : D) (u : Fin M.N.index) :
    (projection (show M.N ≤ M.V from inf_le_right)).map (M.rotation.move d u) =
      M.base.move d ((projection (show M.N ≤ M.V from inf_le_right)).map u) := by
  obtain ⟨h,rfl⟩ := M.onto_δ d
  obtain ⟨g,rfl⟩ := Coset.onto M.N u
  rw [M.rotation.move_coset,project_coset,project_coset,M.base.move_coset]

theorem normal (d : D) (v : U) (u : Fin M.N.index) :
    M.rotation.move d (M.translation.move (Multiplicative.ofAdd v) u) =
      M.translation.move (Multiplicative.ofAdd (ρ d v)) (M.rotation.move d u) := by
  obtain ⟨h,rfl⟩ := M.onto_δ d
  obtain ⟨g,rfl⟩ := Coset.onto M.N u
  obtain ⟨x,hx,rfl⟩ := M.full v
  have he : Multiplicative.ofAdd (ρ (M.δ h) (M.μ x)) =
      M.μHom ⟨_, M.conj_mem hx h.val⟩ :=
    congrArg Multiplicative.ofAdd (M.equiv h.val h.property (M.j h) rfl x hx).symm
  rw [he,show Multiplicative.ofAdd (M.μ x) = M.μHom ⟨x,hx⟩ from rfl,
    M.translation.move_coset,M.rotation.move_coset,M.rotation.move_coset,M.translation.move_coset]
  congr 1
  dsimp
  group

end Layer
end
end FourteenCovers.Coset
