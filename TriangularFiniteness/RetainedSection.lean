import TriangularFiniteness.RetainedNilpotent

/-! The full stabilizer case of §8. The orbit maps to a nonzero
    abelian quotient of the principal kernel. -/
namespace TriangularFiniteness.Reduction.Section
noncomputable section
open scoped Classical
open Subgroup Moving

variable {G : Type} [Group G] {n : ℕ} (π : G →* Equiv.Perm (Fin n)) (N : Subgroup G)
  (x : Fin n)

def fixers : Subgroup N where
  carrier := {u | π u x = x}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change π a x = x at ha
    change π b x = x at hb
    simp [ha,hb]
  inv_mem' := by
    intro a ha
    change π a x = x at ha
    simp [Equiv.Perm.inv_eq_iff_eq,ha]

def M : Subgroup N := fixers π N x ⊔ _root_.commutator N

instance normal : (M π N x).Normal := by
  constructor
  intro u hu g
  have hc : ⁅g,u⁆ ∈ M π N x :=
    (show _root_.commutator N ≤ M π N x from le_sup_right)
      (commutator_mem_commutator (mem_top _) (mem_top _))
  simpa [commutatorElement_def] using (M π N x).mul_mem hc hu

instance abelian : IsMulCommutative (N ⧸ M π N x) :=
  ⟨Normal.quotient_commutative_iff_commutator_le.mpr le_sup_right⟩

instance comm : CommGroup (N ⧸ M π N x) := CommGroup.ofIsMulCommutative

abbrev A := Additive (N ⧸ M π N x)

def φ (u : N) : A π N x := Additive.ofMul (QuotientGroup.mk' (M π N x) u)

theorem onto : Function.Surjective (φ π N x) := QuotientGroup.mk_surjective

theorem add (u v : N) : φ π N x (u*v) = φ π N x u + φ π N x v := rfl

theorem ann (u : N) (hu : π u x = x) : φ π N x u = 0 :=
  congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr
    ((show fixers π N x ≤ M π N x from le_sup_left) (show u ∈ fixers π N x from hu)))

theorem nonzero [Finite G] [Group.IsNilpotent N] (move : ∃ u : N, π u x ≠ x) :
    ∃ u : N, φ π N x u ≠ 0 := by
  obtain ⟨u,hu⟩ := move
  have ht : fixers π N x ≠ ⊤ := fun e => hu (show u ∈ fixers π N x from e.symm ▸ mem_top _)
  obtain ⟨L,hL,hf⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left ht
  haveI := NormalizerCondition.normal_of_coatom L normalizerCondition_of_isNilpotent hL
  obtain ⟨v,hv⟩ : ∃ v : N, v ∉ L := by
    by_contra! h
    exact hL.1 (top_unique (fun a _ => h a))
  have hs : L ⊔ zpowers v = ⊤ := hL.lt_iff.mp
    (lt_of_le_not_ge le_sup_left (fun h => hv (h (mem_sup_right (mem_zpowers v)))))
  have hc := Normal.commutator_le_of_self_sup_commutative_eq_top hs (by infer_instance)
  refine ⟨v,fun e => hv ((show M π N x ≤ L from sup_le hf hc) ?_)⟩
  exact (QuotientGroup.eq_one_iff _).mp (congrArg Additive.toMul e)

variable [N.Normal]

def conjugate (t : G) : N →* N where
  toFun := twist N t inferInstance
  map_one' := Subtype.ext (by simp [twist])
  map_mul' a b := Subtype.ext (by simp [twist,mul_assoc])

theorem stable (t : G) (ht : π t x = x) : M π N x ≤ (M π N x).comap (conjugate N t) := by
  apply sup_le
  · intro a ha
    change π a x = x at ha
    apply (show fixers π N x ≤ M π N x from le_sup_left)
    change π (t*a.val*t⁻¹) x = x
    have e : (π t)⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.mpr ht.symm
    simp [ht,ha,e]
  rw [← Subgroup.map_le_iff_le_comap]
  change Subgroup.map _ ⁅(⊤ : Subgroup N),⊤⁆ ≤ _
  rw [Subgroup.map_commutator]
  exact (commutator_mono le_top le_top).trans (show _root_.commutator N ≤ M π N x from le_sup_right)

def T (t : G) (ht : π t x = x) : A π N x →+ A π N x :=
  MonoidHom.toAdditive (QuotientGroup.map _ _ _ (stable π N x t ht))

theorem equiv (t : G) (ht : π t x = x) (u : N) :
    φ π N x (twist N t inferInstance u) = T π N x t ht (φ π N x u) := rfl

omit [N.Normal] in
theorem same (u v : N) (e : π u x = π v x) : φ π N x u = φ π N x v := by
  have he : π (v⁻¹*u : N) x = x := by simp [e]
  have ha := ann π N x _ he
  rw [add] at ha
  have hb := ann π N x (v⁻¹*v) (by simp)
  rw [add] at hb
  exact add_left_cancel (ha.trans hb.symm)

theorem nontrivial_action (D : Subgroup G) (perf : ⁅D,D⁆ = D) (le : N ≤ D)
    (reach : ∀ d : D, ∃ u : N, π u x = π d x)
    (nz : ∃ u : N, φ π N x u ≠ 0) :
    ∃ j ∈ D, ∃ h : π j x = x, ∃ u : N, T π N x j h (φ π N x u) ≠ φ π N x u := by
  by_contra! h
  choose r hr using reach
  let f (d : D) := φ π N x (r d)
  have mul (a b : D) : f (a*b) = f a + f b := by
    let j := (r a).val⁻¹*a.val
    have hj : j ∈ D := D.mul_mem (D.inv_mem (le (r a).property)) a.property
    have he : π j x = x := by
      rw [show j = _ from rfl,map_mul,map_inv,Equiv.Perm.mul_apply,
        Equiv.Perm.inv_eq_iff_eq]
      exact (hr a).symm
    let u := r a * twist N j inferInstance (r b)
    have hu : π (r (a*b)) x = π u x := by
      rw [hr]
      change π (a.val*b.val) x = π ((r a).val * (j*(r b).val*j⁻¹)) x
      have e : (r a).val * (j*(r b).val*j⁻¹) = a.val*(r b).val*j⁻¹ := by
        rw [← mul_assoc,← mul_assoc,show (r a).val * j = a.val by simp [j]]
      have ei : (π j)⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.mpr he.symm
      simp only [e,map_mul,map_inv,Equiv.Perm.mul_apply,ei,hr]
    unfold f
    rw [same _ _ _ _ u hu,show u = _ from rfl,add,equiv π N x j he,h j hj he]
  let L : Subgroup G := {
    carrier := {g | ∃ h : g ∈ D, f ⟨g,h⟩ = 0}
    one_mem' := ⟨D.one_mem,ann π N x _ (by simpa using hr 1)⟩
    mul_mem' := by
      rintro a b ⟨ha,h⟩ ⟨hb,k⟩
      refine ⟨D.mul_mem ha hb,?_⟩
      change f ((⟨a,ha⟩ : D)*⟨b,hb⟩) = 0
      rw [mul,h,k,zero_add]
    inv_mem' := by
      rintro a ⟨ha,h⟩
      refine ⟨D.inv_mem ha,?_⟩
      have e := mul (⟨a,ha⟩ : D)⁻¹ ⟨a,ha⟩
      rw [inv_mul_cancel,h,add_zero] at e
      exact e.symm.trans (ann π N x _ (by simpa using hr 1)) }
  have hd : D ≤ L := by
    rw [← perf]
    apply commutator_le.mpr
    intro a ha b hb
    let u : D := ⟨a,ha⟩
    let v : D := ⟨b,hb⟩
    refine ⟨(u*v*u⁻¹*v⁻¹).property,?_⟩
    change f (u*v*u⁻¹*v⁻¹) = 0
    have hz : f 1 = 0 := ann π N x _ (by simpa using hr 1)
    rw [mul,mul,mul,add_right_comm (f u),← mul,add_assoc,← mul,
      mul_inv_cancel,mul_inv_cancel,hz,zero_add]
  obtain ⟨u,hu⟩ := nz
  obtain ⟨h',e⟩ := hd (le u.property)
  exact hu ((same π N x _ _ (hr ⟨_,h'⟩)).symm.trans e)

/-- The remaining representation-theoretic input on the constructed quotient. -/
inductive LinearSection {V : Type} [AddCommGroup V] (f : V →+ V) (q : ℕ) : Prop
  | factor {K W : Type} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
      (size : Fintype.card K = q) (H : AddSubgroup V) (p : H →+ W)
      (surj : Function.Surjective p) (L : W →ₗ[K] W) (moves : ∃ w, L w ≠ w)
      (inter : ∀ a : H, f a = a → L (p a) = p a)

end
end TriangularFiniteness.Reduction.Section

namespace TriangularFiniteness.Reduction.Arithmetic
open scoped Classical
open Moving Retained Subgroup Section
noncomputable section

variable {G J : Type} [Group G] {C : Cover} (B : Arithmetic C G J)

def full (i : B.Block) (x : Fin C.n) : Prop :=
  ∀ s ∈ (B.core i).S, ∃ d ∈ B.D i, B.π d x = x ∧ B.ρ i d = s

theorem displaced (j : J) (hm : B.moves j) (x : Fin C.n) :
    ∃ d : B.D (B.block j), B.π d x ≠ x := by
  by_contra! h
  let S := {y : Fin C.n | ∀ d : B.D (B.block j), B.π d y = y}
  have all := B.transitive S ⟨x,h⟩ (by
    intro k a ha d
    let g := B.gen k
    let e : B.D (B.block j) := ⟨g⁻¹*d.val*(g⁻¹)⁻¹,(B.normal_D _).conj_mem _ d.property _⟩
    have hh : B.π e a = a := ha e
    change B.π (g⁻¹*d.val*(g⁻¹)⁻¹) a = a at hh
    rw [inv_inv,map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
      Equiv.Perm.inv_eq_iff_eq] at hh
    rw [← B.mark]
    exact hh)
  apply hm
  intro d hd
  exact Equiv.ext (fun y => all y ⟨d,hd⟩)

variable [Fintype J]

theorem reach (i : B.Block) (x : Fin C.n) (hf : B.full i x) (d : B.D i) :
    ∃ u : B.kernel i, B.π u x = B.π d x := by
  have hs : B.ρ i d ∈ (B.core i).S := by
    rw [← B.projects i]
    exact ⟨_,d.property,rfl⟩
  obtain ⟨y,hy,he,hr⟩ := hf _ hs
  refine ⟨⟨d.val*y⁻¹,⟨(B.D i).mul_mem d.property ((B.D i).inv_mem hy),?_⟩⟩,?_⟩
  · change B.ρ i (d.val*y⁻¹) = 1
    rw [map_mul,map_inv,hr,mul_inv_cancel]
  change B.π (d.val*y⁻¹) x = _
  rw [map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.inv_eq_iff_eq.mpr he.symm]

def acts (i : B.Block) (x : Fin C.n) :=
  ∃ g ∈ B.D i, ∃ h : B.π g x = x, ∃ u : B.kernel i,
    T B.π (B.kernel i) x g h (φ B.π (B.kernel i) x u) ≠ φ B.π (B.kernel i) x u

theorem active (j : J) (hm : B.moves j) (x : Fin C.n) (hf : B.full (B.block j) x) :
    B.acts (B.block j) x := by
  letI := B.joint.finite
  apply nontrivial_action B.π (B.kernel (B.block j)) x (B.D (B.block j))
    (B.residues.perfect _) inf_le_left (B.reach _ _ hf)
  apply nonzero
  obtain ⟨d,hd⟩ := B.displaced j hm x
  obtain ⟨u,hu⟩ := B.reach _ _ hf d
  exact ⟨u,fun h => hd (hu.symm.trans h)⟩

theorem sectionOf (i : B.Block) (x : Fin C.n) (hf : B.full i x)
    (t : G) (ht : B.π t x = x) {q : ℕ}
    (linear : LinearSection (T B.π (B.kernel i) x t ht) q) :
    Stabilizer q B.π (B.D i) t x := by
  letI := B.joint.finite
  letI := Fintype.ofFinite (A B.π (B.kernel i) x)
  cases linear with
  | factor size H p surj L mv inter =>
    exact Stabilizer.sectionOf (B.kernel i) inf_le_left inferInstance (B.reach _ _ hf)
      (φ _ _ _) (add _ _ _) (onto _ _ _) (ann _ _ _) _ (equiv _ _ _ t ht)
      size H p surj L mv inter

end
end TriangularFiniteness.Reduction.Arithmetic

namespace TriangularFiniteness.Reduction.Arithmetic
open scoped Classical
open Moving Retained Subgroup Section
noncomputable section

variable {G J : Type} [Group G] {C : Cover} (B : Arithmetic C G J)

/-- The stabilizer acts on the quotient through its image in S. -/
theorem descend (i : B.Block) (x : Fin C.n) (a b : G)
    (ha : a ∈ B.D i) (hb : b ∈ B.D i) (ea : B.π a x = x) (eb : B.π b x = x)
    (he : B.ρ i a = B.ρ i b) :
    T B.π (B.kernel i) x a ea = T B.π (B.kernel i) x b eb := by
  let N := B.kernel i
  have hk : a*b⁻¹ ∈ N := by
    refine ⟨(B.D i).mul_mem ha ((B.D i).inv_mem hb),?_⟩
    change B.ρ i (a*b⁻¹) = 1
    rw [map_mul,map_inv,he,mul_inv_cancel]
  let k : N := ⟨_,hk⟩
  apply AddMonoidHom.ext
  intro v
  obtain ⟨u,rfl⟩ := onto B.π N x v
  rw [← equiv,← equiv]
  have e : twist N a inferInstance u * k = k * twist N b inferInstance u := by
    apply Subtype.ext
    change a*u.val*a⁻¹*(a*b⁻¹) = a*b⁻¹*(b*u.val*b⁻¹)
    simp [mul_assoc]
  have h := congrArg (φ B.π N x) e
  rw [add,add,add_comm (φ _ _ _ k)] at h
  exact add_right_cancel h

/-- At each fixed letter the full-image case now asks only for
    a linear section of the specified nonzero abelian quotient. -/
def SplitTests : Prop :=
  ∀ j, 49 ≤ B.q j → B.moves j →
    ∀ i a, 0 < a → a < C.s i → ∀ x, ∀ h : B.π (B.gen i ^ a) x = x,
      (B.full (B.block j) x → B.acts (B.block j) x →
        LinearSection (T B.π (B.kernel (B.block j)) x (B.gen i ^ a) h) (B.q j)) ∧
      (¬ B.full (B.block j) x →
        Stabilizer (B.q j) B.π (B.D (B.block j)) (B.gen i ^ a) x)

theorem localTests [Fintype J] (tests : B.SplitTests) : B.LocalTests := by
  intro j hj hm i a ha hb x hx
  obtain ⟨f,p⟩ := tests j hj hm i a ha hb x hx
  by_cases hf : B.full (B.block j) x
  · exact B.sectionOf _ x hf _ hx (f hf (B.active j hm x hf))
  exact p hf

end
end TriangularFiniteness.Reduction.Arithmetic

namespace TriangularFiniteness.Reduction.Arithmetic
open Retained

variable {I : Type*} {c : I → Cover} {g j : I → Type} [∀ i, Group (g i)] [∀ i, Fintype (j i)]
  (B : ∀ i, Arithmetic (c i) (g i) (j i))
  (tests : ∀ i, (B i).SplitTests)
  (fixed : FixedPlace.Presentations (fun i => (B i).cutoff) c)

include B tests fixed

theorem split_asymptotic (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ i, N ≤ (c i).n → |(c i).defect - (c i).ratio| < ε :=
  asymptotic B (fun i => (B i).localTests (tests i)) fixed ε he

theorem split_finite_markings (b : ℕ) :
    Set.Finite {x : Labelled | ∃ i, (c i).g ≤ b ∧ (c i).marking = x} :=
  finite_markings B (fun i => (B i).localTests (tests i)) fixed b

end TriangularFiniteness.Reduction.Arithmetic
