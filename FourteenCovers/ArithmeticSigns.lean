import FourteenCovers.ArithmeticLifts
import FourteenCovers.CosetArithmetic

/-! Spherical pairs can be read from signed linear forms on the six
axes, with rotations tested on the twelve endpoints. -/
namespace FourteenCovers.CyclotomicSquare.Arithmetic

open Lifting Coset Square
noncomputable section

variable {p n : ℕ} [Fact p.Prime] (hp : 5 < p) (hn : 2 ≤ n)
  (H : Subgroup (GroupAt hp hn))
attribute [local instance] Coset.rotation_normal

def Pattern.signed {hp : 5 < p} {hn : 2 ≤ n} (D : Pattern hp hn) : Prop :=
  ∃ (f : V (GoldenSquare.B p) →ₗ[ZMod p] ZMod p) (w : EndPoint),
    D.space = LinearMap.ker f ∧ f (vector hp hn w) = 1 ∧
    ∀ v, f (vector hp hn v) ≠ 0 → ∃ j ∈ D.rot,
      (∀ x, f (ad hp hn j x) = f x) ∧
      (turn hp hn j w = v ∨ turn hp hn j w = reverseEnd v)

private theorem test (j : J hp hn H) :
    (rotations hp hn H).π j = 1 ↔
      ∀ x, projV hp hn H (ad hp hn j.val x) = projV hp hn H x := by
  change QuotientGroup.mk' (quotientAction hp hn H).ker j = 1 ↔ _
  rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff,MonoidHom.mem_ker]
  constructor
  · intro h x
    change quotientAction hp hn H j (projV hp hn H x) = _
    rw [h,Module.End.one_apply]
  · intro h
    apply LinearMap.ext
    intro u
    obtain ⟨x,rfl⟩ := (W hp hn H).mkQ_surjective u
    exact h x

private theorem reach :
    (signedAction hp hn H).reachesAxes ↔
    ∃ w, projV hp hn H (vector hp hn w) ≠ 0 ∧
      ∀ v, projV hp hn H (vector hp hn v) ≠ 0 → ∃ j ∈ J hp hn H,
        (∀ x, projV hp hn H (ad hp hn j x) = projV hp hn H x) ∧
        (turn hp hn j w = v ∨ turn hp hn j w = reverseEnd v) := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w.val,by rw [← value]; exact w.property,fun v hv => ?_⟩
    obtain ⟨j,hj,h⟩ := hw ⟨v,by rw [value]; exact hv⟩
    exact ⟨j.val,j.property,(test hp hn H j).mp hj,
      h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
  · rintro ⟨w,hw,h⟩
    refine ⟨⟨w,by rw [value]; exact hw⟩,fun v => ?_⟩
    obtain ⟨j,hj,he,ht⟩ := h v.val (by rw [← value]; exact v.property)
    exact ⟨⟨j,hj⟩,(test hp hn H ⟨j,hj⟩).mpr he,ht.imp Subtype.ext Subtype.ext⟩

private theorem same_kernel (f : V (GoldenSquare.B p) →ₗ[ZMod p] ZMod p)
    (e : W hp hn H = LinearMap.ker f) (x y) :
    projV hp hn H x = projV hp hn H y ↔ f x = f y := by
  rw [← sub_eq_zero,← map_sub,quotient_zero]
  change x-y ∈ W hp hn H ↔ _
  rw [e,LinearMap.mem_ker,map_sub,sub_eq_zero]

theorem signed_iff :
    (signedAction hp hn H).reachesAxes ↔ (pattern hp hn H).signed := by
  rw [reach]
  constructor
  · rintro ⟨w,hw,h⟩
    let u := projV hp hn H (vector hp hn w)
    have hgen (v : EndPoint) : ∃ c : ZMod p, projV hp hn H (vector hp hn v) = c • u := by
      by_cases hv : projV hp hn H (vector hp hn v) = 0
      · exact ⟨0,by rw [hv,zero_smul]⟩
      obtain ⟨j,_,hj,he|he⟩ := h v hv
      · refine ⟨1,?_⟩
        rw [← he,turn_vector,hj,one_smul]
      · have ht := hj (vector hp hn w)
        rw [← turn_vector,he,vector_neg,map_neg] at ht
        exact ⟨-1,by rw [neg_smul,one_smul]; simpa only [neg_neg] using congrArg Neg.neg ht⟩
    choose c hc using hgen
    let f := (axes hp hn).v.constr (ZMod p) (fun i => c (i,false))
    have ef : projV hp hn H = f.smulRight u := by
      apply (axes hp hn).v.ext
      intro i
      rw [LinearMap.smulRight_apply,show f ((axes hp hn).v i) = c (i,false) from
        Module.Basis.constr_basis _ _ _ _]
      exact hc (i,false)
    have e : W hp hn H = LinearMap.ker f := by
      ext x
      change (F hp hn).Hit H 1 x ↔ f x = 0
      rw [← quotient_zero p (F hp hn) (data hp hn).length H]
      change projV hp hn H x = 0 ↔ _
      rw [ef,LinearMap.smulRight_apply,smul_eq_zero,or_iff_left (show u ≠ 0 from hw)]
    refine ⟨f,w,e,?_,fun v hv => ?_⟩
    · apply smul_left_injective (ZMod p) hw
      change f (vector hp hn w) • u = (1 : ZMod p) • u
      rw [← LinearMap.smulRight_apply,← ef,one_smul]
    · have hne : projV hp hn H (vector hp hn v) ≠ 0 := by
        rw [ef,LinearMap.smulRight_apply]
        exact smul_ne_zero hv hw
      obtain ⟨j,hj,he,ht⟩ := h v hne
      exact ⟨j,hj,fun x => (same_kernel hp hn H f e _ _).mp (he x),ht⟩
  · rintro ⟨f,w,e,hw,h⟩
    have hz (v) : projV hp hn H (vector hp hn v) ≠ 0 ↔ f (vector hp hn v) ≠ 0 := by
      simpa using not_congr (same_kernel hp hn H f e (vector hp hn v) 0)
    refine ⟨w,(hz w).mpr (by rw [hw]; exact one_ne_zero),fun v hv => ?_⟩
    obtain ⟨j,hj,he,ht⟩ := h v ((hz v).mp hv)
    exact ⟨j,hj,fun x => (same_kernel hp hn H f e _ _).mpr (he x),ht⟩


/-- In particular, enumeration on stable pairs suffices at every depth. -/
theorem pattern_iff :
    letI := finite_group hp hn
    genus (projTriple hp hn) H = 0 ↔ (F hp hn).P 2 ≤ H ∧
      ((pattern hp hn H).space = ⊤ ∨ (pattern hp hn H).signed) := by
  letI := finite_group hp hn
  rw [arithmetic_iff,signed_iff]
  apply and_congr_right
  intro hH
  apply or_congr_left
  constructor
  · intro h
    apply top_unique
    intro v _
    obtain ⟨x,_,hx,he⟩ := full hp hn v
    exact ⟨x,h hx,hx,he⟩
  · intro h x hx
    apply (hit_iff _ H (data hp hn).length hH x hx).mp
    change (F hp hn).coeff 1 x ∈ (pattern hp hn H).space
    rw [h]
    exact Submodule.mem_top

theorem Pattern.genus_iff {hp : 5 < p} {hn : 2 ≤ n} (D : Pattern hp hn) :
    letI := finite_group hp hn
    genus (projTriple hp hn) D.stabilizer = 0 ↔ D.space = ⊤ ∨ D.signed := by
  letI := finite_group hp hn
  rw [pattern_iff,and_iff_right D.contains,D.realizes]


open scoped Classical

def signAt (p : ℕ) (S : Set EndPoint) (v : EndPoint) : ZMod p :=
  if v ∈ S then 1 else if reverseEnd v ∈ S then -1 else 0

def signForm (S : Set EndPoint) : V (GoldenSquare.B p) →ₗ[ZMod p] ZMod p :=
  (axes hp hn).v.constr (ZMod p) (fun i => signAt p S (i,false))

private theorem rev_rev (v : EndPoint) : reverseEnd (reverseEnd v) = v := by
  rcases v with ⟨i,_|_⟩ <;> rfl

theorem signForm_endpoint (S : Set EndPoint) (sep : ∀ v ∈ S, reverseEnd v ∉ S)
    (v : EndPoint) : signForm hp hn S (vector hp hn v) = signAt p S v := by
  have he (i) : signForm hp hn S (vector hp hn (i,false)) = signAt p S (i,false) :=
    Module.Basis.constr_basis (axes hp hn).v (ZMod p) _ _
  rcases v with ⟨i,_|_⟩
  · exact he i
  · change signForm hp hn S (vector hp hn (reverseEnd (i,false))) = _
    rw [vector_neg,map_neg,he]
    change -(if (i,false) ∈ S then (1 : ZMod p) else if (i,true) ∈ S then -1 else 0) =
      if (i,true) ∈ S then 1 else if (i,false) ∈ S then -1 else 0
    by_cases h : (i,false) ∈ S
    · have h' : (i,true) ∉ S := sep _ h
      simp [h,h']
    · by_cases h' : (i,true) ∈ S <;> simp [h,h']

include hp in
private theorem opposite_values : (1 : ZMod p) ≠ -1 := by
  intro h
  have h2 : (2 : ZMod p) = 0 := by
    rw [show (2 : ZMod p) = 1+1 by norm_num]
    exact eq_neg_iff_add_eq_zero.mp h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have := Nat.le_of_dvd (by decide) hd
  omega

namespace Pattern
variable {hp hn} (D : Pattern hp hn)

/-- A signed subset contains one preferred end of each axis in its
support. Stability of the pair implies that a rotation carrying the
chosen endpoint to any member of the subset preserves its signs. -/
def subsetCriterion : Prop :=
  ∃ (S : Set EndPoint) (w : EndPoint), w ∈ S ∧ (∀ v ∈ S, reverseEnd v ∉ S) ∧
    D.space = LinearMap.ker (signForm hp hn S) ∧
    ∀ v ∈ S, ∃ j ∈ D.rot, turn hp hn j w = v

theorem signed_subset : D.signed ↔ D.subsetCriterion := by
  constructor
  · rintro ⟨f,w,hf,hw,h⟩
    let S := {v | f (vector hp hn v) = 1}
    have sep (v) (hv : v ∈ S) : reverseEnd v ∉ S := by
      change f (vector hp hn (reverseEnd v)) ≠ 1
      rw [vector_neg,map_neg,show f (vector hp hn v) = 1 from hv]
      exact (opposite_values hp).symm
    have vals (v) : f (vector hp hn v) = signAt p S v := by
      by_cases hz : f (vector hp hn v) = 0
      · simp [signAt,S,vector_neg,hz]
      obtain ⟨j,_,hj,he⟩ := h v hz
      have hh := hj (vector hp hn w)
      rw [← turn_vector,hw] at hh
      rcases he with he | he
      · rw [he] at hh
        simp [signAt,S,hh]
      · rw [he] at hh
        have hv : v ∉ S := by
          intro hv
          exact sep _ hv hh
        rw [signAt,if_neg hv,if_pos (show reverseEnd v ∈ S from hh)]
        rw [vector_neg,map_neg] at hh
        simpa only [neg_neg] using congrArg Neg.neg hh
    have eq : f = signForm hp hn S := by
      apply (axes hp hn).v.ext
      intro i
      exact (vals (i,false)).trans (signForm_endpoint hp hn S sep (i,false)).symm
    refine ⟨S,w,hw,sep,by rw [← eq]; exact hf,fun v hv => ?_⟩
    obtain ⟨j,hj,hj',he⟩ := h v (by rw [show f (vector hp hn v) = 1 from hv]; exact one_ne_zero)
    refine ⟨j,hj,he.resolve_right ?_⟩
    intro ht
    have hh := hj' (vector hp hn w)
    rw [← turn_vector,ht,hw] at hh
    exact sep _ hv hh
  · rintro ⟨S,w,hw,sep,he,h⟩
    let f := signForm hp hn S
    have plus (v) (hv : v ∈ S) : f (vector hp hn v) = 1 := by
      unfold f
      rw [signForm_endpoint hp hn S sep,signAt,if_pos hv]
    have hw' := plus w hw
    have keep (v) (hv : v ∈ S) :
        ∃ j ∈ D.rot, (∀ x, f (ad hp hn j x) = f x) ∧ turn hp hn j w = v := by
      obtain ⟨j,hj,ht⟩ := h v hv
      refine ⟨j,hj,fun x => ?_,ht⟩
      have hz : x - f x • vector hp hn w ∈ D.space := by
        rw [he,LinearMap.mem_ker]
        change f _ = 0
        rw [map_sub,map_smul,hw',smul_eq_mul,mul_one,sub_self]
      have hh := D.stable j hj hz
      rw [Submodule.mem_comap,he,LinearMap.mem_ker] at hh
      change f (ad hp hn j _) = 0 at hh
      rw [map_sub,map_smul,← turn_vector,ht,map_sub,map_smul,plus v hv,smul_eq_mul,
        mul_one,sub_eq_zero] at hh
      exact hh
    refine ⟨f,w,he,hw',fun v hv => ?_⟩
    by_cases h1 : v ∈ S
    · obtain ⟨j,hj,hj',ht⟩ := keep v h1
      exact ⟨j,hj,hj',.inl ht⟩
    have h2 : reverseEnd v ∈ S := by
      by_contra hn'
      apply hv
      exact (signForm_endpoint hp hn S sep v).trans (by simp [signAt,h1,hn'])
    obtain ⟨j,hj,hj',ht⟩ := keep _ h2
    exact ⟨j,hj,hj',.inr ht⟩

end Pattern


/-- The nonresidual test on actual arithmetic subgroups. -/
theorem subset_iff :
    letI := finite_group hp hn
    genus (projTriple hp hn) H = 0 ↔ (F hp hn).P 2 ≤ H ∧
      ((pattern hp hn H).space = ⊤ ∨ (pattern hp hn H).subsetCriterion) := by
  letI := finite_group hp hn
  rw [pattern_iff,Pattern.signed_subset]

include hp in
private theorem plus_iff (S : Set EndPoint) (v) : signAt p S v = 1 ↔ v ∈ S := by
  unfold signAt
  split
  · simp_all
  · split <;> simp_all [(opposite_values hp).symm]

include hp in
private theorem minus_iff (S : Set EndPoint) (sep : ∀ v ∈ S, reverseEnd v ∉ S) (v) :
    signAt p S v = -1 ↔ reverseEnd v ∈ S := by
  unfold signAt
  split
  · rename_i h
    simp [sep _ h,opposite_values hp]
  · split <;> simp_all

/-- The two sign sets are interchangeable. The rotation test on their
hyperplanes is precisely transport of one sign set to one of the two
sign sets on the other side. -/
theorem transport_signs (S T : Set EndPoint) (s : ∀ v ∈ S, reverseEnd v ∉ S)
    (t : ∀ v ∈ T, reverseEnd v ∉ T) (ne : S.Nonempty) (j : Rot hp hn) :
    (∀ x, x ∈ LinearMap.ker (signForm hp hn S) ↔
      ad hp hn j x ∈ LinearMap.ker (signForm hp hn T)) ↔
      (∀ v, v ∈ S ↔ turn hp hn j v ∈ T) ∨
      (∀ v, v ∈ S ↔ reverseEnd (turn hp hn j v) ∈ T) := by
  let f := signForm hp hn S
  let g := (signForm hp hn T).comp (ad hp hn j)
  have fval (v) : f (vector hp hn v) = signAt p S v := signForm_endpoint hp hn S s v
  have gval (v) : g (vector hp hn v) = signAt p T (turn hp hn j v) := by
    rw [show g = (signForm hp hn T).comp (ad hp hn j) from rfl,LinearMap.comp_apply,
      ← turn_vector,signForm_endpoint hp hn T t]
  change (∀ x, f x = 0 ↔ g x = 0) ↔ _
  constructor
  · intro h
    obtain ⟨w,hw⟩ := ne
    have fw : f (vector hp hn w) = 1 := (fval w).trans ((plus_iff hp S w).mpr hw)
    have gw : g (vector hp hn w) ≠ 0 := by rw [Ne,← h,fw]; exact one_ne_zero
    have norm (x) : g x = f x * g (vector hp hn w) := by
      have hh := (h (x - f x • vector hp hn w)).mp
        (by rw [map_sub,map_smul,fw,smul_eq_mul,mul_one,sub_self])
      rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hh
    by_cases h1 : turn hp hn j w ∈ T
    · have h' := (gval w).trans ((plus_iff hp T _).mpr h1)
      left
      intro v
      rw [← plus_iff hp S,← plus_iff hp T,← fval,← gval,norm,h',mul_one]
    · have h' : g (vector hp hn w) = -1 := by
        rw [gval,signAt,if_neg h1] at gw ⊢
        split
        · rfl
        · rename_i hn'
          exact (gw (if_neg hn')).elim
      right
      intro v
      rw [← plus_iff hp S,← minus_iff hp T t,← fval,← gval,norm,h',mul_neg_one,neg_inj]
  · intro h
    have e : g = f ∨ g = -f := by
      rcases h with h | h
      · left
        apply (axes hp hn).v.ext
        intro i
        change g (vector hp hn (i,false)) = f (vector hp hn (i,false))
        rw [gval,fval]
        simp only [signAt,h,turn_comm]
      · right
        apply (axes hp hn).v.ext
        intro i
        change g (vector hp hn (i,false)) = -f (vector hp hn (i,false))
        rw [← map_neg,← vector_neg,gval,fval]
        simp only [signAt,h,← turn_comm,rev_rev]
    intro x
    rcases e with e | e <;> simp [e]


/-- Construct the nonresidual sphere directly from the finite data.
The group may interchange the two sets. Reaching each point of the
preferred set from its marked point forces the preserving subgroup
to be transitive on that set. -/
theorem sphere_of_subset (S : Set EndPoint) (w : EndPoint) (hw : w ∈ S)
    (sep : ∀ v ∈ S, reverseEnd v ∉ S) (R : Subgroup (Rot hp hn))
    (pres : ∀ j ∈ R, (∀ v, v ∈ S ↔ turn hp hn j v ∈ S) ∨
      (∀ v, v ∈ S ↔ reverseEnd (turn hp hn j v) ∈ S))
    (trans : ∀ v ∈ S, ∃ j ∈ R, turn hp hn j w = v) :
    letI := finite_group hp hn
    ∃ K : Subgroup (GroupAt hp hn), genus (projTriple hp hn) K = 0 ∧
      ¬ (F hp hn).P 1 ≤ K ∧ J hp hn K = R ∧ W hp hn K = LinearMap.ker (signForm hp hn S) := by
  letI := finite_group hp hn
  let D : Pattern hp hn := {
    space := LinearMap.ker (signForm hp hn S)
    rot := R
    stable := fun j hj _ hx =>
      ((transport_signs hp hn S S sep sep ⟨w,hw⟩ j).mpr (pres j hj) _).mp hx
  }
  refine ⟨D.stabilizer,D.genus_iff.mpr (.inr (D.signed_subset.mpr ⟨S,w,hw,sep,rfl,trans⟩)),?_,
    congrArg Pattern.rot D.realizes,congrArg Pattern.space D.realizes⟩
  intro hk
  obtain ⟨x,_,hx,he⟩ := full hp hn (vector hp hn w)
  have hz : offset hp hn x ∈ LinearMap.ker (signForm hp hn S) := ((D.mem x).mp (hk hx)).2
  rw [offset_kernel hp hn hx,he,LinearMap.mem_ker,signForm_endpoint hp hn S sep,
    (plus_iff hp S w).mpr hw] at hz
  exact one_ne_zero hz

theorem subset_conjugate_iff (K : Subgroup (GroupAt hp hn))
    (hH : (F hp hn).P 2 ≤ H) (hK : (F hp hn).P 2 ≤ K)
    (S T : Set EndPoint) (s : ∀ v ∈ S, reverseEnd v ∉ S)
    (t : ∀ v ∈ T, reverseEnd v ∉ T) (ne : S.Nonempty)
    (hs : W hp hn H = LinearMap.ker (signForm hp hn S))
    (ht : W hp hn K = LinearMap.ker (signForm hp hn T)) :
    (∃ x : GroupAt hp hn, ∀ g, g ∈ H ↔ x*g*x⁻¹ ∈ K) ↔
      ∃ j : Rot hp hn, (∀ a, a ∈ J hp hn H ↔ j*a*j⁻¹ ∈ J hp hn K) ∧
        ((∀ v, v ∈ S ↔ turn hp hn j v ∈ T) ∨
        (∀ v, v ∈ S ↔ reverseEnd (turn hp hn j v) ∈ T)) := by
  rw [conjugate_iff hp hn H K hH hK]
  apply exists_congr
  intro j
  unfold Pattern.Rotates
  apply and_congr Iff.rfl
  change (∀ x, x ∈ W hp hn H ↔ ad hp hn j x ∈ W hp hn K) ↔ _
  rw [hs,ht]
  exact transport_signs hp hn S T s t ne j

/-- Preservation of the unordered pair is automatic for data extracted
from a subgroup. -/
theorem subset_preserved (S : Set EndPoint) (sep : ∀ v ∈ S, reverseEnd v ∉ S)
    (ne : S.Nonempty) (hs : W hp hn H = LinearMap.ker (signForm hp hn S))
    (j : Rot hp hn) (hj : j ∈ J hp hn H) :
    (∀ v, v ∈ S ↔ turn hp hn j v ∈ S) ∨
      (∀ v, v ∈ S ↔ reverseEnd (turn hp hn j v) ∈ S) := by
  apply (transport_signs hp hn S S sep sep ne j).mp
  rw [← hs]
  intro x
  constructor
  · exact fun h => stable hp hn H ⟨j,hj⟩ h
  · intro h
    have hh : ad hp hn j⁻¹ (ad hp hn j x) ∈ W hp hn H :=
      stable hp hn H ⟨j⁻¹,(J hp hn H).inv_mem hj⟩ h
    rwa [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply] at hh

end
end FourteenCovers.CyclotomicSquare.Arithmetic
