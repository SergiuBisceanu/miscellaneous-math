import FourteenCovers.ArithmeticSigns

/-! No nonzero submodule lies in a signed hyperplane.
The five turns about one axis give a two-term relation. Moving
the axis transports it to a basis, so a nonzero invariant kernel
would make the signed form an eigenform. -/
namespace FourteenCovers.CyclotomicSquare.Arithmetic
open Lifting Coset Square
open scoped Classical
noncomputable section
attribute [local instance] Coset.rotation_normal

variable {p n : ℕ} [Fact p.Prime] (hp : 5 < p) (hn : 2 ≤ n)

theorem signed_mixed_axes (S : Set EndPoint) (sep : ∀ v ∈ S, reverseEnd v ∉ S)
    (ne : S.Nonempty) :
    ¬ ∃ c : ZMod p, ∀ x, signForm hp hn S ((axes hp hn).t • x) = c * signForm hp hn S x := by
  let f := signForm hp hn S
  let s := Finset.univ.filter fun i => f ((axes hp hn).v i) ≠ 0
  apply (axes hp hn).mixed hp f s
  · intro i hi
    exact not_not.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  · intro i hi
    have e := (Finset.mem_filter.mp hi).2
    have h : f ((axes hp hn).v i) = signAt p S (i,false) :=
      signForm_endpoint hp hn S sep (i,false)
    rw [h] at e ⊢
    unfold signAt at *
    split
    · exact Or.inl rfl
    split
    · exact Or.inr rfl
    · exfalso; apply e; simp_all
  · obtain ⟨w,hw⟩ := ne
    have h : f (vector hp hn w) = 1 := by
      unfold f
      rw [signForm_endpoint _ _ _ sep,signAt,if_pos hw]
    refine ⟨w.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    intro hz
    unfold vector at h
    split at h
    · rw [map_neg,hz,neg_zero] at h; exact zero_ne_one h
    · exact zero_ne_one (hz.symm.trans h)

theorem detects (S : Set EndPoint) (sep : ∀ v ∈ S, reverseEnd v ∉ S)
    (ne : S.Nonempty)
    (comm : ∀ (g : Rot hp hn) v, ad hp hn g ((axes hp hn).t • v) =
      (axes hp hn).t • ad hp hn g v)
    (v : V (GoldenSquare.B p)) (zero : ∀ g, signForm hp hn S (ad hp hn g v) = 0)
    (a b : ZMod p) (ha : a ≠ 0)
    (avg : a • (axes hp hn).v 0 + b • ((axes hp hn).t • (axes hp hn).v 0) ∈
      Submodule.span (ZMod p) (Set.range fun g => ad hp hn g v)) : False := by
  let f := signForm hp hn S
  let A := axes hp hn
  have eq (i) : a * f (A.v i) + b * f (A.t • A.v i) = 0 := by
    obtain ⟨g,hg⟩ := turn_transitive hp hn (0,false) (i,false)
    have h : ad hp hn g (A.v 0) = A.v i := by
      change ad hp hn g (vector hp hn (0,false)) = vector hp hn (i,false)
      rw [← turn_vector,hg]
    have he : Submodule.span (ZMod p) (Set.range fun j => ad hp hn j v) ≤
        LinearMap.ker (f.comp (ad hp hn g)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change f (ad hp hn g (ad hp hn j v)) = 0
      rw [← Module.End.mul_apply,← map_mul]
      exact zero _
    have hf := he avg
    change f (ad hp hn g (a • A.v 0 + b • (A.t • A.v 0))) = 0 at hf
    rw [map_add,map_smul,map_smul,comm,h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hf
    exact hf
  have hb : b ≠ 0 := by
    intro hz
    have hf : f = 0 := by
      apply A.v.ext
      intro i
      simpa only [hz,zero_mul,add_zero,mul_eq_zero,ha,false_or,LinearMap.zero_apply] using eq i
    apply signed_mixed_axes hp hn S sep ne
    exact ⟨0,fun x => by change f _ = _ * f _; simp [hf]⟩
  let T : Module.End (ZMod p) (V (GoldenSquare.B p)) := A.t • LinearMap.id
  have hf : f.comp T = (-a/b) • f := by
    apply A.v.ext
    intro i
    change f (A.t • A.v i) = (-a/b) * f (A.v i)
    rw [div_mul_eq_mul_div,eq_div_iff hb]
    linear_combination eq i
  exact signed_mixed_axes hp hn S sep ne ⟨-a/b,fun x => DFunLike.congr_fun hf x⟩

end
end FourteenCovers.CyclotomicSquare.Arithmetic
