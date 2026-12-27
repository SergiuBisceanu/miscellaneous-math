/- A criterion for the section to embed, expressed using paths in Quasi. -/
import Truncation
open eq equiv is_equiv sigma sigma.ops pi function
namespace splitid

universe variable u
variables {X : Type.{u}}

/- The composite of ap i and ap back is an equivalence. To cancel ap back,
   it suffices to reflect equalities after projection to Pre. -/
definition reflection_criteria
  (H : Π (a b : Quasi X) (p q : a = b), ap piQ p = ap piQ q → p = q) :
  is_embedding (@i X) :=
begin
  intro a b,
  let e := equiv.mk (back ∘ (@i X))
    (is_equiv_of_equiv_of_homotopy erfl (λ z, (back_i z)⁻¹)),
  let E := eq_equiv_fn_eq e a b,
  let R := λ p : i a = i b, E⁻¹ᵉ (ap back p),
  refine adjointify (ap i) R _ _,
  { intro p, apply H,
    have h : ap back (ap i (R p)) = ap back p, from
      (ap_compose back i (R p))⁻¹ ⬝ to_right_inv E (ap back p),
    let g := piQ ∘ (@i X),
    have k : ap (g ∘ back) (ap i (R p)) = ap (g ∘ back) p, from
      ap_compose g back (ap i (R p)) ⬝ ap (ap g) h ⬝ (ap_compose g back p)⁻¹,
    exact cancel_left (back_pre (i a))
      ((ap_con_eq_con_ap back_pre (ap i (R p)))⁻¹ ⬝
        whisker_right (back_pre (i b)) k ⬝ ap_con_eq_con_ap back_pre p) },
  { intro p, exact ap E⁻¹ᵉ (ap_compose back i p)⁻¹ ⬝ to_left_inv E p }
end

/- Every loop with trivial projection can be written entirely in the
   coherence coordinate. -/
section
variable (h : Π (p : Pre X) (j : J p) (l : j = j),
  ap (λ k : J p, (⟨p,k⟩ : Quasi X)) l = idp)
include h

definition vertical_loop (a : Quasi X) (p : a.1 = a.1)
  (d : p = idp) (l : a.2 =[p] a.2) : sigma_eq p l = idpath a :=
begin
  induction a with v j, induction d using eq.rec_symm,
  let e := pathover_idp j j,
  exact ap (λ t, dpair_eq_dpair idp t) (to_left_inv e l)⁻¹ ⬝
    (ap_dpair (e l))⁻¹ ⬝ h v j (e l)
end

definition vertical_reflection (a b : Quasi X) (p q : a = b)
  (d : ap piQ p = ap piQ q) : p = q :=
begin
  induction q,
  exact (sigma_eq_eta p)⁻¹ ⬝ vertical_loop h a (p..1) d (p..2)
end

definition vertical_embedding : is_embedding (@i X) :=
  reflection_criteria (vertical_reflection h)
end

end splitid
