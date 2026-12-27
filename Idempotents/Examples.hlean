/- The two counterexamples with connected domains. -/
import IdentityTest homotopy.EM homotopy.sphere2 types.fin
open eq equiv is_equiv function pointed is_conn is_trunc algebra fiber sigma sigma.ops
open nat (succ)
namespace splitid
namespace examples

/- Keeping only (f,I) fails to give an embedding already on the 2-sphere. -/
theorem sphere_two : ¬is_embedding (piQ ∘ (@i (carrier (sphere 2)))) :=
  λ h, sphere.not_is_trunc_sphere 1 (iff.mp (pre_embedding_iff _) h)

/- At the identity on K(G,3), evaluation identifies the fibre with G. -/
definition at_identity (X : Type) : Quasi X := ⟨identity.pre X, identity.origin X⟩

definition em_fibre (G : AbGroup) :
    fiber i (at_identity (EM.EM G 3)) ≃ G :=
begin
  let X := EM.EM G 3,
  let conn := EM.is_conn_EM_succ G 2,
  let t := EM.is_trunc_EM G 3,
  let ev := @is_conn.rec 1 X conn (top 1)
    (λ x, @is_trunc_succ _ 0 (@is_set_loopn 3 (pointed.Mk x) t)),
  exact identity.quasi_fibre (identity.origin X) ⬝e identity.sections 1 X ⬝e
    equiv.mk _ ev ⬝e (equiv_of_pequiv (EM.loopn_EMadd1 G 2))⁻¹ᵉ
end

theorem em_three (G : AbGroup) (nz : ¬is_contr G) :
    ¬is_embedding (@i (EM.EM G 3)) :=
  λ h, nz (is_contr_of_inhabited_prop (1 : G)
    (is_trunc_equiv_closed -1 (em_fibre G)
      (@is_prop_fiber_of_is_embedding _ _ i h (at_identity (EM.EM G 3)))))

/- Sawin's choice of group. -/
definition C₂ : AbGroup := AbGroup.mk (fin 2) (@fin.madd_is_ab_group 1)

theorem sawin : ¬is_embedding (@i (EM.EM C₂ 3)) :=
begin
  refine em_three C₂ _, intro contr,
  have p : 0 = succ 0, from ap fin.val (@eq_of_is_contr _ contr (fin.zero 1) (fin.succ (fin.zero 0))),
  cases p
end

end examples
end splitid
