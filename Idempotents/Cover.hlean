/- A double cover induces an equivalence on double loops. -/
import Descent Average
open eq equiv is_equiv function sigma sigma.ops pi is_trunc is_conn trunc pointed fiber
open nat (succ)
open trunc_index
namespace splitid
namespace jump
universe variables u v
variables {X : Type.{u}} {Y : Type.{v}} (g : Y → X) (cov : Π x, ∥bool ≃ fiber g x∥)
include cov

definition fibres (x : X) : is_set (fiber g x) :=
begin
  induction cov x with p,
  exact is_trunc_equiv_closed 0 p _
end

definition loops_aux (y : Y) (p : g y = g y) :
    is_prop (fiber (ap g : y = y → g y = g y) p) :=
begin
  let a := (fiber.mk y p : fiber g (g y)),
  let d := (fiber.mk y idp : fiber g (g y)),
  let e1 := fiber_eq_equiv a d,
  let e2 := sigma_equiv_sigma_right (λ s : y = y, eq_equiv_eq_symm p (ap g s)),
  exact is_trunc_equiv_closed -1 (e1 ⬝e e2 ⬝e (fiber.sigma_char (ap g) p)⁻¹ᵉ)
    (@is_trunc_eq _ -1 (fibres g cov (g y)) a d)
end

definition loops (y : Y) : two y ≃ two (g y) :=
  equiv.mk (ap (ap g)) (@is_embedding_of_is_prop_fiber (y = y) (g y = g y) (ap g)
    (loops_aux g cov y) idp idp)

definition on_cover (P : X → Type) (t : Π x, is_prop (P x))
    (h : Π y, P (g y)) (x : X) : P x :=
  @trunc.elim -1 _ (P x) (t x) (λ e : bool ≃ fiber g x,
    transport P (point_eq (e bool.ff)) (h (point (e bool.ff)))) (cov x)

variable (r : ℕ)

definition bound (t : is_trunc (succ (succ r)) Y) (x : X) : is_trunc r (two x) :=
  on_cover g cov (λ z, is_trunc r (two z)) (λ z, _)
    (λ y, is_trunc_equiv_closed r (loops g cov y)
      (@is_trunc_eq _ r (@is_trunc_eq _ (succ r) t y y) idp idp)) x

definition upper_type (t : is_trunc (succ (succ r)) Y) : is_trunc (succ (succ r)) X :=
  is_trunc_succ_of_is_trunc_loop (minus_one_le_succ (of_nat r))
    (λ x, splitid.lower (r.-1) x (bound g cov r t x))

definition lower_type (t : ¬is_trunc (succ r) Y) : ¬is_trunc (succ r) X :=
  λ h, t (is_trunc_equiv_closed (succ r) (sigma_fiber_equiv g)
    (@is_trunc_sigma _ _ (succ r) h
      (λ x, is_trunc_of_le _ (zero_le_of_nat (succ r)) (fibres g cov x))))

definition connectivity (c : is_conn (succ r) Y) (x : X) : is_conn (r.-1) (two x) :=
  on_cover g cov (λ z, is_conn (r.-1) (two z)) (λ z, _)
    (λ y, is_conn_equiv_closed (r.-1) (loops g cov y)
      (@is_conn_eq (r.-1) _ idp idp (@is_conn_eq r Y y y c))) x

definition connected (y : Y) (c : is_conn (succ r) Y) : is_conn 0 X :=
begin
  have H : is_conn 0 Y, from @is_conn_of_le Y 0 (succ r) (zero_le_of_nat (succ r)) c,
  have reachable : Π x : X, ∥g y = x∥, from on_cover g cov (λ x, ∥g y = x∥) (λ x, _)
    (λ z, trunc_functor -1 (ap g) (merely_of_minus_one_conn (@is_conn_eq -1 Y y z H))),
  exact is_conn_zero (tr (g y)) (λ a b, tconcat (tinverse (reachable a)) (reachable b))
end

definition squares (y : Y) (c : is_conn (succ r) Y)
    (s : is_equiv (λ l : two y, l ⬝ l)) (x : X) :
    is_equiv (λ l : two x, l ⬝ l) :=
begin
  induction merely_of_minus_one_conn (@is_conn_eq -1 X (g y) x (connected g cov r y c)) with p,
  induction p,
  let h := loops g cov y,
  exact @is_equiv.cancel_right _ _ _ h _ (λ l : two (g y), l ⬝ l)
    (is_equiv_of_equiv_of_homotopy (equiv.mk _ s ⬝e h) (λ l, ap_con (ap g) l l))
end

theorem cover_equivalence (y : Y) (c : is_conn (succ r) Y)
    (t : is_trunc (succ (succ r)) Y) (s : is_equiv (λ l : two y, l ⬝ l))
    (rev : Σ p : g y = g y, Π l : two (g y), transport two p l = l⁻¹) :
    is_trunc_fun -2 (@i X) :=
  let sq := squares g cov r y c s in
  let tr := bound g cov r t in
  equivalence r g (@is_conn_of_le Y r (succ r) (trunc_index.self_le_succ _) c) tr
    (λ x z, average r z (connectivity g cov r c z) (tr z) (sq z) (fiber g x) (cov x))
    (g y) rev sq

omit cov

definition natural {f h : Y → X} (p : f = h) (y : Y) (l : two y) :
    transport two (ap (λ t : Y → X, t y) p) (ap (ap f) l) = ap (ap h) l :=
by induction p; reflexivity

definition compose {A B C : Type} (k : B → C) (h : A → B) {a : A} (l : two a) :
    ap (ap (k ∘ h)) l = ap (ap k) (ap (ap h) l) :=
  ap_con_eq_con_ap (λ p : a = a, ap_compose k h p) l ⬝
    idp_con _ ⬝ ap_compose (ap k) (ap h) l

definition twice_inverse {A : Type} {a : A} (l : three a) :
    ap (ap inverse) l = l⁻¹ :=
  (ap_con_eq_con_ap (λ p : two a, inv_eq_inv2 p) l ⬝ idp_con (ap02 inverse l))⁻¹
    ⬝ (inv_eq_inv2 l)⁻¹

definition reflection {Z : Type*} (h : Ω Z → X)
    (c : Π x, ∥bool ≃ fiber h x∥) (swap : Π a : Ω Z, h a = h a⁻¹) :
    Σ p : h idp = h idp, Π l : two (h idp), transport two p l = l⁻¹ :=
begin
  have e1 : h = h ∘ inverse, from eq_of_homotopy swap,
  refine ⟨ap (λ t : Ω Z → X, t idp) e1, _⟩,
  apply is_equiv_rect (loops h c idp), intro l,
  exact natural e1 idp l ⬝ compose h inverse l ⬝
    ap (ap (ap h)) (twice_inverse l) ⬝ ap_inv (ap h) l
end

end jump
end splitid
