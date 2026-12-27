/- The original special cases in dimensions two and three. -/
import LocalSystem Reflection SecondVertical
open eq equiv is_equiv sigma sigma.ops pi function is_trunc is_conn trunc
namespace splitid

universe variable u
variables {X : Type.{u}} (b : X) (conn : is_conn 0 X)

section
variables (t : is_trunc 2 X)
    (inv : Σ p : b = b, Π l : two b, transport two p l = l⁻¹)
    (free : Π l : two b, l = l⁻¹ → l = idp)
include conn t inv free

definition kill_two (f : X → X) (w : I f) (j : J ⟨f,w⟩)
    (l : Π x, w x = w x) (x : X) : ap (ap f) (l x) = idp :=
begin
  apply inj (witness_two (ap f (w x))),
  refine witness_two_ap f (w x) (l x) ⬝ _ ⬝ (witness_two_idp _)⁻¹,
  exact monodromy.kill (λ x : X, idpath x) f
    (λ y a, ap (ap f) a) (λ y a, ap_inv (ap f) a)
    w j conn (λ y, @is_trunc_eq _ 0 (@is_trunc_eq _ 1 t y y) idp idp)
    b inv free (λ y, witness_two (w y) (l y)) x
end

definition same_over (p : Pre X) (j k : J p) :
    (⟨p,j⟩ : Quasi X) = ⟨p,k⟩ :=
begin
  induction p with f w,
  let d := λ x, (j x)⁻¹ ⬝ k x,
  let l := lift_witness f w j conn t d,
  apply vertical_quasi f w j k l.1 (kill_two b conn t inv free f w j l.1),
  intro x, exact whisker_left (j x) (l.2 x) ⬝ con_inv_cancel_left _ _
end

definition equivalent_connected : is_equiv (@i X) :=
begin
  apply first_equiv, intro a, induction a with v r, let a := (⟨v,r⟩ : Quasi X),
  let j := U coherence (V a),
  have step : Π (p q : Pre X), p = q → Π j : J p, Π k : J q,
    (⟨p,j⟩ : Quasi X) = ⟨q,k⟩,
  begin
    intros p q h, induction h, exact same_over b conn t inv free p
  end,
  exact step (piQ j) (piQ a) (pre_preserved a) j.2 a.2
end
end

section
variables (t : is_trunc 3 X)
    (inv : Σ p : b = b, Π l : three b, transport three p l = l⁻¹)
    (free : Π l : three b, l = l⁻¹ → l = idp)
include conn t inv free

definition kill_three (f : X → X) (w : I f) (j : J ⟨f,w⟩)
    (l : Π x, idpath (w x) = idpath (w x)) (x : X) : ap (ap (ap f)) (l x) = idp :=
begin
  apply inj (witness_three (ap f (w x))),
  refine witness_three_ap f (w x) (l x) ⬝ _ ⬝ (witness_three_idp _)⁻¹,
  exact monodromy.kill (λ x : X, idpath (idpath x)) f
    (λ y a, ap (ap (ap f)) a) (λ y a, ap_inv (ap (ap f)) a)
    w j conn (λ y, @is_trunc_eq _ 0 (@is_trunc_eq _ 1 (@is_trunc_eq _ 2 t y y) idp idp) idp idp)
    b inv free (λ y, witness_three (w y) (l y)) x
end

definition embedding_connected : is_embedding (@i X) :=
begin
  apply vertical_embedding, intro p, induction p with f w, intro j,
  exact vertical_quasi_second f w j (kill_three b conn t inv free f w j)
    (lift_witness2 f w j conn t)
end
end

/- The canonical fibre of a constant map contracts on any connected 3-type. -/
definition constant_connected (t : is_trunc 3 X) (h : is_conn 0 X) :
    is_contr (fiber (@i X) (q b)) :=
begin
  let ev := λ l : X → three b, l b,
  have ev_equiv : is_equiv ev,
  begin
    apply adjointify ev (λ (r : three b) (y : X), r),
    { intro z, reflexivity },
    { intro l, apply eq_of_homotopy, intro y,
      have s : is_set (three b), from @is_trunc_eq _ 0
        (@is_trunc_eq _ 1 (@is_trunc_eq _ 2 t b b) idp idp) idp idp,
      exact @trunc.elim -1 _ (l b = l y) (@is_trunc_eq _ -1 s _ _)
        (λ p : b = y, ap l p) (merely_of_minus_one_conn (@is_conn_eq -1 X b y h)) }
  end,
  exact is_contr_equiv_closed
    (fiber.sigma_char ev idp ⬝e (quasi_at_constant b)⁻¹ᵉ)
    (fiber.is_contr_fiber_equiv (equiv.mk ev ev_equiv) idp)
end

end splitid
