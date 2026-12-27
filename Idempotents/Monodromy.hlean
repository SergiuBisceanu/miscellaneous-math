/- The top loop group as a local system. -/
import LiftWitness Reflection SecondVertical
open eq equiv is_equiv sigma sigma.ops pi function is_trunc is_conn trunc
namespace splitid

namespace monodromy
section
variables {X : Type} {P : X → Type} (t : Π x, P x)
definition L [reducible] (x : X) := t x = t x
variables (f : X → X) (F : Π x, L t x → L t (f x))

definition commute_transport {x y : X} (u : x = y) (l : L t x) :
    transport (L t) (ap f u) (F x l) = F y (transport (L t) u l) :=
  by induction u; reflexivity

definition stable (a : Π x, L t (f x)) {x y : X} (u : x = y) :
    transport (L t) (ap f u) (a x) = a y :=
  by induction u; reflexivity

/- For a section a of the pullback along f, F(a) descends once more.
   At each point of the image it is both fixed and inverted. -/
definition kill (hf : Π x l, F x l⁻¹ = (F x l)⁻¹)
    (w : I f) (j : J ⟨f,w⟩) (conn : is_conn 0 X) (sets : Π x, is_set (L t x))
    (b : X) (inv : Σ p : b = b, Π l : L t b, transport (L t) p l = l⁻¹)
    (free : Π l : L t b, l = l⁻¹ → l = idp)
    (a : Π x, L t (f x)) (x : X) : F (f x) (a x) = idp :=
begin
  let d := lift_over f w j conn (L t) (λ z, L t (f z)) (λ z, erfl)
    (λ z, sets (f z)) (λ z, F (f z) (a z)),
  have free_at : Π (y : X) (l : L t y), l = l⁻¹ → l = idp,
  begin
    intro y, intros l r,
    induction merely_of_minus_one_conn (@is_conn_eq -1 X b y conn) with p,
    induction p, exact free l r
  end,
  have H : Π (y : X) (l : L t y), d.1 y = F y l → F y l = idp,
  begin
    intro y, intros l r,
    induction merely_of_minus_one_conn (@is_conn_eq -1 X b y conn) with p,
    induction p, apply free_at,
    exact r⁻¹ ⬝ (stable t f d.1 inv.1)⁻¹ ⬝ ap (transport (L t) (ap f inv.1)) r
      ⬝ commute_transport t f F inv.1 l ⬝ ap (F b) (inv.2 l) ⬝ hf b l
  end,
  exact H (f x) (a x) (d.2 x)
end
end
end monodromy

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
