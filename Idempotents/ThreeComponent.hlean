/- The universe component of Ω ‖S³‖₃. -/
import Quasi homotopy.sphere2
open eq equiv is_equiv sigma sigma.ops pi function is_trunc is_conn trunc pointed
open algebra group int

namespace splitid
namespace three_component

definition K := ptrunc 3 (sphere 3)
definition Y := Ω K
definition X := Σ A : Type₀, ∥Y = A∥
definition b : X := ⟨Y, tr idp⟩

definition path_equiv (s t : X) : (s = t) ≃ (s.1 ≃ t.1) :=
  subtype_eq_equiv s t ⬝e eq_equiv_equiv _ _

definition merely_equal (s : X) : ∥b = s∥ :=
  trunc_functor -1 (λ p, subtype_eq p) s.2

definition connected : is_conn 0 X :=
  is_conn_zero (tr b) (λ s t, tconcat (tinverse (merely_equal s)) (merely_equal t))

definition conn_Y : is_conn 1 Y :=
  @is_conn_loop 1 K (@is_conn_trunc (sphere 3) 2 3 (sphere.is_conn_sphere 3))

definition two_type (s : X) : is_trunc 2 s.1 :=
begin
  induction merely_equal s with p,
  induction p,
  exact @is_trunc_loop K 2 (is_trunc_trunc _ _)
end

definition three_type : is_trunc 3 X :=
  @is_trunc_succ_intro X 2 (λ s t,
    is_trunc_equiv_closed_rev 2 (path_equiv s t)
      (@is_trunc_equiv 2 s.1 t.1 (two_type s) (two_type t)))

/- Univalence identifies the first loop space with the self-equivalences.
   Two more loopings give a section of the double loop family. -/
definition automorphisms (s : X) : two s ≃ (Π x : s.1, x = x) :=
  eq_equiv_fn_eq (path_equiv s s) idp idp ⬝e
    equiv_eq_char erfl erfl ⬝e pi.eq_equiv_homotopy id id

definition sections (s : X) : three s ≃ (Π x : s.1, two x) :=
  eq_equiv_fn_eq (automorphisms s) idp idp ⬝e
    pi.eq_equiv_homotopy (λ x, idp) (λ x, idp)

/- Evaluation is an equivalence since Y is 1-connected and each fibre is a set. -/
definition unit_map : (Π x : Y, two x) ≃ two (Point Y) :=
  @equiv.mk (Π x : Y, two x) (two (Point Y)) (λ f, f (Point Y))
    (@is_conn.rec 0 Y conn_Y (@two Y)
      (λ x, @is_trunc_eq _ 0 (@is_trunc_eq _ 1 (two_type b) x x) idp idp))

definition eval_at_unit : three b ≃ two (Point Y) :=
  sections b ⬝e unit_map

definition degree : two (Point Y) ≃ ℤ :=
  (equiv_of_pequiv (homotopy_group_pequiv_loop_ptrunc 3 (sphere 3)))⁻¹ᵉ
    ⬝e equiv_of_isomorphism (@sphere.πnSn 3 (nat.is_succ.mk 2))

definition triple_loops : three b ≃ ℤ := eval_at_unit ⬝e degree

definition eval_mul (l m : three b) :
    eval_at_unit (l ⬝ m) = eval_at_unit l ⬝ eval_at_unit m :=
  ap (λ p, apd10 p (Point Y)) (ap_con (automorphisms b) l m)
    ⬝ apd10_con (ap (automorphisms b) l) (ap (automorphisms b) m) (Point Y)

definition eval_inv (l : three b) : eval_at_unit l⁻¹ = (eval_at_unit l)⁻¹ :=
  ap (λ p, apd10 p (Point Y)) (ap_inv (automorphisms b) l)
    ⬝ apd10_inv (ap (automorphisms b) l) (Point Y)

definition degree_add (l m : two (Point Y)) :
    degree (l ⬝ m) = degree l +[ℤ] degree m :=
  let f := @sphere.πnSn 3 (nat.is_succ.mk 2) in
  let g := (homotopy_group_pequiv_loop_ptrunc 3 (sphere 3))⁻¹ᵉ* in
  ap (equiv_of_isomorphism f) (@homotopy_group_pequiv_loop_ptrunc_inv_con 2 (sphere 3) l m)
    ⬝ @to_respect_mul_add (πg[3] (sphere 3)) gℤ f (g l) (g m)

definition triple_mul (l m : three b) :
    triple_loops (l ⬝ m) = triple_loops l +[ℤ] triple_loops m :=
  ap degree (eval_mul l m) ⬝ degree_add (eval_at_unit l) (eval_at_unit m)

/- Naturality identifies the action of inversion on Y with inversion of
   double loops at the unit of Y. -/
definition twice_id {A : Type} {a : A} (u : two a) : ap02 id u = u :=
  ap_con_eq_con_ap (λ p : a = a, ap_id p) u ⬝ idp_con (ap id u) ⬝ ap_id u

definition twice_inverse {A : Type} {a : A} (u : three a) :
    ap02 inverse u = u⁻¹ :=
  (ap_con_eq_con_ap (λ p : two a, inv_eq_inv2 p) u ⬝ idp_con (ap02 inverse u))⁻¹
    ⬝ (inv_eq_inv2 u)⁻¹

definition action {s t : X} (p : s = t) (l : three s) (x : s.1) :
    sections t (transport three p l) (path_equiv s t p x) =
    ap02 (path_equiv s t p) (sections s l x) :=
  by induction p; exact (twice_id (sections s l x))⁻¹

definition realize (s t : X) (e : s.1 ≃ t.1) :
    Σ p : s = t, Π (l : three s) (x : s.1),
      sections t (transport three p l) (e x) = ap02 e (sections s l x) :=
  is_equiv_rect (path_equiv s t)
    (λ f : s.1 ≃ t.1, Σ p : s = t, Π (l : three s) (x : s.1),
        sections t (transport three p l) (f x) = ap02 f (sections s l x))
    (λ p, ⟨p, action p⟩) e

definition involution : b.1 ≃ b.1 := eq_equiv_eq_symm (Point K) (Point K)

definition reflection : Σ p : b = b, Π l : three b, transport (@three X) p l = l⁻¹ :=
begin
  induction realize b b involution with p hp,
  refine ⟨p, _⟩, intro l,
  apply inj eval_at_unit,
  have q : eval_at_unit (transport three p l) = ap02 involution (eval_at_unit l),
    from hp l (Point Y),
  exact q ⬝ @twice_inverse K (Point K) (eval_at_unit l) ⬝ (eval_inv l)⁻¹
end

end three_component
end splitid
