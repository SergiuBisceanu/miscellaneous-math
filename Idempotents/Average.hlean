/- Averaging over a merely two-element type. -/
import Maps homotopy.connectedness
open eq equiv is_equiv sigma sigma.ops pi function pointed is_conn is_trunc trunc trunc_index bool
namespace splitid

namespace averaging
universe variables u v

/- Pointed maps from an (r−1)-connected type to an r-type form a set. -/
definition maps_set (r : ℕ) (A : pType.{u}) (B : pType.{v}) (conn : is_conn (r.-1) A)
    (t : is_trunc r B) : is_set (A →* B) :=
  is_trunc_equiv_closed_rev 0
    (pmap.sigma_char A B ⬝e (fiber.sigma_char (λ f : A → B, f pt) pt)⁻¹ᵉ)
    (@is_conn.elim_general (r.-2) (-2).+2 A conn (λ x, B) (λ x, t) pt)

definition ordered (D : Type.{u}) : (bool → D) ≃ (D × D) :=
  equiv.MK (λ f, prod.mk (f ff) (f tt)) (λ d, bool.rec (prod.pr1 d) (prod.pr2 d))
    (λ d, prod.eta d) (λ f, eq_of_homotopy (λ i, by cases i; reflexivity; reflexivity))

definition connected (r : ℕ) (D : Type.{u}) (conn : is_conn (r.-1) D)
    (T : Type.{v}) (ord : trunc -1 (bool ≃ T)) : is_conn (r.-1) (T → D) :=
begin
  refine @trunc.elim -1 _ (is_conn (r.-1) (T → D)) _ _ ord,
  intro o,
  exact is_conn_equiv_closed (r.-1) ((ordered D)⁻¹ᵉ ⬝e arrow_equiv_arrow_left D o)
    (@is_conn_prod D D (r.-1) conn conn)
end

variables {X : Type.{u}} (x : X) {T : Type.{v}}

definition target (x : X) := pointed.Mk (idpath (idpath x))
definition source (x : X) (T : Type.{v}) :=
  pointed.Mk (λ t : T, idpath (idpath x))

definition add (a b : T) : source x T →* target x :=
  pmap.mk (λ g : T → two x, g a ⬝ g b) idp

definition comm (a b : T) : add x a b = add x b a :=
  eq_of_phomotopy (phomotopy.mk (λ g, eckmann_hilton (g a) (g b)) idp)

definition order (o : bool ≃ T) (a b : bool) (n : a = b → empty) :
    add x (o ff) (o tt) = add x (o a) (o b) :=
begin
  cases a,
  { cases b, { exact empty.elim (n idp) }, { reflexivity } },
  { cases b, { exact comm x (o ff) (o tt) }, { exact empty.elim (n idp) } }
end

definition sum_map (o : bool ≃ T) := add x (o ff) (o tt)

definition independent (u v : bool ≃ T) : sum_map x u = sum_map x v :=
  let a := u⁻¹ᵉ (v ff) in
  let b := u⁻¹ᵉ (v tt) in
  let n := λ p : a = b, ff_ne_tt (inj v ((to_right_inv u (v ff))⁻¹ ⬝
    ap u p ⬝ to_right_inv u (v tt))) in
  order x u a b n ⬝ ap011 (add x) (to_right_inv u (v ff)) (to_right_inv u (v tt))

/- A weakly constant map into a set has a unique common value whenever
   the source is merely inhabited. -/
definition descend {A : Type.{u}} {B : Type.{v}} (s : is_set B) (o : trunc -1 A)
    (f : A → B) (k : Π a b, f a = f b) :
    Σ y : B, Π a : A, y = f a :=
begin
  let P := λ y : B, Π a : A, y = f a,
  have t : Π y, is_prop (P y), from λ y,
    @is_trunc_pi A (λ a, y = f a) -1 (λ a, @is_trunc_eq B -1 s y (f a)),
  have h : is_prop (Σ y : B, P y),
  begin
    apply is_prop.mk, intro a b,
    apply @subtype_eq B P t a b,
    exact @trunc.elim -1 _ (a.1 = b.1) (@is_trunc_eq B -1 s _ _)
      (λ v, a.2 v ⬝ (b.2 v)⁻¹) o
  end,
  exact @trunc.elim -1 _ (Σ y : B, P y) h (λ a, ⟨f a, k a⟩) o
end

end averaging
open averaging

/- Sum in either order. The diagonal maps to the square, so dividing
   by two gives a retraction of the constant-family map. -/
universe variables u v
definition average (r : ℕ) {X : Type.{u}} (x : X) (conn : is_conn (r.-1) (two x))
    (t : is_trunc r (two x)) (sq : is_equiv (λ d : two x, d ⬝ d))
    (T : Type.{v}) (ord : trunc -1 (bool ≃ T)) :
    Σ F : (T → two x) → two x, Π d, F (λ t, d) = d :=
begin
  let s := maps_set r (source x T) (target x) (connected r (two x) conn T ord) t,
  let M := descend s ord (sum_map x) (independent x),
  let C := (pmap.mk (λ d : two x, λ t : T, d) idp : target x →* source x T),
  let S := (pmap.mk (λ d : two x, d ⬝ d) idp : target x →* target x),
  have h : M.1 ∘* C = S,
  begin
    refine @trunc.elim -1 _ (M.1 ∘* C = S)
      (@is_trunc_eq _ -1 (maps_set r (target x) (target x) conn t) _ _) _ ord,
    intro o, exact ap (λ f : source x T →* target x, f ∘* C) (M.2 o)
  end,
  let E := equiv.mk _ sq,
  exact ⟨λ g, E⁻¹ᵉ (pmap.to_fun M.1 g), λ d,
    ap E⁻¹ᵉ (ap (λ f : target x →* target x, pmap.to_fun f d) h) ⬝ to_left_inv E d⟩
end

end splitid
