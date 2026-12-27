/- Equality descends by averaging first over the source fibre and then over the target. -/
import LocalSystem Vertical Detection
open eq equiv is_equiv function sigma sigma.ops pi is_trunc is_conn trunc pointed fiber
open nat (succ)
namespace splitid
namespace jump
universe variables u v w
variables {X : Type.{u}} {Y : Type.{v}} (r : ℕ) (g : Y → X) (conn : is_conn r Y)

/- An equality descends along any index on which constants admit a retraction. -/
definition descend {D : Type} {T : Type}
    (m : Σ F : (T → D) → D, Π d, F (λ t, d) = d)
    {d e : D} (p : T → d = e) : d = e :=
  (m.2 d)⁻¹ ⬝ ap m.1 (eq_of_homotopy p) ⬝ m.2 e

include conn
definition transfer {a b : X} (P : X → Type.{w}) (H : Π x, is_trunc (r.-1) (P x))
    (p : P a) (s : fiber g a) (t : fiber g b) : P b :=
begin
  induction s with y h, induction t with z path,
  exact transport P path (@is_conn.elim (r.-1) (pointed.Mk y) conn (λ y, P (g y))
    (λ y, H (g y)) (transport P h⁻¹ p) z)
end
omit conn

definition Mean (x : X) (T : Type.{v}) :=
  Σ F : (T → two x) → two x, Π d, F (λ t, d) = d

variables (trX : Π x : X, is_trunc r (two x))
    (avg : Π x y : X, Mean y (fiber g x))
include conn avg

definition extend (P : X → Type.{w}) (t : Π x, is_trunc (r.-1) (P x))
    {a b y : X} (p : P a) {d e : two y} (q : P b → d = e) : d = e :=
  descend (avg a y) (λ s, descend (avg b y) (λ u, q (transfer r g conn P t p s u)))

include trX
variables (f : X → X) (w : I f) (j : J ⟨f,w⟩)
include j

definition restrict (D : X → Type.{u}) (e : Π x, D x ≃ two (f x))
    (d : Π x, D (f x)) : Σ l : Π x, D x, Π x, l (f x) = d x :=
begin
  let a := (λ x, e (f x) (d x) : Π x, two (f (f x))),
  let l := (λ x, (e x)⁻¹ᵉ (transport two (w x) (a x)) : Π x, D x),
  let F := (λ z, l (f z) = d z),
  have agree : Π x, F (f x),
  begin
    intro x,
    have k : ap (f ∘ f) (w x) = w (f (f x)),
      from ap_compose f f (w x) ⬝ ap02 f (j x) ⬝ j (f x),
    apply inj (e (f (f x))),
    exact to_right_inv (e (f (f x))) _
      ⬝ ap (λ p, transport two p (a (f (f x)))) k⁻¹
      ⬝ tr_ap two (f ∘ f) (w x) (a (f (f x)))
      ⬝ tr_eq_of_pathover (apd a (w x))
  end,
  refine ⟨l, _⟩, intro x,
  apply inj (e (f x)),
  let G := λ z, e (f z) (l (f z)) = e (f z) (d z),
  exact extend r g conn avg G (λ z, @is_trunc_eq _ (r.-1) (trX _) _ _)
    (ap (e (f (f x))) (agree x)) (λ h : G x, h)
end

variables (b : X) (rev : Σ p : b = b, Π l : two b, transport two p l = l⁻¹)
    (sq : Π y : X, is_equiv (λ l : two y, l ⬝ l))
include rev sq

definition vanishes (a : Π x, two (f x)) (x : X) : ap (ap f) (a x) = idp :=
begin
  let F := (λ (z : X) (l : two z), ap (ap f) l),
  let t := λ z : X, idpath z,
  let c := restrict r g conn trX avg f w j (λ z, two (f z)) (λ z, erfl)
    (λ z, F (f z) (a z)),
  let G := λ y : X, Π l : two y, c.1 y = F y l → F y l = idp,
  have start : G b,
  begin
    intros l path,
    have h : F b l = (F b l)⁻¹, from
      path⁻¹ ⬝ (monodromy.stable t f c.1 rev.1)⁻¹ ⬝ ap (transport two (ap f rev.1)) path
        ⬝ monodromy.commute_transport t f F rev.1 l ⬝ ap (F b) (rev.2 l) ⬝ ap_inv (ap f) l,
    apply inj (equiv.mk _ (sq (f b))),
    exact whisker_left (F b l) h ⬝ con.right_inv _
  end,
  have short : Π y, is_trunc (r.-1) (G y),
    from λ y, @is_trunc_pi _ _ (r.-1) (λ l, @is_trunc_pi _ _ (r.-1)
      (λ e, @is_trunc_eq _ (r.-1) (trX _) _ _)),
  exact extend r g conn avg G short start (λ h : G (f x), h (a x) (c.2 x))
end

definition same (s : J ⟨f,w⟩) :
    (⟨⟨f,w⟩,j⟩ : Quasi X) = ⟨⟨f,w⟩,s⟩ :=
begin
  let l := restrict r g conn trX avg f w j (λ x, w x = w x) (λ x, witness_two (w x))
    (λ x, (j x)⁻¹ ⬝ s x),
  apply vertical_quasi f w j s l.1,
  { intro x, apply inj (witness_two (ap f (w x))),
    exact witness_two_ap f (w x) (l.1 x) ⬝
      vanishes r g conn trX avg f w j b rev sq (λ y, witness_two (w y) (l.1 y)) x ⬝
      (witness_two_idp _)⁻¹ },
  { intro x, exact whisker_left (j x) (l.2 x) ⬝ con_inv_cancel_left _ _ }
end
omit j

theorem equivalence : is_trunc_fun -2 (@i X) :=
begin
  apply vertical_detection 0, intro p, induction p with f w, intros j s,
  exact (same r g conn trX avg f w j b rev sq s)⁻¹
end

end jump
end splitid
