/- An unordered pair of paths from the basepoint with a common endpoint. -/
import types.bool types.fiber types.trunc
open eq equiv is_equiv sigma sigma.ops pi function fiber is_trunc trunc pointed bool

namespace splitid
namespace pairs

definition B := Σ T : Type₀, ∥bool ≃ T∥
definition standard : B := ⟨bool, tr erfl⟩
definition paths (s t : B) : (s = t) ≃ (s.1 ≃ t.1) :=
  subtype_eq_equiv s t ⬝e eq_equiv_equiv _ _

/- Specifying the first label fixes the labelling. -/
definition second {A : Type₀} (e g : bool ≃ A) (p : e ff = g ff) : e tt = g tt :=
begin
  let c := to_inv g (e tt),
  have h : c ≠ ff, from λ q, ff_ne_tt (inj e (p ⬝ ap g q⁻¹ ⬝ to_right_inv g (e tt))),
  have t : Π x : bool, x ≠ ff → x = tt,
    begin intro x, cases x, { exact λ d, absurd idp d }, { exact λ d, idp } end,
  exact (to_right_inv g (e tt))⁻¹ ⬝ ap g (t c h)
end

definition Frame (s : B) (a : s.1) := Σ e : bool ≃ s.1, e ff = a

definition unique (s : B) (a : s.1) : is_prop (Frame s a) :=
begin
  have H : is_set s.1, from trunc.elim (λ e : bool ≃ s.1, is_trunc_equiv_closed 0 e _) s.2,
  apply is_prop.mk, intro u v, let p := u.2 ⬝ v.2⁻¹,
  apply sigma_eq (equiv_eq (bool.rec p (second u.1 v.1 p))),
  apply is_prop.elimo
end

definition choose (s : B) (a : s.1) : Frame s a :=
begin
  refine @trunc.elim -1 _ _ (unique s a) _ s.2,
  intro e,
  have c : Π y, e y = a → Frame s a,
  begin
    intro y, cases y,
    { exact λ p, ⟨e, p⟩ },
    { exact λ p, ⟨equiv_bnot ⬝e e, p⟩ }
  end,
  exact c (to_inv e a) (to_right_inv e a)
end

definition mark (s : B) := s.1

definition at_label {s t : B} (p : s = t) (a : s.1) :
    transport mark p a = paths s t p a :=
  by induction p; reflexivity

definition marked_contract : is_contr (Σ s : B, mark s) :=
begin
  apply is_contr.mk (⟨standard,ff⟩ : Σ s : B, mark s),
  intro w, let e := choose w.1 w.2,
  let d := paths standard w.1, let p := to_inv d e.1,
  apply sigma_eq p, apply pathover_of_tr_eq,
  exact at_label p ff ⬝ ap (λ f : bool ≃ w.1.1, f ff) (to_right_inv d e.1) ⬝ e.2
end

definition labels {A : Type₀} (a b : A) : bool → A :=
  bool.rec a b

definition by_labels (A : Type₀) : (Σ a : A, A) ≃ (bool → A) :=
begin
  fapply equiv.MK,
  { exact λ s, labels s.1 s.2 },
  { exact λ f, ⟨f ff, f tt⟩ },
  { intro f, apply eq_of_homotopy, intro c, cases c, reflexivity, reflexivity },
  { intro s, induction s, reflexivity }
end

variable (Z : pType.{0})
definition paths_to (s : B) := Σ z : Z, s.1 → Point Z = z
definition X := Σ s : B, paths_to Z s
definition u (l : Ω Z) : X Z := ⟨standard, Point Z, labels idp l⟩
definition label (x : X Z) := x.1.1

/- Marking one of the two paths lets us contract it together with its
   endpoint. The remaining path is a loop. -/
definition ordered : Ω Z ≃ paths_to Z standard :=
  (sigma_sigma_eq_right (Point Z) (λ z p, Point Z = z))⁻¹ᵉ
    ⬝e sigma_equiv_sigma_right (λ z, by_labels (Point Z = z))

definition marked : Ω Z ≃ (Σ x : X Z, label Z x) :=
  ordered Z ⬝e (sigma_equiv_of_is_contr_left
    (λ t : Σ s : B, mark s, paths_to Z t.1) marked_contract)⁻¹ᵉ
    ⬝e sigma_assoc_comm_equiv mark (paths_to Z)

definition fiber_label (x : X Z) : fiber (u Z) x ≃ label Z x :=
  fiber.equiv_precompose (@pr1 (X Z) (label Z)) (marked Z) x ⬝e fiber_pr1 (label Z) x

definition cover (x : X Z) : ∥bool ≃ fiber (u Z) x∥ :=
  trunc_functor -1 (λ e : bool ≃ label Z x, e ⬝e (fiber_label Z x)⁻¹ᵉ) x.1.2

definition reindex {s t : B} {z z' : Z} (p : s = t) (q : z = z')
    (f : s.1 → Point Z = z) (g : t.1 → Point Z = z')
    (h : Π i, f i ⬝ q = g (paths s t p i)) :
    (⟨s,z,f⟩ : X Z) = ⟨t,z',g⟩ :=
begin
  induction p, induction q,
  exact ap (λ a : s.1 → Point Z = z, (⟨s,z,a⟩ : X Z)) (eq_of_homotopy h)
end

definition relabel {s t : B} {z z' : Z} (e : s.1 ≃ t.1) (q : z = z')
    (f : s.1 → Point Z = z) (g : t.1 → Point Z = z')
    (h : Π i, f i ⬝ q = g (e i)) :
    (⟨s,z,f⟩ : X Z) = ⟨t,z',g⟩ :=
  is_equiv_rect (paths s t)
    (λ d : s.1 ≃ t.1, (Π i, f i ⬝ q = g (d i)) → (⟨s,z,f⟩ : X Z) = ⟨t,z',g⟩)
    (λ p, reindex Z p q f g) e h

/- Exchange the labels and move the endpoint back along the second path. -/
definition swap (l : Ω Z) : u Z l = u Z l⁻¹ :=
begin
  apply @relabel Z standard standard (Point Z) (Point Z)
    equiv_bnot l⁻¹ (labels idp l) (labels idp l⁻¹),
  intro i, cases i,
  { exact idp_con l⁻¹ },
  { exact con.right_inv l }
end

end pairs
end splitid
