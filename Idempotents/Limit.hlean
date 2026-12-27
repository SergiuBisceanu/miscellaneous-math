/- The inverse sequence of Definition 9.1 of Shulman, p. 22. -/
import types.fiber

open eq equiv fiber sigma sigma.ops nat function

namespace splitid
  universe variables l m
  variables {A : Type.{l}} {B : Type.{m}}

  definition Cone (f : A → A) := Σq : ℕ → A, Πn, f (q (succ n)) = q n
  definition first (f : A → A) (w : Cone f) : A := w.1 0

  /- Cycling a pair of maps preserves its type of fixed points. -/
  definition Fixed (f : A → A) := Σx, f x = x
  definition cycle (f : A → B) (g : B → A) (z : Fixed (g ∘ f)) : Fixed (f ∘ g) :=
  ⟨f z.1, ap f z.2⟩

  definition cycle_back (f : A → B) (g : B → A) (z : Fixed (g ∘ f)) :
    cycle g f (cycle f g z) = z :=
  sigma_eq z.2 (eq_pathover_id_right
    (square_of_eq (whisker_right z.2 (ap_compose g f z.2)⁻¹)))

  definition cycle_equiv (f : A → B) (g : B → A) : Fixed (g ∘ f) ≃ Fixed (f ∘ g) :=
  equiv.MK (cycle f g) (cycle g f) (cycle_back g f) (cycle_back f g)

  definition cone_fixed (f : A → A) :
    Cone f ≃ Fixed (λq : ℕ → A, λn, f (q (succ n))) :=
  sigma_equiv_sigma_right (λq, pi.homotopy_equiv_eq (λn, f (q (succ n))) q)

  /- For the identity sequence, concatenate the links starting at q₀. -/
  definition chain (q : ℕ → A) (p : Πn, q (succ n) = q n) : Πn, q 0 = q n :=
  @nat.rec (λn, q 0 = q n) idp (λn e, e ⬝ (p n)⁻¹)

  definition constant_cone (r : A) : Cone (@id A) := ⟨λn, r, λn, idp⟩

  definition at_chain (q : ℕ → A) (p : Πn, q (succ n) = q n) (n : ℕ) :
    ap (λr, r n) (eq_of_homotopy (chain q p)) = chain q p n :=
  ap_eq_apd10 (eq_of_homotopy (chain q p)) n ⬝ apd10_eq_of_homotopy (chain q p) n

  definition chain_eta (w : Cone (@id A)) : constant_cone (first id w) = w :=
  begin
    induction w with q p,
    apply sigma_eq (eq_of_homotopy (chain q p)),
    apply pi.pi_pathover_constant, intro n,
    apply eq_pathover, apply square_of_eq,
    exact !idp_con ⬝ at_chain q p n ⬝ (inv_con_cancel_right (chain q p n) (p n))⁻¹
      ⬝ whisker_right (p n) (at_chain q p (succ n))⁻¹
  end

  definition constant_equiv (A : Type) : A ≃ Cone (@id A) :=
  equiv.MK constant_cone (first id) chain_eta (λr, idp)

end splitid
