/- The comparison over a constant endomap needs only preservation of the
   underlying function by the two maps. -/
import Limit Constant

open eq equiv fiber sigma sigma.ops nat function is_trunc

namespace splitid
  universe variables l m n
  variables {X : Type.{l}} {Q : Type.{m}} {P : Type.{n}}

  /- On sequences, cycle the maps u and v past the shift. -/
  definition rotate {R : Type} (u : R → Q) (v : Q → R) :
    Cone (v ∘ u) ≃ Cone (u ∘ v) :=
  cone_fixed (v ∘ u) ⬝e
    cycle_equiv (λr : ℕ → R, λn, u (r n)) (λq : ℕ → Q, λn, v (q (succ n))) ⬝e
    (cone_fixed (u ∘ v))⁻¹ᵉ

  /- Evaluation recovers the centre of any constant endomap. -/
  definition at_unit (z : X) (t : Retr X) (p : underlying t = (λ x, z)) :
    t = unitSplit z :=
  let w : Marked X := ⟨t, contractImage z t p⟩ in
  let e := ap pr1 (to_right_inv (mark X) w) in
  let a := (mark X)⁻¹ᵉ w in
  let d : underlying (mark X a).1 z = a := idp in
  e⁻¹ ⬝ ap unitSplit (d⁻¹ ⬝ ap10 (ap underlying e ⬝ p) z)

  definition unit_paths (x y : X) : (x = y) ≃ (unitSplit x = unitSplit y) :=
  eq_equiv_fn_eq (mark X) x y ⬝e
    @subtype_eq_equiv (Retr X) (λ t, is_contr t.1) _ (mark X x) (mark X y)

  definition marks [reducible] (r : ℕ → Retr X) := Π n, is_contr (r n).1

  definition mark_family (X : Type) : (ℕ → X) ≃ (Σr : ℕ → Retr X, marks r) :=
  pi.pi_equiv_pi_right (λn, mark X) ⬝e
    (@sigma_pi_equiv_pi_sigma ℕ (λ n, Retr X) (λ n t, is_contr t.1))⁻¹ᵉ

  definition links {A : Type} (f : A → A) (r : ℕ → A) :=
  Π n, f (r (succ n)) = r n

  section
  variables (f : Retr X → Retr X) (e : Π t, underlying (f t) = underlying t)
  include e

  definition unit_links (x : ℕ → X) :
    links id x ≃ links f (λ n, unitSplit (x n)) :=
  pi.pi_equiv_pi_right (λn,
    unit_paths (x (succ n)) (x n) ⬝e
    equiv_eq_closed_left _ (at_unit (x (succ n)) _ (e (unitSplit (x (succ n)))))⁻¹)

  definition mark_cone : Cone (@id X) ≃ (Σ w : Cone f, marks w.1) :=
  sigma_equiv_sigma (mark_family X) (unit_links f e) ⬝e
    sigma_assoc_comm_equiv marks (links f)

  /- Every link preserves the underlying function. -/
  definition propagate (w : Cone f) (n : ℕ) : underlying (w.1 n) = underlying (w.1 0) :=
  @nat.rec (λm, underlying (w.1 m) = underlying (w.1 0)) idp
    (λm ih, (e (w.1 (succ m)))⁻¹ ⬝ ap underlying (w.2 m) ⬝ ih) n

  definition forget_cone (g : Retr X → P) (y : P) (b : X)
    (H : Π t, g t = y → underlying t = (λ x, b)) :
    fiber (λ w : Σ w : Cone f, marks w.1, g (w.1.1 0)) y ≃ fiber (g ∘ first f) y :=
  fiber.sigma_char (λ w : Σ w : Cone f, marks w.1, g (w.1.1 0)) y ⬝e
  sigma_assoc_comm_equiv (λw : Cone f, marks w.1) (λw, g (w.1 0) = y) ⬝e
  sigma_equiv_of_is_contr_right (λs : Σw : Cone f, g (w.1 0) = y, marks s.1.1)
    (λs, is_contr_of_inhabited_prop
      (λn, contractImage b (s.1.1 n) (propagate f e s.1 n ⬝ H _ s.2)) _) ⬝e
  (fiber.sigma_char (g ∘ first f) y)⁻¹ᵉ

  definition marked_fiber (g : Retr X → P) (y : P) (b : X)
    (H : Π t, g t = y → underlying t = (λ x, b)) :
    fiber (λz, g (unitSplit z)) y ≃ fiber (g ∘ first f) y :=
  fiber.equiv_precompose (λ w : Σ w : Cone f, marks w.1, g (w.1.1 0))
    (constant_equiv X ⬝e mark_cone f e) y ⬝e
  forget_cone f e g y b H
  end

  section
  variables (u : Retr X → Q) (v : Q → Retr X) (k : Q → (X → X))
    (hu : Π r, k (u r) = underlying r) (hv : Π q, underlying (v q) = k q)
  include hu hv

  definition local_fiber_over (b : X) (proj : Q → P) (k' : P → (X → X))
    (hp : Π q, k' (proj q) = k q) (y : P) (e : k' y = (λ x, b)) :
    fiber (proj ∘ first (u ∘ v)) y ≃ fiber (λ z, proj (u (unitSplit z))) y :=
  (fiber.equiv_precompose (proj ∘ first (u ∘ v)) (rotate u v) y)⁻¹ᵉ ⬝e
  (marked_fiber (v ∘ u) (λt, hv (u t) ⬝ hu t) (proj ∘ u) y b
    (λt p, (hu t)⁻¹ ⬝ (hp (u t))⁻¹ ⬝ ap k' p ⬝ e))⁻¹ᵉ

  definition local_fiber (b : X) (y : Q) (e : k y = (λ x, b)) :
    fiber (first (u ∘ v)) y ≃ fiber (λ z, u (unitSplit z)) y :=
  local_fiber_over u v k hu hv b id k (λq, idp) y e

  end
end splitid
