import Top LocalSystem
open eq equiv is_equiv sigma sigma.ops pi function is_trunc is_conn trunc pointed nat trunc_index
namespace splitid

namespace degree
universe variables u v
variables {X : Type.{u}} {Y : Type.{v}} (k : ℕ)

/- Loops at a path depend up to equivalence only on its endpoint. -/
definition witness {x y : X} (p : x = y) :
    Ω[succ k] (pointed.Mk p) ≃* Ω[succ (succ k)] (pointed.Mk y) :=
by induction p; exact (loopn_succ_in (succ k) (pointed.Mk x))⁻¹ᵉ*

definition action (f : X → Y) (x : X) :
    Ω[succ (succ k)] (pointed.Mk x) →* Ω[succ (succ k)] (pointed.Mk (f x)) :=
  apn (succ (succ k)) (pmap.mk f idp)

definition on_witness (f : X → Y) {x y : X} (p : x = y) :
    Ω[succ k] (pointed.Mk p) →* Ω[succ k] (pointed.Mk (ap f p)) :=
  apn (succ k) (pmap.mk (ap f) idp)

definition natural (f : X → Y) {x y : X} (p : x = y)
    (l : Ω[succ k] (pointed.Mk p)) :
    witness k (ap f p) (on_witness k f p l) =
    action k f y (witness k p l) :=
begin
  induction p,
  let F := (pmap.mk f idp : pointed.Mk x →* pointed.Mk (f x)),
  let G := (pmap.mk (ap f) idp : Ω (pointed.Mk x) →* Ω (pointed.Mk (f x))),
  have E : ap1 F ~* G, from phomotopy.mk (λ q, ap1_gen_idp_left f q) idp,
  refine ap (witness k (ap f (idpath x))) (apn_phomotopy (succ k) E l)⁻¹ ⬝ _,
  exact (loopn_succ_in_inv_natural (succ k) F l)⁻¹
end

variables (f : X → X) (w : I f) (j : J ⟨f,w⟩) (conn : is_conn 0 X)
    (t : is_trunc (succ (succ k)) X)

definition top_set (x : X) (h : is_trunc (succ (succ k)) X) : is_set (top k x) :=
  @is_set_loopn (succ (succ k)) (pointed.Mk x) h

include j conn t

definition lift (d : Π x, Ω[succ k] (pointed.Mk (w (f x)))) :
    Σ l : Π x, Ω[succ k] (pointed.Mk (w x)), Π x, l (f x) = d x :=
  lift_over f w j conn (top k) (λ x, Ω[succ k] (pointed.Mk (w x)))
    (λ x, equiv_of_pequiv (witness k (w x)))
    (λ x, is_trunc_equiv_closed_rev 0 (equiv_of_pequiv (witness k (w x)))
      (top_set k (f x) t)) d

definition kill (b : X)
    (rev : Σ p : b = b, Π l : top k b, transport (top k) p l = l⁻¹)
    (free : Π l : top k b, l = l⁻¹ → l = idp)
    (l : Π x, Ω[succ k] (pointed.Mk (w x))) (x : X) :
    on_witness k f (w x) (l x) = idp :=
begin
  apply inj (equiv_of_pequiv (witness k (ap f (w x)))),
  refine natural k f (w x) (l x) ⬝ _ ⬝ (respect_pt (witness k (ap f (w x))))⁻¹,
  exact monodromy.kill (λ x : X, Point (Ω[succ k] (pointed.Mk x))) f
    (λ y a, action k f y a)
    (λ y a, apn_inv (succ k) (pmap.mk f idp : pointed.Mk y →* pointed.Mk (f y)) a)
    w j conn (λ y, top_set k y t) b rev free (λ y, witness k (w y) (l y)) x
end

end degree
end splitid
