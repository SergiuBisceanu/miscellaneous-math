/- Changing a witness of pre-idempotence while leaving the endomap fixed. -/
import Maps types.trunc

open eq sigma sigma.ops pi
namespace splitid

universe variable u
variables {X : Type.{u}}

definition move_witness (f : X → X) (w : I f) (j : J ⟨f,w⟩)
  {v : I f} (p : w = v) (x : X) :
  transport J (ap (λ t : I f, (⟨f,t⟩ : Pre X)) p) j x =
    (ap (ap f) (apd10 p x))⁻¹ ⬝ j x ⬝ apd10 p (f x) :=
by induction p; exact (idp_con (j x))⁻¹

definition vertical_J (f : X → X) (w : I f) (j : J ⟨f,w⟩)
  (l : Π x, w x = w x) (x : X) :
  transport J (ap (λ t : I f, (⟨f,t⟩ : Pre X)) (eq_of_homotopy l)) j x =
    (ap (ap f) (l x))⁻¹ ⬝ j x ⬝ l (f x) :=
  move_witness f w j (eq_of_homotopy l) x ⬝
    (whisker_right (j x) (ap (λ t : w x = w x, (ap (ap f) t)⁻¹)
        (apd10_eq_of_homotopy l x)) ◾ apd10_eq_of_homotopy l (f x))

definition vertical_J_trivial (f : X → X) (w : I f) (j : J ⟨f,w⟩)
  (l : Π x, w x = w x) (x : X) (h : ap (ap f) (l x) = idp) :
  transport J (ap (λ t : I f, (⟨f,t⟩ : Pre X)) (eq_of_homotopy l)) j x =
    j x ⬝ l (f x) :=
  vertical_J f w j l x ⬝
    whisker_right (l (f x)) (whisker_right (j x) (ap inverse h) ⬝ idp_con (j x))

definition vertical_quasi (f : X → X) (w : I f) (j j' : J ⟨f,w⟩)
  (l : Π x, w x = w x) (h : Π x, ap (ap f) (l x) = idp)
  (k : Π x, j x ⬝ l (f x) = j' x) :
  (⟨⟨f,w⟩,j⟩ : Quasi X) = ⟨⟨f,w⟩,j'⟩ :=
  sigma_eq (ap (λ t : I f, (⟨f,t⟩ : Pre X)) (eq_of_homotopy l))
    (pathover_of_tr_eq (eq_of_homotopy (λ x, vertical_J_trivial f w j l x (h x) ⬝ k x)))

end splitid
