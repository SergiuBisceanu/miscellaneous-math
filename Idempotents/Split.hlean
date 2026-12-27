/- Shulman's Theorem 5.3.  A direct homotopy on the inverse sequence. -/
import Limit Constant Pre

open eq sigma sigma.ops nat function

namespace splitid
universe variable u
variables {X : Type.{u}}

namespace cone_split
variables (f : X → X) (w : I f)

definition retract (x : X) : Cone f := ⟨λ n, f x, λ n, w x⟩

/- A link p : f y = x equips x with a path f x = x lying over w x. -/
definition fixpoint {x y : X} (p : f y = x) : f x = x :=
  (ap f p)⁻¹ ⬝ w y ⬝ p

definition over (j : Π x, ap f (w x) = w (f x)) {x y : X} (p : f y = x) :
  ap f (fixpoint f w p) = w x :=
by induction p; exact ap02 f (idp_con (w y)) ⬝ j y

definition step {a y x : X} (p : f y = x) (q : a = x)
  (u : f y = y) (h : ap f u = w y) :
  ap f (q ⬝ p⁻¹ ⬝ u) ⬝ p = ap f q ⬝ fixpoint f w p :=
by induction p; exact ap_con f q u ⬝ whisker_left (ap f q) (h ⬝ (idp_con (w y))⁻¹)

definition natural {a y : X} (q : a = y) (u : f y = y) (h : ap f u = w y) :
  ap f (ap f q ⬝ u) = w a ⬝ ap f q :=
by induction q; exact ap02 f (idp_con u) ⬝ h

variables (z : Cone f)
definition route : Π n, z.1 0 = z.1 n :=
  @nat.rec (λ n, z.1 0 = z.1 n) idp
    (λ n q, q ⬝ (z.2 n)⁻¹ ⬝ fixpoint f w (z.2 (succ n)))

definition path (n : ℕ) : f (z.1 0) = z.1 n :=
  ap f (route f w z n) ⬝ fixpoint f w (z.2 n)

definition compatible (j : Π x, ap f (w x) = w (f x)) (n : ℕ) :
  w (z.1 0) ⬝ path f w z n = ap f (path f w z (succ n)) ⬝ z.2 n :=
begin
  let u := fixpoint f w (z.2 (succ n)),
  let h := over f w j (z.2 (succ n)),
  exact whisker_left _ (step f w (z.2 n) (route f w z n) u h)⁻¹
    ⬝ !con.assoc⁻¹
    ⬝ whisker_right (z.2 n) (natural f w (route f w z (succ n)) u h)⁻¹
end

definition at_level (n : ℕ) :
  ap (λ r, r n) (eq_of_homotopy (path f w z)) = path f w z n :=
  ap_eq_apd10 (eq_of_homotopy (path f w z)) n ⬝ apd10_eq_of_homotopy (path f w z) n

definition contract (j : Π x, ap f (w x) = w (f x)) :
  retract f w (first f z) = z :=
begin
  apply sigma_eq (eq_of_homotopy (path f w z)),
  apply pi.pi_pathover_constant, intro n,
  apply eq_pathover, apply square_of_eq,
  exact whisker_left _ (at_level f w z n) ⬝ compatible f w z j n
    ⬝ whisker_right (z.2 n) ((ap02 f (at_level f w z (succ n)))⁻¹
      ⬝ ap_compose' f (λ r, r (succ n)) (eq_of_homotopy (path f w z)))
end
end cone_split

definition split (f : X → X) (w : I f) (j : Π x, ap f (w x) = w (f x)) : Retr X :=
  ⟨Cone f, cone_split.retract f w, first f, λ z, cone_split.contract f w z j⟩

definition underlying_split (f : X → X) (w : I f) (j : Π x, ap f (w x) = w (f x)) :
  underlying (split f w j) = f := idp

end splitid
