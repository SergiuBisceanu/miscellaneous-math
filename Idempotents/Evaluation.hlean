/- The top evaluation subgroup. At the truncation degree the loop
   spaces are already sets, so we take the image before set truncation. -/
import RankOne
open eq equiv is_equiv function pointed is_conn is_trunc sigma sigma.ops pi trunc int
open nat (succ)
namespace splitid
namespace gottlieb
universe variable u
variables (k : ℕ) {X : Type.{u}} (b : X)

/- Evaluation of a (k+2)-fold loop at the identity endomap. -/
definition value (p : top k (@id X)) : top k b :=
  variation.act (succ (succ k)) (λ f : X → X, f b) id p

definition member (a : top k b) := ∥Σ p, value k b p = a∥

definition coords (X : Type.{u}) : top k (@id X) ≃ (Π x : X, top k x) :=
  variation.coords (succ (succ k)) (@id X)

variables (conn : is_conn 0 X) (t : is_trunc (succ (succ k)) X)
include conn t

definition at_base (s r : Π x : X, top k x) (h : s b = r b) : s = r :=
begin
  apply eq_of_homotopy, intro x,
  have pr : is_prop (s x = r x), from @is_trunc_eq _ -1 (degree.top_set k x t) _ _,
  induction merely_of_minus_one_conn (@is_conn_eq -1 X b x conn) with p,
  induction p, exact h
end

/- Evaluation identifies global sections with the fixed elements. -/
theorem fixed_iff (a : top k b) :
    member k b a ↔ (Π p : b = b, transport (top k) p a = a) :=
begin
  apply iff.intro,
  { intro im, intro p,
    have pr : is_prop (transport (top k) p a = a),
      from @is_trunc_eq _ -1 (degree.top_set k b t) _ _,
    refine @trunc.elim -1 _ _ pr _ im,
    intro y, induction y with u h,
    exact ap (transport (top k) p) h⁻¹ ⬝ tr_eq_of_pathover (apd (coords k X u) p) ⬝ h },
  { intro h, let s := line.extend (top k) b conn (degree.top_set k b t) a h,
    let E := coords k X,
    exact tr ⟨to_inv E s.1, apd10 (to_right_inv E s.1) b ⬝ s.2⟩ }
end

theorem trivial_iff :
    is_contr (Π x : X, top k x) ↔ (Π a, member k b a → a = idp) :=
begin
  apply iff.intro,
  { intro h a im,
    have pr : is_prop (a = idp), from @is_trunc_eq _ -1 (degree.top_set k b t) _ _,
    refine @trunc.elim -1 _ _ pr _ im,
    intro y, induction y with u h',
    exact h'⁻¹ ⬝ apd10 (@eq_of_is_contr _ h (coords k X u) (λ x, idp)) b },
  { intro h, refine is_contr.mk (λ x, idp) _, intro s,
    apply at_base k b conn t, apply inverse, apply h,
    let E := coords k X,
    exact tr ⟨to_inv E s, apd10 (to_right_inv E s) b⟩ }
end

theorem criterion (e : top k b ≃ ℤ) (mul : Π l m, e (l ⬝ m) = e l + e m) :
    is_trunc_fun (index k) (@i X) ↔ (Π a, member k b a → a = idp) :=
  iff.trans (rank_one.classification k b conn t e mul) (trivial_iff k b conn t)

end gottlieb
end splitid
