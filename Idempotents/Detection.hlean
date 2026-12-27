/- Detecting the truncation level of a section by loops in a family. -/
import Truncation Top
open eq equiv is_equiv sigma sigma.ops pi function fiber is_trunc pointed nat
namespace splitid

namespace detection
universe variables u v w
variables {A : Type.{u}} {B : Type.{v}} {C : Type.{w}}

definition based (f : A → B) (a : A) : pointed.Mk a →* pointed.Mk (f a) :=
  pmap.mk f idp

/- Looping the fibre projection agrees with projecting the looped fibre. -/
definition projection {D E : Type*} (k : ℕ) (f : D →* E) :
  ppoint (apn k f) ∘* loopn_pfiber k f ~* apn k (ppoint f) :=
begin
  induction k with k ih,
  { reflexivity },
  { refine !passoc⁻¹* ⬝* _,
    refine pwhisker_right _ (ppoint_loop_pfiber (apn k f)) ⬝* _,
    exact !ap1_pcompose⁻¹* ⬝* ap1_phomotopy ih }
end

definition vertical {D E : Type*} (k : ℕ) (f : D →* E)
  (h : Π l : Ω[k] (pfiber f), apn k (ppoint f) l = pt)
  (l : Ω[k] D) (p : apn k f l = pt) : l = pt :=
begin
  let e := equiv_of_pequiv (loopn_pfiber k f),
  let t := (fiber.mk l p : pfiber (apn k f)),
  let m := e⁻¹ᵉ t,
  exact ap (ppoint (apn k f)) (to_right_inv e t)⁻¹ ⬝ projection k f m ⬝ h m
end

/- For a dependent sum, all loops in the kernel come from the family. -/
definition reflect_pr1 (k : ℕ) {P : A → Type.{v}}
  (h : Π (a : A) (b : P a) (l : Ω[k] (pointed.Mk b)),
    apn k (based (λ z : P a, (⟨a,z⟩ : Σ y, P y)) b) l = pt)
  (u : Σ y, P y) (l : Ω[k] (pointed.Mk u))
  (p : apn k (based pr1 u) l = pt) : l = pt :=
begin
  induction u with a b,
  let f := based (@pr1 _ P) (⟨a,b⟩ : Σ y, P y),
  let d := (pmap.mk (fiber_pr1 P a)⁻¹ᵉ idp : pointed.Mk b →* pfiber f),
  let e := equiv.mk (apn k d) (is_equiv_apn k d (to_is_equiv (fiber_pr1 P a)⁻¹ᵉ)),
  refine vertical k f _ l p, intro t,
  exact ap (apn k (ppoint f)) (to_right_inv e t)⁻¹ ⬝
    (apn_pcompose k (ppoint f) d (e⁻¹ᵉ t))⁻¹ ⬝ h a b (e⁻¹ᵉ t)
end

definition reflect_factor (k : ℕ) (g : B → C) (r : B → A) (v : A → C)
  (h : v ∘ r ~ g)
  (H : Π (b : B) (l : Ω[k] (pointed.Mk b)), apn k (based g b) l = pt → l = pt)
  (b : B) (l : Ω[k] (pointed.Mk b)) (p : apn k (based r b) l = pt) : l = pt :=
begin
  apply H,
  have w : v ∘ r = g, from eq_of_homotopy h,
  induction w,
  exact apn_pcompose k (based v (r b)) (based r b) l ⬝
    ap (apn k (based v (r b))) p ⬝ respect_pt _
end

definition cancel {D E : Type*} (R : D →* E)
  (H : Π l : Ω D, ap1 R l = pt → l = pt)
  {x : D} (p q : x = pt) (h : ap R p = ap R q) : p = q :=
begin
  apply eq_of_inv_con_eq_idp, apply H,
  have k : ap R (q⁻¹ ⬝ p) = idp,
    from ap_con R _ _ ⬝ whisker_right _ (ap_inv R q) ⬝ inv_con_eq_idp h,
  exact whisker_right (respect_pt R) (whisker_left _ k) ⬝ con.left_inv _
end

/- The equivalence R ∘ F supplies the path in the first coordinate.
   Triviality of the kernel of ΩR gives its compatibility in the fibre. -/
definition contract {D E T : Type*} (F : D →* E) (R : E →* T)
  (e : is_equiv (R ∘ F)) (H : Π l : Ω E, ap1 R l = pt → l = pt) :
  is_contr (pfiber F) :=
begin
  apply is_contr.mk (Point (pfiber F)), intro t,
  let d := eq_equiv_fn_eq (equiv.mk _ e) (Point D) (fiber.point t),
  let u := ap R (respect_pt F),
  let v := ap R (point_eq t),
  let q := d⁻¹ᵉ (u ⬝ v⁻¹),
  apply @fiber_eq _ _ F (Point E) (Point (pfiber F)) t q, symmetry,
  apply cancel R H,
  exact ap_con R _ _ ⬝ whisker_right v
    ((ap_compose R F q)⁻¹ ⬝ to_right_inv d (u ⬝ v⁻¹)) ⬝ inv_con_cancel_right u v
end

/- At degree zero r reflects equality. At degree n + 1 apply the
   preceding contraction to the n-fold loop maps of s and r. -/
definition detect (s : A → B) (r : B → A) (e : is_equiv (r ∘ s)) (k : ℕ)
  (H : Π (b : B) (l : Ω[k] (pointed.Mk b)), apn k (based r b) l = pt → l = pt) :
  is_trunc_fun (index k) s :=
begin
  cases k with n,
  { let d := equiv.mk _ e,
    let g := equiv.MK s (d⁻¹ᵉ ∘ r) (λ b, H b _ (to_right_inv d (r b))) (to_left_inv d),
    exact is_contr_fiber_equiv g },
  { intro b, apply iff.mpr (is_trunc_iff_is_contr_loop n (fiber s b)),
    intro t, induction t with a p, induction p,
    let F := based s a,
    let R := based r (s a),
    apply is_contr_equiv_closed_rev (equiv_of_pequiv (loopn_pfiber n F)),
    refine contract (apn n F) (apn n R) _ (H (s a)),
    exact is_equiv_of_equiv_of_homotopy
      (equiv.mk _ (is_equiv_apn n (R ∘* F) e)) (apn_pcompose n R F) }
end

end detection

universe variable u
variables {X : Type.{u}}

definition vertical_detection (k : ℕ)
  (h : Π (p : Pre X) (j : J p) (L : Ω[k] (pointed.Mk j)),
    apn k (pmap.mk (λ t : J p, (⟨p,t⟩ : Quasi X)) idp :
      pointed.Mk j →* pointed.Mk (⟨p,j⟩ : Quasi X)) L = pt) :
  is_trunc_fun (index k) (@i X) :=
  detection.detect i back
    (is_equiv_of_equiv_of_homotopy erfl (λ z, (back_i z)⁻¹)) k
    (detection.reflect_factor k piQ back (piQ ∘ i) back_pre (detection.reflect_pr1 k h))

end splitid
