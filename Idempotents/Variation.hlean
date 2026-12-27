/- The variation of a coherence in every loop degree. -/
import Maps types.trunc

open eq equiv is_equiv sigma sigma.ops pi function pointed
open nat (succ)
namespace splitid
namespace variation

/- Use the map with its image basepoint. -/
definition act [reducible] (k : ℕ) {A B : Type} (f : A → B) (a : A) :=
  apn k (pmap_of_map f a)

definition comp (k : ℕ) {A B C : Type} (g : B → C) (f : A → B) (a : A)
  (p : Ω[k] (pointed.Mk a)) :
  act k (g ∘ f) a p = act k g (f a) (act k f a p) :=
  to_homotopy (apn_pcompose k (pmap_of_map g (f a)) (pmap_of_map f a)) p

/- The coordinates of an iterated loop of dependent functions. -/
definition pi_loops (k : ℕ) {A : Type} {B : A → Type} (w : Π x, B x) :
  is_equiv (λ p : Ω[k] (pointed.Mk w), λ x, act k (λ h : Π y, B y, h x) w p) :=
begin
  induction k with k ih,
  { exact is_equiv_id _ },
  { let u := λ x, act k (λ h : Π y, B y, h x) w,
    let E := equiv.mk (λ p : Ω[k] (pointed.Mk w), λ x, u x p) ih,
    let S := eq_equiv_fn_eq E pt pt ⬝e pi.eq_equiv_homotopy (E pt) (E pt) ⬝e
      pi.pi_equiv_pi_right (λ x, eq_equiv_eq_closed (respect_pt (u x)) (respect_pt (u x))),
    apply is_equiv_of_equiv_of_homotopy S, intro p, apply eq_of_homotopy, intro x,
    exact ap (eq_equiv_eq_closed (respect_pt (u x)) (respect_pt (u x)))
      ((ap_eq_apd10 (ap E p) x)⁻¹ ⬝ ap_compose' (λ h, h x) E p) }
end

definition coords (k : ℕ) {A : Type} {B : A → Type} (w : Π x, B x) :
  Ω[k] (pointed.Mk w) ≃ Π x, Ω[k] (pointed.Mk (w x)) :=
  equiv.mk _ (pi_loops k w)

/- The same argument for two independent coordinates. -/
definition pair_loops (k : ℕ) {A B : Type} (w : A × B) :
  is_equiv (λ p : Ω[k] (pointed.Mk w), prod.mk (act k prod.pr1 w p) (act k prod.pr2 w p)) :=
begin
  induction k with k ih,
  { apply is_equiv_of_equiv_of_homotopy erfl, intro p, exact (prod.eta p)⁻¹ },
  { let u := act k prod.pr1 w,
    let v := act k prod.pr2 w,
    let E := equiv.mk (λ p : Ω[k] (pointed.Mk w), prod.mk (u p) (v p)) ih,
    let S := eq_equiv_fn_eq E pt pt ⬝e prod.prod_eq_equiv (E pt) (E pt) ⬝e
      prod.prod_equiv_prod (eq_equiv_eq_closed (respect_pt u) (respect_pt u))
        (eq_equiv_eq_closed (respect_pt v) (respect_pt v)),
    apply is_equiv_of_equiv_of_homotopy S, intro p,
    apply prod.prod_eq,
    { exact ap (eq_equiv_eq_closed (respect_pt u) (respect_pt u))
        (ap_compose' prod.pr1 E p) },
    { exact ap (eq_equiv_eq_closed (respect_pt v) (respect_pt v))
        (ap_compose' prod.pr2 E p) } }
end

definition null (k : ℕ) {A B : Type} (f : A → B) (a : A)
  (h : Π x, f x = f a) (h₀ : h a = idp) (p : Ω[k] (pointed.Mk a)) :
  act k f a p = pt :=
  let v := (phomotopy.mk h h₀ :
    pmap_of_map f a ~* pconst (pointed.Mk a) (pointed.Mk (f a))) in
  to_homotopy (apn_phomotopy k v) p ⬝
    to_homotopy (apn_pconst (pointed.Mk a) (pointed.Mk (f a)) k) p

/- If the first coordinate is constant to degree k, only the second
   contributes to the k-fold loop of a two-variable expression. -/
definition joint (k : ℕ) {A B C D : Type} (f : A → B) (g : A → C)
  (h : B → C → D) (a : A) (p : Ω[k] (pointed.Mk a)) (z : act k f a p = pt) :
  act k (λ x, h (f x) (g x)) a p = act k (h (f a)) (g a) (act k g a p) :=
begin
  let M := λ x, prod.mk (f x) (g x),
  let N := λ x, prod.mk (f a) (g x),
  let H := λ r : B × C, h (prod.pr1 r) (prod.pr2 r),
  have same : act k M a p = act k N a p,
  begin
    apply inj (equiv.mk _ (pair_loops k (M a))),
    apply prod.prod_eq,
    { exact (comp k prod.pr1 M a p)⁻¹ ⬝ z ⬝
        (null k (λ x : A, f a) a (λ x, idp) idp p)⁻¹ ⬝ comp k prod.pr1 N a p },
    { exact (comp k prod.pr2 M a p)⁻¹ ⬝ comp k prod.pr2 N a p }
  end,
  exact comp k H M a p ⬝ ap (act k H (M a)) same ⬝
    (comp k H N a p)⁻¹ ⬝ comp k (h (f a)) g a p
end

/- Move the last loop to the inside. -/
definition shift (k : ℕ) {A : Type} (a : A) :=
  loopn_succ_in k (pointed.Mk a)

definition shift_nat (k : ℕ) {A B : Type} (f : A → B) (a : A)
  (p : Ω[succ k] (pointed.Mk a)) :
  act k (ap f) (idpath a) (shift k a p) = shift k (f a) (act (succ k) f a p) :=
begin
  let e := (phomotopy.mk (λ r, ap1_gen_idp_left f r) idp :
    ap1 (pmap_of_map f a) ~* pmap_of_map (ap f) (idpath a)),
  exact (to_homotopy (apn_phomotopy k e) (shift k a p))⁻¹ ⬝
    to_homotopy (loopn_succ_in_natural k (pmap_of_map f a)) p
end

/- Compose on the left by the chosen path u. -/
definition right (k : ℕ) {A : Type} {a b : A} (u : a = b) :
  Ω[succ k] (pointed.Mk b) ≃ Ω[k] (pointed.Mk u) :=
  equiv_of_pequiv (shift k b) ⬝e
    equiv.mk _ (is_equiv_apn k (pmap_of_map (concat u) (idpath b))
      (is_equiv_concat_left u b))

/- A family of (k+1)-loops determines a k-loop at the identity of w. -/
definition assemble (k : ℕ) {A : Type} {B : A → Type} (w : Π x, B x)
  (l : Π x, Ω[succ k] (pointed.Mk (w x))) :
  Σ p : Ω[k] (pointed.Mk (idpath w)),
    Π x, act k (λ t : w = w, apd10 t x) (idpath w) p = shift k (w x) (l x) :=
begin
  let F := pi.eq_equiv_homotopy w w,
  let E := equiv.mk _ (is_equiv_apn k (pmap_of_map F (idpath w)) (to_is_equiv F))
           ⬝e coords k (F idp),
  let u := λ x, shift k (w x) (l x),
  let p := E⁻¹ᵉ u,
  refine ⟨p,_⟩, intro x,
  exact comp k (λ h : w ~ w, h x) F (idpath w) p ⬝ apd10 (to_right_inv E u) x
end

universe variable u
variables {X : Type.{u}}

/- In this form the unit laws for the two endpoints compute at reflexivity. -/
definition change (f : X → X) (w : I f) (j : J ⟨f,w⟩)
  {v : I f} (p : w = v) (x : X) :
  transport J (ap (λ t : I f, (⟨f,t⟩ : Pre X)) p) j x =
    transport (λ z, z = w (f x)) (ap (ap f) (apd10 p x)) (j x) ⬝ apd10 p (f x) :=
by induction p; reflexivity

definition vary (f : X → X) (w : I f) (j : J ⟨f,w⟩) (p : w = w) :
    J ⟨f,w⟩ :=
  transport J (ap (λ t : I f, (⟨f,t⟩ : Pre X)) p) j

/- The left endpoint has trivial variation. The right endpoint is read at f x. -/
definition at_point (k : ℕ) (f : X → X) (w : I f) (j : J ⟨f,w⟩)
  (l : Π x, Ω[succ k] (pointed.Mk (w x)))
  (p : Ω[k] (pointed.Mk (idpath w)))
  (α : Π x, act k (λ t : w = w, apd10 t x) (idpath w) p = shift k (w x) (l x))
  (x : X) (h : act (succ k) (ap f) (w x) (l x) = idp) :
  coords k j (act k (vary f w j) (idpath w) p) x = right k (j x) (l (f x)) :=
begin
  let a := λ t : w = w, ap (ap f) (apd10 t x),
  let b := λ t : w = w, apd10 t (f x),
  let K := λ (r : ap f (w x) = ap f (w x)) (s : w (f x) = w (f x)),
    transport (λ z, z = w (f x)) r (j x) ⬝ s,
  let u := λ t : w = w, vary f w j t x,
  let v := λ t : w = w, K (a t) (b t),
  let e := (phomotopy.mk (λ t, change f w j t x) idp :
    pmap_of_map u (idpath w) ~* pmap_of_map v (idpath w)),
  have z : act k a (idpath w) p = pt, from
    comp k (ap (ap f)) (λ t : w = w, apd10 t x) (idpath w) p ⬝
      ap (act k (ap (ap f)) (idpath (w x))) (α x) ⬝
      shift_nat k (ap f) (w x) (l x) ⬝
      ap (shift k (ap f (w x))) h ⬝ respect_pt (pmap_of_pequiv (shift k (ap f (w x)))),
  exact (comp k (λ t : J ⟨f,w⟩, t x) (vary f w j) (idpath w) p)⁻¹ ⬝
    to_homotopy (apn_phomotopy k e) p ⬝
    joint k a b K (idpath w) p z ⬝
    ap (act k (K idp) (idpath (w (f x)))) (α (f x))
end

end variation

open variation
universe variable u
variables {X : Type.{u}}

/- In degree k every k-loop of J is a variation of I. Its image in the
   total space contracts because varying I already gives a path there. -/
definition vertical_quasi_all (k : ℕ) (f : X → X) (w : I f) (j : J ⟨f,w⟩)
  (kill : Π (l : Π x, Ω[succ k] (pointed.Mk (w x))) (x : X),
    apn (succ k) (pmap_of_map (ap f) (w x)) (l x) = idp)
  (lift : Π d : Π x, Ω[succ k] (pointed.Mk (w (f x))),
    Σ l : Π x, Ω[succ k] (pointed.Mk (w x)), Π x, l (f x) = d x)
  (L : Ω[k] (pointed.Mk j)) :
  apn k (pmap_of_map (λ r : J ⟨f,w⟩, (⟨⟨f,w⟩,r⟩ : Quasi X)) j) L = pt :=
begin
  let d := λ x, (right k (j x))⁻¹ᵉ (coords k j L x),
  let l := lift d,
  let p := assemble k w l.1,
  have moves : act k (vary f w j) (idpath w) p.1 = L,
  begin
    apply inj (coords k j), apply eq_of_homotopy, intro x,
    exact at_point k f w j l.1 p.1 p.2 x (kill l.1 x) ⬝
      ap (right k (j x)) (l.2 x) ⬝ to_right_inv (right k (j x)) (coords k j L x)
  end,
  let g := λ t : I f, (⟨f,t⟩ : Pre X),
  let c := λ r : J ⟨f,w⟩, (⟨⟨f,w⟩,r⟩ : Quasi X),
  let h := λ t : w = w,
    ((sigma_eq (ap g t) (pathover_of_tr_eq idp))⁻¹ : c (vary f w j t) = c j),
  exact (ap (act k c j) moves)⁻¹ ⬝ (comp k c (vary f w j) (idpath w) p.1)⁻¹ ⬝
    null k (c ∘ vary f w j) (idpath w) h idp p.1
end

end splitid
