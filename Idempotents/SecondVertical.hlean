/- Loops in the last coordinate which arise from a second variation of I. -/
import Vertical

open eq equiv is_equiv sigma sigma.ops pi function
namespace splitid

namespace second
/- Transport round a varying loop gives a null map into the total space. -/
definition transport_null {A : Type} (B : A → Type) {a : A} (b : B a)
  (L : idpath a = idpath a) :
  ap (λ t : B a, (⟨a,t⟩ : Σ y, B y)) (ap (λ p : a = a, transport B p b) L) = idp :=
begin
  let t := λ p : a = a, transport B p b,
  let c := λ v : B a, (⟨a,v⟩ : Σ y, B y),
  let d := λ p : a = a,
    ((sigma_eq p (pathover_of_tr_eq idp))⁻¹ : c (t p) = c b),
  exact ap_compose' c t L ⬝ ap_con_eq d L
end

definition joint {A B C D : Type} (f : A → B) (g : A → C) (k : B → C → D)
  {x y : A} (p : x = y) :
  ap (λ z, k (f z) (g z)) p =
    ap (λ t, k t (g x)) (ap f p) ⬝ ap (k (f y)) (ap g p) :=
by induction p; reflexivity

/- Function extensionality, with the computation rule at each coordinate. -/
definition assemble {A : Type} {B : A → Type} (w : Π x, B x)
  (l : Π x, idpath (w x) = idpath (w x)) :
  Σ p : idpath w = idpath w, Π x, ap (λ t : w = w, apd10 t x) p = l x :=
begin
  let F := pi.eq_equiv_homotopy w w,
  let E := eq_equiv_fn_eq F idp idp,
  let h := (eq_of_homotopy l : F idp = F idp),
  let p := E⁻¹ᵉ h,
  refine ⟨p,_⟩, intro x,
  let g := λ t : w ~ w, t x,
  exact ap_compose g F p ⬝ ap02 g (to_right_inv E h) ⬝
    ap_eq_apd10 h x ⬝ apd10_eq_of_homotopy l x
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

definition at_point (f : X → X) (w : I f) (j : J ⟨f,w⟩)
  (l : Π x, idpath (w x) = idpath (w x))
  (p : idpath w = idpath w) (α : Π x, ap (λ t : w = w, apd10 t x) p = l x)
  (x : X) (h : ap (ap (ap f)) (l x) = idp) :
  apd10 (ap (vary f w j) p) x =
    ap (λ d : w (f x) = w (f x), j x ⬝ d) (l (f x)) :=
begin
  let a := λ t : w = w, ap (ap f) (apd10 t x),
  let b := λ t : w = w, apd10 t (f x),
  let k := λ (r : ap f (w x) = ap f (w x)) (s : w (f x) = w (f x)),
    transport (λ z, z = w (f x)) r (j x) ⬝ s,
  let u := λ t : w = w, vary f w j t x,
  let v := λ t : w = w, k (a t) (b t),
  let e := λ t : w = w, (change f w j t x : u t = v t),
  have z : ap a p = idp, from
    ap_compose (ap (ap f)) (λ t : w = w, apd10 t x) p ⬝
      ap02 (ap (ap f)) (α x) ⬝ h,
  exact (ap_eq_apd10 (ap (vary f w j) p) x)⁻¹ ⬝
    ap_compose' (λ t : J ⟨f,w⟩, t x) (vary f w j) p ⬝
    ap_con_eq_con_ap e p ⬝ idp_con (ap v p) ⬝
    joint a b k p ⬝ (ap02 (λ t, k t idp) z ◾ ap02 (k idp) (α (f x))) ⬝
    idp_con _
end

end second

universe variable u
variables {X : Type.{u}}

definition vertical_quasi_second (f : X → X) (w : I f) (j : J ⟨f,w⟩)
  (kill2 : Π (l : Π x, idpath (w x) = idpath (w x)) (x : X),
    ap (ap (ap f)) (l x) = idp)
  (lift2 : Π d : Π x, idpath (w (f x)) = idpath (w (f x)),
    Σ l : Π x, idpath (w x) = idpath (w x), Π x, l (f x) = d x)
  (L : j = j) :
  ap (λ k : J ⟨f,w⟩, (⟨⟨f,w⟩,k⟩ : Quasi X)) L = idp :=
begin
  let e := λ x, eq_equiv_con_eq_con_left (j x) idp idp,
  let d := λ x, (e x)⁻¹ᵉ (apd10 L x),
  let w' := lift2 d,
  let p := second.assemble w w'.1,
  have moves : ap (second.vary f w j) p.1 = L,
  begin
    apply to_inv (eq_equiv_fn_eq (pi.eq_equiv_homotopy j j) _ _),
    apply eq_of_homotopy, intro x,
    exact second.at_point f w j w'.1 p.1 p.2 x (kill2 w'.1 x) ⬝
      ap (e x) (w'.2 x) ⬝ to_right_inv (e x) (apd10 L x)
  end,
  let g := λ t : I f, (⟨f,t⟩ : Pre X),
  let a := λ p : g w = g w, transport J p j,
  let c := λ k : J ⟨f,w⟩, (⟨⟨f,w⟩,k⟩ : Quasi X),
  exact (ap02 c (ap_compose' a (ap g) p.1 ⬝ moves))⁻¹ ⬝
    second.transport_null J j (ap (ap g) p.1)
end
end splitid
