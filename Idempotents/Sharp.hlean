/- Sharp bounds for the two projections and the fibre at a prescribed coherence. -/
import Maps types.trunc
open eq equiv is_equiv fiber sigma sigma.ops pi function is_trunc

namespace splitid
universe variable u
variables {X : Type.{u}}

namespace cone_split
variables (f : X → X) (w : I f) (j : Π x, ap f (w x) = w (f x))

/- At level zero the fixed-point path reduces by the given coherence. -/
definition recover (x : X) :
    ap (first f) (contract f w (retract f w x) j) = w x :=
begin
  let z := retract f w x,
  let at_zero := λ r : ℕ → X, r 0,
  let p := contract f w z j,
  have top : ap pr1 p = eq_of_homotopy (path f w z), from !sigma_eq_pr1,
  have fixed : fixpoint f w (w x) = w x,
    from whisker_right (w x) (inv_con_eq_idp (j x)⁻¹)
      ⬝ idp_con (w x),
  exact ap_compose at_zero pr1 p ⬝ ap02 at_zero top ⬝ at_level f w z 0
    ⬝ idp_con (fixpoint f w (w x)) ⬝ fixed
end
end cone_split

definition pre_preserved (d : Quasi X) : piQ (U coherence (V d)) = piQ d :=
begin
  induction d with a j, induction a with f w,
  exact ap (λ i : I f, (⟨f, i⟩ : Pre X))
    (eq_of_homotopy (cone_split.recover f w j))
end

definition first_equiv {A : Type} (f : A → A) (p : f ~ id) : is_equiv (first f) :=
  transport (λ g, is_equiv (first g)) (eq_of_homotopy p)⁻¹
    (to_is_equiv (constant_equiv A)⁻¹ᵉ)

section
variable [one : is_trunc 1 X]
include one

definition prop_J (d : Pre X) : is_prop (J d) :=
  by apply is_trunc_pi

definition recover_quasi (d : Quasi X) : U coherence (V d) = d :=
begin
  apply sigma_eq (pre_preserved d),
  apply is_prop.elimo
end

definition i_equiv : is_equiv (@i X) :=
  first_equiv (U coherence ∘ V) recover_quasi

definition i_embedding : is_embedding (@i X) :=
  @is_embedding_of_is_equiv _ _ i i_equiv

definition pre_embedding : is_embedding (piQ ∘ (@i X)) :=
  is_embedding_compose piQ i (@is_embedding_pr1 _ J prop_J) i_embedding
end

definition one_of_pre_embedding (h : is_embedding (piQ ∘ (@i X))) : is_trunc 1 X :=
  iff.mpr (is_trunc_iff_is_contr_loop_succ 1 X)
    (λ b, is_contr_of_inhabited_prop (idpath (idpath b))
      (is_trunc_equiv_closed -1 (pre_at_constant b)
        (@is_prop_fiber_of_is_embedding _ _ (piQ ∘ i) h (piQ (q b)))))

theorem pre_embedding_iff (X : Type.{u}) : is_embedding (piQ ∘ (@i X)) ↔ is_trunc 1 X :=
  iff.intro one_of_pre_embedding (λ h, @pre_embedding X h)

/- A pre-idempotent on a constant function may carry an arbitrary loop.
   Its first coherence contracts that loop. -/
definition coherent_of_pre_equiv (h : is_equiv (piQ ∘ (@i X))) (d : Pre X) : J d :=
  let e := equiv.mk (piQ ∘ (@i X)) h in
  transport J (to_right_inv e d) (i (to_inv e d)).2

definition set_of_pre_equiv (h : is_equiv (piQ ∘ (@i X))) : is_set X :=
  iff.mpr (is_trunc_iff_is_contr_loop_succ 0 X)
    (λ b, is_contr.mk (idpath b) (λ l,
      (ap_constant l b)⁻¹ ⬝ coherent_of_pre_equiv h ⟨c b, λ x, l⟩ b))

definition pre_equiv [h : is_set X] : is_equiv (piQ ∘ (@i X)) :=
  is_equiv_compose piQ i i_equiv
    (to_is_equiv (sigma_equiv_of_is_contr_right J (λ d, _)))

theorem pre_equiv_iff (X : Type.{u}) : is_equiv (piQ ∘ (@i X)) ↔ is_set X :=
  iff.intro set_of_pre_equiv (λ h, @pre_equiv X h)

/- The diagonal model at an arbitrary displacement of the chosen coherence. -/
section
variables (j : Π z : X, J (base z)) (b : X) (δ : X → two b)
definition displaced : J (base b) := λ x, j b x ⬝ δ x

definition displaced_fiber :
    fiber (over j) ⟨base b, displaced j b δ⟩ ≃
      (Σ w : fiber base (base b), readJ j b w = displaced j b δ) :=
begin
  let d := (⟨base b, displaced j b δ⟩ : Quasi X),
  refine fiber.sigma_char (over j) d ⬝e _,
  refine sigma_equiv_sigma_right (λ z, lift_eq (over j z) d) ⬝e _,
  refine sigma_assoc_equiv' (λ z p, transport J p (j z) = d.2) ⬝e _,
  exact sigma_equiv_sigma_left' (fiber.sigma_char base (base b))⁻¹ᵉ
end

definition displaced_translate (l : two b) :
    (readJ j b (vertical b l) = displaced j b δ) ≃ ((diag l : X → two b) = δ) :=
begin
  refine equiv_eq_closed_left (displaced j b δ) (at_vertical j b l) ⬝e _,
  refine pi.eq_equiv_homotopy (λ x, j b x ⬝ l) (displaced j b δ) ⬝e _,
  refine pi_equiv_pi_right (λ x, (eq_equiv_con_eq_con_left (j b x) l (δ x))⁻¹ᵉ) ⬝e _,
  exact pi.homotopy_equiv_eq (diag l) δ
end
end

definition at_unit_coherence (b : X) : J (base b) := coherence (unitSplit b)

definition displaced_quasi (b : X) (δ : X → two b) : Quasi X :=
  ⟨base b, displaced at_unit_coherence b δ⟩

definition quasi_at_family (b : X) (δ : X → two b) :
    fiber i (displaced_quasi b δ) ≃ fiber (diag : two b → X → two b) δ :=
begin
  refine local_fiber (U coherence) V endQ (λ t, idp) (λ d, idp) b (displaced_quasi b δ) idp ⬝e _,
  refine displaced_fiber at_unit_coherence b δ ⬝e _,
  refine (sigma_equiv_sigma_left' (representative b))⁻¹ᵉ ⬝e _,
  refine sigma_equiv_sigma_right (displaced_translate at_unit_coherence b δ) ⬝e _,
  exact (fiber.sigma_char _ _)⁻¹ᵉ
end

definition constant_of_i_equiv (h : is_equiv (@i X)) (b : X) (δ : X → two b) (x y : X) :
    δ x = δ y :=
  let e := equiv.mk (@i X) h in
  let d := displaced_quasi b δ in
  let t := quasi_at_family b δ (fiber.mk (to_inv e d) (to_right_inv e d)) in
  (λ f : Π z, point t = δ z, (f x)⁻¹ ⬝ f y) (ap10 (point_eq t))

/- The extra summand allows one value of the family to vary independently. -/
open sum
definition one_of_i_extra_equiv (h : is_equiv (@i (extra X))) : is_trunc 1 X :=
begin
  apply iff.mpr (is_trunc_iff_is_contr_loop_succ 1 X), intro b,
  apply is_trunc_equiv_closed -2 (two_inr b),
  apply is_contr.mk (idpath (idpath (marked b))), intro l,
  let δ := (sum.rec (λ u, l) (λ x, idp) : extra X → two (marked b)),
  exact constant_of_i_equiv h (marked b) δ (marked b) (inl poly_unit.star)
end

theorem i_extra_equiv_iff (X : Type.{u}) : is_equiv (@i (extra X)) ↔ is_trunc 1 X :=
  iff.intro (@one_of_i_extra_equiv X)
    (λ h : is_trunc 1 X, @i_equiv (extra X)
      (@is_trunc_sum -1 _ X (is_trunc_of_is_contr _ _ oneContr) h))

end splitid
