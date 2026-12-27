/- The universe component of Ω ‖S^{k+2}‖_{k+2}. -/
import Top homotopy.sphere2
open eq equiv is_equiv sigma sigma.ops pi function is_trunc is_conn trunc pointed
open algebra group int
open nat (succ)

namespace splitid
namespace components

variable (k : ℕ)
definition K := ptrunc (succ (succ k)) (sphere (succ (succ k)))
definition Y := Ω (K k)
definition X := Σ A : Type₀, ∥Y k = A∥
definition b : X k := ⟨Y k, tr idp⟩

definition paths (s t : X k) : (s = t) ≃ (s.1 ≃ t.1) :=
  subtype_eq_equiv s t ⬝e eq_equiv_equiv _ _

definition merely_equal (s : X k) : ∥b k = s∥ :=
  trunc_functor -1 (λ p, subtype_eq p) s.2

definition connected : is_conn 0 (X k) :=
  is_conn_zero (tr (b k)) (λ s t, tconcat (tinverse (merely_equal k s)) (merely_equal k t))

definition connectivity_Y : is_conn k (Y k) :=
  @is_conn_loop k (K k) (@is_conn_trunc (sphere (succ (succ k))) (succ k) (succ (succ k))
    (sphere.is_conn_sphere (succ (succ k))))

definition truncation_Y : is_trunc (succ k) (Y k) :=
  @is_trunc_loop (K k) (succ k) (is_trunc_trunc _ _)

definition conn_Y : is_conn 0 (Y k) :=
  @is_conn_of_le (Y k) 0 k (trunc_index.zero_le_of_nat k) (connectivity_Y k)

definition member_trunc (s : X k) : is_trunc (succ k) s.1 :=
begin
  induction merely_equal k s with p,
  induction p,
  exact truncation_Y k
end

definition truncated : is_trunc (succ (succ k)) (X k) :=
  @is_trunc_succ_intro (X k) (succ k) (λ s t,
    is_trunc_equiv_closed_rev (succ k) (paths k s t)
      (@is_trunc_equiv (succ k) s.1 t.1 (member_trunc k s) (member_trunc k t)))

/- At every degree, looping the equivalence between self-equivalences
   and paths identifies loops in the component with sections. -/
definition field (s : X k) (n : ℕ) :=
  pointed.MK (Π x : s.1, Ω[succ n] (pointed.Mk x)) (λ x, idp)

definition begin_section (s : X k) :
    Ω[2] (pointed.Mk s) ≃* field k s 0 :=
  pequiv_of_equiv (eq_equiv_fn_eq (paths k s s) idp idp ⬝e
    equiv.mk _ (is_equiv_ap_to_fun erfl erfl) ⬝e pi.eq_equiv_homotopy id id) idp

definition next_section (s : X k) (n : ℕ) :
    Ω (field k s n) ≃* field k s (succ n) :=
  pequiv_of_equiv (pi.eq_equiv_homotopy (Point (field k s n)) (Point (field k s n))) idp

definition sections (s : X k) : Π n : ℕ,
    Ω[succ (succ n)] (pointed.Mk s) ≃* field k s n
| sections 0 := begin_section k s
| sections (succ n) := loop_pequiv_loop (sections n) ⬝e* next_section k s n

definition sections_mul (s : X k) (n : ℕ) (l m : top n s) (x : s.1) :
    sections k s n (l ⬝ m) x = sections k s n l x ⬝ sections k s n m x :=
begin
  induction n with n h,
  { exact ap (λ p, ap10 p x)
      (ap02 to_fun (ap_con (paths k s s) l m) ⬝ ap_con to_fun _ _) ⬝ ap10_con _ _ x },
  { let f := sections k s n,
    exact ap (λ p, apd10 p x) (loop_pequiv_loop_con f l m)
      ⬝ apd10_con (loop_pequiv_loop f l) (loop_pequiv_loop f m) x }
end

/- A section of a family of sets on a connected type is determined at
   the base point. Pointwise equivalences extend every prescribed value. -/
definition evaluation (A : Type*) (conn : is_conn 0 A)
    (P : A → Type) (sets : Π x, is_set (P x))
    (move : Π x, P (Point A) ≃ P x) : (Π x, P x) ≃ P (Point A) :=
begin
  fapply equiv.MK,
  { exact λ f, f (Point A) },
  { exact λ a x, move x (to_inv (move (Point A)) a) },
  { exact to_right_inv (move (Point A)) },
  { intro f, apply eq_of_homotopy,
    exact @is_conn.elim -1 A conn
      (λ x, move x (to_inv (move (Point A)) (f (Point A))) = f x)
      (λ x, @is_trunc_eq _ -1 (sets x) _ _) (to_right_inv (move (Point A)) (f (Point A))) }
end

/- Left translation supplies the equivalences even in degree two. -/
definition move_unit (x : Y k) : Y k ≃* pointed.Mk x :=
  pequiv_of_equiv (equiv.mk _ (is_equiv_concat_left x (Point (K k)))) idp

definition unit_map : field k (b k) k ≃ Ω[succ k] (Y k) :=
  evaluation (Y k) (conn_Y k) (λ x, Ω[succ k] (pointed.Mk x))
    (λ x, @is_set_loopn (succ k) (pointed.Mk x) (member_trunc k (b k)))
    (λ x, equiv_of_pequiv (loopn_pequiv_loopn (succ k) (move_unit k x)))

definition eval_at_unit : top k (b k) ≃ Ω[succ k] (Y k) :=
  equiv_of_pequiv (sections k (b k) k) ⬝e unit_map k

definition eval_mul (l m : top k (b k)) :
    eval_at_unit k (l ⬝ m) = eval_at_unit k l ⬝ eval_at_unit k m :=
  sections_mul k (b k) k l m (Point (Y k))

/- Move the innermost loop back into the iteration, then use the
   group isomorphism from the top homotopy group of the sphere. -/
definition degree : Ω[succ k] (Y k) ≃ ℤ :=
  (equiv_of_pequiv (loopn_succ_in (succ k) (K k)))⁻¹ᵉ ⬝e
  (equiv_of_pequiv (homotopy_group_pequiv_loop_ptrunc (succ (succ k)) (sphere (succ (succ k)))))⁻¹ᵉ
    ⬝e equiv_of_isomorphism (sphere.πnSn (succ (succ k)))

definition top_loops : top k (b k) ≃ ℤ := eval_at_unit k ⬝e degree k

definition shift_add (l m : Ω[succ k] (Y k)) :
    (loopn_succ_in (succ k) (K k))⁻¹ᵉ* (l ⬝ m) =
    (loopn_succ_in (succ k) (K k))⁻¹ᵉ* l ⬝ (loopn_succ_in (succ k) (K k))⁻¹ᵉ* m :=
  equiv.inv_preserve_binary (loopn_succ_in (succ k) (K k)) concat concat
    (λ p q, loopn_succ_in_con p q) l m

definition degree_add (l m : Ω[succ k] (Y k)) :
    degree k (l ⬝ m) = degree k l +[ℤ] degree k m :=
  let n := succ (succ k) in
  let f := sphere.πnSn n in
  let g := (homotopy_group_pequiv_loop_ptrunc n (sphere n))⁻¹ᵉ* in
  let h := (loopn_succ_in (succ k) (K k))⁻¹ᵉ* in
  ap (equiv_of_isomorphism f)
    (ap g (shift_add k l m) ⬝ @homotopy_group_pequiv_loop_ptrunc_inv_con
      (succ k) (sphere n) (h l) (h m))
    ⬝ @to_respect_mul_add (πg[n] (sphere n)) gℤ f (g (h l)) (g (h m))

definition top_mul (l m : top k (b k)) :
    top_loops k (l ⬝ m) = top_loops k l +[ℤ] top_loops k m :=
  ap (degree k) (eval_mul k l m) ⬝ degree_add k (eval_at_unit k l) (eval_at_unit k m)

definition eval_inv (l : top k (b k)) :
    eval_at_unit k l⁻¹ = (eval_at_unit k l)⁻¹ :=
  eq.cancel_right (eval_at_unit k l)
    ((eval_mul k l⁻¹ l)⁻¹ ⬝ ap (eval_at_unit k) (con.left_inv l)
      ⬝ ap (unit_map k) (respect_pt (sections k (b k) k)) ⬝ (con.left_inv (eval_at_unit k l))⁻¹)

definition based {A B : Type} (e : A ≃ B) (x : A) :
    pointed.Mk x →* pointed.Mk (e x) :=
  pmap.mk e idp

/- Changing the represented type by an equivalence acts on sections
   by the iterated loop map of that equivalence. -/
definition action {s t : X k} (p : s = t) (l : top k s) (x : s.1) :
    sections k t k (transport (top k) p l) (paths k s t p x) =
    apn (succ k) (based (paths k s t p) x) (sections k s k l x) :=
begin
  induction p,
  exact (@apn_pid (pointed.Mk x) (succ k) (sections k s k l x))⁻¹
end

definition realize (s t : X k) (e : s.1 ≃ t.1) :
    Σ p : s = t, Π (l : top k s) (x : s.1),
      sections k t k (transport (top k) p l) (e x) =
      apn (succ k) (based e x) (sections k s k l x) :=
  is_equiv_rect (paths k s t)
    (λ f : s.1 ≃ t.1, Σ p : s = t, Π (l : top k s) (x : s.1),
        sections k t k (transport (top k) p l) (f x) =
        apn (succ k) (based f x) (sections k s k l x))
    (λ p, ⟨p, action k p⟩) e

/- Looping inversion gives inversion at the next degree. -/
definition invert (A : Type*) :
    apn (succ k) (pinverse A) ~* pinverse (Ω[k] (Ω A)) :=
begin
  induction k with n h,
  { exact ap1_pinverse },
  { exact ap1_phomotopy h ⬝* ap1_pinverse }
end

definition involution : (b k).1 ≃ (b k).1 :=
  eq_equiv_eq_symm (Point (K k)) (Point (K k))

definition reflection :
    Σ p : b k = b k, Π l : top k (b k), transport (top k) p l = l⁻¹ :=
begin
  induction realize k (b k) (b k) (involution k) with p hp,
  refine ⟨p, _⟩, intro l,
  apply inj (eval_at_unit k),
  have q : eval_at_unit k (transport (top k) p l) =
          apn (succ k) (pinverse (K k)) (eval_at_unit k l),
    from hp l (Point (Y k)),
  exact q ⬝ invert k (K k) (eval_at_unit k l) ⬝ (eval_inv k l)⁻¹
end

end components
end splitid
