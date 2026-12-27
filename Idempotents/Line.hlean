/- A line with no nonzero section has a reversing loop under double negation. -/
import Odd
open eq equiv is_equiv sigma sigma.ops pi function is_trunc is_conn trunc int algebra sum

namespace splitid
namespace line

definition int_unit (a b : ℤ) (p : a*b = 1) : (a = 1) ⊎ (a = -(1 : ℤ)) :=
begin
  have h : nat_abs a = 1, from nat.eq_one_of_mul_eq_one_right
    ((nat_abs_mul a b)⁻¹ ⬝ ap nat_abs p ⬝ nat_abs_one),
  cases a with n n,
  { exact inl (ap int.of_nat h) },
  { exact inr (ap int.neg_succ_of_nat (ap nat.pred h)) }
end

section
variables (f : ℤ ≃ ℤ) (h : Π i j, f (i + j) = f i + f j)
include h

definition at_zero : f 0 = 0 :=
  @add_right_cancel ℤ _ _ (f 0) _ ((h 0 0)⁻¹ ⬝ (zero_add _)⁻¹)

definition at_neg (z : ℤ) : f (-z) = -(f z) :=
  (neg_eq_of_add_eq_zero ((h z (-z))⁻¹ ⬝ ap f (add.right_inv z) ⬝ at_zero f h))⁻¹

definition at_nat (n : ℕ) : f (int.of_nat n) = int.of_nat n * f 1 :=
begin
  induction n with n ih,
  { exact at_zero f h ⬝ (zero_mul _)⁻¹ },
  { rewrite [int.of_nat_succ, h, ih, right_distrib, one_mul] }
end

definition linear (z : ℤ) : f z = z * f 1 :=
begin
  apply int.by_cases_of_nat z,
  { exact at_nat f h },
  { intro n, exact at_neg f h n ⬝ ap (λ u : ℤ, -u) (at_nat f h n) ⬝ neg_mul_eq_neg_mul _ _ }
end

definition sign : (Π z, f z = z) ⊎ (Π z, f z = -z) :=
begin
  let a := to_inv f 1,
  have r : f 1 * a = 1, from int.mul_comm _ _ ⬝ (linear f h a)⁻¹ ⬝ to_right_inv f 1,
  induction int_unit (f 1) a r with p p,
  { exact inl (λ z, linear f h z ⬝ ap (λ u, z * u) p ⬝ int.mul_one z) },
  { apply inr, intro z, rewrite [linear f h z, p, mul_neg_one_eq_neg] }
end
end

/- A fixed element of the fibre over b extends uniquely along each path. -/
section
variables {X : Type} (P : X → Type) (b : X) (conn : is_conn 0 X)
    (sets : is_set (P b)) (a : P b)

definition Value (x : X) := Σ z : P x, Π p : b = x, transport P p a = z
include conn sets

definition unique_value (x : X) : is_prop (Value P b a x) :=
begin
  induction merely_of_minus_one_conn (@is_conn_eq -1 X b x conn) with p,
  induction p, apply is_prop.mk, intro u v,
  apply sigma_eq ((u.2 idp)⁻¹ ⬝ v.2 idp),
  apply is_prop.elimo
end

definition extend (h : Π p : b = b, transport P p a = a) :
    Σ s : Π x, P x, s b = a :=
begin
  have independent : Π (x : X) (p q : b = x), transport P p a = transport P q a,
    begin intro x p q, revert p, induction q, exact h end,
  have choice : Π x, Value P b a x,
  begin
    intro x,
    exact @trunc.elim -1 _ _ (unique_value P b conn sets a x)
      (λ p : b = x, ⟨transport P p a, λ q, independent x q p⟩)
      (merely_of_minus_one_conn (@is_conn_eq -1 X b x conn))
  end,
  exact ⟨λ x, (choice x).1, ((choice b).2 idp)⁻¹⟩
end
end

section
open odd
variables {X : Type} {P : X → Type} (t : Π x, P x)
definition transport_mul {x y : X} (p : x = y) (l m : L t x) :
    transport (L t) p (l ⬝ m) = transport (L t) p l ⬝ transport (L t) p m :=
  by induction p; reflexivity

variables (b : X) (conn : is_conn 0 X) (e : L t b ≃ ℤ) (mul : Π l m, e (l ⬝ m) = e l + e m)
include mul

definition unit_zero : e idp = 0 :=
  @add_right_cancel ℤ _ _ (e idp) _ ((mul idp idp)⁻¹ ⬝ (zero_add _)⁻¹)

definition inv_neg (l : L t b) : e l⁻¹ = -(e l) :=
  (neg_eq_of_add_eq_zero
    ((mul l l⁻¹)⁻¹ ⬝ ap e (con.right_inv l) ⬝ unit_zero t b e mul))⁻¹

definition dichotomy (p : b = b) :
    (Π l : L t b, transport (L t) p l = l) ⊎
    (Π l : L t b, transport (L t) p l = l⁻¹) :=
begin
  let d := equiv.equiv_ap (L t) p,
  let f := e⁻¹ᵉ ⬝e d ⬝e e,
  have h : Π i j, f (i + j) = f i + f j,
    from λ i j, ap e (ap d (equiv.inv_preserve_binary e concat (λ i j, i+j) mul i j)
      ⬝ transport_mul t p _ _) ⬝ mul _ _,
  have c : Π l : L t b, e (transport (L t) p l) = f (e l),
    from λ l, ap e (ap d (to_left_inv e l)⁻¹),
  induction sign f h with r r,
  { exact inl (λ l, inj e (c l ⬝ r (e l))) },
  { exact inr (λ l, inj e (c l ⬝ r (e l) ⬝ (inv_neg t b e mul l)⁻¹)) }
end

include conn
definition reversal (ctr : is_contr (Π x, L t x)) :
    ¬¬ (Σ p : b = b, Π l : L t b, transport (L t) p l = l⁻¹) :=
begin
  intro h,
  have fixed : Π p : b = b, transport (L t) p (to_inv e 1) = to_inv e 1,
  begin
    intro p, induction dichotomy t b e mul p with r r,
    { exact r _ },
    { exact absurd ⟨p,r⟩ h }
  end,
  let s := extend (L t) b conn (is_trunc_equiv_closed_rev 0 e _) (to_inv e 1) fixed,
  let q := @eq_of_is_contr _ ctr (λ x, idp) s.1,
  exact int.zero_ne_one ((unit_zero t b e mul)⁻¹ ⬝ ap e (apd10 q b ⬝ s.2)
    ⬝ to_right_inv e 1)
end
end

end line
end splitid
