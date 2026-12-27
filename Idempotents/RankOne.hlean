import Degrees Line
open eq equiv is_equiv function sigma sigma.ops pi is_trunc is_conn trunc pointed fiber
open nat (succ)
open trunc_index int algebra
namespace splitid
namespace rank_one
universe variable u
variables (k : ℕ) {X : Type.{u}} (b : X) (conn : is_conn 0 X)
    (t : is_trunc (succ (succ k)) X)
    (e : top k b ≃ ℤ) (mul : Π l m, e (l ⬝ m) = e l + e m)

include mul
definition free (l : top k b) (h : l = l⁻¹) : l = idp :=
begin
  apply inj e, apply odd.double_inj,
  exact (mul l l)⁻¹ ⬝ ap e (whisker_left l h ⬝ con.right_inv l) ⬝ mul idp idp
end
omit mul

include e conn t
definition stable (x : X) (p q : top k x) (h : ¬¬ (p = q)) : p = q :=
begin
  have prop : is_prop (p = q), from @is_trunc_eq _ -1 (degree.top_set k x t) p q,
  induction merely_of_minus_one_conn (@is_conn_eq -1 X b x conn) with path,
  induction path,
  induction int.has_decidable_eq (e p) (e q) with yes no,
  { exact inj e yes },
  { exfalso, exact h (λ p, no (ap e p)) }
end

include mul
definition sufficient
    (rev : ¬¬ (Σ p : b = b, Π l : top k b, transport (top k) p l = l⁻¹)) :
    is_trunc_fun (index k) (@i X) :=
begin
  apply vertical_detection k, intro d, induction d with f w, intro j,
  refine vertical_quasi_all k f w j _ (degree.lift k f w j conn t),
  intro l x, let a := equiv_of_pequiv (degree.witness k (ap f (w x))),
  apply inj a, apply stable k b conn t e,
  exact λ no, rev (λ h, no (ap a (degree.kill k f w j conn t b h (free k b e mul) l x)))
end

/- The identity fibre detects the bound exactly for an infinite cyclic top group. -/
theorem classification :
    is_trunc_fun (index k) (@i X) ↔ is_contr (Π x : X, top k x) :=
  iff.intro (identity_test k) (λ h, sufficient k b conn t e mul
    (line.reversal (λ x : X, Point (Ω[succ k] (pointed.Mk x))) b conn e mul h))

theorem higher (h : ¬is_contr (Π x : X, top k x)) : Least (@i X) ((index k).+1) :=
  least_step (index k) (quasi_upper ((index k).+1) X t) (λ u, h (identity_test k u))

theorem lower (h : is_contr (Π x : X, top k x)) : Least (@i X) (index k) :=
begin
  have H : is_trunc_fun (index k) (@i X), from iff.mpr (classification k b conn t e mul) h,
  cases k with n,
  { exact least_bottom H },
  { apply least_step (index n) H, intro low,
    exact line.reversal (λ x : X, Point (Ω[succ (succ n)] (pointed.Mk x))) b conn e mul h
      (λ rev, odd.odd_section n b conn e mul rev (identity_test n low)) }
end

theorem after : Least (@i (extra X)) ((index k).+1) :=
begin
  apply least_step (index k) (iff.mpr (quasi_classification ((index k).+1) X) t),
  intro low, apply int.zero_ne_one,
  let ht := iff.mp (quasi_classification (index k) X) low,
  have ctr : is_contr ℤ, from is_trunc_equiv_closed -2 e
    (iff.mp (is_trunc_iff_is_contr_loop_succ (succ k) X) ht b),
  exact @eq_of_is_contr ℤ ctr 0 1
end

theorem reversing
    (rev : Σ p : b = b, Π l : top k b, transport (top k) p l = l⁻¹) :
    Least (@i X) (index k) :=
  lower k b conn t e mul (identity_test k (theorem_B k b conn t rev (free k b e mul)))

end rank_one
end splitid
