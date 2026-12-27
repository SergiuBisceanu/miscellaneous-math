/- Theorem B. Inversion on the top loop group suffices in every degree. -/
import AtWitness Detection Variation Components
open eq equiv is_equiv sigma sigma.ops pi function is_trunc is_conn trunc pointed
open int algebra trunc_index
open nat (succ)
namespace splitid

theorem theorem_B (k : ℕ) {X : Type} (b : X) (conn : is_conn 0 X)
    (t : is_trunc (succ (succ k)) X)
    (rev : Σ p : b = b, Π l : top k b, transport (top k) p l = l⁻¹)
    (free : Π l : top k b, l = l⁻¹ → l = idp) :
    is_trunc_fun (index k) (@i X) :=
begin
  apply vertical_detection k,
  intro p, induction p with f w, intro j,
  exact vertical_quasi_all k f w j (degree.kill k f w j conn t b rev free)
    (degree.lift k f w j conn t)
end

namespace components
variable (k : ℕ)

definition top_zero : top_loops k idp = 0 :=
  @add_right_cancel ℤ _ _ (top_loops k idp) _
    ((top_mul k idp idp)⁻¹ ⬝ (zero_add _)⁻¹)

definition no_neg {z : ℤ} (h : -z = z) : z = 0 :=
begin
  cases z with n n,
  { cases n with n, reflexivity, cases h },
  { cases h }
end

definition no_two_torsion (l : top k (b k)) (h : l = l⁻¹) : l = idp :=
begin
  apply inj (top_loops k),
  have p : top_loops k l + top_loops k l⁻¹ = 0,
    from (top_mul k l l⁻¹)⁻¹ ⬝ ap (top_loops k) (con.right_inv l) ⬝ top_zero k,
  exact no_neg (neg_eq_of_add_eq_zero p ⬝ ap (top_loops k) h⁻¹) ⬝ (top_zero k)⁻¹
end

theorem lower_bound : ¬is_trunc (succ k) (X k) :=
begin
  intro t, apply int.zero_ne_one,
  have ctr : is_contr ℤ, from is_trunc_equiv_closed -2 (top_loops k)
    (iff.mp (is_trunc_iff_is_contr_loop_succ (succ k) (X k)) t (b k)),
  exact @eq_of_is_contr ℤ ctr 0 1
end

theorem before : is_trunc_fun (index k) (@i (X k)) :=
  theorem_B k (b k) (connected k) (truncated k) (reflection k) (no_two_torsion k)

theorem after : ¬is_trunc_fun (index k) (@i (extra (X k))) :=
  λ h, lower_bound k (iff.mp (quasi_classification (index k) (X k)) h)

theorem after_upper : is_trunc_fun ((index k).+1) (@i (extra (X k))) :=
  iff.mpr (quasi_classification ((index k).+1) (X k)) (truncated k)

end components

open components
theorem all_degrees (n : ℕ₋₂) :
    Σ A : Type₁, is_conn 0 A × is_trunc (n.+2.+2) A × (¬is_trunc (n.+2.+1) A) ×
      is_trunc_fun n (@i A) × (¬is_trunc_fun n (@i (extra A))) ×
      is_trunc_fun (n.+1) (@i (extra A)) :=
begin
  let k := add_two n,
  rewrite -(sub_two_add_two n),
  exact ⟨X k, prod.mk (connected k) (prod.mk (truncated k) (prod.mk (lower_bound k)
    (prod.mk (before k) (prod.mk (after k) (after_upper k)))))⟩
end

end splitid
