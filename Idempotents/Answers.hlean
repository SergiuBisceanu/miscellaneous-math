import Truncation homotopy.sphere2
open function is_trunc
namespace splitid

/- Both questions fail on the same type. -/
namespace answers
open pointed

definition Y := extra (carrier (sphere 3))

theorem problem10_2 : ¬is_embedding (@i Y) :=
  λ h, sphere.not_is_trunc_sphere 2 (iff.mp (quasi_embedding_iff (carrier (sphere 3))) h)

theorem problem10_3 : ¬is_embedding (piQ ∘ (@i Y)) :=
  λ h, problem10_2 (@i_embedding Y (iff.mp (pre_embedding_iff Y) h))

end answers
end splitid
