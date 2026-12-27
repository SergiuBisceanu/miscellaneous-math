/- The degree of the forgetful map is k - 2. Its test group is in degree k + 2. -/
import types.trunc
open pointed nat trunc_index
namespace splitid

definition index [reducible] (k : ℕ) : ℕ₋₂ := sub_two k
definition top [reducible] (k : ℕ) {X : Type} (x : X) : Type :=
  Ω[succ (succ k)] (pointed.Mk x)

end splitid
