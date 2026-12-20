import MatrixConvolution.Rows

/-! The table of coefficients of a block in §3. -/
noncomputable section
namespace MatrixConvolution.Plane
open Classical
variable {X H V O K : Type} {D : Plane X H V O} {m n : ℕ}
variable [Fintype X] [Field K]

/-- A minimum is attained by the canonical coefficient table. Every
exterior that depends on the record acts by pairing with this table. -/
def table (D : Plane X H V O) (f : D.Rect m n → K) : D.Profiles m n → K :=
  total (Set.rangeFactorization D.record) f

theorem sufficient (f : D.Rect m n → K) (exterior : D.Profiles m n → K) :
    ∑ i, D.table f i * exterior i =
      ∑ x, f x * exterior (Set.rangeFactorization D.record x) :=
  regroup _ f exterior

theorem algorithm {p : ℕ} (f : D.Rect m n → K) (g : D.Rect p n → K)
    (test : Summary X H V (m+1+p) n → K) :
    (∑ i : D.Profiles m n, D.table f i * ∑ j : D.Profiles p n, D.table g j *
        (if seam i.val j.val then test (D.merged i.val j.val) else 0)) =
    ∑ x, ∑ y, f x * g y *
       (if seam (D.record x) (D.record y) then test (D.merged (D.record x) (D.record y)) else 0) :=
  join (Set.rangeFactorization D.record) (Set.rangeFactorization D.record) f g
    (fun i j => if seam i.val j.val then test (D.merged i.val j.val) else 0)

end MatrixConvolution.Plane
