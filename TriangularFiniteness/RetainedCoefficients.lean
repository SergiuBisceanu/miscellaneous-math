import TriangularFiniteness.RetainedTurns

/-! Principal layers in §9, over a truncated valuation ring.
    Lift one leading matrix without imposing any surjectivity on the
    group. Its reduction is independent of every choice of coefficient. -/
namespace TriangularFiniteness.Reduction
noncomputable section
open scoped Classical
open Local ProductAction ProductAction.MatrixTools

variable {R S : Type} [CommRing R] [CommRing S]

def reduceSL (f : R →+* S) : SL R →* SL S where
  toFun g := ⟨Linear.mapMat f g.val,by
    simpa [Linear.mapMat,Mat.det] using congrArg f g.det⟩
  map_one' := SL.inj (by change Linear.mapMat f idm = idm; simp [Linear.mapMat,idm])
  map_mul' g h := SL.inj (by
    change Linear.mapMat f (g.val.mul h.val) =
      (Linear.mapMat f g.val).mul (Linear.mapMat f h.val)
    simp [Linear.mapMat,Mat.mul])

theorem reduceSL_neg (f : R →+* S) : reduceSL f (Adjoint.negId R) = Adjoint.negId S := by
  apply SL.inj
  change Linear.mapMat f (Adjoint.negId R).val = (Adjoint.negId S).val
  simp [Linear.mapMat,Adjoint.negId,SL.val]

/-- The properties of a uniformizer in a quotient of length e.
    The DVR construction below supplies each one. -/
structure Parameter (R K : Type) [CommRing R] [Field K] where
  e : ℕ
  positive : 0 < e
  π : R
  res : R →+* K
  vanish : π^e = 0
  ker : ∀ x, res x = 0 ↔ π ∣ x
  cancel : ∀ n, n < e → ∀ x, π^n * x = 0 → res x = 0

def near (d : R) (A : Mat R) : Mat R :=
  ⟨1 + d*A.a,d*A.b,d*A.c,1 + d*A.d⟩

namespace Parameter

variable {K : Type} [Field K] (P : Parameter R K)

def principal (n : ℕ) : Subgroup (SL R) :=
  (reduceSL (Ideal.Quotient.mk (Ideal.span {P.π^n}))).ker

instance normal (n : ℕ) : (P.principal n).Normal := MonoidHom.normal_ker _

theorem mem_reduce (f : R →+* S) (x : SL R) :
    reduceSL f x = 1 ↔ f (x.val.a-1) = 0 ∧ f x.val.b = 0 ∧ f x.val.c = 0 ∧
      f (x.val.d-1) = 0 := by
  rw [← SL.inj.eq_iff]
  change Linear.mapMat f x.val = idm ↔ _
  simp [Linear.mapMat,idm,sub_eq_zero]

theorem mem (n : ℕ) (x : SL R) : x ∈ P.principal n ↔
    P.π^n ∣ x.val.a-1 ∧ P.π^n ∣ x.val.b ∧ P.π^n ∣ x.val.c ∧ P.π^n ∣ x.val.d-1 := by
  rw [principal,MonoidHom.mem_ker,mem_reduce]
  simp only [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

theorem residue (x : SL R) : x ∈ P.principal 1 ↔ reduceSL P.res x = 1 := by
  simp only [P.mem,mem_reduce,P.ker,pow_one]

theorem last (x : SL R) (hx : x ∈ P.principal P.e) : x = 1 := by
  rw [P.mem] at hx
  simp only [P.vanish,zero_dvd_iff,sub_eq_zero] at hx
  apply SL.inj
  change x.val = idm
  generalize x.val = A at *
  cases A
  simp_all [idm]

theorem near_iff (n : ℕ) (x : SL R) :
    x ∈ P.principal n ↔ ∃ A : Mat R, x.val = near (P.π^n) A := by
  rw [P.mem]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩
    refine ⟨⟨a,b,c,d⟩,?_⟩
    generalize x.val = X at *
    cases X
    simp only [near,Mat.mk.injEq]
    exact ⟨(sub_eq_iff_eq_add'.mp ha),hb,hc,(sub_eq_iff_eq_add'.mp hd)⟩
  rintro ⟨A,hA⟩
  simp [hA,near]

def raw (n : ℕ) (x : SL R) : Mat R :=
  if h : x ∈ P.principal n then ((P.near_iff n x).mp h).choose else idm

theorem raw_spec {n : ℕ} {x : SL R} (h : x ∈ P.principal n) :
    x.val = near (P.π^n) (P.raw n x) := by
  rw [raw,dif_pos h]
  exact ((P.near_iff n x).mp h).choose_spec

def leading (n : ℕ) (x : SL R) : Mat K := Linear.mapMat P.res (P.raw n x)

theorem leading_eq {n : ℕ} (hn : n < P.e) {x : SL R} (A : Mat R)
    (hx : x.val = near (P.π^n) A) :
    P.leading n x = Linear.mapMat P.res A := by
  have he := (P.raw_spec ((P.near_iff n x).mpr ⟨A,hx⟩)).symm.trans hx
  have eq (a b) (h : P.π^n * a = P.π^n * b) : P.res a = P.res b := by
    rw [← sub_eq_zero,← map_sub]
    exact P.cancel n hn _ (by rw [mul_sub,h,sub_self])
  simp only [near,Mat.mk.injEq,add_right_inj] at he
  unfold leading Linear.mapMat
  rw [Mat.mk.injEq]
  exact ⟨eq _ _ he.1,eq _ _ he.2.1,eq _ _ he.2.2.1,eq _ _ he.2.2.2⟩

theorem res_pow {n : ℕ} (h : 0 < n) : P.res (P.π^n) = 0 := by
  rw [map_pow,(P.ker _).mpr dvd_rfl,zero_pow h.ne']

theorem trace {n : ℕ} (hpos : 0 < n) (hn : n < P.e)
    {x : SL R} (hx : x ∈ P.principal n) : tr (P.leading n x) = 0 := by
  let A := P.raw n x
  have he : (near (P.π^n) A).det = 1 := (P.raw_spec hx) ▸ x.det
  have hh : P.π^n * (A.a+A.d + P.π^n*A.det) = 0 := by
    simp only [Mat.det,near] at he ⊢
    linear_combination he
  have ht := P.cancel n hn _ hh
  rw [map_add,map_add,map_mul,P.res_pow hpos,zero_mul,add_zero] at ht
  exact ht

def coeff (n : ℕ) (x : SL R) := Adjoint.entries (P.leading n x)

theorem traceless_coeff {n : ℕ} (hpos : 0 < n) (hn : n < P.e)
    {x : SL R} (hx : x ∈ P.principal n) : traceless (P.coeff n x) = P.leading n x := by
  have hh := P.trace hpos hn hx
  unfold coeff
  generalize P.leading n x = A at *
  obtain ⟨a,b,c,d⟩ := A
  change a + d = 0 at hh
  change Mat.mk a b c (-a) = Mat.mk a b c d
  rw [neg_eq_of_add_eq_zero_right hh]

theorem deeper {n : ℕ} (hpos : 0 < n) (hn : n < P.e)
    {x : SL R} (hx : x ∈ P.principal n) (h : P.coeff n x = 0) :
    x ∈ P.principal (n+1) := by
  have he : P.leading n x = traceless 0 := by rw [← P.traceless_coeff hpos hn hx,h]
  simp only [leading,Linear.mapMat,traceless,Prod.fst_zero,Prod.snd_zero,neg_zero,
    Mat.mk.injEq,P.ker] at he
  rw [P.mem,P.raw_spec hx,pow_succ]
  simp only [near,add_sub_cancel_left]
  exact ⟨mul_dvd_mul_left _ he.1,mul_dvd_mul_left _ he.2.1,
    mul_dvd_mul_left _ he.2.2.1,mul_dvd_mul_left _ he.2.2.2⟩

private def combine (t : R) (A B : Mat R) : Mat R :=
  ⟨A.a + B.a + t * (A.mul B).a,A.b + B.b + t * (A.mul B).b,
    A.c + B.c + t * (A.mul B).c,A.d + B.d + t * (A.mul B).d⟩

private theorem near_mul (t : R) (A B : Mat R) :
    (near t A).mul (near t B) = near t (combine t A B) := by
  simp only [near,combine,Mat.mul,Mat.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem coeff_mul {n : ℕ} (hpos : 0 < n) (hn : n < P.e)
    {x y : SL R} (hx : x ∈ P.principal n) (hy : y ∈ P.principal n) :
    P.coeff n (x*y) = P.coeff n x + P.coeff n y := by
  have h : (x*y).val = near (P.π^n) (combine (P.π^n) (P.raw n x) (P.raw n y)) := by
    change x.val.mul y.val = _
    rw [P.raw_spec hx,P.raw_spec hy,near_mul]
  unfold coeff
  rw [P.leading_eq hn _ h]
  simp [leading,Linear.mapMat,combine,P.res_pow hpos,Adjoint.entries]

private theorem near_conj (g : SL R) (t : R) (A : Mat R) :
    (g.val.mul (near t A)).mul g.val.adj = near t ((g.val.mul A).mul g.val.adj) := by
  have hd := g.det
  generalize g.val = M at *
  simp only [near,Mat.mul,Mat.adj,Mat.det,Mat.mk.injEq] at *
  exact ⟨by linear_combination hd,by ring,by ring,by linear_combination hd⟩

theorem coeff_conj {n : ℕ} (hpos : 0 < n) (hn : n < P.e) (g : SL R)
    {x : SL R} (hx : x ∈ P.principal n) :
    P.coeff n (g*x*g⁻¹) = Adjoint.act (reduceSL P.res g) (P.coeff n x) := by
  have hh : (g*x*g⁻¹).val = near (P.π^n) ((g.val.mul (P.raw n x)).mul g.val.adj) := by
    change (g.val.mul x.val).mul g.val.adj = _
    rw [P.raw_spec hx,near_conj]
  change Adjoint.entries (P.leading n (g*x*g⁻¹)) = Adjoint.entries
    (Adjoint.conj _ (traceless (P.coeff n x)))
  rw [P.leading_eq hn _ hh,P.traceless_coeff hpos hn hx]
  simp only [Adjoint.conj,reduceSL,SL.val,MonoidHom.coe_mk,OneHom.coe_mk,leading,
    Linear.mapMat,Mat.mul,Mat.adj,map_add,map_mul,map_neg]

end Parameter
end
end TriangularFiniteness.Reduction
