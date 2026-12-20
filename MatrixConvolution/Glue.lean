import MatrixConvolution.Boundary

namespace MatrixConvolution
variable {X Y O H V : Type} {m n p : ℕ}

namespace Axis
def associative (a : Axis X O) := ∀ {x y z}, a.t x = a.s y → a.t y = a.s z →
    a.mul (a.mul x y) z = a.mul x (a.mul y z)

variable {a : Axis X O} {x : Line m X} {y : Line n X}

theorem splitPath : a.Path (Fin.append (m := m+1) (n := n+1) x y : Line (m+1+n) X) ↔
    a.Path x ∧ a.Path y ∧ a.t (x (Fin.last m)) = a.s (y 0) := by
  have E : ((Fin.last m).castAdd n).succ = Fin.natAdd (m+1) (0 : Fin (n+1)) := by
    apply Fin.ext
    simp
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · have h' := h (i.castSucc.castAdd n)
      rw [Fin.castSucc_castAdd, show (i.castSucc.castAdd n).succ = i.succ.castAdd (n+1) by rfl,
        Fin.append_left, Fin.append_left] at h'
      exact h'
    · simpa only [Fin.castSucc_natAdd, Fin.succ_natAdd, Fin.append_right]
        using h (Fin.natAdd (m+1) i)
    · simpa only [Fin.castSucc_castAdd, E, Fin.append_left, Fin.append_right]
        using h ((Fin.last m).castAdd n)
  · rintro ⟨hx,hy,h⟩ i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.castSucc_castAdd, Fin.append_left]
      cases i using Fin.lastCases with
      | last => rw [E, Fin.append_right]; exact h
      | cast i =>
        rw [show (i.castSucc.castAdd n).succ = i.succ.castAdd (n+1) by rfl, Fin.append_left]
        exact hx i
    | right i =>
      rw [Fin.castSucc_natAdd, Fin.succ_natAdd, Fin.append_right, Fin.append_right]
      exact hy i

theorem product_join (ha : a.associative) (hy : a.Path y)
    (e : a.t (x (Fin.last m)) = a.s (y 0)) (hx : a.Path x) :
    a.scan (Fin.append (m := m+1) (n := n+1) x y : Line (m+1+n) X) (Fin.last _) =
      a.mul (a.scan x (Fin.last m)) (a.scan y (Fin.last n)) := by
  have leftPart : ∀ i, a.scan (Fin.append (m := m+1) (n := n+1) x y : Line (m+1+n) X)
      (Fin.castAdd (n+1) i) = a.scan x i := by
    intro i
    induction i using Fin.induction with
    | zero =>
      have e0 : Fin.castAdd (n+1) (0 : Fin (m+1)) = 0 := rfl
      rw [e0, scan_zero, scan_zero]
      exact Fin.append_left x y 0
    | succ i ih =>
      rw [show i.succ.castAdd (n+1) = (i.castSucc.castAdd n).succ by rfl, scan_succ,
        Fin.castSucc_castAdd, ih, show (i.castSucc.castAdd n).succ = i.succ.castAdd (n+1) by rfl,
        Fin.append_left, scan_succ]
  suffices hh : ∀ j, a.scan (Fin.append (m := m+1) (n := n+1) x y : Line (m+1+n) X) (Fin.natAdd (m+1) j) =
        a.mul (a.scan x (Fin.last m)) (a.scan y j) by
    simpa only [Fin.natAdd_last] using hh (Fin.last n)
  intro j
  induction j using Fin.induction with
  | zero =>
    have E : ((Fin.last m).castAdd n).succ = Fin.natAdd (m+1) (0 : Fin (n+1)) := by
      apply Fin.ext
      simp
    rw [← E, scan_succ, Fin.castSucc_castAdd, leftPart, E, Fin.append_right, scan_zero]
  | succ i ih =>
    rw [← Fin.succ_natAdd, scan_succ, Fin.castSucc_natAdd, ih, Fin.succ_natAdd, Fin.append_right,
        scan_succ]
    exact ha ((tail hx _).trans (e.trans (by simpa using (fan hy i.castSucc).symm)))
      ((tail hy _).trans (hy i))
end Axis

theorem map_join (f : X → Y) (x : Fin m → X) (y : Fin n → X) :
    f ∘ Fin.append x y = Fin.append (f ∘ x) (f ∘ y) := by
  funext i
  cases i using Fin.addCases <;> simp

namespace Plane
variable (D : Plane X H V O)
def flip : Plane X V H O where
  h := D.v
  v := D.h
  hor := D.ver
  ver := D.hor
  top := D.lft
  bot := D.rgt
  lft := D.top
  rgt := D.bot
  common x := (D.common x).symm
  interchange a b c d := (D.interchange c d a b).symm

def transpose (x : D.Rect m n) : D.flip.Rect n m :=
  ⟨fun i j => x.val j i, x.property.2, x.property.1⟩

theorem transposed (x : D.Rect m n) :
    D.flip.record (D.transpose x) = ((D.record x).1, (D.record x).2.2.2.1,
      (D.record x).2.2.2.2, (D.record x).2.1, (D.record x).2.2.1) := by
  unfold record
  rw [interchange_all x.property]
  rfl

def stitch (x : Grid m n X) (y : Grid p n X) : Grid (m+1+p) n X :=
  Fin.append (m := m+1) (n := p+1) x y
def seam (r : Summary X H V m n) (s : Summary X H V p n) := r.2.2.1 = s.2.1
def merged (r : Summary X H V m n) (s : Summary X H V p n) : Summary X H V (m+1+p) n :=
  (D.v.mul r.1 s.1, r.2.1, s.2.2.1,
    Fin.append (m := m+1) (n := p+1) r.2.2.2.1 s.2.2.2.1,
    Fin.append (m := m+1) (n := p+1) r.2.2.2.2 s.2.2.2.2)

theorem split_grid (x : Grid m n X) (y : Grid p n X) :
    D.fit (stitch x y) ↔
      D.fit x ∧ D.fit y ∧ D.v.t ∘ x (Fin.last m) = D.v.s ∘ y 0 := by
  have h (j : Fin (n+1)) :
      (fun i => stitch x y i j) =
       Fin.append (m := m+1) (n := p+1) (fun i => x i j) (fun i => y i j) := map_join (fun z : Line n X => z j) x y
  constructor
  · intro pxy
    have cols := pxy.2
    simp_rw [h, Axis.splitPath] at cols
    refine ⟨⟨fun i => ?_,fun j => (cols j).1⟩,
      ⟨fun i => ?_,fun j => (cols j).2.1⟩,funext fun j => (cols j).2.2⟩
    · simpa only [stitch, Fin.append_left] using pxy.1 (i.castAdd (p+1))
    · simpa only [stitch, Fin.append_right] using pxy.1 (i.natAdd (m+1))
  · rintro ⟨hx,hy,e⟩
    constructor
    · intro i
      change Fin ((m+1)+(p+1)) at i
      cases i using Fin.addCases with
      | left i => simpa only [stitch, Fin.append_left] using hx.1 i
      | right i => simpa only [stitch, Fin.append_right] using hy.1 i
    · intro j
      rw [h, Axis.splitPath]
      exact ⟨hx.2 j,hy.2 j,congrFun e j⟩

def stack (x : D.Rect m n) (y : D.Rect p n) (e : seam (D.record x) (D.record y)) :
    D.Rect (m+1+p) n := ⟨_,(D.split_grid x.val y.val).mpr ⟨x.property,y.property,e⟩⟩

theorem read_stack (ha : D.v.associative) (x : D.Rect m n) (y : D.Rect p n)
    (e : seam (D.record x) (D.record y)) :
    D.record (D.stack x y e) = D.merged (D.record x) (D.record y) := by
  let f := fun r : Line n X => D.h.scan r (Fin.last n)
  have he : D.v.t (f (x.val (Fin.last m))) = D.v.s (f (y.val 0)) :=
    congrFun ((D.bot.mapScan (x.property.1 _)).trans
      ((congrArg D.hor.scan e).trans (D.top.mapScan (y.property.1 _)).symm)) _
  have P {k} (z : D.Rect k n) : D.v.Path (f ∘ z.val) := by
    intro i
    have h : D.v.t ∘ z.val i.castSucc = D.v.s ∘ z.val i.succ :=
      funext fun j => z.property.2 j i
    exact congrFun ((D.bot.mapScan (z.property.1 _)).trans
      ((congrArg D.hor.scan h).trans (D.top.mapScan (z.property.1 _)).symm)) _
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simp only [record,merged,interchange_all (D.stack x y e).property,interchange_all x.property,
      interchange_all y.property]
    change D.v.scan (f ∘ stitch x.val y.val) (Fin.last (m+1+p)) = _
    rw [stitch,map_join f x.val y.val]
    exact Axis.product_join ha (P y) he (P x)
  · change D.v.s ∘ (Fin.append x.val y.val) (Fin.castAdd (p+1) 0) = _
    rw [Fin.append_left]
    rfl
  · change D.v.t ∘ (Fin.append x.val y.val) (Fin.last (m+1+p)) = _
    rw [← Fin.natAdd_last, Fin.append_right]
    rfl
  · exact map_join (fun r => D.h.s (r 0)) x.val y.val
  · exact map_join (fun r => D.h.t (r (Fin.last n))) x.val y.val

theorem split_unique (x : Grid m n X) (y : Grid p n X)
    (x' : Grid m n X) (y' : Grid p n X) (h : stitch x y = stitch x' y') : x = x' ∧ y = y' := by
  constructor
  · funext i
    simpa only [stitch, Fin.append_left] using congrFun h (i.castAdd (p+1))
  · funext i
    simpa only [stitch, Fin.append_right] using congrFun h (i.natAdd (m+1))

theorem split_exists (z : D.Rect (m+1+p) n) :
    ∃ (x : D.Rect m n) (y : D.Rect p n), seam (D.record x) (D.record y) ∧ stitch x.val y.val = z.val := by
  let x := fun i : Fin (m+1) => z.val (i.castAdd (p+1))
  let y := fun i : Fin (p+1) => z.val (i.natAdd (m+1))
  have e : stitch x y = z.val := by
    funext i
    change Fin ((m+1)+(p+1)) at i
    cases i using Fin.addCases <;> simp [stitch,x,y]
  have h := (D.split_grid x y).mp (e.symm ▸ z.property)
  exact ⟨⟨_,h.1⟩,⟨_,h.2.1⟩,h.2.2,e⟩
end Plane
end MatrixConvolution
