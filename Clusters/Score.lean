import Clusters.Witness

/-!
The inputs are certificates for individual rows. The ranking uses only these
rows and their arithmetic tests. It does not consult any seven-point witness.
-/
namespace Clusters

structure Recipe where
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ
  turn : Bool
  x : ℕ
  y : ℕ
  d : ℕ
  a : ℕ
  f : ℕ
  g : ℕ

structure PairRow where
  l : Recipe
  r : Recipe
  reflect : Bool
  sumLen : ℕ

def primitivePair (p q : ℕ) : Bool :=
  decide (0 < q) && decide (q < p) && decide (p ≤ 6000) &&
    (p % 2 != q % 2) && (Nat.gcd p q == 1)

/-- The two pairs are tested before applying the optional change of variables.
The identity for y is written without a natural-number subtraction. -/
def checkRecipe (t : Recipe) : Bool :=
  let r := if t.turn then t.r + t.s else t.r
  let s := if t.turn then t.r - t.s else t.s
  let h := t.p * r - t.q * s
  let k := t.q * r + t.p * s
  let A := max h k
  let B := min h k
  let u := t.p * r + t.q * s
  let v := Nat.dist (t.q * r) (t.p * s)
  primitivePair t.p t.q && primitivePair t.r t.s &&
    (decide (t.p < t.r) || ((t.p == t.r) && decide (t.q < t.s))) &&
    decide (B < A) && decide (v < u) &&
    decide (0 < t.x) && decide (0 < t.y) && decide (0 < t.d) &&
    (Nat.gcd t.x (Nat.gcd t.y t.d) == 1) &&
    (t.x * A^2 == u * v * t.d) &&
    (t.y^2 * A^4 + (u * v * t.d)^2 == (A * B * t.d)^2) &&
    (t.a * A == B * t.d) && (t.f * A == (u + v) * t.d) && (t.g * A == (u - v) * t.d) &&
    (t.a^2 == t.x^2 + t.y^2) && (t.f^2 == (t.x + t.d)^2 + t.y^2) &&
    (t.g^2 == (Nat.dist t.x t.d)^2 + t.y^2)

def sievePrimes : List ℕ := [101, 103, 107, 109, 113, 127, 131, 137, 139, 149]

/-- Euler's criterion for an odd prime, allowing the zero residue. -/
def passesPrime (n p : ℕ) : Bool :=
  let r := n % p
  (r == 0) || (r ^ ((p - 1) / 2) % p == 1)

/-- Reduce the squared distance before testing numerator times denominator. -/
def passesSieve (num den : ℕ) : Bool :=
  let g := Nat.gcd num den
  let t := (num / g) * (den / g)
  sievePrimes.all (passesPrime t)

/-- Reflection in the imaginary axis interchanges the distances to ±1. -/
def PairRow.center (row : PairRow) : Shape :=
  let f := if row.reflect then row.r.g else row.r.f
  let g := if row.reflect then row.r.f else row.r.g
  normalizeShape (2 * row.sumLen) (row.l.f * f) (row.l.g * g)

/-- Reflection leaves each sorted outer triple unchanged. -/
def PairRow.arms (row : PairRow) : List Shape :=
  [normalizeShape row.r.f (2 * row.r.d) row.r.g,
   normalizeShape row.l.f (2 * row.l.d) row.l.g,
   normalizeShape row.r.f (2 * row.r.a) row.r.g,
   normalizeShape row.l.f (2 * row.l.a) row.l.g]

def checkRow (row : PairRow) : Bool :=
  let l := row.l
  let r := row.r
  let x := l.x * r.d
  let y := l.y * r.d
  let u := r.x * l.d
  let v := r.y * l.d
  let sx := if row.reflect then Nat.dist x u else x + u
  let dx := if row.reflect then x + u else Nat.dist x u
  let t := row.center
  checkRecipe l && checkRecipe r &&
    (row.reflect || (l.x * r.y != r.x * l.y)) && (l.a * r.d != r.a * l.d) &&
    (row.sumLen^2 == sx^2 + (y + v)^2) &&
    passesSieve (dx^2 + (Nat.dist y v)^2) ((l.d * r.d)^2) &&
    decide (t.2.2 < t.1 + t.2.1)

def checkRows (rows : List PairRow) : Bool := rows.all checkRow

theorem checkRows_iff {rows : List PairRow} :
    checkRows rows = true ↔ ∀ row ∈ rows, checkRow row = true :=
  List.all_eq_true

/-- Compare diameter first, then the middle and shortest sides. -/
def shapeBefore (x y : Shape) : Bool :=
  if x.2.2 == y.2.2 then
    if x.2.1 == y.2.1 then decide (x.1 < y.1) else decide (x.2.1 < y.2.1)
  else decide (x.2.2 < y.2.2)

/- Merge sorted runs, keeping one copy of each shape. A true tag records at
least one occurrence as a center. Structural recursion keeps the sort
reducible by the kernel on concrete lists. -/
private abbrev Run := List (Shape × Bool)

private noncomputable def mergeRuns : ℕ → Run → Run → Run
  | 0, l, r => l ++ r
  | _ + 1, [], r => r
  | _ + 1, l, [] => l
  | n + 1, a :: l, b :: r =>
    if a.1 == b.1 then (a.1, a.2 || b.2) :: mergeRuns n l r
    else if shapeBefore a.1 b.1 then a :: mergeRuns n l (b :: r)
    else b :: mergeRuns n (a :: l) r

private noncomputable def mergePairs : List Run → List Run
  | a :: b :: xs => mergeRuns (a.length + b.length) a b :: mergePairs xs
  | xs => xs

private noncomputable def mergeAll : ℕ → List Run → Run
  | _, [] => []
  | _, [a] => a
  | 0, xs => xs.flatten
  | n + 1, xs => mergeAll n (mergePairs xs)

/-- Centers precede shapes used only as arms. Within each class use
increasing diameter, then middle and shortest side. -/
noncomputable def rankShapes (rows : List PairRow) : List Shape :=
  let runs := rows.flatMap fun row =>
    [(row.center, true)] :: row.arms.map (fun s => [(s, false)])
  let sorted := mergeAll runs.length runs
  let parts := sorted.partition Prod.snd
  (parts.1 ++ parts.2).map Prod.fst

end Clusters
