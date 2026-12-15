import FourteenCovers.VoltageOrder

/-!
For a word in the half turn and fifth turn, retain its flag and the six
increments measured at the original six ends. In the basis 1, R, T, RT
the residue of the word and its first derivative can be recovered
from those data up to a common sign.

All entries in this file are integers. The check is independent of p.
Pairs stand for a + b x, where x² = x + 1. The factor 5 clears the
denominator in the displacements of the lifted fifth turn.
-/
namespace FourteenCovers.FlagTable
open Voltage

abbrev Pair := ℤ × ℤ
abbrev Quad := Pair × Pair × Pair × Pair

def gold (z : Pair) : Pair := (z.2,z.1+z.2)

def left (b : Bool) (v : Quad) : Quad :=
  let (a,r,t,u) := v
  if b then (-r,a,-u,t)
  else (-t-r,gold r+u,a+gold t-u,-r)

def diff (b : Bool) (v : Quad) : Quad :=
  if b then 0 else (0,v.2.1,v.2.2.1,0)

structure Row where
  base : Quad
  shift : Quad
  negR : Bool
  negT : Bool

def ray : Axis → Quad
  | 0 => ⟨(1,3),(0,0),(-4,-2),(0,0)⟩
  | 1 => ⟨(-1,-3),(-4,-2),(4,2),(0,0)⟩
  | 2 => ⟨(1,3),(-2,-6),(0,0),(2,6)⟩
  | 3 => ⟨(5,5),(0,0),(-2,-6),(4,2)⟩
  | 4 => ⟨(1,3),(2,6),(-2,-6),(-4,-2)⟩
  | 5 => ⟨(-1,-3),(4,2),(0,0),(-2,-6)⟩

def row : Flag → Row
  | 0 => ⟨⟨(1,0),(0,0),(0,0),(0,0)⟩, ⟨(0,0),(0,0),(0,0),(0,0)⟩, false, false⟩
  | 1 => ⟨⟨(0,0),(0,0),(1,0),(0,0)⟩, ⟨(-4,-2),(0,0),(1,3),(0,0)⟩, false, false⟩
  | 2 => ⟨⟨(-1,0),(0,0),(0,1),(0,0)⟩, ⟨(-2,-6),(0,0),(3,4),(0,0)⟩, false, false⟩
  | 3 => ⟨⟨(0,-1),(0,0),(0,1),(0,0)⟩, ⟨(-2,-6),(0,0),(3,4),(0,0)⟩, false, false⟩
  | 4 => ⟨⟨(0,-1),(0,0),(1,0),(0,0)⟩, ⟨(-4,-2),(0,0),(1,3),(0,0)⟩, false, true⟩
  | 5 => ⟨⟨(0,0),(1,0),(0,0),(0,0)⟩, ⟨(8,14),(1,3),(-8,-14),(2,6)⟩, true, false⟩
  | 6 => ⟨⟨(0,0),(0,0),(0,0),(1,0)⟩, ⟨(8,14),(-6,-8),(-6,-8),(8,14)⟩, true, false⟩
  | 7 => ⟨⟨(0,0),(-1,0),(0,0),(0,1)⟩, ⟨(6,8),(-9,-17),(0,0),(12,16)⟩, true, false⟩
  | 8 => ⟨⟨(0,0),(0,-1),(0,0),(0,1)⟩, ⟨(0,0),(-11,-18),(6,8),(8,14)⟩, true, false⟩
  | 9 => ⟨⟨(0,0),(0,-1),(0,0),(1,0)⟩, ⟨(-6,-8),(-9,-12),(8,14),(2,6)⟩, true, false⟩
  | 10 => ⟨⟨(-1,0),(0,1),(0,0),(-1,0)⟩, ⟨(6,8),(9,12),(-8,-14),(-2,-6)⟩, false, false⟩
  | 11 => ⟨⟨(0,0),(1,0),(-1,0),(0,0)⟩, ⟨(12,16),(1,3),(-9,-17),(2,6)⟩, false, false⟩
  | 12 => ⟨⟨(1,0),(0,0),(0,-1),(1,0)⟩, ⟨(10,20),(-6,-8),(-9,-12),(8,14)⟩, false, false⟩
  | 13 => ⟨⟨(0,1),(-1,0),(0,-1),(0,1)⟩, ⟨(8,14),(-9,-17),(-3,-4),(12,16)⟩, false, false⟩
  | 14 => ⟨⟨(0,1),(0,-1),(-1,0),(0,1)⟩, ⟨(4,2),(-11,-18),(5,5),(8,14)⟩, false, false⟩
  | 15 => ⟨⟨(0,-1),(0,1),(0,0),(0,-1)⟩, ⟨(0,0),(11,18),(-6,-8),(-8,-14)⟩, false, false⟩
  | 16 => ⟨⟨(0,0),(0,1),(0,-1),(-1,0)⟩, ⟨(8,14),(9,12),(-11,-18),(-2,-6)⟩, false, false⟩
  | 17 => ⟨⟨(0,1),(1,0),(-1,-1),(0,0)⟩, ⟨(14,22),(1,3),(-12,-21),(2,6)⟩, false, false⟩
  | 18 => ⟨⟨(1,1),(0,0),(-1,-1),(1,0)⟩, ⟨(14,22),(-6,-8),(-10,-15),(8,14)⟩, false, false⟩
  | 19 => ⟨⟨(1,1),(-1,0),(0,-1),(0,1)⟩, ⟨(8,14),(-9,-17),(-3,-4),(12,16)⟩, false, false⟩
  | 20 => ⟨⟨(0,-1),(1,0),(0,0),(0,-1)⟩, ⟨(-6,-8),(9,17),(0,0),(-12,-16)⟩, false, false⟩
  | 21 => ⟨⟨(0,0),(0,1),(0,-1),(0,-1)⟩, ⟨(2,6),(11,18),(-9,-12),(-8,-14)⟩, false, false⟩
  | 22 => ⟨⟨(0,1),(0,1),(-1,-1),(-1,0)⟩, ⟨(12,16),(9,12),(-12,-21),(-2,-6)⟩, false, false⟩
  | 23 => ⟨⟨(1,1),(1,0),(-1,-1),(0,0)⟩, ⟨(14,22),(1,3),(-12,-21),(2,6)⟩, false, false⟩
  | 24 => ⟨⟨(1,1),(0,0),(0,-1),(1,0)⟩, ⟨(10,20),(-6,-8),(-9,-12),(8,14)⟩, true, true⟩
  | 25 => ⟨⟨(-1,0),(0,0),(0,0),(-1,0)⟩, ⟨(-8,-14),(6,8),(6,8),(-8,-14)⟩, true, true⟩
  | 26 => ⟨⟨(0,0),(1,0),(-1,0),(0,-1)⟩, ⟨(-2,-6),(9,17),(-1,-3),(-12,-16)⟩, true, true⟩
  | 27 => ⟨⟨(1,0),(0,1),(0,-1),(0,-1)⟩, ⟨(2,6),(11,18),(-9,-12),(-8,-14)⟩, true, true⟩
  | 28 => ⟨⟨(0,1),(0,1),(0,-1),(-1,0)⟩, ⟨(8,14),(9,12),(-11,-18),(-2,-6)⟩, true, true⟩
  | 29 => ⟨⟨(0,-1),(-1,0),(1,0),(0,0)⟩, ⟨(-12,-16),(-1,-3),(9,17),(-2,-6)⟩, true, false⟩
  | 30 => ⟨⟨(0,-1),(1,1),(0,0),(0,-2)⟩, ⟨(-6,-8),(20,35),(-6,-8),(-20,-30)⟩, false, true⟩
  | 31 => ⟨⟨(0,0),(0,2),(0,-1),(-1,-1)⟩, ⟨(8,14),(20,30),(-17,-26),(-10,-20)⟩, false, false⟩
  | 32 => ⟨⟨(0,1),(1,1),(-1,-1),(-1,0)⟩, ⟨(20,30),(10,15),(-20,-35),(0,0)⟩, true, false⟩
  | 33 => ⟨⟨(1,1),(1,0),(-1,-1),(1,0)⟩, ⟨(22,36),(-5,-5),(-18,-29),(10,20)⟩, true, false⟩
  | 34 => ⟨⟨(1,1),(-1,0),(0,-1),(1,1)⟩, ⟨(16,28),(-15,-25),(-9,-12),(20,30)⟩, true, false⟩
  | 35 => ⟨⟨(-1,-1),(0,-1),(0,2),(0,0)⟩, ⟨(-18,-34),(-3,-4),(20,30),(-6,-8)⟩, true, false⟩
  | 36 => ⟨⟨(0,-2),(0,0),(1,1),(0,-1)⟩, ⟨(-20,-30),(8,14),(12,21),(-14,-22)⟩, true, true⟩
  | 37 => ⟨⟨(1,1),(0,-1),(-1,0),(1,1)⟩, ⟨(12,16),(-17,-26),(-1,-3),(16,28)⟩, false, false⟩
  | 38 => ⟨⟨(1,0),(-1,-1),(1,0),(1,1)⟩, ⟨(-4,-2),(-18,-29),(9,17),(14,22)⟩, false, false⟩
  | 39 => ⟨⟨(-1,0),(-1,-1),(1,1),(0,1)⟩, ⟨(-14,-22),(-12,-21),(18,29),(6,8)⟩, false, false⟩
  | 40 => ⟨⟨(-1,-1),(0,0),(1,1),(0,-1)⟩, ⟨(-20,-30),(8,14),(12,21),(-14,-22)⟩, false, false⟩
  | 41 => ⟨⟨(-1,-1),(0,1),(0,1),(-1,-1)⟩, ⟨(-10,-20),(17,26),(3,4),(-16,-28)⟩, false, false⟩
  | 42 => ⟨⟨(0,1),(-1,-1),(0,0),(1,1)⟩, ⟨(0,0),(-18,-29),(8,14),(14,22)⟩, false, false⟩
  | 43 => ⟨⟨(0,0),(-1,-1),(0,1),(0,1)⟩, ⟨(-10,-20),(-12,-21),(17,26),(6,8)⟩, false, false⟩
  | 44 => ⟨⟨(0,-1),(0,-1),(1,1),(0,0)⟩, ⟨(-20,-30),(-3,-4),(18,29),(-6,-8)⟩, false, false⟩
  | 45 => ⟨⟨(0,-1),(0,1),(1,0),(-1,-1)⟩, ⟨(-12,-16),(17,26),(1,3),(-16,-28)⟩, true, false⟩
  | 46 => ⟨⟨(-1,0),(1,1),(0,0),(-1,-1)⟩, ⟨(0,0),(18,29),(-8,-14),(-14,-22)⟩, true, false⟩
  | 47 => ⟨⟨(0,0),(-1,-1),(1,0),(0,1)⟩, ⟨(-12,-16),(-12,-21),(15,25),(6,8)⟩, false, false⟩
  | 48 => ⟨⟨(-1,0),(0,-1),(0,1),(0,0)⟩, ⟨(-16,-28),(-3,-4),(17,26),(-6,-8)⟩, true, false⟩
  | 49 => ⟨⟨(0,-1),(0,0),(0,1),(0,-1)⟩, ⟨(-16,-28),(8,14),(11,18),(-14,-22)⟩, true, false⟩
  | 50 => ⟨⟨(0,0),(1,1),(-1,0),(-1,-1)⟩, ⟨(4,2),(18,29),(-9,-17),(-14,-22)⟩, true, false⟩
  | 51 => ⟨⟨(1,0),(1,1),(0,-1),(0,-1)⟩, ⟨(10,20),(12,21),(-17,-26),(-6,-8)⟩, true, false⟩
  | 52 => ⟨⟨(0,-1),(0,-1),(0,1),(0,0)⟩, ⟨(-16,-28),(-3,-4),(17,26),(-6,-8)⟩, true, false⟩
  | 53 => ⟨⟨(0,-1),(0,0),(1,0),(0,-1)⟩, ⟨(-18,-24),(8,14),(9,17),(-14,-22)⟩, true, false⟩
  | 54 => ⟨⟨(-1,0),(0,1),(0,0),(-1,-1)⟩, ⟨(-8,-14),(17,26),(0,0),(-16,-28)⟩, true, false⟩
  | 55 => ⟨⟨(0,-1),(-1,-1),(1,1),(0,1)⟩, ⟨(-14,-22),(-12,-21),(18,29),(6,8)⟩, true, true⟩
  | 56 => ⟨⟨(1,1),(0,1),(-1,-1),(0,0)⟩, ⟨(20,30),(3,4),(-18,-29),(6,8)⟩, true, false⟩
  | 57 => ⟨⟨(1,1),(0,0),(0,-1),(0,1)⟩, ⟨(16,28),(-8,-14),(-11,-18),(14,22)⟩, true, true⟩
  | 58 => ⟨⟨(0,1),(0,-1),(0,0),(1,1)⟩, ⟨(8,14),(-17,-26),(0,0),(16,28)⟩, true, true⟩
  | 59 => ⟨⟨(0,0),(-1,-1),(0,1),(1,1)⟩, ⟨(-2,-6),(-18,-29),(11,18),(14,22)⟩, true, true⟩
  | _ => ⟨0,0,false,false⟩

def sign (b : Bool) (i : Flag) : ℤ :=
  if (if b then (row i).negR else (row i).negT) then -1 else 1

def step (b : Bool) : Step := if b then r else t
def nextFlag (b : Bool) (i : Flag) := (step b).go i

def position (i : Flag) (a : Axis) := Vertices.act (flag i) a.val

def cost (b : Bool) (i : Flag) (a : Axis) : ℤ :=
  let n := position (nextFlag b i) a
  let w : List ℤ := if b then [0,0,1,0,-1,-1] else [1,0,0,0,0,0]
  if n < 6 then w[n]?.getD 0 else -(w[n-6]?.getD 0)

def scalar (z : Pair) (v : Quad) : Quad :=
  let (a,b,c,d) := v
  z.1 • v + z.2 • (gold a,gold b,gold c,gold d)

def column (i : Flag) (k : Axis) : Quad :=
  let (a,b,c,d) := (row i).base
  let e := ray k
  scalar a e + scalar b (left true e) + scalar c (left false e) +
    scalar d (left true (left false e))

def lin (i : Flag) (v : Axis → ℤ) : Quad :=
  v 0 • column i 0 + v 1 • column i 1 + v 2 • column i 2 +
  v 3 • column i 3 + v 4 • column i 4 + v 5 • column i 5

def shift (i : Flag) (v : Axis → ℤ) : Quad := (row i).shift + lin i v

theorem base_nonzero : ∀ i : Flag, i = 0 ∨
    let (_,b,c,d) := (row i).base
    b.1.natAbs = 1 ∨ b.2.natAbs = 1 ∨ c.1.natAbs = 1 ∨ c.2.natAbs = 1 ∨
    d.1.natAbs = 1 ∨ d.2.natAbs = 1 := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem base_step : ∀ (b : Bool) (i : Flag),
    left b (row i).base = sign b i • (row (nextFlag b i)).base := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem offset_step : ∀ (b : Bool) (i : Flag),
    left b (row i).shift + (5 : ℤ) • diff b (row i).base =
      sign b i • shift (nextFlag b i) (cost b i) := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem column_step : ∀ (b : Bool) (i : Flag) (k : Axis),
    left b (column i k) = sign b i • column (nextFlag b i) k := by decide +kernel

end FourteenCovers.FlagTable
