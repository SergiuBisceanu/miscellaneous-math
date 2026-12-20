/-!
Exact finite check of the stored data in Appendix A.5.

All entries are translated by 64 microtesla and multiplied by 10^40.
Differences therefore retain all input decimals. The scale of a squared
distance is the square of this factor. Grid checks use only the kernel.
-/

def absDiff (a b : Nat) : Nat := (a-b) + (b-a)

def total (x y : List Nat) (p : Nat → Nat) : Nat :=
  (List.zipWith (fun a b => p (absDiff a b)) x y).sum

/-- Strict comparison at the first site only. -/
def nearer (x a b : List Nat) : Bool :=
  decide (absDiff (x.headD 0) (a.headD 0) < absDiff (x.headD 0) (b.headD 0))

/-- The gap exceeds twice the tolerance times the L1 distance between the
two templates. The tolerance is expressed in 10⁻⁷ microtesla. -/
def safe (scale tol : Nat) (x a b : List Nat) : Bool :=
  let sq := fun n : Nat => n*n
  decide (x.length = 42 ∧ a.length = 42 ∧ b.length = 42 ∧
    10000000 * total x a sq + 2 * scale * tol * total a b id <
      10000000 * total x b sq)
