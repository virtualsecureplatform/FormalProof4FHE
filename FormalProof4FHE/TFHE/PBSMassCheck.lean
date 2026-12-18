module

public import Std

@[expose] public section

/-!
# Finite symmetric noise laws

Entry i is the integer weight of magnitude i in torus word units.
Split its probability equally between both signs. These must be the
weights of a specified law. Observed sample frequencies are insufficient.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Mass

/-- Accumulate a moment directly so kernel replay does not construct
an intermediate indexed list for every exponent. -/
def weighted (n i : Nat) : List Nat → Nat
  | [] => 0
  | w :: rest => w * i^n + weighted n (i+1) rest

/-- Numerator of the moment of order 2n. -/
def moment (xs : List Nat) (n : Nat) : Nat := weighted (2*n) 0 xs

/-- The even moments of a standard normal obey this recurrence. -/
def factor : Nat → Nat
  | 0 => 1
  | n+1 => (2*n+1)*factor n

def variance (bits : Nat) (σ : Rat) : Rat := (σ * 2^bits)^2

/-- Check the moments through order 2k, then compare the largest squared
magnitude with the smallest remaining Gaussian moment ratio. -/
def check (xs : List Nat) (bits : Nat) (σ : Rat) (k : Nat) : Bool :=
  let v := variance bits σ
  decide (0 < xs.sum ∧ (((xs.length-1:Nat):Rat)^2 ≤ (2*k+1:Nat) * v)) &&
  (List.range (k+1)).all fun n =>
    decide ((moment xs n:Rat) ≤ ((xs.sum * factor n:Nat):Rat) * v^n)

/-- A sufficient last index for the support check, rounded up. -/
def depth (xs : List Nat) (bits : Nat) (σ : Rat) : Nat :=
  let v := variance bits σ
  let d := 2*v.num.toNat
  ((xs.length - 1)^2 * v.den + d - 1) / d

end FormalProof4FHE.TFHE.PBSCheck.Tail.Mass
