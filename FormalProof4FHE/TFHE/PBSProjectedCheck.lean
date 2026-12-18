module

public import FormalProof4FHE.TFHE.PBSTail

@[expose] public section

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Projected

def lowRadius (p : Params) : Rat :=
  switchRadius p + (((halfStep (p.lowBits - 11) : Rat) + 1/2) / 2^p.lowBits + 1/16)

def highRadius (p : Params) (u : Nat) : Rat :=
  p.n * (u : Rat) / 2^32 + 1/10

/-- Reserve a projection allowance and a strict output radius in turns.
The offset converts the output target to the 1/8 threshold used by `fits`. -/
def outputBudget (p : Params) (u : Nat) (allowance radius : Rat) : Rat :=
  p.n * (u : Rat) / 2^32 + allowance + (1/8 - radius)

/-- The two row tails each get 2^-43, the projection tail gets 2^-42.
The remaining 2^-41 can cover exceptional setups. -/
def check (p : Params) (u : Nat) : Bool :=
  valid p && decide (p.n ≤ 630 ∧
    1025 * (halfStep (32 - p.levels * p.bgBits) : Rat) / 2^32 ≤ 1/510) &&
  fits 42 (lowRadius p) (addressProxy p) &&
  fits 42 (highRadius p u) (outputProxy p)

/-- A public, key-independent check on the low ciphertext mask. -/
def maskOK (p : Params) (mask : List Int) : Bool :=
  let d := p.lowBits - 11
  mask.length == p.n && decide
    (8 * (mask.map fun x => ((x + halfStep d) % (2^d : Nat) - halfStep d : Int).natAbs).sum
      ≤ 2^p.lowBits)

def stock : Params := { tfhepp with inputMSE := tfhepp.bkSD^2 }

end FormalProof4FHE.TFHE.PBSCheck.Tail.Projected
