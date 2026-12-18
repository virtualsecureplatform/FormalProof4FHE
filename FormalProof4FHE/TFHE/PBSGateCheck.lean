module

public import FormalProof4FHE.TFHE.PBSProjectedCheck
public import FormalProof4FHE.TFHE.PBSLUT

@[expose] public section

/-! Exact budgets for the stock two-input Boolean gate certificate. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates

open Words Projected

def params (p : Params) (g : Gate) := { p with inputMSE := g.proxy p }

/-- Upper bounds on the Hamming weights of the binary and the
full level-1 secret. The output radius is 1/d turns. -/
structure Limits where
  low : Nat
  high : Nat
  d : Nat

def fixed : Limits := ⟨630, 1024, 21⟩
def sampled : Limits := ⟨413, 703, 32⟩

namespace Limits

/-- Signed mask projection at tilt 16384, plus the body roundings. -/
def rounding (l : Limits) : Rat :=
  (((l.low:Rat) * l.high * (689/1024000) + 32) / 16384) + (l.low:Rat) * 8192 / 2^32

/-- Including the body, at most high + 1 components contribute. -/
def units (l : Limits) : Nat := (l.high + 1) * 17

def check (l : Limits) (g : Gate) : Bool :=
  decide (8 < l.d) && valid (params stock g) &&
    fits 43 (lowRadius (params stock g)) (addressProxy (params stock g)) &&
    fits 43 (outputBudget stock l.units l.rounding (1/l.d)) (outputProxy stock)

end Limits

end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates
