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

def tight : Limits := ⟨409, 694, 40⟩
def tightFixed : Limits := ⟨630, 1024, 27⟩

/-- Three mask rows with a certified energy cap, three unrestricted body rows. -/
def energyLimit : Nat := 630 * 3 * (512000 + 1024 * 32^2)
def energyProxy : Rat := energyLimit * stock.bkSD^2

/-- The two components use separate tail bounds over the same fresh masks. -/
def bothLimit : Nat := 630 * 6 * 512000
def cap (both : Bool) := if both then bothLimit else energyLimit
def proxyFor (both : Bool) : Rat := cap both * stock.bkSD^2
def joint : Limits := ⟨409, 694, 44⟩
def universal : Limits := ⟨630, 1024, 29⟩

namespace Limits

/-- Signed mask projection at tilt 16384, plus the body roundings. -/
def rounding (l : Limits) : Rat :=
  (((l.low:Rat) * l.high * (444/1000000) + 32) / 16384) + (l.low:Rat) * 8192 / 2^32

/-- Including the body, at most high + 1 components contribute. -/
def units (l : Limits) : Nat := (l.high + 1) * 17

def check (l : Limits) (g : Gate) : Bool :=
  decide (8 < l.d) && valid (params stock g) &&
    fits 43 (lowRadius (params stock g)) (addressProxy (params stock g)) &&
    fits 43 (outputBudget stock l.units l.rounding (1/l.d)) (outputProxy stock)

def checkMode (l : Limits) (both : Bool) (g : Gate) : Bool :=
  decide (8 < l.d) && valid (params stock g) &&
    fits 43 (lowRadius (params stock g)) (addressProxy (params stock g)) &&
    fits 43 (outputBudget stock l.units l.rounding (1/l.d)) (proxyFor both)

def checkEnergy (l : Limits) (g : Gate) := l.checkMode false g

/-- A zero high weight forces the entire subset key to be zero. -/
def zeroCase (l : Limits) : Limits := ⟨0, 0, l.d⟩

def checkAll (l : Limits) (g : Gate) : Bool :=
  l.checkMode true g && l.zeroCase.checkEnergy g

/-- Exact weights include the binary prefix in the high count. -/
def feasible (l : Limits) : Bool :=
  decide (l.low ≤ 630 ∧ l.low ≤ l.high ∧ l.high ≤ l.low + 394)

def checkKey (l : Limits) (g : Gate) : Bool :=
  l.feasible && l.checkMode (l.high != 0) g

def checkPair (l : Limits) := l.checkKey .nand && l.checkKey .xorGate

def maxDistance (l : Limits) := (2^32-1)/l.d

end Limits

end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Exact

/-- Coefficient recurrence for (1+X)^630 (2+X)^m, accumulated below
the cutoff. The derivative identity and divisibility are proved in
PBSExactWeights. The arithmetic checker only needs natural numbers. -/
def counts (m : Nat) (fuel k prev cur acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | n+1 => counts m n (k+1) cur
      (((1260+m)*cur + (630+m)*prev - (3*k*cur + (k-1)*prev))/(2*(k+1))) (acc+cur)

def tail (m n : Nat) := counts m n 0 0 (2^m) 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem checks : tail 0 221 * 2^45 ≤ 2^630 ∧ tail 394 330 * 2^45 ≤ 2^630*3^394 := by
  decide +kernel

end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Exact
