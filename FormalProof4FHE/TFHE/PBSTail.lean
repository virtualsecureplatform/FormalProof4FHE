module

public import FormalProof4FHE.TFHE.PBSCheck

@[expose] public section

/-!
# Rational test for a conditional sub-Gaussian Boolean bootstrap

All stochastic inputs to this test need a sub-Gaussian proxy, a stronger
hypothesis than the variance estimates in PBSCheck. Charge every rounding
error at its maximum magnitude. The interpretation in terms of probability
is proved in PBSProbability.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail

/-- Number of masks copied by SubsetIdentityKeySwitch. -/
def copied (p : Params) : Nat := if p.subset then p.n else 0

def switched (p : Params) : Nat := 1024 - copied p

/-- At most one signed table lookup per suffix digit. -/
def ksTerms (p : Params) : Nat := switched p * p.ksRows

/-- Number of signed row-error coefficients on a single output path.
There are two components and 1024 terms per negacyclic convolution. -/
def brTerms (p : Params) : Nat := p.n * (2 * p.levels * 1024)

/-- Maximum absolute value of a digit from the standard offset decomposition. -/
def maxDigit (p : Params) : Nat := 2 ^ p.bgBits / 2

/-- Sufficient shape bounds for the packed Stockham error and conversion proof. -/
def supportsStockham (p : Params) (precision : Nat) : Bool :=
  decide (precision ≤ 45 ∧ (precision ≤ 44 ∨ 2*p.levels ≤ 31) ∧
    2*p.levels ≤ 62 ∧ 2*p.levels*maxDigit p ≤ 1023)

/-- Phase units per CMUX, including errors of the encryptions of
zero in the key. Key generation affects only their body, while CMUX
rounding can affect both the mask and the body of the accumulator. -/
def componentBudget (p : Params) (keyUnits cmuxUnits : Nat) : Nat :=
  2 * p.levels * 1024 * maxDigit p * keyUnits + 1025 * cmuxUnits

/-- Bound for integer conversion, in high torus units. -/
inductive Conversion where
  | unit
  | nearest
  deriving BEq

def Conversion.radius : Conversion → Rat
  | .unit => 1
  | .nearest => 1/2

/-- Add the integer conversion radius. The four factors cover the two
transforms, pointwise multiply-accumulate and inverse transform. -/
def transformBound (rows left precision : Nat) (conv : Conversion := .unit) : Rat :=
  (rows : Rat) * 1024 * left * 2^31 * ((1 + 1/2^precision)^4 - 1) + conv.radius

def transformCaps (p : Params) (precision keyUnits cmuxUnits : Nat)
    (conv : Conversion := .unit) : Bool :=
  let a := transformBound 1 1 precision conv
  let b := transformBound (2*p.levels) (maxDigit p) precision conv
  decide ((keyUnits : Rat) ≤ a ∧ a < keyUnits+1 ∧
    (cmuxUnits : Rat) ≤ b ∧ b < cmuxUnits+1)

/-- Maximum absolute residual in integer units, zero at full precision. -/
def halfStep (discarded : Nat) : Nat := 2 ^ discarded / 2

/-- Body and shared masks narrow to the low torus, remaining masks to the
key-switch precision. All quantities in the numerator are level-1 units. -/
def switchRadius (p : Params) : Rat :=
  (((copied p : Rat) + 1) * halfStep (32 - p.lowBits) +
    (switched p : Rat) * halfStep (32 - p.ksRows * p.ksBits)) / 2^32

/-- BRModSwitch uses half the sum of the mask residuals, truncated toward zero.
The coefficient of each mask residual becomes ±1/2. The body incurs one
full rounding residual, and integer division costs at most half a low unit. -/
def modSwitchRadius (p : Params) : Rat :=
  (((p.n : Rat) / 2 + 1) * halfStep (p.lowBits - 11) + 1/2) / 2^p.lowBits

def addressRadius (p : Params) : Rat := switchRadius p + modSwitchRadius p

/-- Per CMUX, at most 1024 signed mask residuals and one body residual.
The caller supplies an absolute *phase* error allowance per step for the backend. -/
def outputRadius (p : Params) (fftUnits : Nat) : Rat :=
  (p.n : Rat) * (1025 * (halfStep (32 - p.levels * p.bgBits) : Rat) + fftUnits) / 2^32

/-- In this mode inputMSE must bound the input sub-Gaussian proxy. -/
def addressProxy (p : Params) : Rat :=
  p.inputMSE + (ksTerms p : Rat) * p.keySD^2

def outputProxy (p : Params) : Rat :=
  (brTerms p : Rat) * ((maxDigit p : Rat) * p.bkSD)^2

/-- A rational upper bound for log 2. Allocate one quarter of the budget
to each of the two signs at the two decision points. -/
def logTwoUpper : Rat := 693147181 / 1000000000

def fits (bits : Nat) (radius proxy : Rat) : Bool :=
  decide (0 ≤ radius ∧ radius < 1/8 ∧ 0 < proxy ∧
    2 * proxy * (((bits : Rat) + 2) * logTwoUpper) ≤ (1/8 - radius)^2)

def check (p : Params) (bits fftUnits : Nat) : Bool :=
  valid p && decide (0 < bits) &&
    fits bits (addressRadius p) (addressProxy p) &&
    fits bits (outputRadius p fftUnits) (outputProxy p)

namespace Search

/-- Optionally reserve room for an incoming bounded phase deviation
and target a smaller output error. For the renewed mode each operand
may deviate by 1/d, with the sum of absolute weights given by w.
The output must again lie within 1/d. -/
inductive Goal where
  | sign
  | renew (w d : Nat)

def Goal.allowed : Goal → Bool
  | .sign => true
  | .renew _ d => decide (8 < d)

def Goal.address (goal : Goal) (r : Rat) : Rat :=
  match goal with
  | .sign => r
  | .renew w d => r + (w:Rat)/d

def Goal.output (goal : Goal) (r : Rat) : Rat :=
  match goal with
  | .sign => r
  | .renew _ d => r + (1/8 - 1/(d:Rat))

def Goal.check (goal : Goal) (p : Params) (bits u : Nat) : Bool :=
  (goal.allowed && valid p) && decide (0 < bits) &&
    fits bits (goal.address (addressRadius p)) (addressProxy p) &&
    fits bits (goal.output (outputRadius p u)) (outputProxy p)

theorem sign_eq (p : Params) (bits u : Nat) :
    Goal.sign.check p bits u = Tail.check p bits u := rfl

end Search

/-- Largest incoming proxy allowed by the address inequality, once the
deterministic radius is smaller than the decoding margin. -/
def inputLimit (p : Params) (bits : Nat) (goal : Search.Goal := .sign) : Rat :=
  (1/8 - goal.address (addressRadius p))^2 / (2 * (((bits : Rat)+2) * logTwoUpper)) -
    (ksTerms p : Rat) * p.keySD^2

/-- Check the two endpoints enclosing the last acceptable backend cap.
The proof of limits_iff is independent of how the endpoints were found. -/
def limits (p : Params) (bits maxUnits : Nat) (goal : Search.Goal := .sign) : Bool :=
  goal.allowed && valid p && decide (0 < bits ∧ 0 < ksTerms p ∧
    0 ≤ goal.address (addressRadius p) ∧ goal.address (addressRadius p) < 1/8 ∧
    0 ≤ inputLimit p bits goal) &&
    fits bits (goal.output (outputRadius p maxUnits)) (outputProxy p) &&
    !fits bits (goal.output (outputRadius p (maxUnits+1))) (outputProxy p)

/-- Extra assumptions for the conditional-mean test. Each cap bounds the
absolute conditional mean of a single signed rounding contribution in
integer units of the indicated torus. -/
structure MeanCaps where
  low : Nat
  high : Nat

def addressDrift (p : Params) (c : MeanCaps) : Rat :=
  switchRadius p + ((halfStep (p.lowBits - 11) : Rat) + 1/2 + p.n * (c.low : Rat)) / 2^p.lowBits

def outputDrift (p : Params) (u : Nat) (c : MeanCaps) : Rat :=
  (p.n : Rat) * (1025 * (c.high : Rat) + u) / 2^32

def addressSpread (p : Params) (c : MeanCaps) : Rat :=
  ((halfStep (p.lowBits - 11) : Rat) / 2 + c.low) / 2^p.lowBits

def outputSpread (p : Params) (c : MeanCaps) : Rat :=
  ((halfStep (32 - p.levels * p.bgBits) : Rat) + c.high) / 2^32

/-- Split the remaining margin evenly between row noise and rounding.
The two groups need no independence. Each gets half the stage budget. -/
def splitFits (bits : Nat) (radius rowProxy roundProxy : Rat) : Bool :=
  fits (bits + 1) radius (4 * rowProxy) && fits (bits + 1) radius (4 * roundProxy)

def checkMeans (p : Params) (bits fftUnits : Nat) (c : MeanCaps) : Bool :=
  valid p && decide (0 < bits) &&
    splitFits bits (addressDrift p c) (addressProxy p) ((p.n : Rat) * (addressSpread p c)^2) &&
    splitFits bits (outputDrift p fftUnits c) (outputProxy p)
      ((p.n : Rat) * 1025 * (outputSpread p c)^2)

end FormalProof4FHE.TFHE.PBSCheck.Tail
