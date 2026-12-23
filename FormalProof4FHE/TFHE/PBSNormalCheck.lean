module

public import FormalProof4FHE.TFHE.PBSTail

@[expose] public section

/-! Gaussian variance screen for conventional single-output PBS. All
variances are normalized by the square of the corresponding modulus.
The statistical interpretation is in PBSNormal. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Normal

structure Options where
  calls : Nat := 1
  fftVariance : Rat := 0
  addressBias : Nat := 0
  outputBias : Nat := 0

structure Stage where
  variance : Rat
  margin : Rat

def before (p : Params) (o : Options) : Stage :=
  ⟨p.inputMSE + iks p + address p, 1/8 - (o.addressBias : Rat)/2^32⟩

def after (p : Params) (o : Options) : Stage :=
  ⟨p.n * cmux p + o.fftVariance, 1/8 - (o.outputBias : Rat)/2^32⟩

def piLower : Rat := 3141592/1000000

/-- Lower bound for exp(x), reduced by powers of two. Capping k
only weakens the estimate for extremely small probabilities. -/
def exponent (x : Rat) : Nat :=
  let y := x / Tail.logTwoUpper
  min 2048 (y.num.toNat / y.den)

def remainder (x : Rat) : Rat := min 1 (x - exponent x * Tail.logTwoUpper)

def expLower (x : Rat) : Rat :=
  2^exponent x * (1 + remainder x / 32)^32

/-- Squared two-sided Mills bound. -/
def squared (s : Stage) : Rat :=
  let x := s.margin^2 / s.variance
  2 / (piLower * x * expLower x)

/-- Produce an upper square-root candidate. Acceptance rechecks its
square and sign, so it is independent of how the root was computed. -/
def estimate (s : Stage) (precision : Nat) : Rat :=
  let v := squared s
  let q := 2^precision
  ((Nat.sqrt (v.num.toNat * q^2 / v.den) + 1 : Nat) : Rat) / q

def fits (s : Stage) (cap : Rat) : Bool :=
  let x := s.margin^2 / s.variance
  decide (0 < s.margin ∧ 0 < s.variance ∧ 0 ≤ remainder x ∧
    0 ≤ cap ∧ 2 ≤ cap^2 * piLower * x * expLower x)

structure Bounds where
  addr : Rat
  output : Rat

def bounds (p : Params) (o : Options) (bits : Nat) : Bounds :=
  let prec := bits + o.calls.log2 + 48
  ⟨estimate (before p o) prec, estimate (after p o) prec⟩

def check (p : Params) (o : Options) (bits : Nat) (b : Bounds) : Bool :=
  valid p && decide (0 < bits ∧ 0 < o.calls ∧ 0 ≤ o.fftVariance ∧
    o.calls * (b.addr + b.output) ≤ (1:Rat)/2^bits) &&
    fits (before p o) b.addr && fits (after p o) b.output

end FormalProof4FHE.TFHE.PBSCheck.Normal
