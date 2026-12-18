module

public import Std

@[expose] public section

/-! Single-output Boolean PBS, normalized torus units. See docs/PBSCheck.md. -/
namespace FormalProof4FHE.TFHE.PBSCheck

structure Params where
  n : Nat
  lowBits : Nat
  subset : Bool
  ksRows : Nat
  ksBits : Nat
  levels : Nat
  bgBits : Nat
  keySD : Rat
  bkSD : Rat
  inputMSE : Rat

/-- TFHEpp 128bit.hpp. Noise scales are the exact rational values of the
binary64 constants, including rounding of the decimal literal. -/
def tfhepp : Params :=
  ⟨630, 16, true, 7, 2, 3, 6, 853272570516939 / 2^63, 1/2^25, 0⟩

/-- Separate preset for python/noiseestimation/params/λ128bit.py. -/
def python128 : Params :=
  ⟨636, 32, false, 4, 3, 2, 8, 853272570516939 / 2^63,
    2586638741762873 / 2^76, 0⟩

def valid (p : Params) : Bool :=
  decide (0 < p.n ∧ p.n ≤ 1024 ∧ 12 ≤ p.lowBits ∧ p.lowBits ≤ 32 ∧
    0 < p.ksRows ∧ 0 < p.ksBits ∧ p.ksBits < 32 ∧ p.ksRows * p.ksBits ≤ p.lowBits ∧
    0 < p.levels ∧ 0 < p.bgBits ∧ p.levels * p.bgBits < 32 ∧
    0 < p.keySD ∧ 0 < p.bkSD ∧ 0 ≤ p.inputMSE)

/-- Variance of ties-up residuals, in source integer units. -/
def residual (bits : Nat) : Rat := ((2 : Rat)^(2*bits) - 1)/12

def iks (p : Params) : Rat :=
  let copied := if p.subset then p.n else 0
  let switched : Rat := ↑(1024 - copied)
  let drop := 32 - p.lowBits
  let discarded := 32 - p.ksRows * p.ksBits
  let mask := switched * (2/3) * (residual discarded + if discarded = 0 then 0 else 1/4)
  let prefixMSE := if drop = 0 then 0 else
    (copied : Rat) * (residual drop + 1/4)/2
  switched * p.ksRows * p.keySD^2 + (mask + prefixMSE + residual drop)/2^64

def address (p : Params) : Rat := (1 + (p.n : Rat)/4) / (12 * 2048^2)

def cmuxRows (p : Params) : Rat :=
  let digit := ((2 : Rat)^(2*p.bgBits) + 2)/12
  2 * (p.levels : Rat) * 1024 * digit * p.bkSD^2

def projectionVariance (p : Params) : Rat :=
  let r := residual (32 - p.levels * p.bgBits)
  r * (1 + 1024 * (2/3)) + 1024 * (2/3)/4

def cmux (p : Params) : Rat :=
  cmuxRows p + (projectionVariance p / 2 + 1/16)/2^64

/-- The reference quantities above are variances or approximations.
Include the ties-up bias when budgeting a second moment. -/
def iksMSE (p : Params) : Rat :=
  let copied : Rat := if p.subset then p.n else 0
  iks p + if 32 - p.lowBits = 0 then 0 else (1/2 - copied/4)^2 / 2^64

/-- The discrete model includes the shifted mean of the body. Bound the
correlated half-unit integer correction using Young's inequality. -/
def addressMSE (p : Params) : Rat :=
  let q := (2 : Rat)^p.lowBits
  let discrete := address p + (1 + (p.n : Rat)/4)/(6*q^2)
  (257/256)*discrete + 257/(4*q^2)

/-- In subset mode allow binary prefix bias with either negacyclic sign.
Charge the unselected projection's entire second moment, since the selector
can be correlated with the shared secret. -/
def cmuxMSE (p : Params) : Rat :=
  if p.subset then
    cmuxRows p + (projectionVariance p + (1/2 + (p.n : Rat)/4)^2)/2^64
  else cmux p + 1/(16*2^64)

def bound (p : Params) : Rat :=
  64 * (p.inputMSE + iksMSE p + addressMSE p + (p.n : Rat) * cmuxMSE p)

def check (p : Params) (budget : Rat) : Bool :=
  valid p && decide (0 < budget ∧ budget < 1 ∧ bound p ≤ budget)

/-- Normalized address error and accumulator coefficient error after each CMUX. -/
structure Trace where
  incoming : Rat
  switched : Rat
  addr : Rat
  acc : Nat → Rat

def energy (f : Trace → Rat) : List Trace → Rat
  | [] => 0
  | t :: ts => (f t)^2 + energy f ts

def failures (n : Nat) : List Trace → Nat
  | [] => 0
  | t :: ts =>
    (if 1 ≤ 64 * t.addr^2 ∨ 1 ≤ 64 * (t.acc n)^2 then 1 else 0) + failures n ts

private theorem square (x : Rat) : 0 ≤ x^2 := by
  rcases Rat.nonneg_total x with h | h
  · exact Rat.pow_nonneg h
  · have := Rat.mul_nonneg h h
    grind

theorem tail (n : Nat) (ts : List Trace) :
    (failures n ts : Rat) ≤ 64 * (energy Trace.addr ts + energy (fun t => t.acc n) ts) := by
  induction ts with
  | nil => simp only [failures, energy]; grind
  | cons t ts ih =>
    simp only [failures, energy]
    have ha : 0 ≤ t.addr^2 := square _
    have hb : 0 ≤ (t.acc n)^2 := square _
    split <;> grind

structure Model (p : Params) (ts : List Trace) : Prop where
  nonempty : ts ≠ []
  input : energy Trace.incoming ts ≤ (ts.length : Rat) * p.inputMSE
  switchStep : energy Trace.switched ts ≤ energy Trace.incoming ts + (ts.length : Rat) * iksMSE p
  addressStep : energy Trace.addr ts ≤ energy Trace.switched ts + (ts.length : Rat) * addressMSE p
  init : energy (fun t => t.acc 0) ts = 0
  step : ∀ i < p.n, energy (fun t => t.acc (i+1)) ts ≤
    energy (fun t => t.acc i) ts + (ts.length : Rat) * cmuxMSE p

theorem sound (p : Params) (budget : Rat) (ts : List Trace)
    (ok : check p budget = true) (h : Model p ts) :
    (failures p.n ts : Rat) ≤ (ts.length : Rat) * budget := by
  have br (i : Nat) (hi : i ≤ p.n) : energy (fun t => t.acc i) ts ≤
      (i : Rat) * ts.length * cmuxMSE p := by
    induction i with
    | zero => rw [h.init]; grind
    | succ i ih =>
      have prev := ih (by omega)
      have next := h.step i hi
      grind
  simp only [check, Bool.and_eq_true, bound] at ok
  have hb := br p.n (by omega)
  have ha := h.input
  have hs := h.switchStep
  have hd := h.addressStep
  have ht := tail p.n ts
  have hn : 0 ≤ (ts.length : Rat) := by grind
  have limit := of_decide_eq_true ok.2
  have hm := Rat.mul_le_mul_of_nonneg_left limit.2.2 hn
  grind

end FormalProof4FHE.TFHE.PBSCheck
