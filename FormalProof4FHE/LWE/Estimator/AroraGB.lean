/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Parameters
public import FormalProof4FHE.LWE.Estimator.Prob

@[expose] public section

/-!
# Certified Arora-GB Algebraic Attack Estimator

Pure `Std`-only exact integer truncated formal power series implementation of the
Hilbert series regularity degree (`gb_cost`) and Arora-GB attack (`AroraGB`),
mirroring `lattice-estimator/estimator/gb.py`:
- Exact integer formal power series `S(z) = ∏_{(d, m) ∈ D} (1 - z^d)^m / (1 - z)^n (mod z^{prec})`
- Exact degree of regularity `dreg = min { k < prec | [z^k] S(z) < 0 }`
- Exact `rop = C(n + dreg, dreg)^ω`, `mem = C(n + dreg, dreg)^2`
- Both `costBounded` (for bounded noise) and `costGaussianLike` (with certified Gaussian
  tail `psSingle(C) = 1 - 2 / (C √(2π)) · exp(-C² / 2)`).

Because every coefficient of `S(z)` is an exact `Int` (no floating-point rounding),
`dreg` is 100% mathematically exact!
-/

namespace FormalProof4FHE.LWE.Estimator.AroraGB

/-- Truncated formal power series `∑_{k=0}^{prec-1} c[k] z^k` with exact `Int` coefficients. -/
abbrev Series := Array Int

/-- Multiply a truncated series by `(1 - z^d)` modulo `z^{prec}` (`d ≥ 1`). -/
def mulOneMinusPow (s : Series) (d : Nat) : Series :=
  let prec := s.size
  if d == 0 || d ≥ prec then s
  else
    Array.ofFn (n := prec) fun i =>
      let idx := i.val
      if idx < d then s[idx]!
      else s[idx]! - s[idx - d]!

/-- Multiply a truncated series by `(1 - z^d)^m` modulo `z^{prec}` (`d ≥ 1`).
Uses exact binomial expansion `(1 - z^d)^m = ∑_{j=0}^{⌊(prec-1)/d⌋} (-1)^j C(m, j) z^{j*d}`
so even HUGE `m` (e.g. `m = 2^100`) runs in `O(prec² / d)` exact integer operations! -/
def mulOneMinusPowExp (s : Series) (d m : Nat) : Series :=
  let prec := s.size
  if d == 0 || m == 0 || d ≥ prec then s
  else
    let maxJ := min m ((prec - 1) / d)
    -- Precompute signed binomial coefficients `c_j = (-1)^j * C(m, j)` for `j = 0 .. maxJ`.
    let rec buildCoeffs (j : Nat) (cur : Int) (acc : Array Int) : Array Int :=
      if j > maxJ then acc
      else
        let nextAcc := acc.push cur
        let nextCur : Int := -(cur * ((m - j : Nat) : Int)) / ((j + 1 : Nat) : Int)
        buildCoeffs (j + 1) nextCur nextAcc
    termination_by maxJ + 1 - j
    let coeffs := buildCoeffs 0 1 #[]
    Array.ofFn (n := prec) fun i =>
      let idx := i.val
      let jLim := min maxJ (idx / d)
      let rec dot (j : Nat) (acc : Int) : Int :=
        if j > jLim then acc
        else dot (j + 1) (acc + coeffs[j]! * s[idx - j * d]!)
      termination_by jLim + 1 - j
      dot 0 0

/-- Initial series `(1 - z)^{-n} = ∑_{k=0}^{prec-1} C(n + k - 1, k) z^k` (for `n ≥ 1`). -/
def invOneMinusPow (n prec : Nat) : Series :=
  if prec == 0 then #[]
  else if n == 0 then
    Array.ofFn (n := prec) fun i => if i.val == 0 then 1 else 0
  else
    let rec build (k : Nat) (cur : Int) (acc : Array Int) : Array Int :=
      if k ≥ prec then acc
      else
        let nextAcc := acc.push cur
        let nextCur : Int := cur * ((n + k : Nat) : Int) / ((k + 1 : Nat) : Int)
        build (k + 1) nextCur nextAcc
    termination_by prec - k
    build 0 1 #[]

/-- Exact Hilbert series `∏_{(d, m) ∈ D} (1 - z^d)^m / (1 - z)^n` truncated to `prec` terms. -/
def hilbertSeries (n : Nat) (D : List (Nat × Nat)) (prec : Nat) : Series :=
  D.foldl (fun s (dm : Nat × Nat) => mulOneMinusPowExp s dm.1 dm.2) (invOneMinusPow n prec)

/-- Exact degree of regularity `dreg = min { k < prec | [z^k] S(z) < 0 }`. -/
def degreeOfRegularity (n : Nat) (D : List (Nat × Nat)) (prec : Nat) : Option Nat :=
  let s := hilbertSeries n D prec
  let rec scan (k : Nat) : Option Nat :=
    if k ≥ s.size then none
    else if s[k]! < 0 then some k
    else scan (k + 1)
  termination_by s.size - k
  scan 0

/-- Result of Arora-GB cost estimation. -/
structure GBResult where
  found : Bool
  ropLog2 : Interval
  memLog2 : Interval
  dreg : Nat
  t : Nat
  mLog2 : Interval
  deriving Repr

def emptyGB : GBResult :=
  { found := false, ropLog2 := Interval.point 0, memLog2 := Interval.point 0,
    dreg := 0, t := 0, mLog2 := Interval.point 0 }

/-- Compute Gröbner basis complexity `C(n + dreg, dreg)^ω` in certified `log₂` space,
matching `gb.gb_cost`. -/
def gbCost (n : Nat) (D : List (Nat × Nat)) (omega : Rat := 2)
    (precOpt : Option Nat := none) (iprec : Nat := defaultPrec) : Option (Nat × Interval × Interval) :=
  let prec := precOpt.getD (min (2 * n) 256)
  match degreeOfRegularity n D prec with
  | none => none
  | some dreg =>
    let bin := choose (n + dreg) dreg
    if bin == 0 then none
    else
      let log2Bin := Interval.log2 (Interval.ofNat bin) iprec
      let ropLog2 := Interval.scaleNonneg omega log2Bin
      let memLog2 := Interval.scaleNonneg 2 log2Bin
      some (dreg, ropLog2, memLog2)

/-- Secret equations `(d, n)` when `xs ≤ xe`, matching `AroraGB.equations_for_secret`. -/
def equationsForSecret (p : LWEParams) (iprec : Nat := defaultPrec) : List (Nat × Nat) :=
  if !p.xsLeXe iprec then []
  else
    match p.xs.bounds with
    | some (a, b) => [((b - a + 1).toNat, p.n)]
    | none =>
      if p.xs.isGaussianLike then
        let s := p.xs.stddevInterval p.n iprec
        let c := (Interval.ratCeil (3 * s.hi)).toNat
        [(2 * c + 1, p.n)]
      else []

/-- Certified single-sample Gaussian tail probability `ps_single(C) = 1 - 2/(C √(2π)) · exp(-C²/2)`. -/
def psSingle (C : Interval) (iprec : Nat := defaultPrec) : Interval :=
  if C.lo ≤ 0 then Interval.point 0
  else
    let c2Half := Interval.scaleNonneg (1 / 2) (Interval.mulRound C C iprec)
    let tailNum := Interval.scaleNonneg 2 (Interval.exp (Interval.neg c2Half) iprec)
    let tailDen := Interval.mulRound C Interval.sqrtTwoPi iprec
    let tail := Interval.divPos tailNum tailDen iprec
    ⟨max 0 (1 - tail.hi), min 1 (1 - tail.lo)⟩

/-- Arora-GB cost using exact bounds on noise (`AroraGB.cost_bounded`). -/
def costBounded (p : LWEParams) (omega : Rat := 2) (iprec : Nat := defaultPrec) : GBResult :=
  match p.xe.bounds with
  | none => emptyGB
  | some (a, b) =>
    let d : Nat := (b - a + 1).toNat
    if d == 0 then emptyGB
    else
      let dn := equationsForSecret p iprec
      -- `m = min(p.m, C(n + d, d))` (exact degree-`≤ d` affine equation count; series only uses `m` up to `prec`).
      let mCap : Nat :=
        if d ≥ 10 then p.m.getD (2 ^ 60)
        else
          let nd := choose (p.n + d) d
          match p.m with
          | none => nd
          | some mLim => min mLim nd
      match gbCost p.n ((d, mCap) :: dn) omega none iprec with
      | none => emptyGB
      | some (dreg, ropLog2, memLog2) =>
        let bin := choose (p.n + dreg) dreg
        let mUsed := match p.m with
          | none => min bin mCap
          | some mLim => if bin < mLim then bin else mCap
        { found := true, ropLog2, memLog2, dreg, t := (d - 1) / 2,
          mLog2 := Interval.log2 (Interval.ofNat (max mUsed 1)) iprec }

/-- Arora-GB cost for Gaussian-like noise (`AroraGB.cost_Gaussian_like`). -/
def costGaussianLike (p : LWEParams) (targetProb : Rat := 99 / 100) (omega : Rat := 2)
    (iprec : Nat := defaultPrec) : GBResult :=
  if !p.xe.isGaussianLike then emptyGB
  else
    let dn := equationsForSecret p iprec
    let sigE := p.xe.stddevInterval (p.m.getD p.n) iprec
    if sigE.lo ≤ 0 then emptyGB
    else
      let tStart : Nat := max 1 (Interval.ratCeil sigE.hi).toNat
      let tMax : Nat := min p.n (tStart + 40)
      let logTarget := Interval.logRat targetProb iprec
      let rec loop (t stuck : Nat) (best : GBResult) : GBResult :=
        if t ≥ tMax ∨ stuck ≥ 5 then best
        else
          let C := Interval.divPos (Interval.ofNat t) sigE iprec
          let sp := psSingle C iprec
          let mCan : Nat :=
            if sp.hi ≥ 1 then 2 ^ 31
            else if sp.lo ≤ 0 then 0
            else
              let logSp := Interval.log sp iprec
              if logSp.hi ≥ 0 then 2 ^ 31
              else
                let ratio := Interval.divPos (Interval.neg logTarget) (Interval.neg logSp) iprec
                (Interval.ratFloor ratio.mid).toNat
          let exceedsM := match p.m with
            | none => false
            | some mLim => mCan > mLim
          if exceedsM || mCan == 0 then best
          else
            let d := 2 * t + 1
            match gbCost p.n ((d, mCan) :: dn) omega (some (min (2 * p.n) 128)) iprec with
            | none => loop (t + 1) stuck best
            | some (dreg, ropLog2, memLog2) =>
              let cur : GBResult :=
                { found := true, ropLog2, memLog2, dreg, t,
                  mLog2 := Interval.log2 (Interval.ofNat mCan) iprec }
              if !best.found || cur.ropLog2.mid < best.ropLog2.mid then
                loop (t + 1) 0 cur
              else
                loop (t + 1) (stuck + 1) best
      termination_by tMax - t
      loop tStart 0 emptyGB

/-- Top-level Arora-GB estimate matching `AroraGB.__call__`. -/
def estimate (rawParams : LWEParams) (targetProb : Rat := 99 / 100) (omega : Rat := 2)
    (iprec : Nat := defaultPrec) : GBResult :=
  let p := rawParams.normalize iprec
  let rB := if p.xe.isBounded then costBounded p omega iprec else emptyGB
  let rG := if p.xe.isGaussianLike then costGaussianLike p targetProb omega iprec else emptyGB
  if rB.found && rG.found then
    if rB.dreg ≤ rG.dreg then rB else rG
  else if rB.found then rB
  else rG

/-! ### Certified Bounded-Noise Arora-GB Lower-Bound Checker (`decide +kernel` compatible) -/

/-- Exact equation system `((d, mCap) :: dn)` for bounded-noise Arora-GB on normalized `p`. -/
def boundedEquations (p : LWEParams) (iprec : Nat := defaultPrec) : Option (List (Nat × Nat)) :=
  match p.xe.bounds with
  | none => none
  | some (a, b) =>
    let d : Nat := (b - a + 1).toNat
    if d == 0 then none
    else
      let dn := equationsForSecret p iprec
      let mCap : Nat :=
        if d ≥ 10 then p.m.getD (2 ^ 60)
        else
          let nd := p.n ^ d
          match p.m with
          | none => nd
          | some mLim => min mLim nd
      some ((d, mCap) :: dn)

/-- Certified lower-bound checker for bounded-noise Arora-GB (`decide +kernel` compatible):
computes the exact integer Hilbert series `S(z)` up to `prec` terms, extracts either the
exact degree of regularity `dreg` or certifies `dreg ≥ prec` (all coefficients `< prec` are
nonnegative), and checks `ω · log₂ C(n + dCheck, dCheck) ≥ targetBits`. -/
def certifyBoundedLowerBound (rawParams : LWEParams) (targetBits : Rat)
    (omega : Rat := 2) (precOpt : Option Nat := none)
    (iprec : Nat := defaultPrec) : Bool :=
  if omega < 0 then false
  else
    let p := rawParams.normalize iprec
    match boundedEquations p iprec with
    | none => false
    | some D =>
      let prec := precOpt.getD (min (2 * p.n) 256)
      let dCheck : Nat := (degreeOfRegularity p.n D prec).getD prec
      let bin := choose (p.n + dCheck) dCheck
      if bin == 0 then false
      else
        let log2Bin := Interval.log2 (Interval.ofNat bin) iprec
        let ropLog2 := Interval.scaleNonneg omega log2Bin
        targetBits ≤ ropLog2.lo

/-! ### Campa–Fumiani–Roy (`arXiv:2608.29977`, PKC 2027):
    New Algebraic Algorithm for Search-LWE (Without Semi-Regularity Assumptions) -/

/-- Output of the **Campa–Fumiani–Roy (`arXiv:2608.29977`, Theorems 1.2 & 5.2) Algebraic
Search-LWE Estimator (`cfr_algebraic`)**:
Solves Search-LWE with bounded error support `d = |supp(e)|` (`2 ≤ d < q`) using
`m_req = C(n + d - 1, d)` samples in time `T = d · C(n + d - 1, d)^ω` (asymptotically
`d · (n^d / d!)^ω`, with NO semi-regularity assumption!) and success probability
`≥ 1 - d / q`. -/
structure CFRAlgebraicResult where
  found : Bool
  /-- `true` when `p.m = some mLim` is smaller than `m_req = C(n + d - 1, d)`. -/
  insufficientSamples : Bool
  /-- Certified `log₂(T) = log₂(d) + ω · log₂ C(n + d - 1, d)`. -/
  ropLog2 : Interval
  /-- Certified memory `log₂(M) = 2 · log₂ C(n + d - 1, d)`. -/
  memLog2 : Interval
  /-- Required sample count `log₂ C(n + d - 1, d)`. -/
  mReqLog2 : Interval
  /-- Error support cardinality `d = |supp(e)|`. -/
  errorSupportD : Nat
  /-- Linear algebra exponent `ω` (default `2`, Strassen `2.807`, etc.). -/
  omega : Rat
  /-- Certified success probability lower bound `1 - d / q` (`Theorem 5.2`). -/
  successProbLower : Rat
  deriving Repr

/-- Exact certified `log₂ C(n + d - 1, d) = ∑_{i=0}^{d-1} log₂((n + i) / (i + 1))`
for any `n ≥ 1, d ≥ 1` (overflow-free even for huge `n, d`!). -/
def log2Multichoose (n d : Nat) (iprec : Nat := defaultPrec) : Interval :=
  if n == 0 || d == 0 then Interval.point 0
  else
    let rec go (i : Nat) (acc : Interval) : Interval :=
      if i ≥ d then acc
      else
        let term := Interval.log2 (Interval.point (((n + i : Nat) : Rat) / ((i + 1 : Nat) : Rat))) iprec
        go (i + 1) (Interval.add acc term)
    termination_by d - i
    go 0 (Interval.point 0)

/-- **Campa–Fumiani–Roy Algebraic Search-LWE Estimator (`cfr_algebraic`, `arXiv:2608.29977`,
Theorems 1.2 & 5.2)**:
- For bounded error distributions (`d = b - a + 1`, `2 ≤ d < q`): evaluates exact
  `log₂ m_req = log₂ C(n + d - 1, d)` and `log₂ T = log₂ d + ω · log₂ C(n + d - 1, d)`,
  checking sample availability against `p.m` (`m_req ≤ p.m`) and certifying success
  probability `≥ 1 - d / q`.
- For unbounded Gaussian-like errors: finds minimal truncation half-width `t ≥ 1` (`d = 2t + 1`)
  such that `psSingle(t / σ_e)^{m_req} ≥ 1/2` (and `m_req ≤ p.m`). -/
def estimateCFRAlgebraic (rawParams : LWEParams) (omega : Rat := 2)
    (iprec : Nat := defaultPrec) : CFRAlgebraicResult :=
  let p := rawParams.normalize iprec
  let empty (insuff : Bool) (d : Nat) (mLog : Interval) : CFRAlgebraicResult :=
    { found := false, insufficientSamples := insuff, ropLog2 := Interval.point 0,
      memLog2 := Interval.point 0, mReqLog2 := mLog, errorSupportD := d,
      omega, successProbLower := 0 }
  if p.n == 0 || p.q < 3 then empty false 0 (Interval.point 0)
  else
    let log2MLimOpt : Option Interval := p.m.map fun mv => Interval.log2 (Interval.ofNat (max 1 mv)) iprec
    let evalD (d : Nat) : CFRAlgebraicResult :=
      if d < 2 || d ≥ p.q then empty false d (Interval.point 0)
      else
        let mReq := log2Multichoose p.n d iprec
        let enoughSamples : Bool := match log2MLimOpt with
          | none => true
          | some mLimI => mReq.lo ≤ mLimI.hi
        if !enoughSamples then empty true d mReq
        else
          let log2D := Interval.log2 (Interval.ofNat d) iprec
          let rop := Interval.add log2D (Interval.scaleNonneg omega mReq)
          let mem := Interval.scaleNonneg 2 mReq
          let pSucc : Rat := 1 - (d : Rat) / (p.q : Rat)
          { found := true, insufficientSamples := false, ropLog2 := rop, memLog2 := mem,
            mReqLog2 := mReq, errorSupportD := d, omega, successProbLower := pSucc }
    match p.xe.bounds with
    | some (a, b) =>
      let d := (b - a + 1).toNat
      evalD d
    | none =>
      if !p.xe.isGaussianLike then empty false 0 (Interval.point 0)
      else
        let sigE := p.xe.stddevInterval (p.m.getD p.n) iprec
        if sigE.lo ≤ 0 then empty false 0 (Interval.point 0)
        else
          let tStart := max 1 (Interval.ratCeil sigE.hi).toNat
          let tEnd := min (tStart + 24) ((p.q - 2) / 2)
          let rec scanT (t : Nat) : CFRAlgebraicResult :=
            if t > tEnd then empty true (2 * tStart + 1) (log2Multichoose p.n (2 * tStart + 1) iprec)
            else
              let d := 2 * t + 1
              let res := evalD d
              if !res.found then
                if res.insufficientSamples then res else scanT (t + 1)
              else
                -- Check that all `m_req` samples stay within `[-t, t]` with prob `≥ 1/2`:
                -- `m_req · (-ln(psSingle(t / σ_e))) ≤ ln 2`
                let C := Interval.divPos (Interval.ofNat t) sigE iprec
                let sp := psSingle C iprec
                let tailOk : Bool :=
                  if sp.hi ≥ 1 then true
                  else if sp.lo ≤ 0 then false
                  else
                    let negLogSp := Interval.neg (Interval.log sp iprec)
                    if negLogSp.lo ≤ 0 then true
                    else
                      let log2NegLogSp := Interval.log2 negLogSp iprec
                      let log2Prod := Interval.add res.mReqLog2 log2NegLogSp
                      -- `m_req * (-ln sp) ≤ ln 2` iff `log2Prod ≤ log2(ln 2) ≈ -0.5288`
                      log2Prod.lo ≤ (-528 / 1000 : Rat)
                if tailOk then res else scanT (t + 1)
          termination_by tEnd + 1 - t
          scanT tStart

/-! ### Wave 12 — Steiner (`EUROCRYPT 2024`, `arXiv:2402.07852`) Generic-Coordinates
    Algebraic LWE, Binary/Ternary Field-Equation Monomial Collapse, & Hybrid Guess+GB -/

/-- Exact square-free monomial count `∑_{k=0}^{d} C(n, k)` in `n` variables of total degree `≤ d`
modulo binary field equations `x_i² - x_i = 0` (`Steiner EUROCRYPT 2024`, `arXiv:2402.07852` §4.3). -/
def squareFreeMonomials (n d : Nat) : Nat :=
  let rec go (k : Nat) (acc : Nat) : Nat → Nat
    | 0 => acc
    | rem + 1 => go (k + 1) (acc + choose n k) rem
  go 0 0 (d + 1)

/-- Exact count of monomials in `n` variables of total degree `≤ d` with each variable degree
capped at `maxExp` (e.g., `maxExp = 1` for binary `x_i² = x_i`, `maxExp = 2` for ternary
`x_i³ = x_i`), computed by truncated polynomial expansion `(1 + t + … + t^{maxExp})^n mod t^{d+1}`. -/
def boundedDegMonomials (n d maxExp : Nat) : Nat :=
  if maxExp == 1 then squareFreeMonomials n d
  else if maxExp == 0 then 1
  else
    let len := d + 1
    let polyMul (a b : Array Nat) : Array Nat :=
      Id.run do
        let mut out := Array.replicate len 0
        for i in [0 : len] do
          let ai := a[i]!
          if ai ≠ 0 then
            for j in [0 : len - i] do
              out := out.set! (i + j) (out[i + j]! + ai * b[j]!)
        out
    let base : Array Nat :=
      Id.run do
        let mut arr := Array.replicate len 0
        for i in [0 : min len (maxExp + 1)] do
          arr := arr.set! i 1
        arr
    let rec powPoly (b : Array Nat) (e : Nat) (acc : Array Nat) : Array Nat :=
      if e == 0 then acc
      else
        let acc' := if e % 2 == 1 then polyMul acc b else acc
        if e ≤ 1 then acc'
        else powPoly (polyMul b b) (e / 2) acc'
    termination_by e
    let init : Array Nat := (Array.replicate len 0).set! 0 1
    let coeffs := powPoly base n init
    coeffs.foldl (· + ·) 0

/-- Output of **Steiner (`EUROCRYPT 2024`, `arXiv:2402.07852`, Thm. 16, Thm. 20–22, Eqs. 26–28)
Generic-Coordinates Algebraic LWE + Binary/Ternary Field-Equation + Hybrid Guess+GB Estimator
(`arora_steiner`)**. -/
structure SteinerGBResult where
  found : Bool
  /-- Tightest algebraic cost `log₂(rop)` using field-equation monomial collapse + hybrid guessing. -/
  ropLog2 : Interval
  /-- Unconditional generic-coordinates Macaulay bound `log₂(rop_Macaulay)` (zero semi-regularity assumption!). -/
  macaulayRopLog2 : Interval
  /-- Memory `log₂(mem)` at the optimal hybrid config. -/
  memLog2 : Interval
  /-- Optimal number of guessed secret coordinates `k*` (`0` = pure GB). -/
  kGuess : Nat
  /-- Degree of regularity `d_reg` of the reduced system in `n - k*` variables. -/
  dreg : Nat
  /-- Unconditional generic-coordinates Macaulay solving degree (`Steiner Eqs. 26–28`). -/
  sdMacaulay : Nat
  /-- Error polynomial degree `D_E` and secret support degree `D_S` (`0` if unbounded). -/
  errorDegD : Nat
  secretDegD : Nat
  /-- Monomial-collapse savings `log₂ C(n-k+d, d) - log₂ N_mon` in bits from field equations. -/
  fieldEqGainBits : Rat
  deriving Repr

/-- **Steiner (`EUROCRYPT 2024`, `arXiv:2402.07852`) Generic-Coordinates Algebraic LWE +
Binary/Ternary Field-Equation & Hybrid Guess+GB (`2014/1018` §4) Estimator (`arora_steiner`)**:
1. Computes the **unconditional** generic-coordinates Macaulay solving degree (`Thm. 16`,
   `Thm. 21–22`, `Eqs. 26–28`) without any semi-regularity heuristic.
2. Uses exact reduced monomial count `boundedDegMonomials (n - k) d_reg (D_S - 1)` modulo
   secret field equations (`x_i² - x_i = 0` for binary, `x_i³ - x_i = 0` for ternary),
   collapsing the Macaulay matrix size dramatically over standard `C(n + d, d)`.
3. Optimizes hybrid coordinate guessing `k ∈ [0, n)` (`|S|^k · N_mon(n - k, d_reg)^ω`). -/
def estimateSteinerGB (rawParams : LWEParams) (omega : Rat := 2)
    (iprec : Nat := defaultPrec) : SteinerGBResult :=
  let flLog2 (x : Float) : Float := Float.log x / 0.6931471805599453
  let ratToFloat (r : Rat) : Float :=
    let numF := if r.num < 0 then -Float.ofNat (-r.num).toNat else Float.ofNat r.num.toNat
    numF / Float.ofNat r.den
  let p := rawParams.normalize iprec
  let empty : SteinerGBResult :=
    { found := false, ropLog2 := Interval.point 0, macaulayRopLog2 := Interval.point 0,
      memLog2 := Interval.point 0, kGuess := 0, dreg := 0, sdMacaulay := 0,
      errorDegD := 0, secretDegD := 0, fieldEqGainBits := 0 }
  if p.n == 0 || p.q < 2 then empty
  else
    -- Determine error degree `D_E`
    let (dE, mAvail) : (Nat × Nat) :=
      match p.xe.bounds with
      | some (a, b) =>
        let d := (b - a + 1).toNat
        let mC := p.m.getD (min (2 ^ 30) (p.n ^ (min d 6)))
        (d, mC)
      | none =>
        if p.xe.isGaussianLike then
          let sigE := ratToFloat (p.xe.stddevInterval (p.m.getD p.n) iprec).mid
          let mC := p.m.getD (min (2 ^ 24) (p.n * p.n * 16))
          let tF := Float.sqrt (2.0 * Float.log (Float.ofNat (max 2 mC))) * sigE
          let t := max 1 tF.ceil.toUInt64.toNat
          (2 * t + 1, mC)
        else (0, 0)
    if dE < 2 || mAvail ≤ p.n then empty
    else
      let dS : Nat := match p.xs.bounds with
        | some (a, b) => (b - a + 1).toNat
        | none => 0
      -- Exact secret-coordinate entropy per guessed coordinate (`log₂ |S|` or `H_∞` proxy)
      let guessCostPerCoord : Float :=
        if dS ≥ 2 then flLog2 (Float.ofNat dS)
        else
          let sigS := ratToFloat (p.xs.stddevInterval p.n iprec).mid
          max 1.0 (flLog2 (max 2.0 (4.0 * sigS)))
      -- Unconditional Macaulay solving degree (`Steiner 2402.07852`, Thm. 21–22, Eqs. 26–28)
      let macaulaySD (nRem : Nat) : Nat :=
        let sd1 := (nRem + 1) * (dE - 1) + 1
        if dS ≥ 2 then
          let sdExch := if dE < dS then nRem * (dS - 1) + dE else sd1
          let sdSmallS := (nRem + 1) * nRem * (dS - 1) + 1
          min sd1 (min sdExch sdSmallS)
        else sd1
      -- Fast `Float` log₂ C(a, b) via Stirling/sum
      let log2BinomF (a b : Nat) : Float :=
        if b > a then 0.0
        else
          let k := min b (a - b)
          let rec go (i : Nat) (acc : Float) : Float :=
            if i ≥ k then acc
            else go (i + 1) (acc + flLog2 (Float.ofNat (a - i)) - flLog2 (Float.ofNat (i + 1)))
          termination_by k - i
          go 0 0.0
      -- Fast `Float` log₂ of reduced monomial count modulo `x_i^{D_S} = ...`
      -- Exact for `nRem ≤ 96` & `d ≤ 32`, binary-entropy / binomial upper bound for larger `(nRem, d)`.
      let log2MonomialsF (nRem d : Nat) : Float :=
        if nRem == 0 || d == 0 then 0.0
        else if dS == 2 then
          if d ≥ nRem then Float.ofNat nRem
          else if nRem ≤ 96 && d ≤ 32 then
            let cnt := squareFreeMonomials nRem d
            if cnt == 0 then 0.0 else flLog2 (Float.ofNat cnt)
          else
            -- Tight binary-entropy upper envelope for `∑_{k=0}^{d} C(n, k)`
            if 2 * d ≥ nRem then Float.ofNat nRem
            else log2BinomF nRem d + flLog2 (Float.ofNat (nRem - d + 1) / Float.ofNat (max 1 (nRem - 2 * d + 1)))
        else if dS == 3 then
          if d ≥ 2 * nRem then Float.ofNat nRem * flLog2 3.0
          else if nRem ≤ 48 && d ≤ 24 then
            let cnt := boundedDegMonomials nRem d 2
            if cnt == 0 then 0.0 else flLog2 (Float.ofNat cnt)
          else
            min (Float.ofNat nRem * flLog2 3.0) (log2BinomF (nRem + d) d)
        else
          log2BinomF (nRem + d) d
      let omegaF := ratToFloat omega
      -- Evaluate hybrid guess count `k` (`0 ≤ k < p.n`)
      let evalK (k : Nat) : Option (Float × Float × Float × Nat × Nat × Float) :=
        if k ≥ p.n then none
        else
          let nRem := p.n - k
          let dList : List (Nat × Nat) :=
            if dS ≥ 2 && dS ≤ 16 then [(dE, mAvail), (dS, nRem)] else [(dE, mAvail)]
          let precLim := min (2 * nRem + 2) 48
          let dReg := (degreeOfRegularity nRem dList precLim).getD (min precLim (macaulaySD nRem))
          let sdMac := macaulaySD nRem
          let log2NMon := log2MonomialsF nRem dReg
          let log2NFull := log2BinomF (nRem + dReg) dReg
          let log2NMac := log2MonomialsF nRem (min sdMac (if dS == 2 then nRem else sdMac))
          let guessBits := Float.ofNat k * guessCostPerCoord
          let ropF := guessBits + omegaF * log2NMon
          let macF := guessBits + omegaF * log2NMac
          let memF := 2.0 * log2NMon
          let gainF := max 0.0 (omegaF * (log2NFull - log2NMon))
          some (ropF, macF, memF, dReg, sdMac, gainF)
      -- Scan candidate guess counts `k` (coarse grid + fine neighborhood around best)
      let kMax := if p.n ≤ 64 then p.n - 1 else min (p.n - 1) 128
      let step := max 1 (kMax / 16)
      let rec scanK (k : Nat) (best : Option (Nat × Float × Float × Float × Nat × Nat × Float)) :
          Option (Nat × Float × Float × Float × Nat × Nat × Float) :=
        if k > kMax then best
        else
          let nxt := match evalK k with
            | none => best
            | some (r, mc, mm, dr, sd, gn) =>
              match best with
              | none => some (k, r, mc, mm, dr, sd, gn)
              | some (_, br, _, _, _, _, _) => if r < br then some (k, r, mc, mm, dr, sd, gn) else best
          scanK (k + max 1 step) nxt
      termination_by kMax + 1 - k
      match scanK 0 none with
      | none => empty
      | some cBest@(cK, _, _, _, _, _, _) =>
        let loK := if cK > step then cK - step else 0
        let hiK := min kMax (cK + step)
        let rec fineK (k : Nat) (cur : (Nat × Float × Float × Float × Nat × Nat × Float)) :
            (Nat × Float × Float × Float × Nat × Nat × Float) :=
          if k > hiK then cur
          else
            let nxt := match evalK k with
              | none => cur
              | some (r, mc, mm, dr, sd, gn) => if r < cur.2.1 then (k, r, mc, mm, dr, sd, gn) else cur
            fineK (k + 1) nxt
        termination_by hiK + 1 - k
        let (wK, wRop, wMac, wMem, wDreg, wSd, wGain) := fineK loK cBest
        let toIntv (v : Float) : Interval :=
          let qv : Rat := (Int.ofNat (max 0 (v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
          ⟨qv, qv + 1 / 128⟩
        let toRat2 (v : Float) : Rat :=
          (Int.ofNat (max 0 (v * 100.0).floor.toUInt64.toNat) : Rat) / 100
        { found := true
        , ropLog2 := toIntv wRop
        , macaulayRopLog2 := toIntv wMac
        , memLog2 := toIntv wMem
        , kGuess := wK
        , dreg := wDreg
        , sdMacaulay := wSd
        , errorDegD := dE
        , secretDegD := dS
        , fieldEqGainBits := toRat2 wGain }

/-! ### Certified Unbounded (`∀ kGuess < n`) Steiner Field-Equation & Hybrid Guess+GB Checker
    (`Steiner EUROCRYPT 2024`, `arXiv:2402.07852`, §4.3–5, `decide +kernel` compatible) -/

/-- `true` iff `d` has bounded support of cardinality `≤ 2` (binary / centered-binary / sparse-binary),
unlocking Steiner's (`arXiv:2402.07852`, §4.3) square-free field-equation monomial collapse `x_i² = x_i`. -/
def isBinarySecretDist (d : NoiseDist) : Bool :=
  match d.bounds with
  | some (a, b) => decide ((b - a + 1).toNat ≤ 2)
  | none => false

/-- Maximum per-variable degree `ds - 1` (`some (ds - 1)` when `d` has bounded support of size
`ds = (b - a + 1).toNat ≥ 2`, `none` otherwise) in the quotient ring
`𝔽_q[x]/(∏_{c ∈ supp(d)} (x_i - c))` (`x_i² = x_i` for binary `maxExp = 1`, `x_i³ = x_i` for
ternary `maxExp = 2`, degree-`2η` reduction for `centeredBinomial η`). -/
def secretMaxVarExp (d : NoiseDist) : Option Nat :=
  match d.bounds with
  | some (a, b) =>
    let ds := (b - a + 1).toNat
    if ds ≥ 2 then some (ds - 1) else none
  | none => none

/-- Pure List-DP (`decide +kernel` friendly, zero `Array.set!`) exact count of monomials in
`n` variables of total degree `≤ d` with each variable's exponent capped at `maxExp ≥ 1`:
computes `∑_{j=0}^{d} [z^j] (1 + z + … + z^{maxExp})^n`.
When `maxExp = 1`, agrees identically with `squareFreeMonomials n d`; when `maxExp ≥ d`,
agrees identically with `choose (n + d) d`! -/
def boundedVarDegCoeff (maxExp : Nat) (coeffs : List Nat) (j : Nat) : Nat :=
  let loIdx : Nat := if j > maxExp then j - maxExp else 0
  ((coeffs.drop loIdx).take (j - loIdx + 1)).foldl (· + ·) 0

def boundedVarDegStep (maxExp : Nat) (coeffs : List Nat) (j : Nat) : Nat → List Nat
  | 0 => []
  | rem + 1 => boundedVarDegCoeff maxExp coeffs j :: boundedVarDegStep maxExp coeffs (j + 1) rem

def boundedVarDegIter (maxExp d : Nat) : Nat → List Nat → List Nat
  | 0, coeffs => coeffs
  | m + 1, coeffs => boundedVarDegIter maxExp d m (boundedVarDegStep maxExp coeffs 0 (d + 1))

def boundedVarDegMonomialsList (n d maxExp : Nat) : Nat :=
  if maxExp == 0 then 1
  else if maxExp == 1 then squareFreeMonomials n d
  else (boundedVarDegIter maxExp d n (1 :: List.replicate d 0)).foldl (· + ·) 0

/-- Exact degree-`≤ dreg` monomial count in `nRem` remaining variables modulo secret field
equations (`maxExpOpt = some maxExp` gives `boundedVarDegMonomialsList nRem dreg maxExp`,
capturing binary `maxExp = 1`, ternary `maxExp = 2`, and `B_η` `maxExp = 2η`; `none` gives
unrestricted `choose (nRem + dreg) dreg`). -/
def monomialCount (maxExpOpt : Option Nat) (nRem dreg : Nat) : Nat :=
  match maxExpOpt with
  | none => choose (nRem + dreg) dreg
  | some maxExp => boundedVarDegMonomialsList nRem dreg maxExp

/-- Secret field/support equations `(d_S, nRem)` on `nRem` remaining variables (included
unconditionally whenever `p.xs` has bounded support `d_S ≥ 2`, justified by
`arora_secret_polynomial_vanishes` without needing `xsLeXe`). -/
def equationsForSecretAt (p : LWEParams) (nRem : Nat) (iprec : Nat := defaultPrec) :
    List (Nat × Nat) :=
  match p.xs.bounds with
  | some (a, b) =>
    let ds := (b - a + 1).toNat
    if ds ≥ 2 then [(ds, nRem)] else []
  | none =>
    if p.xsLeXe iprec && p.xs.isGaussianLike then
      let s := p.xs.stddevInterval p.n iprec
      let c := (Interval.ratCeil (3 * s.hi)).toNat
      [(2 * c + 1, nRem)]
    else []

/-- Exact degree-`≤ d` monomial count for `.blockBinary numBlocks blockLen` secrets in the
block-simplex quotient ring (`x_{r,j}² = x_{r,j}`, `x_{r,u} x_{r,v} = 0` for `u ≠ v`, and
`∑_{j=1}^{blockLen} x_{r,j} = 1`): computes `∑_{j=0}^{min d numBlocks} C(numBlocks, j) · (blockLen - 1)^j`. -/
def blockBinaryMonomials (numBlocks blockLen d : Nat) : Nat :=
  let lim := min d numBlocks
  let rec go (j acc : Nat) : Nat → Nat
    | 0 => acc
    | rem + 1 =>
      go (j + 1) (acc + choose numBlocks j * ((blockLen - 1) ^ j)) rem
  go 0 0 (lim + 1)

/-- Exact bounded-noise equation system `((d_E, mCap) :: dn)` on `nRem = p.n - kGuess` variables. -/
def boundedEquationsAt (p : LWEParams) (nRem : Nat) (iprec : Nat := defaultPrec) :
    Option (List (Nat × Nat)) :=
  match p.xe.bounds with
  | none => none
  | some (a, b) =>
    let d : Nat := (b - a + 1).toNat
    if d == 0 then none
    else
      let dn := equationsForSecretAt p nRem iprec
      let nd := choose (nRem + d) d
      let mCap : Nat :=
        match p.m with
        | none => nd
        | some mLim => min mLim nd
      some ((d, mCap) :: dn)

/-- Fast `O(d)` evaluation of `monomialCount maxExpOpt nRem d` given a precomputed polynomial
coefficient table `coeffs = boundedVarDegIter maxExp dMax nRem (1 :: List.replicate dMax 0)`:
when `maxExpOpt = some maxExp` with `maxExp ≥ 2` and `d ≤ dMax`, sums `coeffs.take (d + 1)` in
`O(d)` additions; otherwise falls back to `monomialCount maxExpOpt nRem d`. -/
def monomialCountWithTable (maxExpOpt : Option Nat) (dMax : Nat) (coeffs : List Nat)
    (nRem d : Nat) : Nat :=
  match maxExpOpt with
  | none => choose (nRem + d) d
  | some maxExp =>
    if maxExp ≥ 2 && d ≤ dMax then
      (coeffs.take (d + 1)).foldl (· + ·) 0
    else
      boundedVarDegMonomialsList nRem d maxExp

/-- Minimal truncation degree `d ∈ [dCur, prec]` whose monomial count already achieves
`targetBits`, pre-filtering by `choose (nRem + dCur) dCur` before evaluating bounded-degree DP. -/
def findTargetRegDegree (maxExpOpt : Option Nat) (nRem prec iprec : Nat)
    (targetBits guessBits omega : Rat) (dCur : Nat) : Nat :=
  if dCur ≥ prec then prec
  else
    let ub := choose (nRem + dCur) dCur
    if ub == 0 ||
        !decide (targetBits ≤ guessBits + omega * ((Nat.log2 ub + 1 : Nat) : Rat)) ||
        !decide (targetBits ≤ guessBits + (Interval.scaleNonneg omega (Interval.log2 (Interval.ofNat ub) iprec)).lo) then
      findTargetRegDegree maxExpOpt nRem prec iprec targetBits guessBits omega (dCur + 1)
    else
      let mon := monomialCount maxExpOpt nRem dCur
      if mon > 0 &&
          decide (targetBits ≤ guessBits + omega * ((Nat.log2 mon + 1 : Nat) : Rat)) &&
          decide (targetBits ≤ guessBits + (Interval.scaleNonneg omega (Interval.log2 (Interval.ofNat mon) iprec)).lo) then
        dCur
      else
        findTargetRegDegree maxExpOpt nRem prec iprec targetBits guessBits omega (dCur + 1)
termination_by prec - dCur

/-- Fast `O(dMax)`-table version of `findTargetRegDegree` using `monomialCountWithTable`. -/
def findTargetRegDegreeWithTable (maxExpOpt : Option Nat) (dMax : Nat) (coeffs : List Nat)
    (nRem prec iprec : Nat) (targetBits guessBits omega : Rat) (dCur : Nat) : Nat :=
  if dCur ≥ prec then prec
  else
    let ub := choose (nRem + dCur) dCur
    if ub == 0 ||
        !decide (targetBits ≤ guessBits + omega * ((Nat.log2 ub + 1 : Nat) : Rat)) ||
        !decide (targetBits ≤ guessBits + (Interval.scaleNonneg omega (Interval.log2 (Interval.ofNat ub) iprec)).lo) then
      findTargetRegDegreeWithTable maxExpOpt dMax coeffs nRem prec iprec targetBits guessBits omega (dCur + 1)
    else
      let mon := monomialCountWithTable maxExpOpt dMax coeffs nRem dCur
      if mon > 0 &&
          decide (targetBits ≤ guessBits + omega * ((Nat.log2 mon + 1 : Nat) : Rat)) &&
          decide (targetBits ≤ guessBits + (Interval.scaleNonneg omega (Interval.log2 (Interval.ofNat mon) iprec)).lo) then
        dCur
      else
        findTargetRegDegreeWithTable maxExpOpt dMax coeffs nRem prec iprec targetBits guessBits omega (dCur + 1)
termination_by prec - dCur

/-- Single-`k` check for `certifySteinerHybridGBLowerBound` using precomputed `coeffs` at `nRem = p.n - k`. -/
def checkSteinerHybridOneK (p : LWEParams) (maxExpOpt : Option Nat)
    (targetBits hSplitBits guessScale omega : Rat)
    (prec iprec dMax : Nat) (coeffs : List Nat) (k : Nat) : Bool :=
  if k ≥ p.n then true
  else
    let guessBits : Rat := guessScale * (k : Rat) * hSplitBits
    if targetBits ≤ guessBits then true
    else
      let nRem := p.n - k
      match boundedEquationsAt p nRem iprec with
      | none => false
      | some D =>
        let dCap : Nat := findTargetRegDegreeWithTable maxExpOpt dMax coeffs nRem prec iprec targetBits guessBits omega (min 1 prec)
        let dCheck : Nat := (degreeOfRegularity nRem D dCap).getD dCap
        let mon := monomialCountWithTable maxExpOpt dMax coeffs nRem dCheck
        if mon == 0 then false
        else
          let log2Mon := Interval.log2 (Interval.ofNat mon) iprec
          let ropLo : Rat := guessBits + (Interval.scaleNonneg omega log2Mon).lo
          decide (targetBits ≤ ropLo)

/-- Downward loop over `kGuess = k` down to `0`, stepping `coeffs` from `nRem = p.n - (kPrev + 1)` to
`nRem + 1 = p.n - kPrev` with a single `boundedVarDegStep` (`O(n)` steps total instead of `O(kLim · n · d)`!). -/
def checkSteinerHybridKDown (p : LWEParams) (maxExpOpt : Option Nat)
    (targetBits hSplitBits guessScale omega : Rat)
    (prec iprec dMax : Nat) (coeffs : List Nat) : Nat → Bool
  | 0 =>
    checkSteinerHybridOneK p maxExpOpt targetBits hSplitBits guessScale omega prec iprec dMax coeffs 0
  | kPrev + 1 =>
    if !checkSteinerHybridOneK p maxExpOpt targetBits hSplitBits guessScale omega prec iprec dMax coeffs (kPrev + 1) then
      false
    else
      let nextCoeffs : List Nat :=
        if kPrev + 1 ≥ p.n then coeffs
        else match maxExpOpt with
          | some maxExp =>
            if maxExp ≥ 2 then boundedVarDegStep maxExp coeffs 0 (dMax + 1) else []
          | none => []
      checkSteinerHybridKDown p maxExpOpt targetBits hSplitBits guessScale omega
        prec iprec dMax nextCoeffs kPrev

/-- **Certified Unbounded (`∀ kGuess < n`) Steiner Field-Equation & Hybrid Guess+GB Lower-Bound Checker**
(`Steiner EUROCRYPT 2024`, `arXiv:2402.07852`, §4.3–5, `decide +kernel` compatible):
Certifies across ALL hybrid secret-guessing counts `0 ≤ kGuess < p.n` and ALL valid regularity
degrees `dreg` that `guessScale · kGuess · hSplit + ω · log₂(monomialCount (secretMaxVarExp p.xs) (n - kGuess) dreg) ≥ targetBits`
— capturing binary (`x_i² = x_i`), ternary (`x_i³ = x_i`), and arbitrary bounded-support secret
quotient rings (`∏_{c ∈ supp(χ_s)} (x_i - c) = 0`)! -/
def certifySteinerHybridGBLowerBound (rawParams : LWEParams)
    (targetBits hSplitBits : Rat) (guessScale : Rat := 1)
    (omega : Rat := 2) (precOpt : Option Nat := none)
    (iprec : Nat := defaultPrec) : Bool :=
  if omega < 0 || hSplitBits ≤ 0 || guessScale ≤ 0 then false
  else
    let p := rawParams.normalize iprec
    if p.n == 0 then false
    else
      match p.xe.bounds with
      | none => false
      | some (a, b) =>
        if (b - a + 1).toNat == 0 then false
        else
          let prec := precOpt.getD (min (2 * p.n) 64)
          let maxExpOpt := secretMaxVarExp p.xs
          let kCutNat : Nat :=
            (Interval.ratCeil (max 0 (targetBits / (guessScale * hSplitBits)))).toNat
          let kLim : Nat := min (p.n - 1) kCutNat
          let cutoffOk : Bool :=
            kLim == p.n - 1 ||
            decide (targetBits ≤ guessScale * ((kLim + 1 : Nat) : Rat) * hSplitBits)
          let nRemInit : Nat := p.n - kLim
          let dMax : Nat := findTargetRegDegree maxExpOpt nRemInit prec iprec targetBits 0 omega (min 1 prec)
          let initCoeffs : List Nat :=
            match maxExpOpt with
            | some maxExp =>
              if maxExp ≥ 2 then boundedVarDegIter maxExp dMax nRemInit (1 :: List.replicate dMax 0)
              else []
            | none => []
          cutoffOk &&
            checkSteinerHybridKDown p maxExpOpt targetBits hSplitBits guessScale omega
              prec iprec dMax initCoeffs kLim

/-- **Boundary-Complete (`∀ kGuess ≤ p.n`) Steiner Field-Equation & Hybrid Guess+GB Lower-Bound Checker**:
Extends `certifySteinerHybridGBLowerBound` with the pure secret-guessing boundary `kGuess = p.n`
(`targetBits ≤ guessScale * p.n * hSplitBits`). -/
def certifySteinerHybridGBFullLowerBound (rawParams : LWEParams)
    (targetBits hSplitBits : Rat) (guessScale : Rat := 1)
    (omega : Rat := 2) (precOpt : Option Nat := none)
    (iprec : Nat := defaultPrec) : Bool :=
  let p := rawParams.normalize iprec
  decide (targetBits ≤ guessScale * (p.n : Rat) * hSplitBits) &&
    certifySteinerHybridGBLowerBound rawParams targetBits hSplitBits guessScale omega precOpt iprec

/-- Single-`k` check for `certifyAssumptionFreeAlgebraicLowerBound` at exact error-equation degree `dErr`. -/
def checkAssumptionFreeOneK (p : LWEParams) (maxExpOpt : Option Nat)
    (targetBits hSplitBits guessScale omega : Rat)
    (iprec dErr : Nat) (coeffs : List Nat) (k : Nat) : Bool :=
  if k ≥ p.n then true
  else
    let guessBits : Rat := guessScale * (k : Rat) * hSplitBits
    if targetBits ≤ guessBits then true
    else
      let nRem := p.n - k
      let mon := monomialCountWithTable maxExpOpt dErr coeffs nRem dErr
      if mon == 0 then false
      else
        let log2Mon := Interval.log2 (Interval.ofNat mon) iprec
        let ropLo : Rat := guessBits + (Interval.scaleNonneg omega log2Mon).lo
        decide (targetBits ≤ ropLo)

/-- Downward `O(n)` table loop for `certifyAssumptionFreeAlgebraicLowerBound`. -/
def checkAssumptionFreeKDown (p : LWEParams) (maxExpOpt : Option Nat)
    (targetBits hSplitBits guessScale omega : Rat)
    (iprec dErr : Nat) (coeffs : List Nat) : Nat → Bool
  | 0 =>
    checkAssumptionFreeOneK p maxExpOpt targetBits hSplitBits guessScale omega iprec dErr coeffs 0
  | kPrev + 1 =>
    if !checkAssumptionFreeOneK p maxExpOpt targetBits hSplitBits guessScale omega iprec dErr coeffs (kPrev + 1) then
      false
    else
      let nextCoeffs : List Nat :=
        if kPrev + 1 ≥ p.n then coeffs
        else match maxExpOpt with
          | some maxExp =>
            if maxExp ≥ 2 then boundedVarDegStep maxExp coeffs 0 (dErr + 1) else []
          | none => []
      checkAssumptionFreeKDown p maxExpOpt targetBits hSplitBits guessScale omega
        iprec dErr nextCoeffs kPrev

/-- **Assumption-Free Macaulay Solving-Degree Algebraic Lower-Bound Checker (`∀ kGuess ≤ p.n, ∀ d_solv ≥ d_E`)**:
Requires **ZERO semi-regularity / Hilbert-series heuristic assumption**: since every Arora-Ge LWE
sample equation `∏_{c ∈ supp(χ_e)} (b_i - ⟨a_i, x⟩ - c) = 0` has exact degree `d_E = |supp(χ_e)|`,
any algebraic/Macaulay/Gröbner-basis solver at degree `d_solv ≥ d_E` in `p.n - kGuess` remaining
variables operates on at least `monomialCount (secretMaxVarExp p.xs) (p.n - kGuess) d_E` monomials! -/
def certifyAssumptionFreeAlgebraicLowerBound (rawParams : LWEParams)
    (targetBits hSplitBits : Rat) (guessScale : Rat := 1)
    (omega : Rat := 2) (iprec : Nat := defaultPrec) : Bool :=
  if omega < 0 || hSplitBits ≤ 0 || guessScale ≤ 0 then false
  else
    let p := rawParams.normalize iprec
    if p.n == 0 || !decide (targetBits ≤ guessScale * (p.n : Rat) * hSplitBits) then false
    else
      match p.xe.bounds with
      | none => false
      | some (a, b) =>
        let dErr : Nat := (b - a + 1).toNat
        if dErr == 0 then false
        else
          let maxExpOpt := secretMaxVarExp p.xs
          let kCutNat : Nat :=
            (Interval.ratCeil (max 0 (targetBits / (guessScale * hSplitBits)))).toNat
          let kLim : Nat := min (p.n - 1) kCutNat
          let cutoffOk : Bool :=
            kLim == p.n - 1 ||
            decide (targetBits ≤ guessScale * ((kLim + 1 : Nat) : Rat) * hSplitBits)
          let nRemInit : Nat := p.n - kLim
          let initCoeffs : List Nat :=
            match maxExpOpt with
            | some maxExp =>
              if maxExp ≥ 2 then boundedVarDegIter maxExp dErr nRemInit (1 :: List.replicate dErr 0)
              else []
            | none => []
          cutoffOk &&
            checkAssumptionFreeKDown p maxExpOpt targetBits hSplitBits guessScale omega
              iprec dErr initCoeffs kLim

/-! ### Wave 23 — Tail-Cut Gaussian-Error Algebraic Lower-Bound Checker (`∀ kGuess ≤ p.n, ∀ B ≥ 0, ∀ dSolv ≥ 2B + 1`) -/

/-- `true` iff `d` is a centered discrete Gaussian distribution (`.discreteGaussian _ 0` or
`.discreteGaussianAlpha _ _ 0`), for which Poisson summation (`AroraGBTheory.discreteGaussian_abs_le_prob_le`)
guarantees the exact peak-density bound `Pr[|e| ≤ B] ≤ (2B + 1) / (√(2π) σ)` for every `B : ℕ`. -/
def isDiscreteGaussian : NoiseDist → Bool
  | .discreteGaussian _ μ => μ == 0
  | .discreteGaussianAlpha _ _ μ => μ == 0
  | _ => false

/-- Precompute certified lower bounds on `log₂(wLo / (2B + 1))` for `B = bCur .. bCur + fuel - 1`
where `2B + 1 < wLo`. -/
def buildTailCutAmpTable (wLo : Rat) (iprec bCur : Nat) : Nat → List Rat
  | 0 => []
  | rem + 1 =>
    let denom : Rat := ((2 * bCur + 1 : Nat) : Rat)
    let entry : Rat :=
      if denom < wLo then
        max 0 (Interval.log2 (Interval.point (wLo / denom)) iprec).lo
      else 0
    entry :: buildTailCutAmpTable wLo iprec (bCur + 1) rem

/-- Scan tail-cut half-width `B = bCur, bCur + 1, …` up to `bMax`:
- If `monomialCount` at degree `2 * bCur + 1` already achieves `targetBits`, then by degree
  monotonicity of `natMonomialCount`, ALL `B ≥ bCur` and ALL `dSolv ≥ 2 * B + 1` are certified!
- Otherwise, if `2 * bCur + 1 < wLo` and the sample-survival amplification bound `ampLo` at `bCur`
  achieves `targetBits`, advance to `bCur + 1`. -/
def checkTailCutScanB (maxExpOpt : Option Nat) (dMax nRem iprec : Nat)
    (coeffs : List Nat) (ampTable : List Rat)
    (targetBits guessBits omega ampScale wLo : Rat) (bCur : Nat) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    let dCur : Nat := 2 * bCur + 1
    let denom : Rat := (dCur : Rat)
    let ampOk : Bool :=
      decide (denom < wLo) &&
      decide (targetBits ≤ guessBits + ampScale * (nRem : Rat) * ampTable.getD bCur 0)
    if ampOk then
      checkTailCutScanB maxExpOpt dMax nRem iprec coeffs ampTable
        targetBits guessBits omega ampScale wLo (bCur + 1) rem
    else
      let mon := monomialCountWithTable maxExpOpt dMax coeffs nRem dCur
      if mon == 0 then false
      else
        let log2Mon := Interval.log2 (Interval.ofNat mon) iprec
        let monLo : Rat := (Interval.scaleNonneg omega log2Mon).lo
        decide (targetBits ≤ guessBits + monLo)

/-- Single-`k` check for `certifyTailCutGaussianAlgebraicLowerBound` at `nRem = p.n - k`. -/
def checkTailCutOneK (p : LWEParams) (maxExpOpt : Option Nat)
    (targetBits hSplitBits guessScale omega ampScale wLo : Rat)
    (iprec dMax bFuel : Nat) (ampTable : List Rat) (coeffs : List Nat) (k : Nat) : Bool :=
  if k ≥ p.n then true
  else
    let guessBits : Rat := guessScale * (k : Rat) * hSplitBits
    if targetBits ≤ guessBits then true
    else
      let nRem := p.n - k
      checkTailCutScanB maxExpOpt dMax nRem iprec coeffs ampTable
        targetBits guessBits omega ampScale wLo 0 bFuel

/-- Downward `O(n)` table loop over `kGuess` for `certifyTailCutGaussianAlgebraicLowerBound`. -/
def checkTailCutKDown (p : LWEParams) (maxExpOpt : Option Nat)
    (targetBits hSplitBits guessScale omega ampScale wLo : Rat)
    (iprec dMax bFuel : Nat) (ampTable : List Rat) (coeffs : List Nat) : Nat → Bool
  | 0 =>
    checkTailCutOneK p maxExpOpt targetBits hSplitBits guessScale omega ampScale wLo
      iprec dMax bFuel ampTable coeffs 0
  | kPrev + 1 =>
    if !checkTailCutOneK p maxExpOpt targetBits hSplitBits guessScale omega ampScale wLo
        iprec dMax bFuel ampTable coeffs (kPrev + 1) then
      false
    else
      let nextCoeffs : List Nat :=
        if kPrev + 1 ≥ p.n then coeffs
        else match maxExpOpt with
          | some maxExp =>
            if maxExp ≥ 2 then boundedVarDegStep maxExp coeffs 0 (dMax + 1) else []
          | none => []
      checkTailCutKDown p maxExpOpt targetBits hSplitBits guessScale omega ampScale wLo
        iprec dMax bFuel ampTable nextCoeffs kPrev

/-- **Certified Tail-Cut Gaussian-Error Algebraic Lower-Bound Checker
(`∀ kGuess ≤ p.n, ∀ B : ℕ, ∀ dSolv ≥ 2B + 1`, `decide +kernel` compatible)**:
Certifies algebraic / Arora-Ge / Gröbner-basis attacks on unbounded discrete-Gaussian LWE
instances (`Frodo`, `TFHE`, `HEStd`, `HElib`, etc.) across ALL hybrid secret-guessing counts
`0 ≤ kGuess ≤ p.n`, ALL error tail-cut half-widths `B ≥ 0` (`|e_i| ≤ B`, equation degree `2B + 1`),
and ALL solving degrees `dSolv ≥ 2B + 1`! -/
def certifyTailCutGaussianAlgebraicLowerBound (rawParams : LWEParams)
    (targetBits hSplitBits : Rat) (guessScale : Rat := 1)
    (omega : Rat := 2) (ampScale : Rat := 1)
    (iprec : Nat := defaultPrec) : Bool :=
  if omega < 0 || hSplitBits ≤ 0 || guessScale ≤ 0 || ampScale < 0 then false
  else
    let p := rawParams.normalize iprec
    if p.n == 0 || !isDiscreteGaussian p.xe || !decide (targetBits ≤ guessScale * (p.n : Rat) * hSplitBits) then false
    else
      let sigEI := p.xe.stddevInterval (p.m.getD p.n) iprec
      if sigEI.lo ≤ 0 then false
      else
        let wLo : Rat := (Interval.mulRound Interval.sqrtTwoPi sigEI iprec).lo
        let maxExpOpt := secretMaxVarExp p.xs
        let kCutNat : Nat :=
          (Interval.ratCeil (max 0 (targetBits / (guessScale * hSplitBits)))).toNat
        let kLim : Nat := min (p.n - 1) kCutNat
        let cutoffOk : Bool :=
          kLim == p.n - 1 ||
          decide (targetBits ≤ guessScale * ((kLim + 1 : Nat) : Rat) * hSplitBits)
        let nRemInit : Nat := p.n - kLim
        let dCapSearch : Nat := min (2 * p.n + 1) 129
        let dRaw : Nat := findTargetRegDegree maxExpOpt nRemInit dCapSearch iprec targetBits 0 omega 1
        let dMax : Nat := if dRaw % 2 == 1 then dRaw else dRaw + 1
        let wBMax : Nat := (Interval.ratCeil (max 0 wLo)).toNat / 2 + 1
        let bFuel : Nat := max (dMax / 2 + 2) (wBMax + 2)
        let dTableMax : Nat := 2 * bFuel + 1
        let ampTable : List Rat := buildTailCutAmpTable wLo iprec 0 wBMax
        let initCoeffs : List Nat :=
          match maxExpOpt with
          | some maxExp =>
            if maxExp ≥ 2 then boundedVarDegIter maxExp dTableMax nRemInit (1 :: List.replicate dTableMax 0)
            else []
          | none => []
        cutoffOk &&
          checkTailCutKDown p maxExpOpt targetBits hSplitBits guessScale omega ampScale wLo
            iprec dTableMax bFuel ampTable initCoeffs kLim

/-- Exact finite-sample (`p.m = some mLim` or `none`) bounded-noise equation system of tail-cut
degree `2B + 1` (`|e_r| ≤ B`) on `nRem = p.n - kGuess` remaining secret variables. -/
def tailCutBoundedEquationsAt (p : LWEParams) (B nRem : Nat) (iprec : Nat := defaultPrec) :
    List (Nat × Nat) :=
  let d : Nat := 2 * B + 1
  let dn := equationsForSecretAt p nRem iprec
  let nd := choose (nRem + d) d
  let mCap : Nat :=
    match p.m with
    | none => nd
    | some mLim => min mLim nd
  (d, mCap) :: dn

/-- Scan tail-cut half-width `B = bCur, bCur + 1, …` up to `bFuel` using finite-sample (`p.m`)
Hilbert regularity degree `degreeOfRegularity` on intermediate widths `B` before assumption-free
monomial count `monomialCountWithTable maxExpOpt dMax coeffs nRem (2 * bCur + 1)` closes all `B ≥ bCur`. -/
def checkFiniteSampleTailCutScanB (p : LWEParams) (maxExpOpt : Option Nat)
    (dMax nRem prec iprec : Nat) (coeffs : List Nat) (ampTable : List Rat)
    (targetBits guessBits omega ampScale wLo : Rat) (bCur : Nat) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    let dCur : Nat := 2 * bCur + 1
    let denom : Rat := (dCur : Rat)
    let ampOk : Bool :=
      decide (denom < wLo) &&
      decide (targetBits ≤ guessBits + ampScale * (nRem : Rat) * ampTable.getD bCur 0)
    if ampOk then
      checkFiniteSampleTailCutScanB p maxExpOpt dMax nRem prec iprec coeffs ampTable
        targetBits guessBits omega ampScale wLo (bCur + 1) rem
    else
      let monRaw := monomialCountWithTable maxExpOpt dMax coeffs nRem dCur
      let rawOk : Bool :=
        monRaw > 0 &&
        decide (targetBits ≤ guessBits + (Interval.scaleNonneg omega (Interval.log2 (Interval.ofNat monRaw) iprec)).lo)
      if rawOk then
        true
      else
        let D := tailCutBoundedEquationsAt p bCur nRem iprec
        let dCap : Nat := findTargetRegDegreeWithTable maxExpOpt dMax coeffs nRem prec iprec targetBits guessBits omega (min 1 prec)
        let dCheck : Nat := (degreeOfRegularity nRem D dCap).getD dCap
        let mon := monomialCountWithTable maxExpOpt dMax coeffs nRem dCheck
        let hilbOk : Bool :=
          mon > 0 &&
          decide (targetBits ≤ guessBits + (Interval.scaleNonneg omega (Interval.log2 (Interval.ofNat mon) iprec)).lo)
        if hilbOk then
          checkFiniteSampleTailCutScanB p maxExpOpt dMax nRem prec iprec coeffs ampTable
            targetBits guessBits omega ampScale wLo (bCur + 1) rem
        else
          false

/-- Single-`k` check for `certifyFiniteSampleTailCutGBLowerBound` at `nRem = p.n - k`. -/
def checkFiniteSampleTailCutOneK (p : LWEParams) (maxExpOpt : Option Nat)
    (targetBits hSplitBits guessScale omega ampScale wLo : Rat)
    (prec iprec dMax bFuel : Nat) (ampTable : List Rat) (coeffs : List Nat) (k : Nat) : Bool :=
  if k ≥ p.n then true
  else
    let guessBits : Rat := guessScale * (k : Rat) * hSplitBits
    if targetBits ≤ guessBits then true
    else
      let nRem := p.n - k
      checkFiniteSampleTailCutScanB p maxExpOpt dMax nRem prec iprec coeffs ampTable
        targetBits guessBits omega ampScale wLo 0 bFuel

/-- Downward `O(n)` table loop over `kGuess` for `certifyFiniteSampleTailCutGBLowerBound`. -/
def checkFiniteSampleTailCutKDown (p : LWEParams) (maxExpOpt : Option Nat)
    (targetBits hSplitBits guessScale omega ampScale wLo : Rat)
    (prec iprec dMax bFuel : Nat) (ampTable : List Rat) (coeffs : List Nat) : Nat → Bool
  | 0 =>
    checkFiniteSampleTailCutOneK p maxExpOpt targetBits hSplitBits guessScale omega ampScale wLo
      prec iprec dMax bFuel ampTable coeffs 0
  | kPrev + 1 =>
    if !checkFiniteSampleTailCutOneK p maxExpOpt targetBits hSplitBits guessScale omega ampScale wLo
        prec iprec dMax bFuel ampTable coeffs (kPrev + 1) then
      false
    else
      let nextCoeffs : List Nat :=
        if kPrev + 1 ≥ p.n then coeffs
        else match maxExpOpt with
          | some maxExp =>
            if maxExp ≥ 2 then boundedVarDegStep maxExp coeffs 0 (dMax + 1) else []
          | none => []
      checkFiniteSampleTailCutKDown p maxExpOpt targetBits hSplitBits guessScale omega ampScale wLo
        prec iprec dMax bFuel ampTable nextCoeffs kPrev

/-- **Finite-Sample (`p.m = some mLim`) Tail-Cut Gaussian-Error Gröbner-Basis Lower-Bound Checker
(`∀ kGuess ≤ p.n, ∀ B : ℕ, ∀ dSolv ≥ 2B + 1`, `decide +kernel` compatible)**:
Tightens `certifyTailCutGaussianAlgebraicLowerBound` on sample-capped discrete-Gaussian LWE
instances (`Frodo640` with `m = 656`, `Frodo976`, `Frodo1344`, finite-`m` LWR source LWEs, etc.)
by enforcing `p.m`'s finite equation count `min mLim C(nRem + 2B + 1, 2B + 1)` via
`tailCutBoundedEquationsAt` on intermediate tail-cut half-widths `B` before assumption-free
monomial count closes all `B ≥ bCut`! -/
def certifyFiniteSampleTailCutGBLowerBound (rawParams : LWEParams)
    (targetBits hSplitBits : Rat) (guessScale : Rat := 1)
    (omega : Rat := 2) (ampScale : Rat := 1)
    (precOpt : Option Nat := none)
    (iprec : Nat := defaultPrec) : Bool :=
  if omega < 0 || hSplitBits ≤ 0 || guessScale ≤ 0 || ampScale < 0 then false
  else
    let p := rawParams.normalize iprec
    if p.n == 0 || !isDiscreteGaussian p.xe || !decide (targetBits ≤ guessScale * (p.n : Rat) * hSplitBits) then false
    else
      let sigEI := p.xe.stddevInterval (p.m.getD p.n) iprec
      if sigEI.lo ≤ 0 then false
      else
        let prec := precOpt.getD (min (2 * p.n) 64)
        let wLo : Rat := (Interval.mulRound Interval.sqrtTwoPi sigEI iprec).lo
        let maxExpOpt := secretMaxVarExp p.xs
        let kCutNat : Nat :=
          (Interval.ratCeil (max 0 (targetBits / (guessScale * hSplitBits)))).toNat
        let kLim : Nat := min (p.n - 1) kCutNat
        let cutoffOk : Bool :=
          kLim == p.n - 1 ||
          decide (targetBits ≤ guessScale * ((kLim + 1 : Nat) : Rat) * hSplitBits)
        let nRemInit : Nat := p.n - kLim
        let dCapSearch : Nat := max prec (min (2 * p.n + 1) 129)
        let dRaw : Nat := findTargetRegDegree maxExpOpt nRemInit dCapSearch iprec targetBits 0 omega 1
        let dMax : Nat := if dRaw % 2 == 1 then dRaw else dRaw + 1
        let wBMax : Nat := (Interval.ratCeil (max 0 wLo)).toNat / 2 + 1
        let bFuel : Nat := max (dMax / 2 + 2) (wBMax + 2)
        let dTableMax : Nat := max dRaw (2 * bFuel + 1)
        let ampTable : List Rat := buildTailCutAmpTable wLo iprec 0 wBMax
        let initCoeffs : List Nat :=
          match maxExpOpt with
          | some maxExp =>
            if maxExp ≥ 2 then boundedVarDegIter maxExp dTableMax nRemInit (1 :: List.replicate dTableMax 0)
            else []
          | none => []
        cutoffOk &&
          checkFiniteSampleTailCutKDown p maxExpOpt targetBits hSplitBits guessScale omega ampScale wLo
            prec iprec dTableMax bFuel ampTable initCoeffs kLim

/-! ### Wave 24 — Exact `.blockBinary` Block-Simplex Quotient Algebraic Checker
    (`∀ kGuess ≤ numBlocks, ∀ B : ℕ, ∀ dSolv ≥ 2B + 1`, `decide +kernel` compatible) -/

/-- Scan tail-cut half-width `B = bCur, bCur + 1, …` for `.blockBinary numBlocks blockLen`
using exact block-simplex quotient monomials `blockBinaryMonomials kRem blockLen (2B + 1)`
instead of overcounting via `squareFreeMonomials`! -/
def checkBlockBinaryTailCutScanB (kRem blockLen iprec : Nat)
    (ampTable : List Rat) (targetBits guessBits omega ampScale wLo : Rat) (bCur : Nat) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    let dCur : Nat := 2 * bCur + 1
    let denom : Rat := (dCur : Rat)
    let ampOk : Bool :=
      decide (denom < wLo) &&
      decide (targetBits ≤ guessBits + ampScale * ((kRem * (blockLen - 1) : Nat) : Rat) * ampTable.getD bCur 0)
    if ampOk then
      checkBlockBinaryTailCutScanB kRem blockLen iprec ampTable targetBits guessBits omega ampScale wLo (bCur + 1) rem
    else
      let mon := blockBinaryMonomials kRem blockLen dCur
      if mon == 0 then false
      else
        let log2Mon := Interval.log2 (Interval.ofNat mon) iprec
        let monLo : Rat := (Interval.scaleNonneg omega log2Mon).lo
        decide (targetBits ≤ guessBits + monLo)

/-- Loop over guessed blocks `k = kStart .. kLim` for `.blockBinary numBlocks blockLen`. -/
def checkBlockBinaryTailCutLoopK (numBlocks blockLen iprec bFuel : Nat)
    (ampTable : List Rat) (targetBits hBlockBits guessScale omega ampScale wLo : Rat) (k : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let guessBits : Rat := guessScale * (k : Rat) * hBlockBits
    let okHere : Bool :=
      if k ≥ numBlocks then decide (targetBits ≤ guessBits)
      else if targetBits ≤ guessBits then true
      else
        checkBlockBinaryTailCutScanB (numBlocks - k) blockLen iprec ampTable
          targetBits guessBits omega ampScale wLo 0 bFuel
    if okHere then
      checkBlockBinaryTailCutLoopK numBlocks blockLen iprec bFuel ampTable
        targetBits hBlockBits guessScale omega ampScale wLo (k + 1) rem
    else false

/-- **Exact `.blockBinary` Block-Simplex Quotient Algebraic Lower-Bound Checker
(`∀ kGuess ≤ numBlocks, ∀ B : ℕ, ∀ dSolv ≥ 2B + 1`, `decide +kernel` compatible)**:
Uses the exact `.blockBinary` quotient-ring monomial count `blockBinaryMonomials (numBlocks - kGuess) blockLen dSolv`
modulo `x_{r,j}² = x_{r,j}`, `x_{r,u} x_{r,v} = 0` (`u ≠ v`), and `∑_j x_{r,j} = 1`
(never overcounting via `squareFreeMonomials`!) and exact per-block entropy `hBlockBits ≤ log₂ blockLen`! -/
def certifyBlockBinaryTailCutGBLowerBound (rawParams : LWEParams)
    (numBlocks blockLen : Nat) (targetBits hBlockBits : Rat)
    (guessScale : Rat := 1) (omega : Rat := 2) (ampScale : Rat := 1)
    (iprec : Nat := defaultPrec) : Bool :=
  if omega < 0 || hBlockBits ≤ 0 || guessScale ≤ 0 || ampScale < 0 || numBlocks == 0 || blockLen < 2 then false
  else
    let p := rawParams.normalize iprec
    if !isDiscreteGaussian p.xe || !decide (targetBits ≤ guessScale * (numBlocks : Rat) * hBlockBits) then false
    else
      let sigEI := p.xe.stddevInterval (p.m.getD p.n) iprec
      if sigEI.lo ≤ 0 then false
      else
        let wLo : Rat := (Interval.mulRound Interval.sqrtTwoPi sigEI iprec).lo
        let kCutNat : Nat :=
          (Interval.ratCeil (max 0 (targetBits / (guessScale * hBlockBits)))).toNat
        let kLim : Nat := min (numBlocks - 1) kCutNat
        let cutoffOk : Bool :=
          kLim == numBlocks - 1 ||
          decide (targetBits ≤ guessScale * ((kLim + 1 : Nat) : Rat) * hBlockBits)
        let wBMax : Nat := (Interval.ratCeil (max 0 wLo)).toNat / 2 + 1
        let bFuel : Nat := max (min numBlocks 64 + 2) (wBMax + 2)
        let ampTable : List Rat := buildTailCutAmpTable wLo iprec 0 wBMax
        cutoffOk &&
          checkBlockBinaryTailCutLoopK numBlocks blockLen iprec bFuel ampTable
            targetBits hBlockBits guessScale omega ampScale wLo 0 (kLim + 1)

end FormalProof4FHE.LWE.Estimator.AroraGB
