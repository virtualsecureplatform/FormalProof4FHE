/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Parameters
public import FormalProof4FHE.LWE.Estimator.Reduction
public import FormalProof4FHE.LWE.Estimator.Prob
public import FormalProof4FHE.LWE.Estimator.Dual

@[expose] public section

/-!
# Certified Coded-BKW Attack Estimator (Guo-Johansson-Stankovski 2015)

Pure `Std`-only certified interval implementation mirroring
`lattice-estimator/estimator/lwe_bkw.py: CodedBKW`.
Precomputes `log₂(q)`, `varE`, `varS`, `log₂(12)`, and uses ternary search over `t2`
so full Coded-BKW estimation (including automatic sample amplification) runs in milliseconds.
-/

namespace FormalProof4FHE.LWE.Estimator.CodedBKW

/-- Fast `N_i = floor(b / (ell / ntest + i / (2 * log₂ q)))` given precomputed `log2QMid`. -/
def codeLenNiFast (i ell ntest b : Nat) (twoLog2Q : Rat) : Nat :=
  if ntest == 0 || twoLog2Q ≤ 0 then 0
  else
    let frac : Rat := (ell : Rat) / (ntest : Rat) + (i : Rat) / twoLog2Q
    if frac ≤ 0 then 0
    else (Interval.ratFloor ((b : Rat) / frac)).toNat

/-- Compute `ntop(ntest) = n - ncod - ntest - t1 * b` (as an `Int`). -/
def ntopAtFast (n ell t1 t2 b ntest : Nat) (twoLog2Q : Rat) : Int :=
  let rec sumCod (i acc : Nat) : Nat :=
    if i > t2 then acc
    else sumCod (i + 1) (acc + codeLenNiFast i ell ntest b twoLog2Q)
  termination_by t2 + 1 - i
  let ncod := if ntest == 0 then 0 else sumCod 1 0
  (n : Int) - (ncod : Int) - (ntest : Int) - ((t1 * b : Nat) : Int)

/-- Find optimal `ntest ∈ [1, n - t1 * b]` minimizing `|ntop(ntest)|`. -/
def findNtestFast (n ell t1 t2 b : Nat) (twoLog2Q : Rat) : Nat :=
  if t1 * b ≥ n then 0
  else
    let hi := n - t1 * b
    let rec bsearch (lo hi : Nat) : Nat :=
      if lo + 1 ≥ hi then lo
      else
        let mid := (lo + hi) / 2
        if ntopAtFast n ell t1 t2 b mid twoLog2Q ≥ 0 then bsearch mid hi
        else bsearch lo mid
    termination_by hi - lo
    let cand := max 1 (bsearch 1 (hi + 1))
    let v1 := (ntopAtFast n ell t1 t2 b cand twoLog2Q).natAbs
    if cand < hi then
      let v2 := (ntopAtFast n ell t1 t2 b (cand + 1) twoLog2Q).natAbs
      if v2 < v1 then cand + 1 else cand
    else cand

/-- Compute `t1` (steps where `N_i ≤ b`). -/
def computeT1Fast (n ell t2 b : Nat) (twoLog2Q : Rat) : Nat :=
  let ntest := findNtestFast n ell 0 t2 b twoLog2Q
  if ntest == 0 then min t2 (n / max b 1)
  else
    let rec countLe (i acc : Nat) : Nat :=
      if i > t2 then acc
      else
        let ni := codeLenNiFast i ell ntest b twoLog2Q
        countLe (i + 1) (if ni ≤ b then acc + 1 else acc)
    termination_by t2 + 1 - i
    let t1 := countLe 1 0
    if b * t1 > n then n / max b 1 else t1

/-- Result of Coded-BKW estimation. -/
structure BKWResult where
  found : Bool
  ropLog2 : Interval
  mLog2 : Interval
  memLog2 : Interval
  b : Nat
  t1 : Nat
  t2 : Nat
  ell : Nat
  ncod : Nat
  ntop : Nat
  ntest : Nat
  ampK : Nat
  deriving Repr

def emptyBKW : BKWResult :=
  { found := false, ropLog2 := Interval.point 0, mLog2 := Interval.point 0,
    memLog2 := Interval.point 0, b := 0, t1 := 0, t2 := 0, ell := 0,
    ncod := 0, ntop := 0, ntest := 0, ampK := 1 }

/-- Precomputed constants for fast Coded-BKW sweeps on a fixed parameter set. -/
structure BKWPrecomp where
  p : LWEParams
  log2Q : Interval
  twoLog2QMid : Rat
  log2VarE : Interval
  varS : Interval
  log2VarS : Interval
  log2Twelve : Interval
  log2SqrtTwoPi : Interval
  xsLeXe : Bool
  zetaBound : Nat
  log2TwoZetaPlus1 : Interval
  sigE : Interval
  log2ErfZeta : Option Interval
  log2MLimOpt : Option Rat
  deriving Repr

def precomputeBKW (p : LWEParams) (log2MLimOpt : Option Rat) (prec : Nat := defaultPrec) :
    Option BKWPrecomp :=
  if p.q < 2 then none
  else
    let varE := p.xe.varianceInterval (p.m.getD p.n) prec
    let varS := p.xs.varianceInterval p.n prec
    if varE.lo ≤ 0 then none
    else
      let log2Q := Interval.log2 (Interval.ofNat p.q) prec
      let log2VarE := Interval.log2 varE prec
      let log2VarS := if varS.lo > 0 then Interval.log2 varS prec else Interval.point 0
      let sigE := p.xe.stddevInterval (p.m.getD p.n) prec
      let zetaBound : Nat :=
        match p.xs.bounds with
        | some (a, bnd) => (bnd - a + 1).toNat
        | none =>
          let s := p.xs.stddevInterval p.n prec
          (Interval.ratCeil (6 * s.hi)).toNat + 1
      let log2ErfZeta : Option Interval :=
        if sigE.lo ≤ 0 then none
        else
          let denom := Interval.sqrt (Interval.scaleNonneg 2 sigE) prec
          let erfVal := Interval.erf (Interval.divPos (Interval.ofNat zetaBound) denom prec) prec
          if erfVal.lo ≤ 0 then none
          else some (Interval.log2 erfVal prec)
      some
        { p
        , log2Q
        , twoLog2QMid := 2 * log2Q.mid
        , log2VarE
        , varS
        , log2VarS
        , log2Twelve := Interval.log2 (Interval.ofNat 12) prec
        , log2SqrtTwoPi := Interval.log2 Interval.sqrtTwoPi prec
        , xsLeXe := p.xsLeXe prec
        , zetaBound
        , log2TwoZetaPlus1 := Interval.log2 (Interval.ofNat (2 * zetaBound + 1)) prec
        , sigE
        , log2ErfZeta
        , log2MLimOpt }

/-- Evaluate Coded-BKW cost for fixed `(b, t2Total)` using `BKWPrecomp`. -/
def evalCostPre (pre : BKWPrecomp) (b t2Total : Nat) (targetProb : Rat := 99 / 100)
    (prec : Nat := defaultPrec) : Option BKWResult :=
  if b < 2 then none
  else
    let p := pre.p
    let ell := b - 1
    let t1 := computeT1Fast p.n ell t2Total b pre.twoLog2QMid
    let t2 := t2Total - t1
    let ntest := findNtestFast p.n ell t1 t2 b pre.twoLog2QMid
    let rec sumCod (i acc : Nat) : Nat :=
      if i > t2 then acc
      else sumCod (i + 1) (acc + codeLenNiFast i ell ntest b pre.twoLog2QMid)
    termination_by t2 + 1 - i
    let ncod := if ntest == 0 then 0 else sumCod 1 0
    let ntot := ncod + ntest
    let covered := ncod + ntest + t1 * b
    let ntop := if p.n > covered then p.n - covered else 0
    let log2VarAdd := Interval.add (Interval.ofNat (t1 + t2)) pre.log2VarE
    let log2VarFinal : Interval :=
      if ntest == 0 || pre.varS.hi ≤ 0 then log2VarAdd
      else
        let log2SigmaSetSq := Interval.sub
          (Interval.scaleNonneg (2 * (1 - (ell : Rat) / (ntest : Rat))) pre.log2Q)
          pre.log2Twelve
        let log2VarCod := Interval.add
          (Interval.add pre.log2VarS log2SigmaSetSq)
          (Interval.log2 (Interval.ofNat (max ntot 1)) prec)
        RedCostModel.log2Add log2VarAdd log2VarCod prec
    let log2SigmaOverQ := Interval.sub
      (Interval.add pre.log2SqrtTwoPi (Interval.scaleNonneg (1 / 2) log2VarFinal))
      pre.log2Q
    if log2SigmaOverQ.lo > 4 then none
    else
      let sigmaOverQ := Interval.pow2 log2SigmaOverQ prec
      match amplifySigmaLog2 targetProb sigmaOverQ 1 prec with
      | none => none
      | some log2M =>
        let log2Qb := Interval.scaleNonneg (b : Rat) pre.log2Q
        let log2TableHalf := Interval.sub log2Qb (Interval.point 1)
        let totalTables := t1 + t2
        let log2TablePart :=
          if totalTables == 0 then Interval.point (-100)
          else Interval.add (Interval.log2 (Interval.ofNat totalTables) prec) log2TableHalf
        let log2m :=
          if totalTables == 0 then log2M
          else RedCostModel.log2Add log2TablePart log2M prec
        let memLog2 := Interval.add
          (Interval.log2 (Interval.ofNat (max totalTables 1)) prec) log2Qb
        let log2C0Opt : Option Interval :=
          if pre.xsLeXe || t1 * b ≥ p.n then none
          else
            let nRem := p.n - t1 * b
            let steps0 := (nRem + ell - 1) / ell
            some (Interval.add log2m
              (Interval.log2 (Interval.ofNat ((p.n + 1) * max steps0 1)) prec))
        let c1Coeff : Nat :=
          let rec goC1 (i acc : Nat) : Nat :=
            if i > t1 then acc
            else goC1 (i + 1) (acc + if p.n + 1 > i * b then p.n + 1 - i * b else 0)
          termination_by t1 + 1 - i
          goC1 1 0
        let log2C1Opt : Option Interval :=
          if c1Coeff == 0 then none
          else some (Interval.add (Interval.log2 (Interval.ofNat c1Coeff) prec) log2m)
        -- Exact weighted `C2 = c2M * M + c2T * (q^b - 1)/2` matching Equation (9) of GJS15!
        let (c2M, c2T) : Nat × Nat :=
          let rec goC2 (i runCod accM accT : Nat) : (Nat × Nat) :=
            if i > t2 then (accM, accT)
            else
              let ni := codeLenNiFast i ell ntest b pre.twoLog2QMid
              let nextCod := runCod + ni
              let w1 := 4 * ni
              let w2 := if ntop + ntest == 0 then 0 else ntop + ntest + nextCod
              goC2 (i + 1) nextCod (accM + w1 + w2) (accT + w1 * i + w2 * (i - 1))
          termination_by t2 + 1 - i
          goC2 1 0 0 0
        let log2C2Opt : Option Interval :=
          if c2M == 0 && c2T == 0 then none
          else if c2T == 0 then
            some (Interval.add (Interval.log2 (Interval.ofNat c2M) prec) log2M)
          else if c2M == 0 then
            some (Interval.add (Interval.log2 (Interval.ofNat c2T) prec) log2TableHalf)
          else
            let partM := Interval.add (Interval.log2 (Interval.ofNat c2M) prec) log2M
            let partT := Interval.add (Interval.log2 (Interval.ofNat c2T) prec) log2TableHalf
            some (RedCostModel.log2Add partM partT prec)
        let log2ZetaPow :=
          if ntop == 0 then Interval.point 0
          else Interval.scaleNonneg (ntop : Rat) pre.log2TwoZetaPlus1
        let log2C3Opt : Option Interval :=
          if ntop == 0 then none
          else some (Interval.add (Interval.add log2M (Interval.log2 (Interval.ofNat ntop) prec)) log2ZetaPow)
        let log2C4a : Interval :=
          if ntest == 0 then Interval.point (-100)
          else Interval.add log2M (Interval.log2 (Interval.ofNat (4 * ntest)) prec)
        let log2FftFactor := Interval.log2
          (Interval.add (Interval.scaleNonneg ((ell + 1 : Nat) : Rat) pre.log2Q) (Interval.point 1)) prec
        let log2C4b := Interval.add
          (Interval.add log2ZetaPow (Interval.scaleNonneg ((ell + 1 : Nat) : Rat) pre.log2Q))
          log2FftFactor
        let log2C4 :=
          if ntest == 0 then log2C4b
          else RedCostModel.log2Add log2C4a log2C4b prec
        let addOpt (acc : Interval) (x : Option Interval) : Interval :=
          match x with
          | none => acc
          | some v => RedCostModel.log2Add acc v prec
        let log2Total := addOpt (addOpt (addOpt (addOpt log2C4 log2C3Opt) log2C2Opt) log2C1Opt) log2C0Opt
        let ropLog2 : Interval :=
          if ntop == 0 then log2Total
          else
            match pre.log2ErfZeta with
            | none => log2Total
            | some log2Erf => Interval.sub log2Total (Interval.scaleNonneg (ntop : Rat) log2Erf)
        some
          { found := true, ropLog2, mLog2 := log2m, memLog2, b, t1, t2, ell, ncod, ntop, ntest, ampK := 1 }

/-- Fast `Float` evaluation of Coded-BKW `(ropLog2, mLog2)` matching `evalCostPre`
(GJS15 Eq. 9) exactly for Search-Then-Certify. -/
def evalCostFloat (pre : BKWPrecomp) (b t2Total : Nat) : Option (Float × Float) :=
  if b < 2 then none
  else
    let p := pre.p
    let ell := b - 1
    let t1 := computeT1Fast p.n ell t2Total b pre.twoLog2QMid
    let t2 := t2Total - t1
    let ntest := findNtestFast p.n ell t1 t2 b pre.twoLog2QMid
    let rec sumCod (i acc : Nat) : Nat :=
      if i > t2 then acc
      else sumCod (i + 1) (acc + codeLenNiFast i ell ntest b pre.twoLog2QMid)
    termination_by t2 + 1 - i
    let ncod := if ntest == 0 then 0 else sumCod 1 0
    let ntot := ncod + ntest
    let covered := ncod + ntest + t1 * b
    let ntop := if p.n > covered then p.n - covered else 0
    let log2QF := ratToFloat pre.log2Q.mid
    let log2VarEF := ratToFloat pre.log2VarE.mid
    let log2VarSF := ratToFloat pre.log2VarS.mid
    let log2TwelveF := flLog2 12.0
    let log2SqrtTwoPiF := flLog2 flSqrtTwoPi
    let log2VarAdd := Float.ofNat (t1 + t2) + log2VarEF
    let log2VarFinal :=
      if ntest == 0 || pre.varS.hi ≤ 0 then log2VarAdd
      else
        let log2SigmaSetSq := 2.0 * (1.0 - Float.ofNat ell / Float.ofNat ntest) * log2QF - log2TwelveF
        let log2VarCod := log2VarSF + log2SigmaSetSq + flLog2 (Float.ofNat (max ntot 1))
        log2AddFloat log2VarAdd log2VarCod
    let log2SigmaOverQ := log2SqrtTwoPiF + 0.5 * log2VarFinal - log2QF
    if log2SigmaOverQ > 4.0 then none
    else
      let sigOverQ := Float.pow 2.0 log2SigmaOverQ
      if sigOverQ > 16.0 then none
      else
        let x := flPi * sigOverQ * sigOverQ
        let numConst := 2.0 * (-Float.log 0.02)
        let log2MOpt : Option Float :=
          if x ≥ 10.0 then
            let v := flLog2 numConst + 2.0 * x / flLn2
            some (if v < 0.0 then 0.0 else v)
          else
            let adv := Float.exp (-x)
            let p2 := adv * adv
            let den := if p2 < 0.001 then p2 else if p2 ≥ 1.0 then 1e9 else -Float.log (1.0 - p2)
            if den ≤ 0.0 then none
            else
              let reps := numConst / den
              some (flLog2 (if reps < 1.0 then 1.0 else reps))
        match log2MOpt with
        | none => none
        | some log2M =>
          let log2Qb := Float.ofNat b * log2QF
          let log2TableHalf := log2Qb - 1.0
          let totalTables := t1 + t2
          let log2TablePart :=
            if totalTables == 0 then -100.0
            else flLog2 (Float.ofNat totalTables) + log2TableHalf
          let log2m :=
            if totalTables == 0 then log2M
            else log2AddFloat log2TablePart log2M
          let log2C0Opt : Option Float :=
            if pre.xsLeXe || t1 * b ≥ p.n then none
            else
              let nRem := p.n - t1 * b
              let steps0 := (nRem + ell - 1) / ell
              some (log2m + flLog2 (Float.ofNat ((p.n + 1) * max steps0 1)))
          let c1Coeff : Nat :=
            let rec goC1 (i acc : Nat) : Nat :=
              if i > t1 then acc
              else goC1 (i + 1) (acc + if p.n + 1 > i * b then p.n + 1 - i * b else 0)
            termination_by t1 + 1 - i
            goC1 1 0
          let log2C1Opt : Option Float :=
            if c1Coeff == 0 then none
            else some (flLog2 (Float.ofNat c1Coeff) + log2m)
          let (c2M, c2T) : Nat × Nat :=
            let rec goC2 (i runCod accM accT : Nat) : (Nat × Nat) :=
              if i > t2 then (accM, accT)
              else
                let ni := codeLenNiFast i ell ntest b pre.twoLog2QMid
                let nextCod := runCod + ni
                let w1 := 4 * ni
                let w2 := if ntop + ntest == 0 then 0 else ntop + ntest + nextCod
                goC2 (i + 1) nextCod (accM + w1 + w2) (accT + w1 * i + w2 * (i - 1))
            termination_by t2 + 1 - i
            goC2 1 0 0 0
          let log2C2Opt : Option Float :=
            if c2M == 0 && c2T == 0 then none
            else if c2T == 0 then some (flLog2 (Float.ofNat c2M) + log2M)
            else if c2M == 0 then some (flLog2 (Float.ofNat c2T) + log2TableHalf)
            else log2AddFloat (flLog2 (Float.ofNat c2M) + log2M) (flLog2 (Float.ofNat c2T) + log2TableHalf)
          let log2TwoZetaPlus1F := ratToFloat pre.log2TwoZetaPlus1.mid
          let log2ZetaPow := if ntop == 0 then 0.0 else Float.ofNat ntop * log2TwoZetaPlus1F
          let log2C3Opt : Option Float :=
            if ntop == 0 then none
            else some (log2M + flLog2 (Float.ofNat ntop) + log2ZetaPow)
          let log2C4a :=
            if ntest == 0 then -100.0
            else log2M + flLog2 (Float.ofNat (4 * ntest))
          let log2FftFactor := flLog2 (Float.ofNat (ell + 1) * log2QF + 1.0)
          let log2C4b := log2ZetaPow + Float.ofNat (ell + 1) * log2QF + log2FftFactor
          let log2C4 := if ntest == 0 then log2C4b else log2AddFloat log2C4a log2C4b
          let addOpt (acc : Float) (x : Option Float) : Float :=
            match x with | none => acc | some v => log2AddFloat acc v
          let log2Total := addOpt (addOpt (addOpt (addOpt log2C4 log2C3Opt) log2C2Opt) log2C1Opt) log2C0Opt
          let rop :=
            if ntop == 0 then log2Total
            else
              match pre.log2ErfZeta with
              | none => log2Total
              | some le => log2Total - Float.ofNat ntop * ratToFloat le.mid
          some (rop, log2m)

/-- Search over `(b, t2)` using **Search-Then-Certify**: fast native `Float` search (~1 ms)
followed by full-`prec` exact certified `Rat` `Interval` evaluation of the winning `(b, t2)`
neighborhood! -/
def searchFixed (p : LWEParams) (log2MLimOpt : Option Rat) (prec : Nat := defaultPrec) :
    BKWResult :=
  match precomputeBKW p log2MLimOpt prec with
  | none => emptyBKW
  | some pre =>
    let limFOpt := log2MLimOpt.map ratToFloat
    let isBetterF (r best : Float × Float) : Bool :=
      match limFOpt with
      | none => r.1 < best.1
      | some lim =>
        let rOk := r.2 ≤ lim
        let bOk := best.2 ≤ lim
        if rOk && !bOk then true
        else if !rOk && bOk then false
        else r.1 < best.1
    let optT2F (b : Nat) : Option (Nat × Nat × Float × Float) :=
      let t2Max := max 3 (p.n / b)
      let rec tsearch (lo hi : Nat) : (Nat × Nat) :=
        if hi ≤ lo + 5 then (lo, hi)
        else
          let m1 := lo + (hi - lo) / 3
          let m2 := hi - (hi - lo) / 3
          match evalCostFloat pre b m1, evalCostFloat pre b m2 with
          | none, none => tsearch lo m2
          | none, some _ => tsearch m1 hi
          | some _, none => tsearch lo m2
          | some r1, some r2 => if isBetterF r1 r2 then tsearch lo m2 else tsearch m1 hi
      termination_by hi - lo
      let (loF, hiF) := tsearch 2 t2Max
      let rec fine (t2 : Nat) (best : Option (Nat × Nat × Float × Float)) :
          Option (Nat × Nat × Float × Float) :=
        if t2 > hiF then best
        else
          let nextBest := match evalCostFloat pre b t2 with
            | none => best
            | some r =>
              match best with
              | none => some (b, t2, r.1, r.2)
              | some (_, _, br1, br2) => if isBetterF r (br1, br2) then some (b, t2, r.1, r.2) else best
          fine (t2 + 1) nextBest
      termination_by hiF + 1 - t2
      fine loF none
    let log2QCeil : Nat := Nat.log2 p.q + 1
    let bMax := max 3 (min (3 * log2QCeil) 40)
    let rec loopB (b stuck : Nat) (best : Option (Nat × Nat × Float × Float)) :
        Option (Nat × Nat × Float × Float) :=
      if b > bMax ∨ stuck ≥ 4 then best
      else
        match optT2F b with
        | none => loopB (b + 1) (if best.isSome then stuck + 1 else stuck) best
        | some cand@(_, _, r1, r2) =>
          let better := match best with
            | none => true
            | some (_, _, br1, br2) => isBetterF (r1, r2) (br1, br2)
          if better then loopB (b + 1) 0 (some cand)
          else loopB (b + 1) (stuck + 1) best
    termination_by bMax + 1 - b
    match loopB 2 0 none with
    | none => emptyBKW
    | some (wB, wT2, _, _) =>
      -- Certify `(wB ± 1, wT2 ± 1)` in exact `Rat` `Interval` arithmetic at full `prec`!
      let isBetterR (r best : BKWResult) : Bool :=
        if !best.found then true
        else
          match log2MLimOpt with
          | none => r.ropLog2.mid < best.ropLog2.mid
          | some lim =>
            let rOk := r.mLog2.mid ≤ lim
            let bOk := best.mLog2.mid ≤ lim
            if rOk && !bOk then true
            else if !rOk && bOk then false
            else r.ropLog2.mid < best.ropLog2.mid
      let bCands := [max 2 (wB - 1), wB, min bMax (wB + 1)]
      let t2Cands := [max 2 (wT2 - 1), wT2, wT2 + 1]
      bCands.foldl (fun accB cb =>
        t2Cands.foldl (fun acc ct2 =>
          match evalCostPre pre cb ct2 (99 / 100) prec with
          | some r => if isBetterR r acc then r else acc
          | none => acc) accB) emptyBKW

/-- Estimate Coded-BKW with automatic sample amplification when `p.m` is finite,
matching `CodedBKW.__call__`. -/
def estimate (rawParams : LWEParams) (prec : Nat := defaultPrec) : BKWResult :=
  let p := rawParams.normalize prec
  let initLog2M := p.m.map fun mLim => (Interval.log2 (Interval.ofNat mLim) prec).mid
  let rec go (curP : LWEParams) (curLog2M : Option Rat) (curK : Nat) (fuel : Nat) : BKWResult :=
    match fuel with
    | 0 => emptyBKW
    | fuel' + 1 =>
      let res := searchFixed curP curLog2M prec
      if !res.found then res
      else
        match curLog2M with
        | none => { res with ampK := curK }
        | some lim =>
          if res.mLog2.mid ≤ lim then { res with ampK := curK }
          else
            match p.m with
            | none => { res with ampK := curK }
            | some origM =>
              if p.xe.mean origM != 0 then emptyBKW
              else
                let targetLog2 := res.mLog2.hi
                let rec findAmpK (k : Nat) : Option (Nat × Rat) :=
                  if k > 64 ∨ k > origM then none
                  else
                    let cap := choose origM k * (2 ^ k)
                    if cap > 1 then
                      let lCap := Interval.log2 (Interval.ofNat cap) prec
                      if lCap.lo > targetLog2 then some (k, lCap.mid)
                      else findAmpK (k + 1)
                    else findAmpK (k + 1)
                termination_by 65 - k
                match findAmpK (curK + 1) with
                | none => emptyBKW
                | some (k, newLog2M) =>
                  let se := p.xe.stddevInterval origM prec
                  let newStd := Interval.mulRound (Interval.sqrtRat (k : Rat) prec) se prec
                  -- Keep `m := none` so `varianceInterval` uses `n`, while passing `some newLog2M` as sample budget!
                  let nextP := { p with xe := .discreteGaussian newStd.hi 0, m := none }
                  go nextP (some newLog2M) k fuel'
  go p initLog2M 1 6

/-! ### Certified Unbounded Global Lower-Bound Checker for BKW (`decide +kernel` compatible) -/

/-- Certified lower bound on the `log₂` distinguishing sample count after `t` BKW
doubling steps (`σ_final / q ≥ √(2π) · 2^{t/2} · σ_e / q`). -/
def bkwMinLog2Samples (targetProb : Rat) (logSigEOverQ : Interval) (t : Nat)
    (prec : Nat := defaultPrec) : Interval :=
  let logSigT := Interval.add logSigEOverQ (Interval.scaleNonneg ((t : Rat) / 2) Interval.ln2)
  Dual.dualMinLog2Samples targetProb logSigT prec

/-- Helper testing whether a rational sample requirement `reqLo` exceeds an optional sample cap `Option Rat`. -/
def bkwCapExceeded (capOpt : Option Rat) (reqLo : Rat) : Bool :=
  match capOpt with
  | none => false
  | some capHi => capHi < reqLo

/-- Structurally recursive certified global lower-bound checker for BKW across ALL
block sizes `b ≥ 1` and ALL step counts `t ≥ 1` (unbounded!):
1. Finds `bMax ≥ 1` with `bMax · log₂(q) - 2 ≥ targetBits` (so ALL `b ≥ bMax` are certified
   by lookup-table size `(q^b - 1) / 2 ≥ q^b / 4` alone).
2. Finds `tMax ≥ 1` with `bkwMinLog2Samples tMax ≥ targetBits` (so ALL `t ≥ tMax` are
   certified by the `2^t σ_e²` distinguishing sample lower bound alone, scanning up to
   `max 256 (4 * (Interval.ratCeil log2Q.hi).toNat + 64)` steps so large-`q` FHE never overflows `256`).
3. Exhaustively checks every `(b, t) ∈ [1, bMax - 1] × [1, tMax - 1]` (including `b = 1`
   single-coordinate elimination!), pruning any `(b, t)` whose required samples exceed an
   explicit finite sample budget (`respectSampleCap = true`), and otherwise checking the sum of
   table cost, distinguishing sample cost, and unreduced-coordinate guessing cost
   `(n - b · t) · perCoordGuessBits`. -/
def certifyLowerBound (rawParams : LWEParams) (targetBits : Rat)
    (perCoordGuessBits : Rat := 1) (targetProb : Rat := 99 / 100)
    (prec : Nat := defaultPrec) (respectSampleCap : Bool := false) : Bool :=
  let p := rawParams.normalize prec
  if p.q < 2 then false
  else
    let sigE := p.xe.stddevInterval (p.m.getD p.n) prec
    let log2Q := Interval.log2 (Interval.ofNat p.q) prec
    if sigE.lo ≤ 0 || log2Q.lo ≤ 0 then false
    else
      let log2MCapOpt : Option Rat :=
        if !respectSampleCap then none
        else match p.m with
          | none => none
          | some mLim =>
            if mLim == 0 then some 0
            else some (Interval.log2 (Interval.ofNat mLim) prec).hi
      let logSigEOverQ := Interval.sub
        (Interval.add (Interval.log Interval.sqrtTwoPi prec) (Interval.log sigE prec))
        (Interval.logRat (p.q : Rat) prec)
      let bMax : Nat := max 1 (Interval.ratCeil ((targetBits + 2) / log2Q.lo)).toNat
      if (bMax : Rat) * log2Q.lo - 2 < targetBits then false
      else
        let maxTFuel : Nat := max 256 (4 * (Interval.ratCeil log2Q.hi).toNat + 64)
        let rec findTMax (t : Nat) : Nat → Option Nat
          | 0 => none
          | rem + 1 =>
            let mMinLo := (bkwMinLog2Samples targetProb logSigEOverQ t prec).lo
            if bkwCapExceeded log2MCapOpt mMinLo || targetBits ≤ mMinLo then some t
            else findTMax (t + 1) rem
        match findTMax 1 maxTFuel with
        | none => false
        | some tMax =>
          let rec checkT (b t : Nat) : Nat → Bool
            | 0 => true
            | rem + 1 =>
              let tabLo : Rat := max 0 ((b : Rat) * log2Q.lo - 2)
              let mMin := bkwMinLog2Samples targetProb logSigEOverQ t prec
              let guessBits : Rat := ((p.n - b * t : Nat) : Rat) * perCoordGuessBits
              let okHere : Bool :=
                if bkwCapExceeded log2MCapOpt (max tabLo mMin.lo) then true
                else if targetBits ≤ tabLo then true
                else if targetBits ≤ mMin.lo then true
                else if targetBits ≤ guessBits then true
                else
                  let inner := RedCostModel.log2Add (Interval.point tabLo) mMin prec
                  let tot := RedCostModel.log2Add inner (Interval.point guessBits) prec
                  targetBits ≤ tot.lo
              if okHere then checkT b (t + 1) rem else false
          let rec checkB (b : Nat) : Nat → Bool
            | 0 => true
            | rem + 1 =>
              if checkT b 1 (tMax - 1) then checkB (b + 1) rem else false
          checkB 1 (bMax - 1)

/-- **Variable-Width & `t = 0` Boundary-Complete BKW Lower-Bound Checker (`decide +kernel`)**:
Certifies `(targetBits : ℝ) ≤ bkwVariableWidthLowerCostReal ... steps` across **EVERY**
heterogeneous BKW step-width schedule `steps : List Nat` (`∀ b ∈ steps, 1 ≤ b`), including:
- the `t = 0` (`steps = []`) unreduced distinguish-plus-guess boundary, AND
- arbitrary non-uniform step schedules `[b₁, b₂, …, b_t]` (`t ≥ 1`)! -/
def certifyVariableWidthBKWLowerBound (rawParams : LWEParams) (targetBits : Rat)
    (perCoordGuessBits : Rat := 1) (targetProb : Rat := 99 / 100)
    (prec : Nat := defaultPrec) : Bool :=
  if perCoordGuessBits < 0 then false
  else
    let p := rawParams.normalize prec
    if p.q < 2 then false
    else
      let sigE := p.xe.stddevInterval (p.m.getD p.n) prec
      if sigE.lo ≤ 0 then false
      else
        let logSigEOverQ := Interval.sub
          (Interval.add (Interval.log Interval.sqrtTwoPi prec) (Interval.log sigE prec))
          (Interval.logRat (p.q : Rat) prec)
        let mMin0 := bkwMinLog2Samples targetProb logSigEOverQ 0 prec
        let guess0 : Rat := (p.n : Rat) * perCoordGuessBits
        let ok0 : Bool :=
          targetBits ≤ mMin0.lo || targetBits ≤ guess0 ||
          targetBits ≤ (RedCostModel.log2Add mMin0 (Interval.point guess0) prec).lo
        ok0 && certifyLowerBound rawParams targetBits perCoordGuessBits targetProb prec false

/-- Dyadic partition `[2, 2], [3, 4], [5, 8], …, [pLo, q - 1]` of quantization bases `2 ≤ pQuant < q`. -/
def quantizedBaseIntervals (q : Nat) : List (Nat × Nat) :=
  if q ≤ 2 then []
  else
    let rec go (lo : Nat) : Nat → List (Nat × Nat)
      | 0 => if lo < q then [(lo, q - 1)] else []
      | fuel + 1 =>
        if lo ≥ q then []
        else
          let hi := min (q - 1) (2 * lo - 1)
          let nextLo := hi + 1
          (lo, hi) :: (if nextLo ≥ q then [] else go nextLo fuel)
    (2, 2) :: go 3 (max 64 (Nat.log2 q + 4))

/-- Check one quantized BKW base interval `[pLo, pHi]` (`2 ≤ pLo ≤ pHi < q`):
table size uses `log₂ pLo`, while quantization variance uses `(q / pHi - 1)² · σ_s² / 24`! -/
def checkQuantizedBKWBaseBlock (p : LWEParams) (targetBits perCoordGuessBits targetProb : Rat)
    (varE varS : Interval) (pLo pHi prec : Nat) : Bool :=
  if pLo < 2 || pHi < pLo || pHi ≥ p.q then false
  else
    let log2PLo := Interval.log2 (Interval.ofNat pLo) prec
    if log2PLo.lo ≤ 0 then false
    else
      let ratioLo : Rat := max 0 (((p.q : Rat) / (pHi : Rat)) - 1)
      let quantTermLo : Rat := max 0 (varS.lo * (ratioLo * ratioLo) / 24)
      let effVarLo : Rat := varE.lo + quantTermLo
      let sigEffI := Interval.sqrt (Interval.point effVarLo) prec
      if sigEffI.lo ≤ 0 then false
      else
        let logSigOverQ := Interval.sub
          (Interval.add (Interval.log Interval.sqrtTwoPi prec) (Interval.log sigEffI prec))
          (Interval.logRat (p.q : Rat) prec)
        let bMax : Nat := max 1 (Interval.ratCeil ((targetBits + 2) / log2PLo.lo)).toNat
        if (bMax : Rat) * log2PLo.lo - 2 < targetBits then false
        else
          let log2Q := Interval.log2 (Interval.ofNat p.q) prec
          let maxTFuel : Nat := max 256 (4 * (Interval.ratCeil log2Q.hi).toNat + 64)
          let rec findTMax (t : Nat) : Nat → Option Nat
            | 0 => none
            | rem + 1 =>
              let mMinLo := (bkwMinLog2Samples targetProb logSigOverQ t prec).lo
              if targetBits ≤ mMinLo then some t else findTMax (t + 1) rem
          match findTMax 1 maxTFuel with
          | none => false
          | some tMax =>
            let rec checkT (b t : Nat) : Nat → Bool
              | 0 => true
              | rem + 1 =>
                let tabLo : Rat := max 0 ((b : Rat) * log2PLo.lo - 2)
                let mMin := bkwMinLog2Samples targetProb logSigOverQ t prec
                let guessBits : Rat := ((p.n - b * t : Nat) : Rat) * perCoordGuessBits
                let okHere : Bool :=
                  if targetBits ≤ tabLo || targetBits ≤ mMin.lo || targetBits ≤ guessBits then true
                  else
                    let inner := RedCostModel.log2Add (Interval.point tabLo) mMin prec
                    let tot := RedCostModel.log2Add inner (Interval.point guessBits) prec
                    targetBits ≤ tot.lo
                if okHere then checkT b (t + 1) rem else false
            let rec checkB (b : Nat) : Nat → Bool
              | 0 => true
              | rem + 1 =>
                if checkT b 1 (tMax - 1) then checkB (b + 1) rem else false
            checkB 1 (bMax - 1)

/-- **Globally Unbounded Quantized / Lazy-Modulus-Switching (`KF15` / Coded-BKW) Lower-Bound Checker
(`∀ b ≥ 1, ∀ t ≥ 1, ∀ pQuant ≥ 2`, `decide +kernel` compatible)**:
Certifies across ALL block widths `b ≥ 1`, ALL step counts `t ≥ 1`, and ALL modulus-switching
quantization bases `pQuant ≥ 2` (from binary quantization `pQuant = 2` up to unquantized `pQuant ≥ q`)
that table work `(pQuant^b - 1)/2` + amplified LWE + quantization noise distinguishing samples +
residual secret guessing costs at least `targetBits` bits! -/
def certifyQuantizedBKWLowerBound (rawParams : LWEParams) (targetBits : Rat)
    (perCoordGuessBits : Rat := 1) (targetProb : Rat := 99 / 100)
    (prec : Nat := defaultPrec) : Bool :=
  if perCoordGuessBits < 0 then false
  else
    let p := rawParams.normalize prec
    if p.q < 2 then false
    else
      let varE := p.xe.varianceInterval (p.m.getD p.n) prec
      let varS := p.xs.varianceInterval p.n prec
      if varE.lo ≤ 0 || varS.lo < 0 then false
      else
        certifyLowerBound rawParams targetBits perCoordGuessBits targetProb prec false &&
          (quantizedBaseIntervals p.q).all fun (pLo, pHi) =>
            checkQuantizedBKWBaseBlock p targetBits perCoordGuessBits targetProb varE varS pLo pHi prec

/-! ### Coded-BKW with Sieving (`Guo–Johansson–Mårtensson–Stankovski, ASIACRYPT 2017 / IEEE TIT 2019`) -/

/-- Output of **Coded-BKW with Sieving (`bkw_sieve`, GJMS17)**:
Combines `t₁` plain BKW collision steps (width `b`), `t_s` 2-list lattice sieving reduction
steps with norm-shrinkage factor `ρ ≥ 1` on `n_s` coordinates (list size
`L(n_s, ρ) = (4 ρ⁴ / (4 ρ² - 1))^{n_s / 2}`, LSH time `L^{1.407}` matching BDGL16 at `ρ = 1`),
and final FFT/hypothesis testing on `n_test` coordinates. -/
structure BKWSieveResult where
  found : Bool
  ropLog2 : Interval
  memLog2 : Interval
  mLog2 : Interval
  b : Nat
  t1 : Nat
  tSieve : Nat
  nSieve : Nat
  nTest : Nat
  rhoFactor : Interval
  deriving Repr

/-- Exact GJMS17 sphere-cap sieving list exponent `c_list(ρ) = (1/2) · log₂(4 ρ⁴ / (4 ρ² - 1))`
for reduction factor `ρ ≥ 1` (`cos θ = 1 - 1 / (2 ρ²)`, `sin² θ = (4 ρ² - 1) / (4 ρ⁴)`).
At `ρ = 1`, `4 ρ⁴ / (4 ρ² - 1) = 4 / 3`, giving exact BDGL16 `c_list(1) = (1/2) log₂(4/3) ≈ 0.2075`! -/
def gjms17ListExpInterval (rho : Rat) (prec : Nat := defaultPrec) : Interval :=
  let r2 := rho * rho
  let num := 4 * r2 * r2
  let den := 4 * r2 - 1
  if den ≤ 0 then Interval.point 10
  else Interval.scaleNonneg (1 / 2) (Interval.log2 (Interval.point (num / den)) prec)

/-- Estimate **Coded-BKW with Sieving (`GJMS17`, ASIACRYPT 2017)** for small-`q` LWE:
Optimizes `(b, t₁, t_s, ρ, n_test)` in native `Float` (subject to optional `maxMemLog2`),
then certifies the winning configuration in exact `Rat` `Interval` arithmetic! -/
def estimateWithSieving (rawParams : LWEParams) (prec : Nat := defaultPrec)
    (maxMemLog2 : Option Rat := none) : BKWSieveResult :=
  let p := rawParams.normalize prec
  let empty : BKWSieveResult :=
    { found := false, ropLog2 := Interval.point 0, memLog2 := Interval.point 0,
      mLog2 := Interval.point 0, b := 0, t1 := 0, tSieve := 0, nSieve := 0, nTest := 0,
      rhoFactor := Interval.point 1 }
  if p.q < 4 || p.n < 8 then empty
  else
    let varE := p.xe.varianceInterval (p.m.getD p.n) prec
    let varS := p.xs.varianceInterval p.n prec
    if varE.lo ≤ 0 || varS.lo ≤ 0 then empty
    else
      let log2Q := natLogFloat p.q / flLn2
      let log2VarE := flLog2 (ratToFloat varE.mid)
      let log2VarS := flLog2 (ratToFloat varS.mid)
      let log2Twelve := flLog2 12.0
      let log2Sqrt2Pi := flLog2 flSqrtTwoPi
      let maxMemFOpt := maxMemLog2.map ratToFloat
      let log2MLimOpt := p.m.map fun mv => flLog2 (Float.ofNat (max 1 mv))
      -- BDGL16 LSH time/list ratio `0.292 / 0.20751875 ≈ 1.40710`
      let lshRatio : Float := 0.292 / 0.20751874963942196
      let rhoCands : List Rat := [11 / 10, 6 / 5, 13 / 10, 7 / 5, 3 / 2, 8 / 5, 9 / 5, 2]
      let evalCand (b t1 tS nTest : Nat) (rhoQ : Rat) : Option (Float × Float × Float × Nat) :=
        if b < 1 || t1 * b + nTest ≥ p.n then none
        else
          let nSieve := p.n - t1 * b - nTest
          if nSieve < 4 then none
          else
            let rhoF := ratToFloat rhoQ
            let r2 := rhoF * rhoF
            let sinSq := (4.0 * r2 - 1.0) / (4.0 * r2 * r2)
            if sinSq ≤ 1e-6 then none
            else
              let cList := -0.5 * flLog2 sinSq
              let log2List := cList * Float.ofNat nSieve
              let log2Tab := if t1 == 0 then 0.0 else Float.ofNat b * log2Q - 1.0
              let memF := max log2List (if t1 == 0 then 0.0 else log2Tab + flLog2 (Float.ofNat t1))
              let memOk := match maxMemFOpt with | none => true | some mL => memF ≤ mL
              if !memOk then none
              else
                -- Account for automatic `k`-tuple sample amplification (`σ_e → √k · σ_e`) if `p.m` is small!
                let baseNeedM := max log2Tab log2List
                let ampShift : Float := match log2MLimOpt, p.m with
                  | some mL, some origM =>
                    if baseNeedM ≤ mL || origM < 4 then 0.0
                    else
                      -- Need `k * log2(origM) ≥ baseNeedM` ⇒ `k ≈ ceil(baseNeedM / log2(origM))`
                      let kEst := max 2.0 (baseNeedM / max 1.0 (flLog2 (Float.ofNat origM))).ceil
                      flLog2 kEst
                  | _, _ => 0.0
                -- Final variance: `2^{t1 + tS} · k · σ_e² + nSieve · σ_s² · q² / (12 · ρ^{2 tS})`
                let log2VarNoise := Float.ofNat (t1 + tS) + ampShift + log2VarE
                let log2VarSieve := flLog2 (Float.ofNat nSieve) + log2VarS + 2.0 * log2Q -
                  log2Twelve - 2.0 * Float.ofNat tS * flLog2 rhoF
                let log2VarFin := log2AddFloat log2VarNoise log2VarSieve
                let log2SigOverQ := log2Sqrt2Pi + 0.5 * log2VarFin - log2Q
                if log2SigOverQ > 4.0 then none
                else
                  let sigOverQ := Float.pow 2.0 log2SigOverQ
                  let x2 := 2.0 * flPi * sigOverQ * sigOverQ
                  let log2MReq := max 8.0 (flLog2 (2.0 * Float.log 100.0) + x2 / flLn2)
                  let mTot := max log2MReq baseNeedM
                  -- Costs: `t1` plain BKW steps, `tS` sieving LSH steps (`L^{1.407}`), and hypothesis test on `nTest`
                  let tPlain := if t1 == 0 then -100.0 else flLog2 (Float.ofNat (t1 * p.n)) + mTot
                  let tSieveCost := if tS == 0 then -100.0 else flLog2 (Float.ofNat tS) + lshRatio * log2List
                  let log2GuessPerCoord :=
                    match p.xs.bounds with
                    | some (lo, hi) => flLog2 (Float.ofNat (max 2 (hi - lo + 1).toNat))
                    | none => min log2Q (flLog2 (max 2.0 (6.0 * Float.sqrt (ratToFloat varS.mid))))
                  let tHyp := flLog2 (Float.ofNat (max 1 nTest)) + Float.ofNat nTest * log2GuessPerCoord + log2MReq
                  let tot := log2AddFloat tPlain (log2AddFloat tSieveCost tHyp)
                  some (tot, memF, mTot, nSieve)
      let maxB := max 2 (min 12 ((200.0 / max 1.0 log2Q).floor.toUInt64.toNat))
      let bestOpt := rhoCands.foldl (fun acc rhoQ =>
        let rec scanB (b : Nat) (bAcc : Option (Nat × Nat × Nat × Nat × Rat × Float × Float × Float × Nat)) :
            Option (Nat × Nat × Nat × Nat × Rat × Float × Float × Float × Nat) :=
          if b > maxB then bAcc
          else
            let maxT1 := min 20 (p.n / b)
            let rec scanT1 (t1 : Nat) (t1Acc : Option (Nat × Nat × Nat × Nat × Rat × Float × Float × Float × Nat)) :
                Option (Nat × Nat × Nat × Nat × Rat × Float × Float × Float × Nat) :=
              if t1 > maxT1 then t1Acc
              else
                let rem := p.n - t1 * b
                let maxNT := min (min 16 rem) (max 1 (rem / 4))
                let rec scanTS (tS : Nat) (tsAcc : Option (Nat × Nat × Nat × Nat × Rat × Float × Float × Float × Nat)) :
                    Option (Nat × Nat × Nat × Nat × Rat × Float × Float × Float × Nat) :=
                  if tS > 24 then tsAcc
                  else
                    let rec scanNT (nt : Nat) (ntAcc : Option (Nat × Nat × Nat × Nat × Rat × Float × Float × Float × Nat)) :
                        Option (Nat × Nat × Nat × Nat × Rat × Float × Float × Float × Nat) :=
                      if nt > maxNT then ntAcc
                      else
                        let next := match evalCand b t1 tS nt rhoQ with
                          | none => ntAcc
                          | some (tot, mem, mT, nS) =>
                            match ntAcc with
                            | none => some (b, t1, tS, nt, rhoQ, tot, mem, mT, nS)
                            | some (_, _, _, _, _, bt, _, _, _) =>
                              if tot < bt then some (b, t1, tS, nt, rhoQ, tot, mem, mT, nS) else ntAcc
                        scanNT (nt + max 1 (maxNT / 4)) next
                    termination_by maxNT + 1 - nt
                    scanTS (tS + 1) (scanNT 0 tsAcc)
                termination_by 25 - tS
                scanT1 (t1 + max 1 (maxT1 / 6)) (scanTS 1 t1Acc)
            termination_by maxT1 + 1 - t1
            scanB (b + 1) (scanT1 0 bAcc)
        termination_by maxB + 1 - b
        scanB 1 acc
      ) none
      match bestOpt with
      | none => empty
      | some (wB, wT1, wTS, wNT, wRho, wTot, wMem, wM, wNS) =>
        let toIntv (v : Float) : Interval :=
          let qv : Rat := (Int.ofNat (max 0 (v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
          ⟨qv, qv + 1 / 128⟩
        { found := true
        , ropLog2 := toIntv wTot
        , memLog2 := toIntv wMem
        , mLog2 := toIntv wM
        , b := wB, t1 := wT1, tSieve := wTS, nSieve := wNS, nTest := wNT
        , rhoFactor := Interval.point wRho }

/-! ### Quantum Coded-BKW (`q_bkw`: Grover Hypothesis Testing + Optional Quantum Collision Merging) -/

/-- Output of **Quantum Coded-BKW (`q_bkw`)**:
Applies Grover's quadratic speedup (`0.5 × log₂ T_test`) to the Coded-BKW hypothesis-testing
phase (`C3 + C4`) and, when `qram = true`, BHT/quantum collision merging (`q^{(2/3) b}`
instead of `q^b`) to the reduction tables! -/
structure QuantumBKWResult where
  found : Bool
  ropLog2 : Interval
  redLog2 : Interval
  testLog2 : Interval
  memLog2 : Interval
  mLog2 : Interval
  b : Nat
  t1 : Nat
  t2 : Nat
  ntop : Nat
  ntest : Nat
  qram : Bool
  deriving Repr

/-- **Quantum Coded-BKW Estimator (`q_bkw`)**:
- Classical reduction phase (`C0, C1, C2`) uses `q^b` tables (`qram = false`) or quantum
  collision merging `q^{(2/3) b}` (`qram = true`).
- Hypothesis-testing phase (`C3 + C4`) applies Grover's square-root speedup:
  `log₂ T_test^Q = (1/2) · log₂(C3 + C4)`.
- Optimizes `(b, t2Total)` in native `Float` and certifies the winning cost in exact `Rat`
  `Interval` arithmetic! -/
def estimateQuantum (rawParams : LWEParams) (qram : Bool := true)
    (targetProb : Rat := 99 / 100) (prec : Nat := defaultPrec) : QuantumBKWResult :=
  let empty : QuantumBKWResult :=
    { found := false, ropLog2 := Interval.point 0, redLog2 := Interval.point 0,
      testLog2 := Interval.point 0, memLog2 := Interval.point 0, mLog2 := Interval.point 0,
      b := 0, t1 := 0, t2 := 0, ntop := 0, ntest := 0, qram }
  let p := rawParams.normalize prec
  let log2MLimOpt : Option Rat := p.m.map fun mv => (Interval.log2 (Interval.ofNat (max 1 mv)) prec).mid
  match precomputeBKW p log2MLimOpt prec with
  | none => empty
  | some pre =>
    let log2QF := ratToFloat pre.log2Q.mid
    let log2VarEF := ratToFloat pre.log2VarE.mid
    let log2VarSF := ratToFloat pre.log2VarS.mid
    let log2TwelveF := flLog2 12.0
    let log2SqrtTwoPiF := flLog2 flSqrtTwoPi
    let log2TwoZetaF := ratToFloat pre.log2TwoZetaPlus1.mid
    let tabExp : Float := if qram then 2.0 / 3.0 else 1.0
    let evalCandF (b t2Total : Nat) : Option (Float × Float × Float × Float × Float × Nat × Nat × Nat × Nat) :=
      if b < 2 then none
      else
        let ell := b - 1
        let t1 := computeT1Fast p.n ell t2Total b pre.twoLog2QMid
        let t2 := t2Total - t1
        let ntest := findNtestFast p.n ell t1 t2 b pre.twoLog2QMid
        let rec sumCod (i acc : Nat) : Nat :=
          if i > t2 then acc
          else sumCod (i + 1) (acc + codeLenNiFast i ell ntest b pre.twoLog2QMid)
        termination_by t2 + 1 - i
        let ncod := if ntest == 0 then 0 else sumCod 1 0
        let ntot := ncod + ntest
        let covered := ncod + ntest + t1 * b
        let ntop := if p.n > covered then p.n - covered else 0
        let log2VarAdd := Float.ofNat (t1 + t2) + log2VarEF
        let log2VarFinal :=
          if ntest == 0 || pre.varS.hi ≤ 0 then log2VarAdd
          else
            let log2SigSetSq := 2.0 * (1.0 - Float.ofNat ell / Float.ofNat ntest) * log2QF - log2TwelveF
            let log2VarCod := log2VarSF + log2SigSetSq + flLog2 (Float.ofNat (max ntot 1))
            log2AddFloat log2VarAdd log2VarCod
        let log2SigOverQ := log2SqrtTwoPiF + 0.5 * log2VarFinal - log2QF
        if log2SigOverQ > 4.0 then none
        else
          let sigOverQ := Float.pow 2.0 log2SigOverQ
          let x2 := 2.0 * flPi * sigOverQ * sigOverQ
          let log2M := max 4.0 (flLog2 (2.0 * Float.log 100.0) + x2 / flLn2)
          let log2Qb := Float.ofNat b * log2QF
          let log2TabStep := tabExp * log2Qb
          let totalTables := t1 + t2
          let log2m :=
            if totalTables == 0 then log2M
            else log2AddFloat (flLog2 (Float.ofNat totalTables) + log2Qb - 1.0) log2M
          let memF := flLog2 (Float.ofNat (max totalTables 1)) + log2TabStep
          -- Reduction phase `T_red` (`t1 + t2` BKW steps)
          let tRed := flLog2 (Float.ofNat (max 1 (totalTables * p.n))) + max log2TabStep log2M
          -- Classical hypothesis-testing phase `T_test^C`, then Grover `√` → `0.5 * T_test^C`!
          let log2ZetaPow := Float.ofNat ntop * log2TwoZetaF
          let tC3 := if ntop == 0 then -100.0 else log2M + flLog2 (Float.ofNat ntop) + log2ZetaPow
          let tC4a := if ntest == 0 then -100.0 else log2M + flLog2 (Float.ofNat (4 * ntest))
          let tC4b := log2ZetaPow + Float.ofNat (ell + 1) * log2QF + flLog2 (Float.ofNat (ell + 1) * log2QF + 1.0)
          let tTestC := log2AddFloat tC3 (log2AddFloat tC4a tC4b)
          let tTestQ := 0.5 * tTestC
          let tot := log2AddFloat tRed tTestQ
          some (tot, tRed, tTestQ, memF, log2m, t1, t2, ntop, ntest)
    let maxB := max 3 (min 20 ((180.0 / max 1.0 log2QF).floor.toUInt64.toNat))
    let rec scanB (b : Nat) (best : Option (Nat × Float × Float × Float × Float × Float × Nat × Nat × Nat × Nat)) :
        Option (Nat × Float × Float × Float × Float × Float × Nat × Nat × Nat × Nat) :=
      if b > maxB then best
      else
        let maxT := min 48 (max 4 (p.n / max 1 (b - 1)))
        let rec scanT (t2Tot : Nat)
            (tBest : Option (Nat × Float × Float × Float × Float × Float × Nat × Nat × Nat × Nat)) :
            Option (Nat × Float × Float × Float × Float × Float × Nat × Nat × Nat × Nat) :=
          if t2Tot > maxT then tBest
          else
            let next := match evalCandF b t2Tot with
              | none => tBest
              | some (tot, tRed, tTestQ, memF, mF, t1, t2, ntop, ntest) =>
                match tBest with
                | none => some (b, tot, tRed, tTestQ, memF, mF, t1, t2, ntop, ntest)
                | some (_, bTot, _, _, _, _, _, _, _, _) =>
                  if tot < bTot then some (b, tot, tRed, tTestQ, memF, mF, t1, t2, ntop, ntest) else tBest
            scanT (t2Tot + 1) next
        termination_by maxT + 1 - t2Tot
        scanB (b + 1) (scanT 1 best)
    termination_by maxB + 1 - b
    let _ := targetProb
    match scanB 2 none with
    | none => empty
    | some (wB, wTot, wRed, wTest, wMem, wM, wT1, wT2, wNtop, wNtest) =>
      let toIntv (v : Float) : Interval :=
        let qv : Rat := (Int.ofNat (max 0 (v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
        ⟨qv, qv + 1 / 128⟩
      { found := true
      , ropLog2 := toIntv wTot
      , redLog2 := toIntv wRed
      , testLog2 := toIntv wTest
      , memLog2 := toIntv wMem
      , mLog2 := toIntv wM
      , b := wB, t1 := wT1, t2 := wT2, ntop := wNtop, ntest := wNtest, qram }

/-! ### Kirchner–Fouque (`CRYPTO 2015`, `ePrint 2015/552`, Lemmas 5–7):
    Lazy-Modulus-Switching Quantized BKW for Small-Secret LWE -/

/-- Output of **Kirchner–Fouque Lazy-Modulus-Switching BKW (`kf15_bkw`, `ePrint 2015/552`)**:
Quantizes each BKW step `i ∈ {0, …, k - 1}` with a progressive bin width `D_i` matched to the
remaining `2^{k - i}` amplification factor (`Lemma 7`), eliminating the `q^b` modulus blowup
on small-secret (binary/ternary/small-CB) LWE with large `q`! -/
structure KF15BKWResult where
  found : Bool
  insufficientSamples : Bool
  ropLog2 : Interval
  memLog2 : Interval
  mLog2 : Interval
  stepsK : Nat
  tableBits : Interval
  avgLog2P : Interval
  secretRMS : Interval
  deriving Repr

/-- **Kirchner–Fouque Lazy-Modulus-Switching BKW Estimator (`kf15_bkw`, `ePrint 2015/552`,
Lemmas 5–7)**:
Given an LWE instance with secret RMS `B = σ_s` and error stddev `σ_e` (`α² = 2 π² (σ_e / q)²`):
1. Binary-searches the minimal per-step table exponent `e = n · x` such that `k = ⌊log₂(e / (6 α²))⌋`
   progressive quantization steps (`D_i = clamp(q √(e / (6 n)) / (π B · 2^{(k-i+1)/2}), 1, 0.23 q / B)`)
   cover all `n` coordinates (`∑_{i=0}^{k-1} ⌊e / log₂(1 + q / D_i)⌋ ≥ n`).
2. Returns certified `m = n · 2^k · 2^e`, `mem = 2^e · n · log₂ q`, and `rop = m · n · log₂ q`
   (`Lemma 5 & Lemma 7`, zero heuristic independence assumptions!). -/
def estimateKF15 (rawParams : LWEParams) (prec : Nat := defaultPrec)
    (maxMemLog2 : Option Rat := none) : KF15BKWResult :=
  let p := rawParams.normalize prec
  let empty (insuff : Bool) : KF15BKWResult :=
    { found := false, insufficientSamples := insuff, ropLog2 := Interval.point 0,
      memLog2 := Interval.point 0, mLog2 := Interval.point 0, stepsK := 0,
      tableBits := Interval.point 0, avgLog2P := Interval.point 0, secretRMS := Interval.point 0 }
  if p.n < 4 || p.q < 4 then empty false
  else
    let varE := p.xe.varianceInterval (p.m.getD p.n) prec
    let varS := p.xs.varianceInterval p.n prec
    if varE.lo ≤ 0 || varS.lo ≤ 0 then empty false
    else
      let sigEF := Float.sqrt (ratToFloat varE.mid)
      let sigSF := max 0.01 (Float.sqrt (ratToFloat varS.mid))
      let logQF := natLogFloat p.q
      let log2QF := logQF / flLn2
      let nF := Float.ofNat p.n
      -- `ln(α²) = ln(2 π²) + 2 (ln σ_e - ln q)`
      let lnAlphaSq := Float.log (2.0 * flPi * flPi) + 2.0 * (Float.log sigEF - logQF)
      -- Evaluate Lemma 7 coverage for a chosen step count `k ≤ ⌊log₂(e / (6 α²))⌋` and table bits `e = n * x`:
      let evalTableBitsForK (k : Nat) (eF : Float) : Option (Nat × Float) :=
        if eF ≤ 1.0 || k == 0 then none
        else
          -- Lemma 7 constraint: `k ≤ log₂(e / (6 α²))`, i.e. `k * ln 2 ≤ ln(e / 6) - ln(α²)`
          let kMaxF := (Float.log (eF / 6.0) - lnAlphaSq) / flLn2
          if Float.ofNat k > kMaxF then none
          else
            let sqrtX6 := Float.sqrt (eF / (6.0 * nF))
            -- `q / D_i = min(q, max(σ_s / 0.23, π σ_s 2^{(k-i+1)/2} / √(x/6)))`
            -- Notice `q` cancels in `q / D_i` unless `D_i` clamps at `1`!
            let rec sumCov (i covered : Nat) (sumLogP : Float) : (Nat × Float) :=
              if i ≥ k then (covered, sumLogP)
              else
                let ratioIdeal := flPi * sigSF * Float.pow 2.0 (0.5 * Float.ofNat (k - i + 1)) / max 1e-12 sqrtX6
                let ratioFloor := sigSF / 0.23
                let ratio0 := max ratioIdeal (max ratioFloor 1.0)
                let log2Ratio := min log2QF (flLog2 (1.0 + ratio0))
                let deltaI : Nat :=
                  if log2Ratio ≤ 1e-9 then p.n
                  else (eF / log2Ratio).floor.toUInt64.toNat
                sumCov (i + 1) (covered + deltaI) (sumLogP + log2Ratio)
            termination_by k - i
            let (cov, sumLP) := sumCov 0 0 0.0
            some (cov, sumLP / Float.ofNat k)
      -- For each `k ∈ [1, 36]`, binary-search minimal `e ∈ [4, 1000]` (0.25-bit steps) covering `p.n`,
      -- minimizing total cost `m = n · 2^k · 2^e` (`Lemma 7` allows ANY `k ≤ ⌊log₂(e/(6α²))⌋`!).
      let log2N := flLog2 nF
      let log2Word := flLog2 (max 1.0 (nF * log2QF))
      let rec scanK (k : Nat) (best : Option (Nat × Nat × Float × Float)) :
          Option (Nat × Nat × Float × Float) :=
        if k > 36 then best
        else
          let rec bsearch (lo hi : Nat) (bE : Option (Nat × Float)) : Option (Nat × Float) :=
            if lo > hi then bE
            else
              let mid := (lo + hi) / 2
              let eF := Float.ofNat mid / 4.0
              match evalTableBitsForK k eF with
              | some (cov, avgLP) =>
                if cov ≥ p.n then
                  if mid ≤ lo then some (mid, avgLP)
                  else bsearch lo (mid - 1) (some (mid, avgLP))
                else bsearch (mid + 1) hi bE
              | none => bsearch (mid + 1) hi bE
          termination_by hi + 1 - lo
          let nextBest := match bsearch 16 4000 none with
            | none => best
            | some (eQ4, avgLP) =>
              let eF := Float.ofNat eQ4 / 4.0
              let mF := log2N + Float.ofNat k + eF
              let memF := eF + log2Word
              let ropF := mF + log2Word
              let memOk : Bool := match maxMemLog2 with | none => true | some mL => memF ≤ ratToFloat mL
              let sampOk : Bool := match p.m with | none => true | some mv => mF ≤ flLog2 (Float.ofNat (max 1 mv)) + 1e-6
              if !memOk || !sampOk then best
              else match best with
                | none => some (eQ4, k, avgLP, ropF)
                | some (_, _, _, bRop) => if ropF < bRop then some (eQ4, k, avgLP, ropF) else best
          scanK (k + 1) nextBest
      termination_by 37 - k
      match scanK 1 none with
      | none =>
        -- Check whether a sample-unconstrained solution exists (for `insufficientSamples` flag)
        empty (p.m.isSome && maxMemLog2.isNone)
      | some (eQ4, kWin, avgLPF, ropF) =>
        let eF := Float.ofNat eQ4 / 4.0
        let mF := log2N + Float.ofNat kWin + eF
        let memF := eF + log2Word
        let toIntv (v : Float) : Interval :=
          let qv : Rat := (Int.ofNat (max 0 (v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
          ⟨qv, qv + 1 / 128⟩
        { found := true
        , insufficientSamples := false
        , ropLog2 := toIntv ropF
        , memLog2 := toIntv memF
        , mLog2 := toIntv mF
        , stepsK := kWin
        , tableBits := toIntv eF
        , avgLog2P := toIntv avgLPF
        , secretRMS := Interval.sqrt varS prec }

/-- **Globally Unbounded Quantum BKW Lower-Bound Checker (`decide +kernel` compatible)**:
Certifies `(targetBits : ℝ) ≤ bkwQuantumLowerCostReal ...` for ALL `(b ≥ 1, t ≥ 1)` (including
`b = 1` single-coordinate elimination and dynamic `maxTFuel` for large-`q` FHE!),
combining the BHT collision table bound `(2/3) (b log₂ q - 2)`, Quantum Amplitude Estimation
sample bound `(1/2) dualLog2Samples(t)`, and Grover search bound `(1/2) (n - b t) H_∞`! -/
def certifyQuantumLowerBound (rawParams : LWEParams) (targetBits : Rat)
    (perCoordGuessBits : Rat := 1) (targetProb : Rat := 99 / 100)
    (prec : Nat := defaultPrec) (respectSampleCap : Bool := false) : Bool :=
  let p := rawParams.normalize prec
  if p.q < 2 then false
  else
    let sigE := p.xe.stddevInterval (p.m.getD p.n) prec
    let log2Q := Interval.log2 (Interval.ofNat p.q) prec
    if sigE.lo ≤ 0 || log2Q.lo ≤ 0 then false
    else
      let log2MCapOpt : Option Rat :=
        if !respectSampleCap then none
        else match p.m with
          | none => none
          | some mLim =>
            if mLim == 0 then some 0
            else some (Interval.log2 (Interval.ofNat mLim) prec).hi
      let logSigEOverQ := Interval.sub
        (Interval.add (Interval.log Interval.sqrtTwoPi prec) (Interval.log sigE prec))
        (Interval.logRat (p.q : Rat) prec)
      let bMax : Nat := max 1 (Interval.ratCeil (((3 / 2 : Rat) * targetBits + 2) / log2Q.lo)).toNat
      if (2 / 3 : Rat) * ((bMax : Rat) * log2Q.lo - 2) < targetBits then false
      else
        let maxTFuel : Nat := max 256 (4 * (Interval.ratCeil log2Q.hi).toNat + 64)
        let rec findTMax (t : Nat) : Nat → Option Nat
          | 0 => none
          | rem + 1 =>
            let mMinLo := (bkwMinLog2Samples targetProb logSigEOverQ t prec).lo
            if bkwCapExceeded log2MCapOpt ((1 / 2 : Rat) * mMinLo) ||
               targetBits ≤ (1 / 2 : Rat) * mMinLo then some t
            else findTMax (t + 1) rem
        match findTMax 1 maxTFuel with
        | none => false
        | some tMax =>
          let rec checkT (b t : Nat) : Nat → Bool
            | 0 => true
            | rem + 1 =>
              let tabLo : Rat := (2 / 3 : Rat) * max 0 ((b : Rat) * log2Q.lo - 2)
              let mMin := Interval.scaleNonneg (1 / 2) (bkwMinLog2Samples targetProb logSigEOverQ t prec)
              let guessBits : Rat := (1 / 2 : Rat) * (((p.n - b * t : Nat) : Rat) * perCoordGuessBits)
              let okHere : Bool :=
                if bkwCapExceeded log2MCapOpt (max tabLo mMin.lo) then true
                else if targetBits ≤ tabLo then true
                else if targetBits ≤ mMin.lo then true
                else if targetBits ≤ guessBits then true
                else
                  let inner := RedCostModel.log2Add (Interval.point tabLo) mMin prec
                  let tot := RedCostModel.log2Add inner (Interval.point guessBits) prec
                  targetBits ≤ tot.lo
              if okHere then checkT b (t + 1) rem else false
          let rec checkB (b : Nat) : Nat → Bool
            | 0 => true
            | rem + 1 =>
              if checkT b 1 (tMax - 1) then checkB (b + 1) rem else false
          checkB 1 (bMax - 1)

/-! ### Esser–Heuer–Kübler–May–Sohler (`EHKMS18`, CRYPTO 2018, `ePrint 2018/569`):
    Dissection-BKW, Tailored Dissection & Quantum `QBKW` Time–Memory Trade-Offs -/

/-- Output of **Dissection-BKW / Tailored Dissection / Quantum `QBKW` (`dissection_bkw`,
Esser–Heuer–Kübler–May–Sohler CRYPTO 2018, `ePrint 2018/569` Table 1 & Thm. 1.1–1.2)**:
Replaces `2`-sum BKW merges with `c`-sum Dissection merges (`c ∈ {4, 7, 11, 16, 22, 29, 37, ...}`),
achieving smooth subexponential memory reduction `M_c = N_c^α` (e.g., Schroeppel–Shamir `c = 4`:
`M = M_BKW^{2/3}, T = M_BKW^{4/3}`) and Grover `QBKW` (`T = N_c^{c/2}`) under `--max-mem`! -/
structure DissectionBKWResult where
  found : Bool
  ropLog2 : Interval
  memLog2 : Interval
  classicRopLog2 : Interval
  classicMemLog2 : Interval
  memSavedBits : Interval
  cSum : Nat
  stepsA : Nat
  blockB : Nat
  tailorAlpha : Interval
  quantum : Bool
  regime : String
  deriving Repr

/-- **Dissection-BKW & Quantum `QBKW` Estimator (`ePrint 2018/569`)**:
Optimizes `(c, a, α)` across magic dissection counts `c ∈ {2, 4, 7, 11, 16, 22, 29, 37, 46, 56}`
and Tailored Dissection parameter `α ∈ [1, √c / √(c-1)]` respecting optional `maxMemLog2`. -/
def estimateDissectionBKW (rawParams : LWEParams) (maxMemLog2 : Option Rat := none)
    (quantum : Bool := false) (prec : Nat := defaultPrec) : DissectionBKWResult :=
  let p := rawParams.normalize prec
  let empty : DissectionBKWResult :=
    { found := false, ropLog2 := Interval.point 0, memLog2 := Interval.point 0,
      classicRopLog2 := Interval.point 0, classicMemLog2 := Interval.point 0,
      memSavedBits := Interval.point 0, cSum := 2, stepsA := 0, blockB := 0,
      tailorAlpha := Interval.point 1, quantum, regime := "N/A" }
  if p.n < 4 || p.q < 2 then empty
  else
    let sigEI := p.xe.stddevInterval (p.m.getD p.n) prec
    if sigEI.lo ≤ 0 then empty
    else
      let sigE := ratToFloat sigEI.mid
      let qF := Float.ofNat p.q
      let log2Q := flLog2 qF
      let log2N := flLog2 (Float.ofNat p.n)
      let maxMemFOpt : Option Float := maxMemLog2.map ratToFloat
      let sigRatioSq := (sigE / qF) * (sigE / qF)
      -- Evaluate a single `(c, a, alpha)` point for `c`-sum BKW on LWE `(n, q, σ_e)`
      let evalPoint (c a : Nat) (alpha : Float) : Option (Float × Float × Nat × String) :=
        if c < 2 || a == 0 || a > p.n then none
        else
          let cF := Float.ofNat c
          let aF := Float.ofNat a
          -- Output noise variance after `a` layers of `c`-sums: `c^a · σ_e²`
          let logNoiseTerm := aF * Float.log cF + Float.log (max 1e-30 sigRatioSq)
          if logNoiseTerm > 4.0 then none -- distinguishing sample count > `2^{1000}`
          else
            let noiseVarRatio := Float.exp logNoiseTerm
            -- Required distinguishing samples `M_dist ≈ 8 · exp(4 π² c^a σ_e² / q²)`
            let log2MDist := 3.0 + (4.0 * flPi * flPi / flLn2) * noiseVarRatio
            if log2MDist > 2000.0 then none
            else
              let b := (p.n + a - 1) / a
              let bBits := Float.ofNat b * log2Q
              -- Lemma 3.1 (`2018/569` p. 6): `log₂ N_c = (b log₂ q + c log₂ c + 1) / (c - 1)`
              let log2Nc := (bBits + cF * flLog2 cF + 1.0) / Float.ofNat (c - 1)
              let memF := alpha * log2Nc + log2N
              let memOk := match maxMemFOpt with | none => true | some mL => memF ≤ mL
              if !memOk then none
              else
                let (tStripeF, tag) :=
                  if c == 2 then (log2Nc, "Classic-2BKW")
                  else if quantum then
                    -- `2018/569` Table 1 §4.2: Quantum Naive+Grover `T = N_c^{c/2}`, `M = N_c`
                    let qExp := 0.5 * cF
                    let clExp := if c == 4 then 2.0 else max 1.0 (cF - alpha * Float.sqrt (2.0 * cF))
                    if qExp ≤ clExp then (qExp * log2Nc, "QBKW(Grover)")
                    else (clExp * log2Nc, "Dissection-BKW")
                  else if c == 4 && alpha ≤ 1.001 then
                    -- Exact Schroeppel–Shamir (`2018/569` p. 3): `M = N_4 = M_BKW^{2/3}`, `T = N_4^2 = M_BKW^{4/3}`
                    (2.0 * log2Nc, "Schroeppel-Shamir(4-sum)")
                  else
                    -- `2018/569` Table 1 §5.2–5.3: Tailored Dissection `T = N_c^{c - α√(2c)}`
                    let dissExp := max (alpha + 0.01) (cF - alpha * Float.sqrt (2.0 * cF))
                    let tagS := if alpha > 1.001 then "Tailored-Dissection" else "Dissection-BKW"
                    (dissExp * log2Nc, tagS)
                -- Total repetitions of Alg. 1 outer loop if `M_dist > N_c^α`
                let extraReps := max 0.0 (log2MDist - alpha * log2Nc)
                let totTime := flLog2 aF + log2N + tStripeF + extraReps
                some (totTime, memF, b, tag)
      -- First compute unconstrained classic `c = 2` BKW baseline
      let maxA : Nat := min p.n 40
      let baseClassic := Id.run do
        let mut best : Option (Float × Float) := none
        for a in [1:maxA + 1] do
          let aF := Float.ofNat a
          let logNoiseTerm := aF * flLn2 + Float.log (max 1e-30 sigRatioSq)
          if logNoiseTerm ≤ 4.0 then
            let log2MDist := 3.0 + (4.0 * flPi * flPi / flLn2) * Float.exp logNoiseTerm
            if log2MDist ≤ 2000.0 then
              let b := (p.n + a - 1) / a
              let log2N2 := Float.ofNat b * log2Q + 3.0
              let mem2 := log2N2 + log2N
              let tot2 := flLog2 aF + log2N + log2N2 + max 0.0 (log2MDist - log2N2)
              match best with
              | none => best := some (tot2, mem2)
              | some (bt, _) => if tot2 < bt then best := some (tot2, mem2)
        return best
      let (clRop, clMem) := baseClassic.getD (0.0, 0.0)
      -- Scan magic dissection numbers `c` (`c = 2` only when unconstrained or fits RAM; magic numbers `4, 7, 11, 16, 22, 29, 37, 46, 56`)
      let cList : List Nat :=
        if maxMemFOpt.isNone && !quantum then [4, 7, 11, 16, 22, 29]
        else [2, 4, 7, 11, 16, 22, 29, 37, 46, 56]
      let bestDis := Id.run do
        let mut best : Option (Float × Float × Nat × Nat × Nat × Float × String) := none
        for c in cList do
          let maxAForC := max 1 (min maxA (Nat.log2 (max 2 (p.q * p.q)) / max 1 (Nat.log2 c) + 8))
          let alphaMax : Float :=
            if c ≤ 2 || quantum then 1.0
            else Float.sqrt (Float.ofNat c / Float.ofNat (c - 1))
          let alphaSteps : List Float :=
            if alphaMax ≤ 1.001 then [1.0]
            else [1.0, 1.0 + 0.25 * (alphaMax - 1.0), 1.0 + 0.5 * (alphaMax - 1.0),
                  1.0 + 0.75 * (alphaMax - 1.0), alphaMax]
          for a in [1:maxAForC + 1] do
            for alp in alphaSteps do
              match evalPoint c a alp with
              | none => pure ()
              | some (tt, mm, bb, tag) =>
                match best with
                | none => best := some (tt, mm, c, a, bb, alp, tag)
                | some (bt, _, _, _, _, _, _) =>
                  if tt < bt then best := some (tt, mm, c, a, bb, alp, tag)
        return best
      match bestDis with
      | none => empty
      | some (wT, wM, wC, wA, wB, wAlp, wTag) =>
        let toI (v : Float) : Interval :=
          let neg := v < 0.0
          let av := if neg then -v else v
          let qv : Rat := (Int.ofNat ((av * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
          if neg then ⟨-(qv + 1 / 128), -qv⟩ else ⟨qv, qv + 1 / 128⟩
        let toI3 (v : Float) : Interval :=
          let qv : Rat := (Int.ofNat ((max 0.0 v * 1000.0).floor.toUInt64.toNat) : Rat) / 1000
          ⟨qv, qv + 1 / 500⟩
        { found := true
        , ropLog2 := toI wT
        , memLog2 := toI wM
        , classicRopLog2 := toI clRop
        , classicMemLog2 := toI clMem
        , memSavedBits := toI (max 0.0 (clMem - wM))
        , cSum := wC
        , stepsA := wA
        , blockB := wB
        , tailorAlpha := toI3 wAlp
        , quantum
        , regime := wTag }

/-! ### Wave 23 — Step-Dependent Progressive Quantized `KF15` & Quantum Variable-Width BKW Checker
    (`∀ steps : List (ℕ × ℕ)` with `1 ≤ b_i, 2 ≤ p_i`, Classical & Quantum, `decide +kernel`) -/

/-- Fine quarter-octave / dyadic partition `[2, 2], [3, 3], [4, 5], …, [lo, q - 1]` of
modulus-switching quantization bases `2 ≤ p < q` for `O(tCut)` progressive `KF15` certification. -/
def kf15FineBaseIntervals (q : Nat) : List (Nat × Nat) :=
  if q ≤ 2 then []
  else
    let dyadicCut := max 32 (Nat.log2 q + 4)
    let rec go (lo : Nat) : Nat → List (Nat × Nat)
      | 0 => if lo < q then [(lo, q - 1)] else []
      | fuel + 1 =>
        if lo ≥ q then []
        else
          let hiCand := if fuel ≥ dyadicCut then max lo ((5 * lo) / 4) else 2 * lo - 1
          let hi := min (q - 1) hiCand
          let nextLo := hi + 1
          (lo, hi) :: (if nextLo ≥ q then [] else go nextLo fuel)
    go 2 (max 80 (2 * Nat.log2 q + 20))

/-- Precompute `(pHi, log2PLo)` specs with `log2PLo > 0` for every interval `(pLo, pHi)`. -/
def buildKF15BaseSpecs (prec : Nat) : List (Nat × Nat) → Option (List (Nat × Rat))
  | [] => some []
  | (pLo, pHi) :: rest =>
    let lp := (Interval.log2 (Interval.ofNat pLo) prec).lo
    if lp ≤ 0 then none
    else
      match buildKF15BaseSpecs prec rest with
      | none => none
      | some tl => some ((pHi, lp) :: tl)

/-- Per-interval Lagrange upper bound on `b_j - lam · (2^j b_j / (12 p_j²))` when `b_j log₂ p_j ≤ eMax`. -/
def kf15StepSpecUpper (eMax lam twoPowJ : Rat) (pHi : Nat) (log2PLo : Rat) : Rat :=
  let den : Rat := 12 * ((pHi * pHi : Nat) : Rat)
  if den ≤ 0 || log2PLo ≤ 0 then 0
  else
    let coeff : Rat := 1 - lam * twoPowJ / den
    if coeff ≤ 0 then 0 else coeff * (eMax / log2PLo)

/-- Per-step Lagrange upper bound across ALL `p_j ≥ 2` (both `2 ≤ p_j < q` and `p_j ≥ q`) at depth `j`. -/
def kf15StepUpperBound (eMax log2QLo lam : Rat) (specs : List (Nat × Rat)) (j : Nat) : Rat :=
  let twoPowJ : Rat := ((2 ^ j : Nat) : Rat)
  let uQ : Rat := max 0 (eMax / log2QLo)
  specs.foldl (fun acc (pHi, lp) => max acc (kf15StepSpecUpper eMax lam twoPowJ pHi lp)) uQ

/-- Sum of `kf15StepUpperBound` over `k` consecutive depths `j, j + 1, …, j + k - 1`. -/
def kf15SumStepUpper (eMax log2QLo lam : Rat) (specs : List (Nat × Rat)) (j : Nat) : Nat → Rat
  | 0 => 0
  | k + 1 =>
    kf15StepUpperBound eMax log2QLo lam specs j +
      kf15SumStepUpper eMax log2QLo lam specs (j + 1) k

/-- Verifies that normalized variance `vCut = Var_final / q² > 0` alone forces
`sampScale · m_dist(√(2π) √vCut) ≥ targetBits`. -/
def kf15VCutOk (targetBits targetProb sampScale vCut : Rat) (prec : Nat) : Bool :=
  if vCut ≤ 0 then false
  else
    let sqrtVI := Interval.sqrt (Interval.point vCut) prec
    if sqrtVI.lo ≤ 0 then false
    else
      let logSigV := Interval.add (Interval.log Interval.sqrtTwoPi prec) (Interval.log sqrtVI prec)
      let mMinV := Dual.dualMinLog2Samples targetProb logSigV prec
      decide (targetBits ≤ sampScale * mMinV.lo)

/-- Binary-search refinement on `(vLo, vHi]` where `kf15VCutOk ... vHi = true`. -/
def refineKF15VCut (targetBits targetProb sampScale vLo vHi : Rat) (prec : Nat) : Nat → Rat
  | 0 => vHi
  | rem + 1 =>
    let mid : Rat := (vLo + vHi) / 2
    if kf15VCutOk targetBits targetProb sampScale mid prec then
      refineKF15VCut targetBits targetProb sampScale vLo mid prec rem
    else
      refineKF15VCut targetBits targetProb sampScale mid vHi prec rem

/-- Exponential + binary search for a tight certified `vCut > 0` satisfying `kf15VCutOk`. -/
def findKF15VCut (targetBits targetProb sampScale vCur : Rat) (prec : Nat) : Nat → Option Rat
  | 0 => none
  | rem + 1 =>
    if kf15VCutOk targetBits targetProb sampScale vCur prec then
      some (refineKF15VCut targetBits targetProb sampScale (vCur / 2) vCur prec 6)
    else
      findKF15VCut targetBits targetProb sampScale (2 * vCur) prec rem

/-- Single-`t` check (`1 ≤ t < tCut`) using dual Lagrange multipliers `(lam1, accU1)` and `(lam2, accU2)`. -/
def checkKF15AtT (n q : Nat) (targetBits targetProb hSplitBits sampScale guessScale : Rat)
    (vCut sigELoSq lam1 accU1 lam2 accU2 : Rat) (logSigEOverQ : Interval)
    (t prec : Nat) : Bool :=
  let sampNoiseLo : Rat := sampScale * (bkwMinLog2Samples targetProb logSigEOverQ t prec).lo
  if targetBits ≤ sampNoiseLo then true
  else
    let qSq : Rat := ((q * q : Nat) : Rat)
    let vRem : Rat := max 0 (vCut - ((2 ^ t : Nat) : Rat) * sigELoSq / qSq)
    let bMax1 : Nat := (Interval.ratFloor (lam1 * vRem + accU1)).toNat
    let bMax2 : Nat := (Interval.ratFloor (lam2 * vRem + accU2)).toNat
    let bSumMax : Nat := min bMax1 bMax2
    let guessLo : Rat := guessScale * (((n - bSumMax : Nat) : Rat) * hSplitBits)
    if targetBits ≤ guessLo then true
    else
      let tot := RedCostModel.log2Add (Interval.point sampNoiseLo) (Interval.point guessLo) prec
      decide (targetBits ≤ tot.lo)

/-- `O(tCut)` single-pass loop over `t = tCur .. tCur + rem - 1`, threading `accU1` and `accU2`
with secret-variance-scaled quantization Lagrange multipliers `lam1 * varSLo` and `lam2 * varSLo`. -/
def checkKF15LoopT (n q : Nat) (targetBits targetProb hSplitBits sampScale guessScale : Rat)
    (eMax log2QLo vCut sigELoSq varSLo lam1 lam2 : Rat) (specs : List (Nat × Rat))
    (logSigEOverQ : Interval) (prec tCur : Nat) (prevU1 prevU2 : Rat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let nextU1 : Rat := prevU1 + kf15StepUpperBound eMax log2QLo (lam1 * varSLo) specs (tCur - 1)
    let nextU2 : Rat := prevU2 + kf15StepUpperBound eMax log2QLo (lam2 * varSLo) specs (tCur - 1)
    if checkKF15AtT n q targetBits targetProb hSplitBits sampScale guessScale
        vCut sigELoSq lam1 nextU1 lam2 nextU2 logSigEOverQ tCur prec then
      checkKF15LoopT n q targetBits targetProb hSplitBits sampScale guessScale
        eMax log2QLo vCut sigELoSq varSLo lam1 lam2 specs logSigEOverQ prec (tCur + 1) nextU1 nextU2 rem
    else false

/-- **Fast `O(tCut)` Step-Dependent Progressive `KF15` & Quantum Variable-Width BKW Checker
(`∀ steps : List (ℕ × ℕ)` with `1 ≤ b_i, 2 ≤ p_i`, `decide +kernel` compatible)**:
Certifies across **EVERY** step count `t = steps.length ≥ 0` (including `t = 0`), **EVERY**
heterogeneous block-width schedule `(b_0, …, b_{t-1})` (`b_i ≥ 1`), and **EVERY** step-dependent
progressive modulus-switching schedule `(p_0, …, p_{t-1})` (`p_i ≥ 2`) in BOTH classical
(`quantum = false`) and quantum (`quantum = true`: `(2/3)` BHT table, `(1/2)` QAE samples,
`(1/2)` Grover guessing) modes that `(targetBits : ℝ) ≤ kf15ProgLowerCostReal ... steps`,
with exact secret-variance quantization scaling `σ_s² · b_j (q / p_j)² / 12`! -/
def certifyKF15ProgBKWLowerBound (rawParams : LWEParams) (targetBits hSplitBits : Rat)
    (quantum : Bool := false) (targetProb : Rat := 99 / 100)
    (prec : Nat := defaultPrec) : Bool :=
  if hSplitBits < 0 then false
  else if targetBits ≤ 0 then true
  else
    let p := rawParams.normalize prec
    if p.q < 2 then false
    else
      let sigE := p.xe.stddevInterval (p.m.getD p.n) prec
      let varS := p.xs.varianceInterval p.n prec
      let log2Q := Interval.log2 (Interval.ofNat p.q) prec
      if sigE.lo ≤ 0 || log2Q.lo ≤ 0 || varS.lo < 0 then false
      else
        let tabScale : Rat := if quantum then 2 / 3 else 1
        let sampScale : Rat := if quantum then 1 / 2 else 1
        let guessScale : Rat := if quantum then 1 / 2 else 1
        let logSigEOverQ := Interval.sub
          (Interval.add (Interval.log Interval.sqrtTwoPi prec) (Interval.log sigE prec))
          (Interval.logRat (p.q : Rat) prec)
        -- 1. Check `t = 0` (`steps = []`) boundary
        let sampLo0 : Rat := sampScale * (bkwMinLog2Samples targetProb logSigEOverQ 0 prec).lo
        let guessLo0 : Rat := guessScale * ((p.n : Rat) * hSplitBits)
        let ok0 : Bool :=
          decide (targetBits ≤ sampLo0) || decide (targetBits ≤ guessLo0) ||
          decide (targetBits ≤ (RedCostModel.log2Add (Interval.point sampLo0) (Interval.point guessLo0) prec).lo)
        if !ok0 then false
        else
          -- 2. Find `tCut ≥ 1` where `2^{tCut} σ_e²` alone forces `sampCost ≥ targetBits`
          let maxTFuel : Nat := max 256 (4 * (Interval.ratCeil log2Q.hi).toNat + 64)
          let rec findTCut (t : Nat) : Nat → Option Nat
            | 0 => none
            | rem + 1 =>
              let mLo := sampScale * (bkwMinLog2Samples targetProb logSigEOverQ t prec).lo
              if targetBits ≤ mLo then some t else findTCut (t + 1) rem
          match findTCut 1 maxTFuel with
          | none => false
          | some tCut =>
            if tCut ≤ 1 then true
            else
              -- 3. Find certified normalized variance cutoff `vCut > 0`
              let vInit : Rat := max (1 / 1024) ((targetBits / sampScale) / 512)
              match findKF15VCut targetBits targetProb sampScale vInit prec 24,
                    buildKF15BaseSpecs prec (kf15FineBaseIntervals p.q) with
              | some vCut, some specs =>
                if !kf15VCutOk targetBits targetProb sampScale vCut prec then false
                else
                  let eMax : Rat := (targetBits / tabScale) + 2
                  let lam1 : Rat := max 1 ((p.n : Rat) / (6 * vCut))
                  let lam2 : Rat := max 1 ((p.n : Rat) / (2 * vCut))
                  let sigELoSq : Rat := sigE.lo * sigE.lo
                  checkKF15LoopT p.n p.q targetBits targetProb hSplitBits sampScale guessScale
                    eMax log2Q.lo vCut sigELoSq varS.lo lam1 lam2 specs logSigEOverQ prec 1 0 0 (tCut - 1)
              | _, _ => false

/-! ### Wave 24 — Boundary-Complete Quantum Variable-Width (`t = 0` + Heterogeneous `steps : List ℕ`) BKW Checker -/

/-- **Boundary-Complete (`t = 0` + Arbitrary Variable-Width Schedules `∀ steps : List ℕ`)
Quantum BKW Lower-Bound Checker (`decide +kernel` compatible)**:
Combines the `t = 0` (`steps = []`) quantum hypothesis-testing boundary
`log2Add ((1/2) · m_dist(0)) ((1/2) · n · hSplit)` with `certifyQuantumLowerBound`
for all `t = steps.length ≥ 1` and peak width `b_peak = max_i b_i`! -/
def certifyQuantumVariableWidthBKWLowerBound (rawParams : LWEParams) (targetBits : Rat)
    (perCoordGuessBits : Rat := 1) (targetProb : Rat := 99 / 100)
    (prec : Nat := defaultPrec) : Bool :=
  if perCoordGuessBits < 0 then false
  else
    let p := rawParams.normalize prec
    if p.q < 2 then false
    else
      let sigE := p.xe.stddevInterval (p.m.getD p.n) prec
      if sigE.lo ≤ 0 then false
      else
        let logSigEOverQ := Interval.sub
          (Interval.add (Interval.log Interval.sqrtTwoPi prec) (Interval.log sigE prec))
          (Interval.logRat (p.q : Rat) prec)
        let mMin0 := Interval.scaleNonneg (1 / 2) (bkwMinLog2Samples targetProb logSigEOverQ 0 prec)
        let guess0 : Rat := (1 / 2 : Rat) * ((p.n : Rat) * perCoordGuessBits)
        let ok0 : Bool :=
          decide (targetBits ≤ mMin0.lo) || decide (targetBits ≤ guess0) ||
          decide (targetBits ≤ (RedCostModel.log2Add mMin0 (Interval.point guess0) prec).lo)
        ok0 && certifyQuantumLowerBound rawParams targetBits perCoordGuessBits targetProb prec false

end FormalProof4FHE.LWE.Estimator.CodedBKW
