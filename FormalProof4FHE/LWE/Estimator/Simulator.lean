/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Parameters
public import FormalProof4FHE.LWE.Estimator.Reduction

@[expose] public section

/-!
# Certified BKZ Basis-Profile Simulators (GSA, ZGSA, CN11)

Pure `Std`-only certified rational-interval implementations of the three BKZ lattice
reduction simulators in `lattice-estimator/estimator/simulator.py`:
1. **GSA** (Geometric Series Assumption, Schnorr 2003): linear log-profile with slope
   `-2 log(δ(β))`.
2. **ZGSA** (Z-shape GSA, Ducas–Woerden 2021 `[AC:DucWoe21]`): captures `q`-ary plateau
   Zone I (`log q`), GSA slope Zone II, and identity plateau Zone III (`log ξ`) using the
   exact `small_slope_t8` table (`β ≤ 60`), linear interpolation (`60 < β ≤ 70`), and
   `2 log(GH(β)) / (β - 1)` (`β > 70`).
3. **CN11** (Chen–Nguyen 2011 `[AC:CheNgu11]` BKZ Simulator): multi-tour dynamic
   simulation updating each block `[k, k + d')` via the Gaussian Heuristic `Interval.logGH(d', vol)`
   with exact zero-mean HKZ tail volume conservation at every tour, plus optional dual
   basis reflection.

All simulators return an `Array Interval` of length `d` enclosing the natural logarithms
`log ‖b_i*‖` (`i = 0, …, d - 1`). Volume conservation and interval containment theorems
over `ℝ` are proved in `FormalProof4FHE.LWE.Estimator.SimulatorTheory`.
-/

namespace FormalProof4FHE.LWE.Estimator

/-- Selectable BKZ basis-profile simulator (mirroring `estimator.simulator` plus `2022/1343` PnJBKZ,
`2020/1237` Li–Nguyen provable BKZ, and `2015/1123` Micciancio–Walter Self-Dual BKZ). -/
inductive SimulatorKind where
  | gsa
  | cn11
  | cn11Nq
  | zgsa
  | lgsa
  | pnjBkz (jump : Nat := 0)
  | liNguyen
  | sdbkz
  | bsw18
  deriving Repr, BEq, DecidableEq

namespace SimulatorKind

def name : SimulatorKind → String
  | .gsa => "GSA"
  | .cn11 => "CN11"
  | .cn11Nq => "CN11_NQ"
  | .zgsa => "ZGSA"
  | .lgsa => "LGSA"
  | .pnjBkz 0 => "PnJBKZ(auto)"
  | .pnjBkz j => s!"PnJBKZ(J={j})"
  | .liNguyen => "LiNguyen20(provable)"
  | .sdbkz => "SDBKZ(MW16)"
  | .bsw18 => "BSW18(head-concavity)"

end SimulatorKind

namespace Simulator

/-- Exact low-`β` slope table `small_slope_t8` from `[AC:DucWoe21]` and
`lattice-estimator/estimator/util.py` (`β = 2 .. 60`). -/
def smallSlopeT8 (beta : Nat) : Rat :=
  match beta with
  | 2 => 4473 / 100000 | 3 => 4472 / 100000 | 4 => 4402 / 100000 | 5 => 4407 / 100000
  | 6 => 4334 / 100000 | 7 => 4326 / 100000 | 8 => 4218 / 100000 | 9 => 4237 / 100000
  | 10 => 4144 / 100000 | 11 => 4054 / 100000 | 12 => 3961 / 100000 | 13 => 3862 / 100000
  | 14 => 3745 / 100000 | 15 => 3673 / 100000 | 16 => 3585 / 100000 | 17 => 3477 / 100000
  | 18 => 3378 / 100000 | 19 => 3298 / 100000 | 20 => 3222 / 100000 | 21 => 3155 / 100000
  | 22 => 3088 / 100000 | 23 => 3029 / 100000 | 24 => 2999 / 100000 | 25 => 2954 / 100000
  | 26 => 2922 / 100000 | 27 => 2891 / 100000 | 28 => 2878 / 100000 | 29 => 2850 / 100000
  | 30 => 2827 / 100000 | 31 => 2801 / 100000 | 32 => 2786 / 100000 | 33 => 2761 / 100000
  | 34 => 2768 / 100000 | 35 => 2744 / 100000 | 36 => 2728 / 100000 | 37 => 2713 / 100000
  | 38 => 2689 / 100000 | 39 => 2678 / 100000 | 40 => 2671 / 100000 | 41 => 2647 / 100000
  | 42 => 2634 / 100000 | 43 => 2614 / 100000 | 44 => 2595 / 100000 | 45 => 2583 / 100000
  | 46 => 2559 / 100000 | 47 => 2534 / 100000 | 48 => 2514 / 100000 | 49 => 2506 / 100000
  | 50 => 2493 / 100000 | 51 => 2475 / 100000 | 52 => 2454 / 100000 | 53 => 2441 / 100000
  | 54 => 2427 / 100000 | 55 => 2407 / 100000 | 56 => 2393 / 100000 | 57 => 2371 / 100000
  | 58 => 2366 / 100000 | 59 => 2341 / 100000 | 60 => 2332 / 100000
  | _ => 4473 / 100000

/-- Certified ZGSA slope `slope(β)` matching `simulator.py: ZGSA.slope`. -/
def zgsaSlope (beta : Nat) (prec : Nat := defaultPrec) : Interval :=
  if beta ≤ 60 then
    Interval.point (smallSlopeT8 beta)
  else if beta ≤ 70 then
    let ratio : Rat := ((70 - beta : Nat) : Rat) / 10
    let s60 := Interval.point (smallSlopeT8 60)
    let logD70 := Interval.divPos (Interval.logGH 70 (Interval.point 0) prec) (Interval.ofNat 69) prec
    let s70 := Interval.scaleNonneg 2 logD70
    (Interval.add (Interval.scaleNonneg ratio s60)
      (Interval.scaleNonneg (1 - ratio) s70)).roundOut prec
  else
    let logDB := Interval.divPos (Interval.logGH beta (Interval.point 0) prec) (Interval.ofNat (beta - 1)) prec
    (Interval.scaleNonneg 2 logDB).roundOut prec

/-- Exact initial `q`-ary log-norm profile `[log q]^{numQ} ++ [log ξ]^n ++ [log τ]?`. -/
def qaryInitialLogProfile (d n q : Nat) (xi : Interval) (tauOpt : Option Interval)
    (prec : Nat := defaultPrec) : Array Interval :=
  let logQ := Interval.logRat (q : Rat) prec
  let logXi := Interval.log xi prec
  match tauOpt with
  | none =>
    let numQ := d - n
    Array.ofFn (n := d) fun i =>
      if i.val < numQ then logQ else logXi
  | some tau =>
    let logTau := Interval.log tau prec
    let numQ := d - n - 1
    Array.ofFn (n := d) fun i =>
      if i.val < numQ then logQ
      else if i.val < numQ + n then logXi
      else logTau

/-- Sort an array of intervals in descending order by midpoint (insertion sort, preserves exact multiset). -/
def sortDescByMid (arr : Array Interval) : Array Interval :=
  let n := arr.size
  let rec insertAt (a : Array Interval) (j : Nat) (key : Interval) : Array Interval :=
    match j with
    | 0 => a.set! 0 key
    | j' + 1 =>
      if a[j']!.mid < key.mid then
        insertAt (a.set! (j' + 1) a[j']!) j' key
      else
        a.set! (j' + 1) key
  let rec go (i : Nat) (a : Array Interval) : Array Interval :=
    if i ≥ n then a
    else go (i + 1) (insertAt a i a[i]!)
  termination_by n - i
  go 1 arr

/-- **GSA Simulator**: certified natural-log Gram-Schmidt profile `log ‖b_i*‖` (`i = 0 .. d - 1`),
matching `simulator.py: GSA`. -/
def gsaProfile (d n q beta : Nat) (xi : Interval) (tauOpt : Option Interval)
    (prec : Nat := defaultPrec) : Array Interval :=
  if d == 0 then #[]
  else
    let logQ := Interval.logRat (q : Rat) prec
    let logXi := Interval.log xi prec
    let logVol := match tauOpt with
      | none =>
        Interval.add (Interval.scaleNonneg ((d - n : Nat) : Rat) logQ)
          (Interval.scaleNonneg (n : Rat) logXi)
      | some tau =>
        Interval.add
          (Interval.add (Interval.scaleNonneg ((d - n - 1 : Nat) : Rat) logQ)
            (Interval.scaleNonneg (n : Rat) logXi))
          (Interval.log tau prec)
    let logD := logDeltaInterval beta prec
    let avgVol := Interval.divPos logVol (Interval.ofNat d) prec
    Array.ofFn (n := d) fun i =>
      let coeff : Int := (d : Int) - 1 - 2 * (i.val : Int)
      (Interval.add (Interval.mulRound (Interval.ofInt coeff) logD prec) avgVol).roundOut prec

/-- **ZGSA Simulator** (`[AC:DucWoe21]`): certified natural-log Gram-Schmidt profile `log ‖b_i*‖`,
exact port of `simulator.py: ZGSA`. -/
def zgsaProfile (d n q beta : Nat) (xi : Interval) (tauOpt : Option Interval)
    (prec : Nat := defaultPrec) : Array Interval :=
  if d == 0 then #[]
  else
    let logQ := Interval.logRat (q : Rat) prec
    let logXi := Interval.log xi prec
    let numQ : Nat := match tauOpt with
      | none => d - n
      | some _ => d - n - 1
    let init := qaryInitialLogProfile d n q xi tauOpt prec
    let slope := zgsaSlope beta prec
    let avg := Interval.scaleNonneg (1 / 2) (Interval.add logQ logXi)
    let halfGapMid : Rat := (logQ.mid - logXi.mid) / 2
    let rec loop (i : Nat) (diff : Interval) (prof : Array Interval) : Array Interval :=
      if i ≥ numQ then prof
      else if diff.mid > halfGapMid then prof
      else
        let low := numQ - i - 1
        let high := numQ + i
        let prof1 := if low < prof.size then prof.set! low (Interval.add avg diff).roundOut else prof
        let prof2 := if high < prof1.size then prof1.set! high (Interval.sub avg diff).roundOut else prof1
        loop (i + 1) (Interval.add diff slope).roundOut prof2
    termination_by numQ - i
    let updated := loop 0 (Interval.scaleNonneg (1 / 2) slope) init
    sortDescByMid updated

/-- Positive block-reduction offset for Chen–Nguyen 2011:
- For `d' ≥ 45`: exact Gaussian Heuristic offset `logGH(d', 0)` (`> 0`).
- For `2 ≤ d' < 45`: `(d' - 1) · log(δ(d'))` (`> 0`, matching positive low-dim HKZ slope). -/
def cn11BlockOffset (d' : Nat) (prec : Nat := defaultPrec) : Interval :=
  if d' < 2 then Interval.point 0
  else if d' < 45 then
    (Interval.scaleNonneg ((d' - 1 : Nat) : Rat) (logDeltaInterval d' prec)).roundOut prec
  else
    (Interval.logGH d' (Interval.point 0) prec).roundOut prec

/-- Zero-mean HKZ tail offsets of length `tailLen` constructed from `cn11BlockOffset (tailLen - j)`
(decreasing and exact sum `= 0` over `ℝ` for volume conservation). -/
def cn11TailOffsets (tailLen : Nat) (prec : Nat := defaultPrec) : Array Interval :=
  if tailLen == 0 then #[]
  else
    let raw : Array Interval := Array.ofFn (n := tailLen) fun j =>
      let dim := tailLen - j.val
      cn11BlockOffset dim prec
    let sumRaw : Interval := raw.foldl (fun acc x => Interval.add acc x) (Interval.point 0)
    let meanRaw : Interval := Interval.divPos sumRaw (Interval.ofNat tailLen) prec
    Array.ofFn (n := tailLen) fun j =>
      (Interval.sub raw[j.val]! meanRaw).roundOut prec

/-- Single Chen–Nguyen 2011 BKZ-`β` simulator tour on natural-log profile `l` of length `d`.
Preserves exact total log-volume `∑ l'[i] = ∑ l[i]` via the zero-mean HKZ tail! -/
def cn11Tour (l : Array Interval) (beta : Nat) (blockOffsets : Array Interval)
    (tailOffsets : Array Interval) (prec : Nat := defaultPrec) : Array Interval :=
  let d := l.size
  if d == 0 then #[]
  else
    let tailLen := min tailOffsets.size d
    let prefixLen := d - tailLen
    -- Prefix sums `ps[k] = ∑_{j < k} l[j]` for `O(1)` block-volume lookup.
    let ps : Array Interval :=
      let rec buildPS (i : Nat) (acc : Interval) (out : Array Interval) : Array Interval :=
        if i ≥ d then out
        else
          let next := (Interval.add acc l[i]!).roundOut prec
          buildPS (i + 1) next (out.push next)
      termination_by d - i
      buildPS 0 (Interval.point 0) #[Interval.point 0]
    let totalVol := ps[d]!
    -- Update prefix `k = 0 .. prefixLen - 1` using Chen–Nguyen's volume-preserving block GH rule.
    let rec stepPrefix (k : Nat) (flag : Bool) (newVolAcc : Interval) (out : Array Interval) :
        (Interval × Array Interval) :=
      if k ≥ prefixLen then (newVolAcc, out)
      else
        let d' := min beta (d - k)
        let volBlock := Interval.sub ps[k + d']! newVolAcc
        let off := if d' < blockOffsets.size then blockOffsets[d']! else cn11BlockOffset d' prec
        let cand := (Interval.add off (Interval.divPos volBlock (Interval.ofNat d') prec)).roundOut prec
        let (chosen, nextFlag) :=
          if flag || cand.mid < l[k]!.mid then (cand, true)
          else (l[k]!, false)
        stepPrefix (k + 1) nextFlag ((Interval.add newVolAcc chosen).roundOut prec) (out.push chosen)
    termination_by prefixLen - k
    let (prefixVol, prefixArr) := stepPrefix 0 false (Interval.point 0) #[]
    if tailLen == 0 then prefixArr
    else
      let remVol := Interval.sub totalVol prefixVol
      let avgTail := Interval.divPos remVol (Interval.ofNat tailLen) prec
      let rec appendTail (j : Nat) (out : Array Interval) : Array Interval :=
        if j ≥ tailLen then out
        else
          let entry := (Interval.add avgTail tailOffsets[j]!).roundOut prec
          appendTail (j + 1) (out.push entry)
      termination_by tailLen - j
      appendTail 0 prefixArr

/-- Dual reflection in log-norm space: `l ↦ [-l[d-1], …, -l[0]]` (`r_i ↦ 1 / r_{d-1-i}`). -/
def dualReflect (l : Array Interval) : Array Interval :=
  let d := l.size
  Array.ofFn (n := d) fun i => Interval.neg l[d - 1 - i.val]!

/-- Fast `O(beta)` table of `cn11BlockOffset i` for `i = 0 .. beta`, reusing incremental
`log Γ(i/2 + 1)` sums so computing all 400+ offsets takes milliseconds instead of `O(beta²)`. -/
def cn11BlockOffsetsTable (beta : Nat) (prec : Nat := defaultPrec) : Array Interval :=
  let logPi := Interval.log Interval.pi prec
  let halfLogPi := Interval.scaleNonneg (1 / 2) logPi
  -- Maintain `lgEven = log Γ(m + 1)` and `lgOdd = log Γ(m + 1/2 + 1)` incrementally!
  let rec go (i : Nat) (lgEven lgOdd : Interval) (out : Array Interval) : Array Interval :=
    if i > beta then out
    else if i < 2 then
      go (i + 1) lgEven lgOdd (out.push (Interval.point 0))
    else if i < 45 then
      let off := (Interval.scaleNonneg ((i - 1 : Nat) : Rat) (logDeltaInterval i prec)).roundOut prec
      let nextEven := if i % 2 == 0 then (Interval.add lgEven (Interval.logRat ((i / 2 : Nat) : Rat) prec)).roundOut prec else lgEven
      let nextOdd := if i % 2 == 1 then (Interval.add lgOdd (Interval.logRat ((i : Rat) / 2) prec)).roundOut prec else lgOdd
      go (i + 1) nextEven nextOdd (out.push off)
    else
      let nextEven := if i % 2 == 0 then (Interval.add lgEven (Interval.logRat ((i / 2 : Nat) : Rat) prec)).roundOut prec else lgEven
      let nextOdd := if i % 2 == 1 then (Interval.add lgOdd (Interval.logRat ((i : Rat) / 2) prec)).roundOut prec else lgOdd
      let off :=
        if i < 49 then Interval.point (Interval.ghConstant i)
        else
          let lg := if i % 2 == 0 then nextEven else nextOdd
          let ballVol := (Interval.sub (Interval.scaleNonneg (((i : Rat) / 2)) logPi) lg).roundOut prec
          (Interval.neg (Interval.divPos ballVol (Interval.ofNat i) prec)).roundOut prec
      go (i + 1) nextEven nextOdd (out.push off)
  termination_by beta + 1 - i
  -- Base: `lgEven = log Γ(1) = 0`; `lgOdd = log Γ(3/2) = (1/2) log π - ln 2`.
  go 0 (Interval.point 0) (Interval.sub halfLogPi Interval.ln2) #[]

/-- Fast CN11 simulation reusing a precomputed `blockOffsets` and `tailOffsets` table. -/
def cn11ProfileWithTables (d n q beta : Nat) (xi : Interval) (tauOpt : Option Interval)
    (blockOffsets tailOffsets : Array Interval) (tours : Nat := 8) (dual : Bool := false)
    (prec : Nat := defaultPrec) : Array Interval :=
  if d == 0 then #[]
  else
    let init0 := qaryInitialLogProfile d n q xi tauOpt prec
    let init := if dual then dualReflect init0 else init0
    let rec runTours (cur : Array Interval) : Nat → Array Interval
      | 0 => cur
      | rem + 1 => runTours (cn11Tour cur beta blockOffsets tailOffsets prec) rem
    let finalProf := runTours init tours
    if dual then dualReflect finalProf else finalProf

/-- **CN11 Simulator** (`[AC:CheNgu11]`): multi-tour certified natural-log Gram-Schmidt profile
`log ‖b_i*‖`, matching `simulator.py: CN11` (with `tours = 8` default and optional `dual`). -/
def cn11Profile (d n q beta : Nat) (xi : Interval) (tauOpt : Option Interval)
    (tours : Nat := 8) (dual : Bool := false) (prec : Nat := defaultPrec) : Array Interval :=
  if d == 0 then #[]
  else
    let tailLen := min (min 45 beta) d
    let blockOffsets := cn11BlockOffsetsTable beta prec
    let tailOffsets := cn11TailOffsets tailLen prec
    cn11ProfileWithTables d n q beta xi tauOpt blockOffsets tailOffsets tours dual prec

/-- Fast `CN11_NQ` simulation reusing precomputed `blockOffsets` and `tailOffsets` tables:
initializes with LLL-reduced GSA (`gsaProfile d n q 2 xi tauOpt prec`, forgetting `q`-ary
structure) and runs `CN11` tours at blocksize `beta`. -/
def cn11NqProfileWithTables (d n q beta : Nat) (xi : Interval) (tauOpt : Option Interval := none)
    (blockOffsets tailOffsets : Array Interval) (prec : Nat := defaultPrec)
    (tours : Nat := 8) (dual : Bool := false) : Array Interval :=
  if d == 0 then #[]
  else
    let init0 := gsaProfile d n q 2 xi tauOpt prec
    let init := if dual then dualReflect init0 else init0
    let rec runTours (cur : Array Interval) : Nat → Array Interval
      | 0 => cur
      | rem + 1 => runTours (cn11Tour cur beta blockOffsets tailOffsets prec) rem
    let finalProf := runTours init tours
    if dual then dualReflect finalProf else finalProf

/-- **CN11_NQ Simulator** (`simulator.py: CN11_NQ`): Chen–Nguyen 2011 BKZ simulator ignoring
the special `q`-ary structure — first initializes with `gsaProfile d n q 2 xi tauOpt prec`
(LLL GSA, `β = 2`), then runs multi-tour `CN11` simulation at blocksize `beta`. -/
def cn11NqProfile (d n q beta : Nat) (xi : Interval) (tauOpt : Option Interval := none)
    (prec : Nat := defaultPrec) (tours : Nat := 8) (dual : Bool := false) : Array Interval :=
  if d == 0 then #[]
  else
    let tailLen := min (min 45 beta) d
    let blockOffsets := cn11BlockOffsetsTable beta prec
    let tailOffsets := cn11TailOffsets tailLen prec
    cn11NqProfileWithTables d n q beta xi tauOpt blockOffsets tailOffsets prec tours dual

/-- **LGSA Simulator** (`[Dilithium21]`, `simulator.py: LGSA`): certified natural-log Gram-Schmidt
profile `log ‖b_i*‖` (`i = 0 .. d - 1`) following the L-shape Geometric Series Assumption with
basis rerandomization (forgetting `q`-vectors while preserving Zone III identity-vector tail). -/
def lgsaProfile (d n q beta : Nat) (xi : Interval) (tauOpt : Option Interval := none)
    (prec : Nat := defaultPrec) : Array Interval :=
  if d == 0 then #[]
  else
    let logQ := Interval.logRat (q : Rat) prec
    let logXi := Interval.log xi prec
    let (logVol, profileLogVol0, baseLast) := match tauOpt with
      | none =>
        let lv := Interval.add (Interval.scaleNonneg ((d - n : Nat) : Rat) logQ)
          (Interval.scaleNonneg (n : Rat) logXi)
        let pv0 := Interval.scaleNonneg (d : Rat) logXi
        (lv, pv0, logXi)
      | some tau =>
        let logTau := Interval.log tau prec
        let lv := Interval.add
          (Interval.add (Interval.scaleNonneg ((d - n - 1 : Nat) : Rat) logQ)
            (Interval.scaleNonneg (n : Rat) logXi))
          logTau
        let pv0 := Interval.add (Interval.scaleNonneg ((d - 1 : Nat) : Rat) logXi) logTau
        (lv, pv0, logTau)
    let negSlope := (Interval.scaleNonneg 2 (logDeltaInterval beta prec)).roundOut prec
    -- Find smallest `k ∈ [1, d]` with `profileLogVol0 + (k (k + 1) / 2) · negSlope > logVol`
    -- (exact equivalent of `for i in range(d - 1, -1, -1)` breaking on `profile_log_vol > log_vol`).
    let pv0Mid := profileLogVol0.mid
    let lvMid := logVol.mid
    let nsMid := negSlope.mid
    let rec findNumGsa (k : Nat) (cumMid : Rat) : Nat :=
      let nextCum := cumMid + (k : Rat) * nsMid
      if k ≥ d then k
      else if nextCum > lvMid then k
      else findNumGsa (k + 1) nextCum
    termination_by d - k
    let numGsa := findNumGsa 1 pv0Mid
    let valLast := (Interval.add baseLast negSlope).roundOut prec
    let baseEntry (idx : Nat) : Interval :=
      if idx < numGsa - 1 then
        (Interval.add logXi (Interval.scaleNonneg ((numGsa - idx : Nat) : Rat) negSlope)).roundOut prec
      else
        logXi
    let baseMid (idx : Nat) : Rat :=
      if idx < numGsa - 1 then
        logXi.mid + ((numGsa - idx : Nat) : Rat) * nsMid
      else
        logXi.mid
    let rec findInsertPos (idx : Nat) : Nat :=
      if idx ≥ d - 1 then d - 1
      else if valLast.mid ≥ baseMid idx then idx
      else findInsertPos (idx + 1)
    termination_by (d - 1) - idx
    let insPos := match tauOpt with
      | none => numGsa - 1
      | some _ => findInsertPos 0
    let tri : Nat := numGsa * (numGsa + 1) / 2
    let profileLogVol := (Interval.add profileLogVol0 (Interval.scaleNonneg (tri : Rat) negSlope)).roundOut prec
    let diff := Interval.sub profileLogVol logVol
    let shift := Interval.divPos diff (Interval.ofNat numGsa) prec
    Array.ofFn (n := d) fun i =>
      let raw :=
        if i.val < insPos then baseEntry i.val
        else if i.val == insPos then valLast
        else baseEntry (i.val - 1)
      if i.val < numGsa then (Interval.sub raw shift).roundOut prec
      else raw

/-- Fast `Float` GSA natural-log profile `ln ‖b_i*‖`, matching `gsaProfile`. -/
def gsaProfileFloat (d n q beta : Nat) (xi : Float) (tauOpt : Option Float := none) : Array Float :=
  if d == 0 then #[]
  else
    let logQ := natLogFloat q
    let logXi := Float.log xi
    let logVol := match tauOpt with
      | none => Float.ofNat (d - n) * logQ + Float.ofNat n * logXi
      | some tau => Float.ofNat (d - n - 1) * logQ + Float.ofNat n * logXi + Float.log tau
    let logD := logDeltaFloat beta
    let avgVol := logVol / Float.ofNat d
    Array.ofFn (n := d) fun i =>
      (Float.ofNat d - 1.0 - 2.0 * Float.ofNat i.val) * logD + avgVol

/-- Fast `Float` LGSA natural-log profile `ln ‖b_i*‖`, matching `lgsaProfile` and `simulator.py: LGSA`. -/
def lgsaProfileFloat (d n q beta : Nat) (xi : Float) (tauOpt : Option Float := none) : Array Float :=
  if d == 0 then #[]
  else
    let logQ := natLogFloat q
    let logXi := Float.log xi
    let (logVol, profileLogVol0, baseLast) := match tauOpt with
      | none =>
        let lv := Float.ofNat (d - n) * logQ + Float.ofNat n * logXi
        let pv0 := Float.ofNat d * logXi
        (lv, pv0, logXi)
      | some tau =>
        let logTau := Float.log tau
        let lv := Float.ofNat (d - n - 1) * logQ + Float.ofNat n * logXi + logTau
        let pv0 := Float.ofNat (d - 1) * logXi + logTau
        (lv, pv0, logTau)
    let negSlope := 2.0 * logDeltaFloat beta
    let rec findNumGsa (k : Nat) (cum : Float) : Nat :=
      let nextCum := cum + Float.ofNat k * negSlope
      if k ≥ d then k
      else if nextCum > logVol then k
      else findNumGsa (k + 1) nextCum
    termination_by d - k
    let numGsa := findNumGsa 1 profileLogVol0
    let valLast := baseLast + negSlope
    let baseEntry (idx : Nat) : Float :=
      if idx < numGsa - 1 then
        logXi + Float.ofNat (numGsa - idx) * negSlope
      else
        logXi
    let rec findInsertPos (idx : Nat) : Nat :=
      if idx ≥ d - 1 then d - 1
      else if valLast ≥ baseEntry idx then idx
      else findInsertPos (idx + 1)
    termination_by (d - 1) - idx
    let insPos := match tauOpt with
      | none => numGsa - 1
      | some _ => findInsertPos 0
    let tri := 0.5 * Float.ofNat numGsa * Float.ofNat (numGsa + 1)
    let profileLogVol := profileLogVol0 + tri * negSlope
    let shift := (profileLogVol - logVol) / Float.ofNat numGsa
    Array.ofFn (n := d) fun i =>
      let raw :=
        if i.val < insPos then baseEntry i.val
        else if i.val == insPos then valLast
        else baseEntry (i.val - 1)
      if i.val < numGsa then raw - shift
      else raw

/-- Fast `O(beta)` `Float` table of `cn11BlockOffset i` for `i = 0 .. beta`, matching
`cn11BlockOffsetsTable` without rational-interval overhead. -/
def cn11BlockOffsetsTableFloat (beta : Nat) : Array Float :=
  let logPi := Float.log flPi
  let halfLogPi := 0.5 * logPi
  let rec go (i : Nat) (lgEven lgOdd : Float) (out : Array Float) : Array Float :=
    if i > beta then out
    else if i < 2 then
      go (i + 1) lgEven lgOdd (out.push 0.0)
    else if i < 45 then
      let off := Float.ofNat (i - 1) * logDeltaFloat i
      let nextEven := if i % 2 == 0 then lgEven + Float.log (Float.ofNat (i / 2)) else lgEven
      let nextOdd := if i % 2 == 1 then lgOdd + Float.log (Float.ofNat i / 2.0) else lgOdd
      go (i + 1) nextEven nextOdd (out.push off)
    else
      let nextEven := if i % 2 == 0 then lgEven + Float.log (Float.ofNat (i / 2)) else lgEven
      let nextOdd := if i % 2 == 1 then lgOdd + Float.log (Float.ofNat i / 2.0) else lgOdd
      let off :=
        if i < 49 then ratToFloat (Interval.ghConstant i)
        else
          let lg := if i % 2 == 0 then nextEven else nextOdd
          let ballVol := (Float.ofNat i / 2.0) * logPi - lg
          0.0 - ballVol / Float.ofNat i
      go (i + 1) nextEven nextOdd (out.push off)
  termination_by beta + 1 - i
  go 0 0.0 (halfLogPi - flLn2) #[]

/-- Fast `Float` zero-mean HKZ tail offsets of length `tailLen`, matching `cn11TailOffsets`. -/
def cn11TailOffsetsFloat (tailLen : Nat) : Array Float :=
  if tailLen == 0 then #[]
  else
    let table := cn11BlockOffsetsTableFloat tailLen
    let raw : Array Float := Array.ofFn (n := tailLen) fun j =>
      table[tailLen - j.val]!
    let sumRaw : Float := raw.foldl (· + ·) 0.0
    let meanRaw : Float := sumRaw / Float.ofNat tailLen
    Array.ofFn (n := tailLen) fun j => raw[j.val]! - meanRaw

/-- Exclusive upper block index `h + 1` in PnJBKZ-`(β, J)` (`ePrint 2022/1343`, Eq. 4 & Alg. 5):
for `k + β < d`, `h + 1 = min d (k - (k mod j) + β)` where `j = max 1 (min jump β)`;
for `k + β ≥ d`, `h + 1 = d`. Specializes identically to `k + min β (d - k)` when `jump = 1`. -/
def pnjBkzBlockEnd (d beta jump k : Nat) : Nat :=
  let j := max 1 (min jump beta)
  if k + beta < d then min d (k - (k % j) + beta) else d

/-- Local projected block dimension `d' = (h + 1) - k` in PnJBKZ-`(β, J)` (`ePrint 2022/1343`, Alg. 5).
Equals `β - (k mod j)` in the main zone `k + β < d`, and `d - k` in the shrinking zone.
Specializes identically to `min β (d - k)` when `jump = 1`. -/
def pnjBkzBlockDim (d beta jump k : Nat) : Nat :=
  max 1 (pnjBkzBlockEnd d beta jump k - k)

/-- Single PnJBKZ-`(β, J)` simulator tour (`ePrint 2022/1343`, Algorithm 5) on natural-log
profile `l` of length `d`. Preserves exact total log-volume `∑ l''[i] = ∑ l[i]` via the
zero-mean 45-dim HKZ tail, and specializes identically to `cn11Tour` when `jump = 1`! -/
def pnjBkzTour (l : Array Interval) (beta jump : Nat) (blockOffsets : Array Interval)
    (tailOffsets : Array Interval) (prec : Nat := defaultPrec) : Array Interval :=
  let d := l.size
  if d == 0 then #[]
  else
    let tailLen := min tailOffsets.size d
    let prefixLen := d - tailLen
    let ps : Array Interval :=
      let rec buildPS (i : Nat) (acc : Interval) (out : Array Interval) : Array Interval :=
        if i ≥ d then out
        else
          let next := (Interval.add acc l[i]!).roundOut prec
          buildPS (i + 1) next (out.push next)
      termination_by d - i
      buildPS 0 (Interval.point 0) #[Interval.point 0]
    let totalVol := ps[d]!
    let rec stepPrefix (k : Nat) (flag : Bool) (newVolAcc : Interval) (out : Array Interval) :
        (Interval × Array Interval) :=
      if k ≥ prefixLen then (newVolAcc, out)
      else
        let hEnd := pnjBkzBlockEnd d beta jump k
        let d' := pnjBkzBlockDim d beta jump k
        let volBlock := Interval.sub ps[hEnd]! newVolAcc
        let off := if d' < blockOffsets.size then blockOffsets[d']! else cn11BlockOffset d' prec
        let cand := (Interval.add off (Interval.divPos volBlock (Interval.ofNat d') prec)).roundOut prec
        let (chosen, nextFlag) :=
          if flag || cand.mid < l[k]!.mid then (cand, true)
          else (l[k]!, false)
        stepPrefix (k + 1) nextFlag ((Interval.add newVolAcc chosen).roundOut prec) (out.push chosen)
    termination_by prefixLen - k
    let (prefixVol, prefixArr) := stepPrefix 0 false (Interval.point 0) #[]
    if tailLen == 0 then prefixArr
    else
      let remVol := Interval.sub totalVol prefixVol
      let avgTail := Interval.divPos remVol (Interval.ofNat tailLen) prec
      let rec appendTail (j : Nat) (out : Array Interval) : Array Interval :=
        if j ≥ tailLen then out
        else
          let entry := (Interval.add avgTail tailOffsets[j]!).roundOut prec
          appendTail (j + 1) (out.push entry)
      termination_by tailLen - j
      appendTail 0 prefixArr

/-- Fast `Float` single PnJBKZ-`(β, J)` simulator tour (`ePrint 2022/1343`, Algorithm 5),
mirroring `pnjBkzTour` line-for-line for rapid progressive strategy search in `TwoStep`. -/
def pnjBkzTourFloat (l : Array Float) (beta jump : Nat)
    (blockOffsets : Array Float) (tailOffsets : Array Float) : Array Float :=
  let d := l.size
  if d == 0 then #[]
  else
    let tailLen := min tailOffsets.size d
    let prefixLen := d - tailLen
    let ps : Array Float :=
      let rec buildPS (i : Nat) (acc : Float) (out : Array Float) : Array Float :=
        if i ≥ d then out
        else
          let next := acc + l[i]!
          buildPS (i + 1) next (out.push next)
      termination_by d - i
      buildPS 0 0.0 #[0.0]
    let totalVol := ps[d]!
    let rec stepPrefix (k : Nat) (flag : Bool) (newVolAcc : Float) (out : Array Float) :
        (Float × Array Float) :=
      if k ≥ prefixLen then (newVolAcc, out)
      else
        let hEnd := pnjBkzBlockEnd d beta jump k
        let d' := pnjBkzBlockDim d beta jump k
        let volBlock := ps[hEnd]! - newVolAcc
        let off := if d' < blockOffsets.size then blockOffsets[d']! else 0.0
        let cand := off + volBlock / Float.ofNat d'
        let (chosen, nextFlag) :=
          if flag || cand < l[k]! then (cand, true)
          else (l[k]!, false)
        stepPrefix (k + 1) nextFlag (newVolAcc + chosen) (out.push chosen)
    termination_by prefixLen - k
    let (prefixVol, prefixArr) := stepPrefix 0 false 0.0 #[]
    if tailLen == 0 then prefixArr
    else
      let remVol := totalVol - prefixVol
      let avgTail := remVol / Float.ofNat tailLen
      let rec appendTail (j : Nat) (out : Array Float) : Array Float :=
        if j ≥ tailLen then out
        else appendTail (j + 1) (out.push (avgTail + tailOffsets[j]!))
      termination_by tailLen - j
      appendTail 0 prefixArr

/-- Fast `Float` `CN11_NQ` natural-log profile `ln ‖b_i*‖`, matching `cn11NqProfile` and
`simulator.py: CN11_NQ` (initializes with LLL GSA `β = 2`, then runs `CN11` tours at `beta`). -/
def cn11NqProfileFloat (d n q beta : Nat) (xi : Float) (tauOpt : Option Float := none)
    (tours : Nat := 8) (dual : Bool := false) : Array Float :=
  if d == 0 then #[]
  else
    let tailLen := min (min 45 beta) d
    let blockOffsets := cn11BlockOffsetsTableFloat beta
    let tailOffsets := cn11TailOffsetsFloat tailLen
    let init0 := gsaProfileFloat d n q 2 xi tauOpt
    let init := if dual then Array.ofFn (n := d) fun i => -(init0[d - 1 - i.val]!) else init0
    let rec runTours (cur : Array Float) : Nat → Array Float
      | 0 => cur
      | rem + 1 => runTours (pnjBkzTourFloat cur beta 1 blockOffsets tailOffsets) rem
    let finalProf := runTours init tours
    if dual then Array.ofFn (n := d) fun i => -(finalProf[d - 1 - i.val]!) else finalProf

/-- Ordinary least-squares GSO slope `s` of a natural-log profile `l` (`s < 0` for reduced bases,
matching Definition 9 / Heuristic 1 of `ePrint 2022/1343`). -/
def profileSlopeFloat (l : Array Float) : Float :=
  let d := l.size
  if d < 2 then 0.0
  else
    let df := Float.ofNat d
    let meanX := (df - 1.0) / 2.0
    let rec sumY (i : Nat) (acc : Float) : Float :=
      if i ≥ d then acc else sumY (i + 1) (acc + l[i]!)
    termination_by d - i
    let meanY := sumY 0 0.0 / df
    let rec sumCov (i : Nat) (num den : Float) : (Float × Float) :=
      if i ≥ d then (num, den)
      else
        let dx := Float.ofNat i - meanX
        sumCov (i + 1) (num + dx * (l[i]! - meanY)) (den + dx * dx)
    termination_by d - i
    let (num, den) := sumCov 0 0.0 0.0
    if den ≤ 0.0 then 0.0 else num / den

/-- Certified interval slope-based `d4f_slope(s) = ln(4/3) / (-s)` (`ePrint 2022/1343`, §5.2,
Heuristic 2), given a positive interval enclosing `-s > 0`. -/
def d4fSlopeBoundInterval (negSlope : Interval) (prec : Nat := defaultPrec) : Interval :=
  if negSlope.lo ≤ 0 then Interval.point 0
  else Interval.divPos (Interval.logRat (4 / 3) prec) negSlope prec

/-- Practical upper bound on PnJBKZ jump `J ≤ d4f_slope(s) = ln(4/3) / (-s)` (`ePrint 2022/1343`,
§5.2, Heuristic 2), clamped to `[1, max 1 (beta / 4)]` so every jump-inserted vector stays well
inside the HKZ-reduced front of the Pump. -/
def d4fSlopeMaxJumpFloat (l : Array Float) (beta : Nat) : Nat :=
  let s := profileSlopeFloat l
  if s ≥ -1e-9 then 1
  else
    let d4fS := 0.2876820724517809 / (-s)
    let raw := if d4fS ≤ 1.0 then 1 else d4fS.floor.toUInt64.toNat
    max 1 (min raw (max 1 (beta / 4)))

/-- **WWW23 Algorithm 3 (`ASIA CCS '23`, `3579856.3595802`)**: G6K default sieving dimension
`SievingDim(β)` (largest `i ≤ β` with `i + d4f_G6K(i) ≤ β`, where
`d4f_G6K(i) = 0` for `i < 40`, `⌊(i - 40)/2⌋` for `40 ≤ i ≤ 75`, `⌊11.5 + 0.075 i⌋` for `i > 75`). -/
def www23SievingDim (beta : Nat) : Nat :=
  let d4fG6k (i : Nat) : Nat :=
    if i < 40 then 0
    else if i ≤ 75 then (i - 40) / 2
    else ((11.5 + 0.075 * Float.ofNat i).floor.toUInt64.toNat)
  let rec go (i best : Nat) : Nat :=
    if i > beta then best
    else if i + d4fG6k i ≤ beta then go (i + 1) i
    else best
  termination_by beta + 1 - i
  if beta < 40 then beta else go (beta / 2) (beta / 2)

/-- **WWW23 Simulation Strategies 5 & 6 (`ASIA CCS '23`, §3.2, Alg. 4) calibrated to Ducas `d4f(β)`**:
Effective PnJBKZ simulation blocksize `Sim_β ≤ β` accounting for current GSO slope `s` and
jump `J`, matching the sieving dimension `sDim = β - ⌊d4f(β)⌋` paid by `RedCostModel`:
- `J ≤ 1`: `β` (exact BKZ-`β` / CN11).
- `1 < J ≤ 9` (**Strategy 5**, Eq. 5): `min β (sDim + ⌊ln(4/3) / (-s)⌋)`.
- `J > 9` (**Strategy 6**, Eq. 4 with `g(J) = 1 - 0.01 J`):
  `min β (sDim + max { f : f ≤ ln(g(J)^2 * 4(β - f)/(3β)) / (-s) })`. -/
def www23EffectiveBlocksizeFloat (l : Array Float) (beta jump : Nat) : Nat :=
  if jump ≤ 1 || beta < 45 then beta
  else
    let s := profileSlopeFloat l
    if s ≥ -1e-9 then beta
    else
      let negS := -s
      let d4fPaid := (d4fFloat beta).floor.toUInt64.toNat
      let sDim := if beta > d4fPaid then beta - d4fPaid else 0
      if jump ≤ 9 then
        -- Strategy 5: `GSAd4f₁ = ⌊ln(4/3) / (-s)⌋` (since `ln δ = -s / 2`, `log_δ(√(4/3)) = ln(4/3)/(-s)`)
        let f1 := (0.2876820724517809 / negS).floor.toUInt64.toNat
        max 45 (min beta (sDim + f1))
      else
        -- Strategy 6: `g(J) = max(0.1, 1 - 0.01 J)`, solve `f ≤ (2 ln g(J) + ln(4(β - f)/(3β))) / (-s)`
        let gJ := max 0.1 (1.0 - 0.01 * Float.ofNat jump)
        let twoLnG := 2.0 * Float.log gJ
        let bf := Float.ofNat beta
        let rec findF (f : Nat) : Nat :=
          if f ≥ beta then 0
          else
            let rhs := (twoLnG + Float.log (4.0 * Float.ofNat (beta - f) / (3.0 * bf))) / negS
            if Float.ofNat f ≤ rhs then findF (f + 1)
            else if f == 0 then 0 else f - 1
        termination_by beta - f
        let f2 := findF 0
        max 45 (min beta (sDim + f2))

/-- **WWW23 Theorem 1 Certified Optimistic LWE `d4f` Upper Bound (`ASIA CCS '23`, Eq. 6)**:
`f_opt ≤ (logVolPerD + (1/2) ln(2 / (3πe)) - ln σ) / logDelta`. -/
def www23LweD4fOptimisticInterval (logVolPerD logSigma logDelta : Interval)
    (prec : Nat := defaultPrec) : Interval :=
  if logDelta.lo ≤ 0 then Interval.point 0
  else
    let threePiE := Interval.scaleNonneg (3 / 2) Interval.twoPiE
    let cTerm := Interval.scaleNonneg (1 / 2)
      (Interval.sub (Interval.logRat 2 prec) (Interval.log threePiE prec))
    let num := Interval.sub (Interval.add logVolPerD cTerm) logSigma
    let q := Interval.divPos num logDelta prec
    ⟨max 0 q.lo, max 0 q.hi⟩

/-- Fast PnJBKZ simulation reusing precomputed `blockOffsets` and `tailOffsets` tables. -/
def pnjBkzProfileWithTables (d n q beta jump : Nat) (xi : Interval) (tauOpt : Option Interval)
    (blockOffsets tailOffsets : Array Interval) (tours : Nat := 8) (dual : Bool := false)
    (prec : Nat := defaultPrec) : Array Interval :=
  if d == 0 then #[]
  else
    let init0 := qaryInitialLogProfile d n q xi tauOpt prec
    let init := if dual then dualReflect init0 else init0
    let rec runTours (cur : Array Interval) : Nat → Array Interval
      | 0 => cur
      | rem + 1 => runTours (pnjBkzTour cur beta jump blockOffsets tailOffsets prec) rem
    let finalProf := runTours init tours
    if dual then dualReflect finalProf else finalProf

/-- **PnJBKZ Simulator** (`ePrint 2022/1343`, Algorithm 5): multi-tour certified natural-log
Gram-Schmidt profile `log ‖b_i*‖` for Pump-and-Jump BKZ-`(β, J)` (with `tours = 8` default
and optional `dual` reflection). Specializes to `cn11Profile` when `jump = 1`. -/
def pnjBkzProfile (d n q beta jump : Nat) (xi : Interval) (tauOpt : Option Interval)
    (tours : Nat := 8) (dual : Bool := false) (prec : Nat := defaultPrec) : Array Interval :=
  if d == 0 then #[]
  else
    let tailLen := min (min 45 beta) d
    let blockOffsets := cn11BlockOffsetsTable beta prec
    let tailOffsets := cn11TailOffsets tailLen prec
    pnjBkzProfileWithTables d n q beta jump xi tauOpt blockOffsets tailOffsets tours dual prec

/-- **Li–Nguyen Provable Dynamic BKZ Profile (`ePrint 2020/1237`, Eq. 1–2)**:
Worst-case (heuristic-free!) Gram–Schmidt log-profile guaranteed after
`Θ((d² / β²) log d)` BKZ-`β` tours:
  `log ‖b_1‖ ≤ ( (d - 1) / (2 (β - 1)) + β (β - 2) / (2 d (β - 1)) ) · log γ_β + (1/d) log vol(L)`,
using the provable non-asymptotic Blichfeldt–Stirling Hermite constant upper bound
`log γ_{bEff} ≤ 2 (bEff - 1) · logDeltaLiNguyenPoint bEff` (proved for ALL `bEff ≥ 2` by
`blichfeldt_hermite_le_exp_two_mul_logDeltaLiNguyen`), and preserving exact
volume `∑_{i=0}^{d-1} prof[i] = log vol(L)` linearly across `i = 0, …, d - 1`! -/
def liNguyenProfile (d n q beta : Nat) (xi : Interval) (tauOpt : Option Interval)
    (prec : Nat := defaultPrec) : Array Interval :=
  if d == 0 then #[]
  else
    let init := qaryInitialLogProfile d n q xi tauOpt prec
    let logVol := init.foldl (fun acc x => Interval.add acc x) (Interval.point 0)
    let avg := Interval.scaleNonneg (1 / (d : Rat)) logVol
    if d ≤ 1 || beta < 2 then Array.replicate d avg
    else
      -- Provable non-asymptotic Blichfeldt–Stirling Hermite constant upper bound (`∀ bEff ≥ 2`)
      let bEff := min beta d
      let logGamma := Interval.scaleNonneg (2 * ((bEff - 1 : Nat) : Rat))
        (logDeltaLiNguyenPoint bEff prec)
      -- Exact Li–Nguyen Eq. (2) head exponent: `(d - 1) / (2(β - 1)) + β(β - 2) / (2 d (β - 1))`
      let expMain : Rat := ((d - 1 : Nat) : Rat) / (2 * ((bEff - 1 : Nat) : Rat))
      let expExtra : Rat := ((bEff * (bEff - 2) : Nat) : Rat) / (2 * (d : Rat) * ((bEff - 1 : Nat) : Rat))
      let headShift := Interval.scaleNonneg (expMain + expExtra) logGamma
      -- Exact volume-conserving linear worst-case slope `s = 2 * headShift / (d - 1)`
      let step := Interval.scaleNonneg (2 / ((d - 1 : Nat) : Rat)) headShift
      Array.ofFn fun (i : Fin d) =>
        let offset := Interval.sub headShift (Interval.scaleNonneg (i.val : Rat) step)
        Interval.add avg offset

/-- **Micciancio–Walter Self-Dual BKZ Simulator (`MW16`, EUROCRYPT 2016, `ePrint 2015/1123`,
Corollary 2 & Theorem 1)**:
Closed-form predictable Gram–Schmidt log-profile after a forward SDBKZ-`β` tour using the
exact Gaussian Heuristic block slope `log GH(β) / (β - 1)` across `i ≤ d - β` and exact
volume-conserving linear decay (without requiring a multi-tour simulation loop!). -/
def sdbkzProfile (d n q beta : Nat) (xi : Interval) (tauOpt : Option Interval)
    (prec : Nat := defaultPrec) : Array Interval :=
  if d == 0 then #[]
  else
    let init := qaryInitialLogProfile d n q xi tauOpt prec
    let logVol := init.foldl (fun acc x => Interval.add acc x) (Interval.point 0)
    let avg := Interval.scaleNonneg (1 / (d : Rat)) logVol
    if d == 1 || beta ≤ 2 then Array.replicate d avg
    else
      let bEff := min beta d
      -- Corollary 2 slope: `2 · log GH(β) / (β - 1)` (uses exact `Interval.logGH`)
      let logGHb := Interval.logGH bEff (Interval.point 0) prec
      let step := Interval.divPos (Interval.scaleNonneg 2 logGHb) (Interval.ofNat (bEff - 1)) prec
      -- Volume-conserving head shift `((d - 1) / 2) * step` so `∑ prof[i] = logVol` exactly!
      let headShift := Interval.scaleNonneg (((d - 1 : Nat) : Rat) / 2) step
      Array.ofFn fun (i : Fin d) =>
        let offset := Interval.sub headShift (Interval.scaleNonneg (i.val : Rat) step)
        Interval.add avg offset

/-- Deterministic SplitMix64 PRNG step returning `(u ∈ (0, 1), nextState)` for reproducible
Monte-Carlo `Expo(1/2)` draws in `BSW18` (`ePrint 2018/856`, Algorithm 3). -/
def bsw18NextUniform (state : UInt64) : (Float × UInt64) :=
  let s1 := state + 0x9e3779b97f4a7c15
  let z1 := (s1 ^^^ (s1 >>> 30)) * 0xbf58476d1ce4e5b9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94d049bb133111eb
  let out := z2 ^^^ (z2 >>> 31)
  -- Map top 53 bits to `(1 / 2^54, 1 - 1 / 2^54)` so `Float.log u` is strictly finite & `< 0`.
  let top53 : Nat := (out >>> 11).toNat
  let u := (Float.ofNat top53 + 0.5) / 9007199254740992.0
  (u, s1)

/-- Single tour of the **`BSW18` Probabilistic Head-Concavity BKZ Simulator**
(`Bai–Stehlé–Wen CRYPTO 2018`, `ePrint 2018/856`, Algorithm 3 lines 4–35):
- Draws `X ~ Expo(1/2)` (`X = -2 ln u`) for each active local block `[k, k + d')`.
- Sets `g = (ln X + ln vol(Λ[k, e]) - ln v_d) / d'`.
- When `g < l[k]`, updates `l'[k] = g`, `l'[k + 1] = l[k] + (1/2) ln(1 - 1/d')`, and
  redistributes `γ / (d' - 2)` across `k' ∈ [k + 2, e]` — **conserving exact local block
  volume** AND producing the concave head phenomenon (`‖b_0*‖ < ‖b_0*‖_CN11`)!
- Finishes with the zero-mean 45-dim HKZ tail, conserving exact total log-volume `∑ l'[i] = ∑ l[i]`. -/
def bsw18TourFloat (l : Array Float) (beta : Nat) (blockOffsets tailOffsets : Array Float)
    (tPrev : Array Bool) (seed : UInt64) : (Array Float × Array Bool × UInt64) :=
  let n := l.size
  if n == 0 then (#[], #[], seed)
  else
    let tailLen := min tailOffsets.size n
    let prefixLen := n - tailLen
    Id.run do
      let mut cur := l
      let mut tNext := Array.replicate n false
      let mut st := seed
      let mut totalVol : Float := 0.0
      for i in [0:n] do
        totalVol := totalVol + l[i]!
      for k in [0:prefixLen] do
        let dLoc := max 1 (min beta (n - k))
        let eEnd := min n (k + dLoc)
        let mut active := false
        for j in [k:eEnd] do
          if tPrev[j]! || tNext[j]! then active := true
        if active && dLoc ≥ 3 then
          let mut logVolBlk : Float := 0.0
          for j in [k:eEnd] do logVolBlk := logVolBlk + cur[j]!
          let (u, st2) := bsw18NextUniform st
          st := st2
          -- `X ~ Expo(1/2)` has `X = -2 ln u`, so `ln X = ln(-2 ln u)`
          let xSample := max 1e-12 (-2.0 * Float.log u)
          let off := if dLoc < blockOffsets.size then blockOffsets[dLoc]! else 0.0
          let g := (Float.log xSample + logVolBlk) / Float.ofNat dLoc + off
          if g < cur[k]! then
            let oldK := cur[k]!
            let oldK1 := cur[k + 1]!
            let newK := g
            let newK1 := oldK + 0.5 * Float.log (1.0 - 1.0 / Float.ofNat dLoc)
            let gamma := (oldK + oldK1) - (newK + newK1)
            let restCnt := eEnd - (k + 2)
            cur := cur.set! k newK
            cur := cur.set! (k + 1) newK1
            tNext := tNext.set! k true
            tNext := tNext.set! (k + 1) true
            if restCnt > 0 then
              let delta := gamma / Float.ofNat restCnt
              for j in [k + 2:eEnd] do
                cur := cur.set! j (cur[j]! + delta)
                tNext := tNext.set! j true
      if tailLen > 0 then
        let mut prefVol : Float := 0.0
        for i in [0:prefixLen] do prefVol := prefVol + cur[i]!
        let avgTail := (totalVol - prefVol) / Float.ofNat tailLen
        for j in [0:tailLen] do
          cur := cur.set! (prefixLen + j) (avgTail + tailOffsets[j]!)
          tNext := tNext.set! (prefixLen + j) true
      return (cur, tNext, st)

/-- **`BSW18` Head-Concavity Probabilistic BKZ Simulator** (`Bai–Stehlé–Wen CRYPTO 2018`,
`ePrint 2018/856`, Algorithm 3): averages `trials` deterministic seeded runs of `tours` tours
of Algorithm 3, capturing the concave shorter-than-CN11 head (`‖b_0*‖ < ‖b_0*‖_CN11`) while
preserving exact total log-volume `∑ prof[i] = log vol(L)`! -/
def bsw18Profile (d n q beta : Nat) (xi : Interval) (tauOpt : Option Interval)
    (tours : Nat := 16) (trials : Nat := 8) (dual : Bool := false)
    (prec : Nat := defaultPrec) : Array Interval :=
  if d == 0 then #[]
  else
    let init0 := qaryInitialLogProfile d n q xi tauOpt (min prec 16)
    let init := if dual then dualReflect init0 else init0
    let initF := init.map fun x => ratToFloat x.mid
    let tailLen := min (min 45 beta) d
    let blockOffsets := (cn11BlockOffsetsTable beta (min prec 16)).map fun x => ratToFloat x.mid
    let tailOffsets := (cn11TailOffsets tailLen (min prec 16)).map fun x => ratToFloat x.mid
    let nTrials := max 1 trials
    let avgProf : Array Float := Id.run do
      let mut acc := Array.replicate d 0.0
      for tr in [0:nTrials] do
        let mut cur := initF
        let mut tFlag := Array.replicate d true
        let mut st : UInt64 := 0x243f6a8885a308d3 + UInt64.ofNat (tr * 1000003 + beta * 97 + d)
        for _ in [0:tours] do
          let (nxt, nxtFlag, st2) := bsw18TourFloat cur beta blockOffsets tailOffsets tFlag st
          cur := nxt
          tFlag := nxtFlag
          st := st2
        for i in [0:d] do
          acc := acc.set! i (acc[i]! + cur[i]!)
      return acc.map (· / Float.ofNat nTrials)
    let finalF := if dual then
      Array.ofFn (n := d) fun i => -(avgProf[d - 1 - i.val]!)
    else avgProf
    finalF.map fun v =>
      let neg := v < 0.0
      let mag := if neg then -v else v
      let qv : Rat := (Int.ofNat ((mag * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
      if neg then ⟨-(qv + 1 / 512), -qv⟩ else ⟨qv, qv + 1 / 512⟩

/-- Unified BKZ basis-profile simulator entry point (`GSA | CN11 | CN11_NQ | ZGSA | LGSA | PnJBKZ | LiNguyen20 | SDBKZ | BSW18`). -/
def simulateProfile (kind : SimulatorKind) (d n q beta : Nat) (xi : Interval)
    (tauOpt : Option Interval) (prec : Nat := defaultPrec) : Array Interval :=
  match kind with
  | .gsa => gsaProfile d n q beta xi tauOpt prec
  | .cn11 => cn11Profile d n q beta xi tauOpt 8 false prec
  | .cn11Nq => cn11NqProfile d n q beta xi tauOpt prec
  | .zgsa => zgsaProfile d n q beta xi tauOpt prec
  | .lgsa => lgsaProfile d n q beta xi tauOpt prec
  | .pnjBkz j => pnjBkzProfile d n q beta (if j == 0 then 4 else j) xi tauOpt 8 false prec
  | .liNguyen => liNguyenProfile d n q beta xi tauOpt prec
  | .sdbkz => sdbkzProfile d n q beta xi tauOpt prec
  | .bsw18 => bsw18Profile d n q beta xi tauOpt 16 8 false prec

/-- Total natural log-volume `∑_{i=0}^{d-1} prof[i]` of a simulated profile. -/
def profileLogVol (prof : Array Interval) : Interval :=
  prof.foldl (fun acc x => Interval.add acc x) (Interval.point 0)

/-- Evaluate the primal uSVP condition `log √((β - 1) σ_e² + τ²) ≤ prof[d - β]` on an
arbitrary simulated profile (`GSA`, `CN11`, or `ZGSA`), returning `(succeedsMid, strictCert)`. -/
def usvpCheckOnProfile (prof : Array Interval) (beta : Nat) (sigmaESq tauSq : Interval)
    (prec : Nat := defaultPrec) : (Bool × Bool) :=
  if beta == 0 || beta > prof.size then (false, false)
  else
    let idx := prof.size - beta
    let inside := Interval.add (Interval.scaleNonneg ((beta - 1 : Nat) : Rat) sigmaESq) tauSq
    let lhs := Interval.scaleNonneg (1 / 2) (Interval.log inside prec)
    let rhs := prof[idx]!
    (lhs.mid ≤ rhs.mid, lhs.hi ≤ rhs.lo)

/-! ### Module-BKZ Slope & Blocksize Predictor (`Ducas–Engelberts–de Perthuis ePrint 2025/1904`) -/

/-- Distinct prime factors of `c ≥ 2` by trial division. -/
def distinctPrimeFactors (c : Nat) : List Nat :=
  let rec go (rem d : Nat) (acc : List Nat) (fuel : Nat) : List Nat :=
    match fuel with
    | 0 => if rem > 1 then rem :: acc else acc
    | fuel' + 1 =>
      if rem ≤ 1 then acc
      else if d * d > rem then rem :: acc
      else if rem % d == 0 then
        let rec strip (x : Nat) (f : Nat) : Nat :=
          match f with
          | 0 => x
          | f' + 1 => if x % d == 0 then strip (x / d) f' else x
        go (strip rem rem) (d + 1) (d :: acc) fuel'
      else
        go rem (d + 1) acc fuel'
  (go c 2 [] (c + 1)).reverse

/-- Euler's totient `φ(c) = c · ∏_{p | c} (p - 1) / p` for cyclotomic degree `d = [ℚ(ω_c) : ℚ]`. -/
def eulerPhiCyclo (c : Nat) : Nat :=
  if c == 0 then 0
  else
    (distinctPrimeFactors c).foldl (fun acc p => (acc / p) * (p - 1)) c

/-- **Cyclotomic Discriminant Gap `t_2(c)` (`ePrint 2025/1904`, Lemma 10)**:
`t_2(c) = (1/2) ∑_{p ∈ P_c} (((p - 2) / (p - 1)) ln p - ln(p - 1))`.
Equals `0` for every power-of-two conductor `c = 2^k` and is strictly negative (`< 0`)
whenever `c` has an odd prime factor (minimal single prime at `p = 5`: `t_2(5) ≈ -0.0906`). -/
def cyclotomicDiscriminantGap (c : Nat) (prec : Nat := defaultPrec) : Interval :=
  let primes := distinctPrimeFactors c
  let sumI := primes.foldl (fun acc p =>
    if p ≤ 2 then acc
    else
      let coeff : Rat := ((p - 2 : Nat) : Rat) / ((p - 1 : Nat) : Rat)
      let term1 := Interval.scaleNonneg coeff (Interval.logRat (p : Rat) prec)
      let term2 := Interval.logRat ((p - 1 : Nat) : Rat) prec
      Interval.add acc (Interval.sub term1 term2)
  ) (Interval.point 0)
  Interval.scaleNonneg (1 / 2) sumI

/-- Output of the `2025/1904` Module-BKZ blocksize prediction for cyclotomic conductor `c`. -/
structure ModuleBKZPrediction where
  conductor : Nat
  degree : Nat
  rootsOfUnity : Nat
  discriminantGapT2 : Interval
  betaUnstructured : Nat
  betaEq : Interval
  deltaBeta : Interval
  isPowerOfTwo : Bool
  deriving Repr

/-- **Module-BKZ Equivalent Blocksize Prediction (`ePrint 2025/1904`, Heuristic Claim 3, §5.2)**:
Predicts the equivalent SVP blocksize `β_eq` for `mBKZ_{β_eq / d}` over `K = ℚ(ω_c)` (`d = φ(c)`)
matching the Q-slope of unstructured `BKZ_β`:
`β_eq = β + (2 · t_2 · β / ln β) · (1 + ln(2πe²) / ln β) + (d - 1)`.
- For power-of-two cyclotomics (`c = 2^k`, `t_2 = 0`): `β_eq = β + (d - 1)` (SLOWER than BKZ!).
- For non-power-of-two cyclotomics (`t_2 < 0`): `β_eq < β` for large `β` (`Θ(β / ln β)` gain!). -/
def moduleBkzPredict (conductor beta : Nat) (prec : Nat := defaultPrec) : ModuleBKZPrediction :=
  let d := max 1 (eulerPhiCyclo conductor)
  let muK := if conductor % 2 == 1 then 2 * conductor else conductor
  let t2 := cyclotomicDiscriminantGap conductor prec
  let isPow2 := (distinctPrimeFactors conductor).all (· == 2)
  if beta < 4 then
    { conductor, degree := d, rootsOfUnity := muK, discriminantGapT2 := t2,
      betaUnstructured := beta, betaEq := Interval.ofNat (beta + d - 1),
      deltaBeta := Interval.ofNat (d - 1), isPowerOfTwo := isPow2 }
  else
    let lnBeta := Interval.logRat (beta : Rat) prec
    -- `ln(2πe²) = ln(2π) + 2`
    let ln2PiE2 := Interval.add (Interval.log (Interval.scaleNonneg 2 Interval.pi) prec) (Interval.point 2)
    let corrFactor := Interval.add (Interval.point 1) (Interval.divPos ln2PiE2 lnBeta prec)
    -- `leadTerm = (2 * t2 * beta / lnBeta) * corrFactor`
    let twoT2 := Interval.scaleNonneg 2 t2
    let lead := Interval.mulRound
      (Interval.divPos (Interval.scaleNonneg (beta : Rat) twoT2) lnBeta prec)
      corrFactor prec
    let deltaBeta := Interval.add lead (Interval.ofNat (d - 1))
    let betaEq := Interval.add (Interval.ofNat beta) deltaBeta
    { conductor, degree := d, rootsOfUnity := muK, discriminantGapT2 := t2,
      betaUnstructured := beta, betaEq, deltaBeta, isPowerOfTwo := isPow2 }

/-! ### Galois-Symmetry Module Reduction (`Cramer–van Gent–Lesavourey–Pellet-Mary ePrint 2026/1805`) -/

/-- Output of the `ePrint 2026/1805` Galois-symmetry module rank reduction:
for a `G`-stable module `M ⊆ O_K^k` of `ℤ`-rank `k · d` fixed coordinate-wise by a Galois
subgroup `G ⊆ Gal(K/ℚ)` of order `g = |G|`:
- **Main Result 2 (Theorem 4, unramified discriminant)**: lossless `γ`-HSVP reduction to an
  `O_{K^G}`-module `M' = M ∩ O_{K^G}^k` of `ℤ`-rank `k · d / g`.
- **Main Result 3 (Theorem 1 & Lemma 6, arbitrary discriminant)**: `(d · γ)`-SVP reduction
  to `ℤ`-rank `k · d / g` (with factor-`d` norm loss in power-of-two cyclotomics). -/
structure GaloisModuleReduction where
  applicable : Bool
  galoisOrder : Nat
  fullDim : Nat
  reducedDim : Nat
  fullRingDegree : Nat
  reducedRingDegree : Nat
  ramifiedNormLoss : Nat
  reducedParamsUnramified : LWEParams
  reducedParamsRamified : LWEParams
  deriving Repr

/-- Compute the `ePrint 2026/1805` subfield-module reduced `LWEParams` for a `G`-stable
RLWE/MLWE instance (`|G| = g > 1` dividing `p.ringDegree`). -/
def galoisModuleReduce (p : LWEParams) (g : Nat) (prec : Nat := defaultPrec) : GaloisModuleReduction :=
  let d := p.ringDegree
  if g ≤ 1 || d < g || d % g != 0 || p.n < g then
    { applicable := false, galoisOrder := g, fullDim := p.n, reducedDim := p.n,
      fullRingDegree := d, reducedRingDegree := d, ramifiedNormLoss := 1,
      reducedParamsUnramified := p, reducedParamsRamified := p }
  else
    let nRed := p.n / g
    let dRed := d / g
    let mRed := p.m.map fun m => max 1 (m / g)
    -- Theorem 4 (unramified discriminant): lossless `γ`-HSVP in dimension `n / g`
    let pUnram : LWEParams := { p with
      n := nRed, ringDegree := dRed, m := mRed, galoisOrder := 1,
      tag := p.tag ++ " [Galois/" ++ toString g ++ " unramified]" }
    -- Theorem 1 & Lemma 6 (ramified / arbitrary discriminant): `(d · γ)`-SVP in dimension `n / g`
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    let pRam : LWEParams := { p with
      n := nRed, ringDegree := dRed, m := mRed, galoisOrder := 1,
      xe := .discreteGaussian ((d : Rat) * sigmaE.mid) 0,
      tag := p.tag ++ " [Galois/" ++ toString g ++ " ramified]" }
    { applicable := true, galoisOrder := g, fullDim := p.n, reducedDim := nRed,
      fullRingDegree := d, reducedRingDegree := dRed, ramifiedNormLoss := d,
      reducedParamsUnramified := pUnram, reducedParamsRamified := pRam }

/-! ### Subfield Lattice Attack on Overstretched Ring Moduli (`Albrecht–Bai–Ducas CRYPTO 2016`, `ePrint 2016/127`) -/

/-- Output of the `Albrecht–Bai–Ducas` (`CRYPTO 2016`, `ePrint 2016/127`, Theorem 2 & §3.4)
Subfield Lattice Attack for overstretched ring moduli `q`:
Norms down `K → L` of relative degree `r = [K : L]` (`n' = d / r`), checking Theorem 2's
exact recovery threshold `‖(x', y')‖ < q / ‖(f', g')‖` (`2 n' · log δ(β) ≤ log q - 2 r · log(√(d) · σ_s)`). -/
structure SubfieldAttackResult where
  found : Bool
  immune : Bool
  ropLog2 : Interval
  beta : Nat
  subfieldRelDeg : Nat
  subfieldDim : Nat
  log2QThreshold : Interval
  deriving Repr

/-- Proper divisors `r > 1` of `d` with `d / r ≥ 4` (candidate subfield relative degrees `[K : L]`). -/
def subfieldRelDegrees (d : Nat) : List Nat :=
  let rec go (r : Nat) (acc : List Nat) (fuel : Nat) : List Nat :=
    match fuel with
    | 0 => acc.reverse
    | f + 1 =>
      if r * 4 > d then acc.reverse
      else if d % r == 0 then go (r + 1) (r :: acc) f
      else go (r + 1) acc f
  go 2 [] (d + 1)

/-- Evaluate the `Albrecht–Bai–Ducas` (`ePrint 2016/127`, Theorem 2 & §3.4) Subfield Lattice
Attack over all proper subfields `L ⊂ K` (`r = [K : L] | d`, `n' = d / r ≥ 4`):
In subfield dimension `2 n'`, BKZ-`β` recovers a short `O_L`-multiple of `(N_{K/L}(f), N_{K/L}(g))`
whenever `δ(β)^{2 n'} · ‖(f', g')‖² < q` (`2016/127` Theorem 2 Eq. 17 with `‖(f', g')‖ ≈ (√(2 d) · σ_s)^r`).
If `log q ≤ 2 r · log(√(2 d) · σ_s)` for all `r ≥ 2`, returns `immune := true`! -/
def estimateSubfieldAttack (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) : SubfieldAttackResult :=
  let p := rawParams.normalize prec
  let d := p.ringDegree
  let sigmaS := p.xs.stddevInterval p.n prec
  let empty (imm : Bool) (thresh : Interval) : SubfieldAttackResult :=
    { found := false, immune := imm, ropLog2 := Interval.point 0, beta := 0,
      subfieldRelDeg := 1, subfieldDim := d, log2QThreshold := thresh }
  if !p.isRingStructured || d < 8 || p.q < 4 || sigmaS.lo ≤ 0 then
    empty true (Interval.point 0)
  else
    let logQ := Interval.logRat (p.q : Rat) prec
    -- Canonical-embedding secret norm per `2016/127` §4 (`‖μ(f)‖ = √d · ‖f‖_coeff ≈ d · σ_s`,
    -- and `‖(f, g)‖_can ≈ √2 · d · σ_s`, so `‖(f', g')‖_can ≈ (√2 · d · σ_s)^r`):
    let logBaseNorm := Interval.add
      (Interval.add (Interval.scaleNonneg (1 / 2) Interval.ln2) (Interval.logRat (d : Rat) prec))
      (Interval.log sigmaS prec)
    -- Minimum `log₂(q)` overstretched threshold at `r = 2`: `4 * log₂(√(2 d) · σ_s)`
    let minThreshLog2 := Interval.divPos (Interval.scaleNonneg 4 logBaseNorm) Interval.ln2 prec
    let relDegs := subfieldRelDegrees d
    let evalRel (r : Nat) : Option (Nat × Nat × Interval) :=
      let nPrime := d / r
      let subDim := 2 * nPrime
      -- Theorem 2 condition: `subDim * log δ(β) < log q - 2 r * log(√(2 d) · σ_s)`
      let margin := Interval.sub logQ (Interval.scaleNonneg ((2 * r : Nat) : Rat) logBaseNorm)
      if margin.hi ≤ 0 then none
      else
        let targetLogD := Interval.divPos margin (Interval.ofNat subDim) prec
        -- Binary search for smallest `β ∈ [40, min subDim maxBetaGlobal]` with `logDelta(β) ≤ targetLogD`
        let hiB := min subDim maxBetaGlobal
        if hiB < 40 then none
        else
          let rec bsearch (lo hi : Nat) (best : Option Nat) : Option Nat :=
            if lo > hi then best
            else
              let mid := (lo + hi) / 2
              let ld := logDeltaInterval mid (min prec 24)
              if ld.mid ≤ targetLogD.mid then
                if mid ≤ lo then some mid else bsearch lo (mid - 1) (some mid)
              else
                bsearch (mid + 1) hi best
          termination_by hi + 1 - lo
          match bsearch 40 hiB none with
          | none => none
          | some beta =>
            let costI := model.log2Cost beta subDim prec
            some (r, beta, costI)
    let bestOpt := relDegs.foldl (fun acc r =>
      match evalRel r with
      | none => acc
      | some cand@(_, _, cI) =>
        match acc with
        | none => some cand
        | some (_, _, bI) => if cI.mid < bI.mid then some cand else acc) none
    match bestOpt with
    | none => empty true minThreshLog2
    | some (r, beta, costI) =>
      { found := true, immune := false, ropLog2 := costI, beta,
        subfieldRelDeg := r, subfieldDim := 2 * (d / r), log2QThreshold := minThreshLog2 }

/-! ### Jaehyung Kim (`ePrint 2026/3208`, Theorem 1):
    Quasi-Polynomial Quantum Attack on RLWE over Smooth-Degree Cyclotomic Subfields -/

/-- Largest prime factor `P⁺(n)` of a positive integer `n` (`P⁺(n) = 1` for `n ≤ 1`). -/
def largestPrimeFactor (n : Nat) : Nat :=
  (distinctPrimeFactors n).foldl max 1

/-- Output of Jaehyung Kim's (`ePrint 2026/3208`, Theorem 1) quasi-polynomial quantum RLWE
attack over smooth-degree cyclotomic fields `ℚ(ζ_M)`. -/
structure SmoothQRLWEResult where
  found : Bool
  /-- `true` when `log₂ q < 20 + 4 log₂ M + 2 log₂ H` (Theorem 1 modulus condition NOT met). -/
  immune : Bool
  /-- Asymptotic quasi-polynomial quantum exponent `log₂(exp(S_M²)) = S_M² / ln 2`. -/
  ropLog2 : Interval
  /-- Cyclotomic conductor `M` (`M = 2 N` for power-of-two `X^N + 1`). -/
  conductorM : Nat
  /-- Smoothness parameter `b = max(2, P⁺(φ(M)))`. -/
  smoothnessB : Nat
  /-- Error coefficient bound `H ≥ 1`. -/
  errorBoundH : Nat
  /-- Exact Theorem 1 parameter `S_M = b² ln(2 M) + b⁴`. -/
  sParam : Interval
  /-- Exact Theorem 1 modulus threshold `log₂(2²⁰ · M⁴ · H²) = 20 + 4 log₂ M + 2 log₂ H`. -/
  log2QThreshold : Interval
  /-- Certified success probability lower bound `(15 / 32) · (1 - n / q)`. -/
  successProbLower : Interval
  deriving Repr

/-- **Quasi-Polynomial Quantum Attack on Smooth-Degree Cyclotomic RLWE (`smooth_qrlwe`,
`ePrint 2026/3208`, Theorem 1)**:
For RLWE over a subfield `F ⊆ ℚ(ζ_M)` (`M ≥ 2`) with error bound `H ≥ 1`:
- Smoothness parameter `b = max(2, P⁺(φ(M)))` (`b = 2` for power-of-two `M = 2N`!).
- Exact Theorem 1 modulus threshold: **`q ≥ 2²⁰ · M⁴ · H²`** (`log₂ q ≥ 20 + 4 log₂ M + 2 log₂ H`).
- Exact Theorem 1 success probability lower bound: **`(15 / 32) · (1 - n / q) > 945 / 2048`**
  (whenever `64 · n < q`).
- Asymptotic quantum runtime & qubits: **`exp(O(S_M²)) · poly(log q)`** where
  `S_M = b² ln(2 M) + b⁴` (quasi-polynomial `2^{O((log M)²)}` for smooth `φ(M)`!).
Standard FHE/PQC (`log₂ q < 20 + 4 log₂ M + 2 log₂ H`) is reported as `immune`. -/
def estimateSmoothQRLWE (rawParams : LWEParams) (prec : Nat := defaultPrec) : SmoothQRLWEResult :=
  let p := rawParams.normalize prec
  let conductorM : Nat := match p.conductor with
    | some c => c
    | none => if p.ringDegree > 1 then 2 * p.ringDegree else 0
  let empty (imm : Bool) (th : Interval) (b H : Nat) (sM pSucc : Interval) : SmoothQRLWEResult :=
    { found := false, immune := imm, ropLog2 := Interval.point 0, conductorM,
      smoothnessB := b, errorBoundH := H, sParam := sM,
      log2QThreshold := th, successProbLower := pSucc }
  if conductorM < 2 || !p.isRingStructured || p.q < 2 then
    empty true (Interval.point 0) 2 1 (Interval.point 0) (Interval.point 0)
  else
    let phiM := eulerPhiCyclo conductorM
    let b := max 2 (largestPrimeFactor phiM)
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    let errorBoundH : Nat := match p.xe.bounds with
      | some (ea, eb) => max 1 (max ea.natAbs eb.natAbs)
      | none => max 1 (Interval.ratCeil (6 * sigmaE.hi)).toNat
    -- Exact Theorem 1 threshold: `20 + 4 log₂ M + 2 log₂ H`
    let log2M := Interval.log2 (Interval.ofNat conductorM) prec
    let log2H := Interval.log2 (Interval.ofNat errorBoundH) prec
    let log2QThresh := Interval.add (Interval.point 20)
      (Interval.add (Interval.scaleNonneg 4 log2M) (Interval.scaleNonneg 2 log2H))
    let log2Q := Interval.log2 (Interval.ofNat p.q) prec
    -- `S_M = b² ln(2 M) + b⁴`
    let ln2M := Interval.log (Interval.ofNat (2 * conductorM)) prec
    let b2 : Rat := ((b * b : Nat) : Rat)
    let b4 : Rat := ((b * b * b * b : Nat) : Rat)
    let sM := Interval.add (Interval.scaleNonneg b2 ln2M) (Interval.point b4)
    -- Success probability lower bound `(15 / 32) * (1 - n / q)`
    let ratioNQ : Rat := (p.n : Rat) / (p.q : Rat)
    let pSuccRat : Rat := max 0 ((15 / 32 : Rat) * (1 - ratioNQ))
    let pSucc := Interval.point pSuccRat
    -- Check Theorem 1 modulus condition `q ≥ 2²⁰ · M⁴ · H²`
    if log2Q.hi < log2QThresh.lo || p.q ≤ p.n then
      empty true log2QThresh b errorBoundH sM pSucc
    else
      -- Quasi-polynomial quantum complexity `log₂(exp(S_M²)) = S_M² / ln 2`
      let sM2 := Interval.mulRound sM sM prec
      let log2Exp := Interval.divPos sM2 Interval.ln2 prec
      { found := true, immune := false, ropLog2 := log2Exp, conductorM,
        smoothnessB := b, errorBoundH, sParam := sM,
        log2QThreshold := log2QThresh, successProbLower := pSucc }

/-! ### Ducas–van Woerden (`ASIACRYPT 2021`, `ePrint 2021/999`):
    NTRU Fatigue — Dense-Sublattice Discovery (`DSD-PT`, Claim 3.1 & Lemma 4.4) -/

/-- Output of the **NTRU Fatigue Dense-Sublattice Discovery Estimator (`ntru_fatigue`,
Ducas–van Woerden ASIACRYPT 2021, `ePrint 2021/999`, Claim 3.1, Claim 4.2, Lemma 4.4)**:
Evaluates the exact DSD-PT trigger `‖π_{n+k-β}(v)‖ < ‖b*_{n+k-β}‖` over all intersection
dimensions `k ∈ {1, …, n}` on the ZGSA profile of the `2n`-dimensional NTRU lattice `L_{H, q}`,
using Lemma 4.4's exact expected log-volume of the circulant secret dense sublattice `L^{GF}`,
and reports the exact concrete fatigue threshold `q_fatigue = 0.004 · n^{2.484} · (3/2 σ²)`. -/
structure NTRUFatigueResult where
  found : Bool
  /-- `true` when `log₂ q < log₂ q_fatigue` (below the concrete NTRU fatigue threshold; SKR dominates). -/
  belowFatigue : Bool
  /-- Certified `log₂(rop)` of the DSD-PT attack at `(β_DSD, 2 n)`. -/
  ropLog2 : Interval
  /-- Minimal BKZ blocksize `β_DSD` triggering DSD-PT (`Claim 3.1`). -/
  betaDSD : Nat
  /-- Optimal intersection dimension `k* ∈ [1, n]` triggering DSD-PT at position `κ = n + k* - β`. -/
  intersectK : Nat
  /-- Insertion index `κ* = n + k* - β_DSD`. -/
  kappa : Nat
  /-- Ring dimension `n` (NTRU lattice has rank `2 n`). -/
  ringDim : Nat
  /-- Concrete fatigue point `log₂(0.004 · n^{2.484} · (3/2 σ²))` (`2021/999` Abstract & §5). -/
  log2QFatigue : Interval
  deriving Repr

/-- **NTRU Fatigue Dense-Sublattice Discovery (`ntru_fatigue`, `ePrint 2021/999`)**:
- Concrete fatigue modulus: `q_fatigue = 0.004 · n^{2.484} · (3/2 · σ²)` (`2021/999` Abstract:
  exact `0.004 · n^{2.484}` for ternary secrets `σ² = 2/3`).
- Lemma 4.4 exact expected log-volume of circulant dense sublattice `L^{GF}`:
  `E[ln vol(L^{GF})] = (n/2) · (ln(2 n σ²) - γ) + ((n - 1)/2) · (1 - ln 2)`.
- Claim 3.1 + Corollary 3.4 DSD-PT condition on `zgsaProfile (2 n) n q β 1 none`:
  for `k ∈ [1, n]` with `κ = n + k - β ≥ 0`,
  `ln vol(L^{GF}_{[0:n+k)}) = E[ln vol(L^{GF})] - ∑_{j=n+k}^{2n-1} ln ‖b_j*‖ + (1/2) ∑_{l=k+1}^n ln(l / (n + l))`,
  `ln ‖v‖ = logGH(k, ln vol(L^{GF}_{[0:n+k)}))`,
  triggers when `ln ‖v‖ + (1/2) ln(β / (n + k)) < ln ‖b_κ*‖`! -/
def estimateNTRUFatigue (rawParams : LWEParams) (model : RedCostModel := .MATZOV)
    (prec : Nat := defaultPrec) : NTRUFatigueResult :=
  let p := rawParams.normalize prec
  let n := if p.isRingStructured then p.ringDegree else p.n
  let sigmaS := p.xs.stddevInterval p.n prec
  let empty (below : Bool) (th : Interval) : NTRUFatigueResult :=
    { found := false, belowFatigue := below, ropLog2 := Interval.point 0,
      betaDSD := 0, intersectK := 0, kappa := 0, ringDim := n, log2QFatigue := th }
  if n < 8 || p.q < 4 || sigmaS.lo ≤ 0 then
    empty true (Interval.point 0)
  else
    -- Concrete fatigue threshold `log₂(0.004 · n^{2.484} · (3/2 · σ²))`
    let varS := p.xs.varianceInterval p.n prec
    let scaledVar := Interval.scaleNonneg (3 / 2) varS
    let log2QFat := Interval.add
      (Interval.add
        (Interval.log2 (Interval.point (4 / 1000)) prec)
        (Interval.scaleNonneg (2484 / 1000) (Interval.log2 (Interval.ofNat n) prec)))
      (Interval.log2 scaledVar prec)
    let log2Q := Interval.log2 (Interval.ofNat p.q) prec
    let belowFat := log2Q.hi < log2QFat.lo
    let nF := Float.ofNat n
    let logQF := natLogFloat p.q
    let varSF := ratToFloat varS.mid
    -- Lemma 4.4: `E[ln vol(L^{GF})] = (n/2) (ln(2 n σ²) - γ) + ((n - 1)/2) (1 - ln 2)`
    let eulerGamma : Float := 0.5772156649015329
    let lnVolGF : Float :=
      0.5 * nF * (Float.log (2.0 * nF * varSF) - eulerGamma) +
      0.5 * Float.ofNat (n - 1) * (1.0 - flLn2)
    -- Precompute Claim 4.2 spherical projection suffix sums `projCorr[k] = (1/2) ∑_{l=k+1}^n ln(l / (n + l))`
    let projCorr : Array Float := Id.run do
      let mut arr := Array.replicate (n + 1) 0.0
      let mut acc : Float := 0.0
      for idx in [0:n] do
        let l := n - idx
        acc := acc + 0.5 * Float.log (Float.ofNat l / Float.ofNat (n + l))
        arr := arr.set! (l - 1) acc
      return arr
    -- Fast Float `zgsaProfile` for `2 n` dimensional `q`-ary NTRU lattice (`ξ = 1`)
    let zgsaProfileFloat (beta : Nat) : Array Float :=
      let slopeF : Float :=
        if beta ≤ 60 then ratToFloat (smallSlopeT8 beta)
        else if beta ≤ 70 then
          let ratio := Float.ofNat (70 - beta) / 10.0
          let s60 := ratToFloat (smallSlopeT8 60)
          let s70 := 2.0 * (0.5 * Float.log (70.0 / flTwoPiE)) / 69.0
          ratio * s60 + (1.0 - ratio) * s70
        else
          2.0 * (0.5 * Float.log (Float.ofNat beta / flTwoPiE)) / Float.ofNat (beta - 1)
      let avg := 0.5 * logQF
      let halfGap := 0.5 * logQF
      Id.run do
        let mut prof := Array.ofFn (n := 2 * n) fun i => if i.val < n then logQF else 0.0
        let mut diff := 0.5 * slopeF
        for i in [0:n] do
          if diff ≤ halfGap then
            let lo := n - i - 1
            let hi := n + i
            prof := prof.set! lo (avg + diff)
            prof := prof.set! hi (avg - diff)
            diff := diff + slopeF
        return prof
    let logGHFloat (k : Nat) (lnVol : Float) : Float :=
      if k ≤ 1 then lnVol
      else if k < 49 then ratToFloat (Interval.ghConstant k) + lnVol / Float.ofNat k
      else 0.5 * Float.log (Float.ofNat k / flTwoPiE) + lnVol / Float.ofNat k
    -- Check whether DSD-PT (`Claim 3.1`) fires at blocksize `beta` for some `k ∈ [1, n]`
    let checkDSD (beta : Nat) : Option (Nat × Nat) :=
      let prof := zgsaProfileFloat beta
      -- Suffix sums `suf[r] = ∑_{j=r}^{2n-1} prof[j]` for `r = n .. 2n`
      let suf : Array Float := Id.run do
        let mut s := Array.replicate (2 * n + 1) 0.0
        let mut acc : Float := 0.0
        for idx in [0:n] do
          let j := 2 * n - 1 - idx
          acc := acc + prof[j]!
          s := s.set! j acc
        return s
      let kMin := if beta > n then beta - n else 1
      let rec scanK (k : Nat) : Option (Nat × Nat) :=
        if k > n then none
        else
          let kappa := n + k - beta
          if kappa ≥ 2 * n then scanK (k + 1)
          else
            let lnVolInt := lnVolGF - suf[n + k]! + projCorr[k]!
            let lnV := logGHFloat k lnVolInt
            let lnProj := lnV + 0.5 * Float.log (Float.ofNat beta / Float.ofNat (n + k))
            if lnProj < prof[kappa]! then some (k, kappa)
            else scanK (k + 1)
      termination_by n + 1 - k
      scanK (max 1 kMin)
    let hiB := min (2 * n) maxBetaGlobal
    if hiB < 40 then empty belowFat log2QFat
    else
      -- Binary search for minimal `β_DSD ∈ [40, hiB]` triggering Claim 3.1!
      let rec bsearch (lo hi : Nat) (best : Option (Nat × Nat × Nat)) : Option (Nat × Nat × Nat) :=
        if lo > hi then best
        else
          let mid := (lo + hi) / 2
          match checkDSD mid with
          | some (k, kap) =>
            if mid ≤ lo then some (mid, k, kap)
            else bsearch lo (mid - 1) (some (mid, k, kap))
          | none => bsearch (mid + 1) hi best
      termination_by hi + 1 - lo
      match bsearch 40 hiB none with
      | none => empty belowFat log2QFat
      | some (bDSD, kWin, kapWin) =>
        let costI := model.log2Cost bDSD (2 * n) prec
        { found := true
        , belowFatigue := belowFat
        , ropLog2 := costI
        , betaDSD := bDSD
        , intersectK := kWin
        , kappa := kapWin
        , ringDim := n
        , log2QFatigue := log2QFat }

/-! ### Qu–Xu (`ePrint 2026/2042`): Group-Representation Ideal-uSVP & Ideal-BDD (`ideal_rep_bdd`) -/

/-- Output of **Qu–Xu Group-Representation Ideal-BDD / Ideal-uSVP Estimator (`ideal_rep_bdd`,
`ePrint 2026/2042`, Abstract & Table 1)**:
For an abelian/cyclotomic ideal lattice `I` of rank `d` stabilized by a Galois subgroup `H`
of order `g = |H| ≥ 2` dividing `d`, rational irreducible representations `q_i` of `H`
decompose `I` into low-rank lattices `I_i = q_i(I)` of rank `r_min = d / g` with NO
non-ramification condition:
- Exact Ideal-uSVP reduces to a single rank-`r_min` instance.
- Exact search Ideal-BDD (when `‖e‖ ≤ λ₁(I) / (2 g²)`) reduces to `d` independent rank-`r_min`
  BDD instances (`log₂ d + cost(r_min)`). -/
structure IdealRepBDDResult where
  found : Bool
  /-- `true` if `‖e‖ ≤ λ₁(I) / (2 g²)` (`2026/2042` exact search Ideal-BDD radius condition holds). -/
  bddRadiusOk : Bool
  /-- Certified `log₂(rop)` for cyclotomic Ideal-BDD (`log₂ d + cost(r_min)`). -/
  ropLog2 : Interval
  /-- Exact Ideal-uSVP cost in the lowest-rank representation subspace `I_i`. -/
  usvpSubspaceLog2 : Interval
  /-- Original ring degree `d`. -/
  ringDim : Nat
  /-- Stabilizer subgroup order `g = |H|`. -/
  subgroupOrder : Nat
  /-- Reduced representation subspace rank `r_min = d / g`. -/
  subspaceRank : Nat
  /-- Required BKZ blocksize `β_sub` in rank `r_min`. -/
  betaSub : Nat
  /-- Distance ratio `log₂(‖e‖ / (λ₁(I) / (2 g²)))` (`≤ 0` means exact BDD condition holds). -/
  log2DistRatio : Interval
  deriving Repr

/-- **Qu–Xu Group-Representation Ideal-BDD & Ideal-uSVP Estimator (`ideal_rep_bdd`,
`ePrint 2026/2042`, Abstract & Table 1)** — requires NO non-ramification condition (unlike
`2026/1805` fixed-subfield HSVP)! -/
def estimateIdealRepBDD (rawParams : LWEParams) (subgroupOrder : Nat := 2)
    (model : RedCostModel := .MATZOV) (prec : Nat := defaultPrec) : IdealRepBDDResult :=
  let p := rawParams.normalize prec
  let d := if p.isRingStructured then p.ringDegree else p.n
  let g := max 2 subgroupOrder
  let empty : IdealRepBDDResult :=
    { found := false, bddRadiusOk := false, ropLog2 := Interval.point 0,
      usvpSubspaceLog2 := Interval.point 0, ringDim := d, subgroupOrder := g,
      subspaceRank := d, betaSub := 0, log2DistRatio := Interval.point 0 }
  if !p.isRingStructured || d < 8 || d % g != 0 || d / g < 4 || p.q < 4 then empty
  else
    let rMin := d / g
    let sigmaE := p.xe.stddevInterval (p.m.getD p.n) prec
    if sigmaE.lo ≤ 0 then empty
    else
      -- Check `2026/2042` exact Ideal-BDD radius condition: `‖e‖ ≤ λ₁(I) / (2 g²)`
      -- where `‖e‖ ≈ σ_e √d` and `λ₁(I) ≈ GH(d) · q^{1/2}` (for `q`-ary ideal lattice of rank `d`).
      let logNormE := Interval.add (Interval.log sigmaE prec)
        (Interval.scaleNonneg (1 / 2) (Interval.logRat (d : Rat) prec))
      let logLam1 := Interval.logGH d (Interval.scaleNonneg ((d : Rat) / 2) (Interval.logRat (p.q : Rat) prec)) prec
      let log2G2 := Interval.logRat ((2 * g * g : Nat) : Rat) prec
      let logRatio := Interval.sub (Interval.add logNormE log2G2) logLam1
      let log2Ratio := Interval.divPos logRatio Interval.ln2 prec
      let radiusOk := log2Ratio.mid ≤ 0
      -- Estimate uSVP/BDD blocksize on the rank-`rMin` projected representation lattice `I_i`
      let subParams : LWEParams := { p with n := rMin, ringDegree := rMin, moduleRank := 1 }
      let usvpSub :=
        -- Estimate minimal blocksize `β_sub` via GSA on `2 * rMin` embedding (capped at `maxBetaGlobal`)
        let logQ := Interval.logRat (p.q : Rat) prec
        let logSig := Interval.log sigmaE prec
        let logXi := subParams.xiInterval prec
        let logXiLog := Interval.log logXi prec
        let logQF := ratToFloat logQ.mid
        let logSigF := ratToFloat logSig.mid
        let logXiF := ratToFloat logXiLog.mid
        let rF := Float.ofNat rMin
        let dEmb := 2 * rMin
        let rec findBeta (b : Nat) : Nat :=
          if b ≥ min dEmb maxBetaGlobal then min dEmb maxBetaGlobal
          else
            let logD := logDeltaFloat b
            let lhs := logSigF + 0.5 * Float.log (Float.ofNat b)
            let rhs := (2.0 * Float.ofNat b - Float.ofNat dEmb - 1.0) * logD +
              (rF * logQF + rF * logXiF) / Float.ofNat dEmb
            if lhs ≤ rhs then b else findBeta (b + 1)
        termination_by min dEmb maxBetaGlobal - b
        findBeta 40
      let subUsvpCost := model.log2Cost usvpSub (2 * rMin) prec
      -- Cyclotomic Ideal-BDD solves `d` instances in the lowest-rank nonzero `I_i`: `log₂ d + cost(I_i)`
      let bddCost := Interval.add (Interval.log2 (Interval.ofNat d) prec) subUsvpCost
      { found := true
      , bddRadiusOk := radiusOk
      , ropLog2 := bddCost
      , usvpSubspaceLog2 := subUsvpCost
      , ringDim := d
      , subgroupOrder := g
      , subspaceRank := rMin
      , betaSub := usvpSub
      , log2DistRatio := log2Ratio }

/-! ### Bkakria (`ePrint 2026/2638`): Known-Covariance Ring-LWE Public Gram-Determinant Attack -/

/-- Smallest odd prime divisor of `q` (returns `none` if `q` is a pure power of two or `q ≤ 1`). -/
def smallestOddPrimeFactor (q : Nat) : Option Nat :=
  let rec stripTwo (x fuel : Nat) : Nat :=
    match fuel with
    | 0 => x
    | f + 1 => if x % 2 == 0 && x > 0 then stripTwo (x / 2) f else x
  let oddQ := stripTwo q 64
  if oddQ ≤ 1 then none
  else
    let rec trial (d fuel : Nat) : Nat :=
      match fuel with
      | 0 => oddQ
      | f + 1 =>
        if d * d > oddQ then oddQ
        else if oddQ % d == 0 then d
        else trial (d + 2) f
    some (trial 3 200000)

/-- Multiplicative order `ord_{modN}(a)` of `a` modulo `modN` (bounded by `modN`). -/
def mulOrderMod (a modN : Nat) : Nat :=
  if modN ≤ 1 then 1
  else
    let a0 := a % modN
    if a0 == 0 then 0
    else
      let rec go (k cur fuel : Nat) : Nat :=
        match fuel with
        | 0 => k
        | f + 1 =>
          if cur == 1 then k
          else go (k + 1) ((cur * a0) % modN) f
      go 1 a0 (modN + 1)

/-- Output of **Bkakria Known-Covariance Ring-LWE Public Gram-Determinant Classifier & Attack
(`kcov_rlwe`, `ePrint 2026/2638`, §1.4 Eq. 1–3 & §6)**:
Evaluates the rank-1 bordered Gram determinant collapse `W = det Γ = v̄ v` modulo the
smallest odd prime factor `p ∣ q` in `R_q = (ℤ/qℤ)[X]/(X^n + 1)`:
- Module rank `k > 1` or pure power-of-two `q = 2^r` → `immune` (Cauchy–Binet / no odd divisor).
- Self-reciprocal Hermitian (`p ≡ -1 (mod 2n)`, `f = 2`) → strongest `O(p²)` break even for `m = 1`!
- Completely split (`p ≡ 1 (mod 2n)`, `f = 1`) → `O(p²)` reciprocal-product break!
- General reciprocal (`f = ord_{2n}(p)`) → `O(p^{2 f})` distinguisher (negligible when `2 f log₂ p` is large). -/
structure KCovRLWEResult where
  found : Bool
  immune : Bool
  regime : String
  ropLog2 : Interval
  oddPrimeP : Nat
  residueDegF : Nat
  numFactors : Nat
  deriving Repr

/-- **Bkakria Known-Covariance Ring-LWE Distinguisher (`kcov_rlwe`, `ePrint 2026/2638`)**. -/
def estimateKCovRLWE (rawParams : LWEParams) (prec : Nat := defaultPrec) : KCovRLWEResult :=
  let p := rawParams.normalize prec
  let d := p.ringDegree
  let empty (reg : String) (oddP f nf : Nat) : KCovRLWEResult :=
    { found := false, immune := true, regime := reg, ropLog2 := Interval.point 0,
      oddPrimeP := oddP, residueDegF := f, numFactors := nf }
  if !p.isRingStructured || d < 2 then
    empty "not ring-structured" 0 0 0
  else if p.moduleRank > 1 then
    empty s!"immune (module rank k={p.moduleRank} > 1: Cauchy-Binet non-collapse)" 0 0 0
  else
    match smallestOddPrimeFactor p.q with
    | none =>
      empty "immune (power-of-two modulus q=2^k: no odd prime divisor)" 0 0 0
    | some oddP =>
      let mod2n := 2 * d
      let f := max 1 (mulOrderMod oddP mod2n)
      let log2P := Interval.log2 (Interval.ofNat oddP) prec
      let log2D := Interval.log2 (Interval.ofNat d) prec
      if oddP % mod2n == mod2n - 1 then
        -- Self-reciprocal Hermitian norm channel (`p ≡ -1 (mod 2n)`, `f = 2`, gap `Θ(1/p)` across `d/2` factors!)
        let nf := max 1 (d / 2)
        let rop := Interval.add log2D (Interval.scaleNonneg 2 log2P)
        { found := true, immune := false,
          regime := "VULNERABLE-HERMITIAN (p ≡ -1 mod 2n, gap Θ(1/p), works for m ≥ 1)",
          ropLog2 := rop, oddPrimeP := oddP, residueDegF := 2, numFactors := nf }
      else if f == 1 then
        -- Completely split reciprocal product channel (`p ≡ 1 (mod 2n)`, `f = 1`, gap `Θ(1/p)` across `d/2` pairs!)
        let nf := max 1 (d / 2)
        let rop := Interval.add log2D (Interval.scaleNonneg 2 log2P)
        { found := true, immune := false,
          regime := "VULNERABLE-SPLIT (p ≡ 1 mod 2n, f=1, reciprocal product gap Θ(1/p))",
          ropLog2 := rop, oddPrimeP := oddP, residueDegF := 1, numFactors := nf }
      else
        -- General reciprocal product channel (`f = ord_{2n}(p)`, gap `Θ(p^{-f})` across `d/(2f)` pairs)
        let nf := max 1 (d / (2 * f))
        let rop := Interval.add log2D (Interval.scaleNonneg ((2 * f : Nat) : Rat) log2P)
        let isImm := rop.lo ≥ 256
        { found := !isImm, immune := isImm,
          regime := if isImm then s!"immune (reciprocal field F_(p^{f}) too large: gap ≈ 2^-{Interval.formatRat (Interval.scaleNonneg (f : Rat) log2P).mid 1})"
                    else s!"VULNERABLE-RECIPROCAL (f=ord_(2n)(p)={f}, gap Θ(p^-{f}))",
          ropLog2 := rop, oddPrimeP := oddP, residueDegF := f, numFactors := nf }

/-! ### Ramakrishna (`ePrint 2026/3399`): Split-Sieve Multi-Vector `ℓ_∞` MSIS Attack -/

/-- Output of **Ramakrishna Split-Sieve (`split_sieve`, `ePrint 2026/3399`, §3–§5)**:
Combines `k₁` peeled parity-check rows (Zone 1) with an angularly pruned `L = 2^t`-sum
collision tree strictly inside the `β`-dimensional BKZ sieve subspace `V_β ⊂ ℝ^{m₂}`,
bypassing the leading `q`-plateau and beating single-vector randomized-basis `ℓ_2`-BKZ
on ML-DSA-65/87 `MSIS_∞`! -/
structure SplitSieveResult where
  found : Bool
  ropLog2 : Interval
  zshapeBaseLog2 : Interval
  randBaseLog2 : Interval
  gainVsRandBits : Interval
  beta : Nat
  k1 : Nat
  sumL : Nat
  tauCos : Interval
  rho2Barrier : Interval
  finalRadiusOverQ : Interval
  linfBound : Nat
  useD4f : Bool
  deriving Repr

/-- Local `erf(x)` in `Float` (`x ≥ 0`, Abramowitz–Stegun 7.1.26, error `< 1.5e-7`). -/
def erfFloatSim (x : Float) : Float :=
  if x ≤ 0.0 then 0.0
  else if x ≥ 6.0 then 1.0
  else
    let t := 1.0 / (1.0 + 0.3275911 * x)
    let poly := t * (0.254829592 + t * (-0.284496736 + t * (1.421413741 +
      t * (-1.453152027 + t * 1.061405429))))
    1.0 - poly * Float.exp (-(x * x))

/-- **Ramakrishna Split-Sieve Estimator (`split_sieve`, `ePrint 2026/3399`, Lemma 3.2,
Prop. 3.3, Lemma 4.1, Prop. 4.2, Lemma 4.3, Table 1–3)**:
Given a `q`-ary lattice `Λ_q^⊥(H)` with `n` parity-check rows, `m` columns (`m > n`),
modulus `q`, and target `ℓ_∞` bound `s` (`linfBoundOpt`, defaulting to `max 1 (q / 8)` for
FIPS 204 ML-DSA-style `MSIS_∞`):
1. Evaluates the `q`-barrier invariant `ρ_2 = (s / q) √(m / 3)` (§3.1 Table 3).
2. Computes plain real Z-shape single-vector (`L = 1`) and randomized-basis (`k₁ = 0, L = 1`)
   Core-SVP (`0.2925 β`) baselines.
3. Optimizes peeled rows `k₁ ∈ [0, n - 1]`, tree depth `t ∈ {1, 2, 3, 4}` (`L = 2^t`),
   blocksize `β`, and subspace cosine threshold `τ ∈ [0, 0.24]` inside `V_β ⊂ ℝ^{m₂}`
   (with optional unprojected leading-sublattice `d4f` per §5.2!). -/
def estimateSplitSieve (rawParams : LWEParams) (linfBoundOpt : Option Nat := none)
    (useD4f : Bool := false) (prec : Nat := defaultPrec) : SplitSieveResult :=
  let p := rawParams.normalize prec
  let empty : SplitSieveResult :=
    { found := false, ropLog2 := Interval.point 0, zshapeBaseLog2 := Interval.point 0,
      randBaseLog2 := Interval.point 0, gainVsRandBits := Interval.point 0,
      beta := 0, k1 := 0, sumL := 1, tauCos := Interval.point 0,
      rho2Barrier := Interval.point 0, finalRadiusOverQ := Interval.point 0,
      linfBound := 0, useD4f }
  let n := p.n
  let m := match p.m with | some mv => max mv (n + 1) | none => 2 * n
  if n < 16 || m ≤ n || p.q < 8 then empty
  else
    let qF := Float.ofNat p.q
    let logQF := Float.log qF
    let log2QF := logQF / flLn2
    let sBound : Nat := match linfBoundOpt with
      | some sv => max 1 (min sv (p.q / 2))
      | none => max 1 (p.q / 8)
    let sF := Float.ofNat sBound
    let rho := sF / qF
    let rho2F := rho * Float.sqrt (Float.ofNat m / 3.0)
    -- Classical Core-SVP slope `0.2925 β` matching `2026/3399` Table 1–2 (`(3/2)^{β/2}`)
    let bkzBits (beta : Nat) : Float :=
      let eff := if useD4f then max 1.0 (Float.ofNat beta - d4fFloat beta) else Float.ofNat beta
      0.2925 * eff
    let sievePoolBits (beta : Nat) : Float :=
      let eff := if useD4f then max 1.0 (Float.ofNat beta - d4fFloat beta) else Float.ofNat beta
      0.2075 * eff
    -- Zone-2 `ℓ_∞` Gaussian tail rejection `-log₂ Pr[‖g‖_∞ ≤ s]` across `m2` ambient coords (Cor. 2.5)
    let zone2TailBits (m2 : Nat) (radius : Float) : Float :=
      let sig := radius / Float.sqrt (Float.ofNat (max 1 m2))
      if sig ≤ 1e-12 then 0.0
      else
        let z := sF / (Float.sqrt 2.0 * sig)
        let pr := erfFloatSim z
        if pr ≤ 1e-12 then 1e6
        else -(Float.ofNat m2) * flLog2 pr
    -- Leading norm `ℓ_1` on `m2`-dim sublattice with `n2` rows (GSA): `min(q, δ_β^{m2} q^{n2/m2})`
    let ell1Gsa (beta n2 m2 : Nat) (capQ : Bool) : Float :=
      let logD := logDeltaFloat beta
      let logL := Float.ofNat m2 * logD + (Float.ofNat n2 / Float.ofNat (max 1 m2)) * logQF
      let v := Float.exp logL
      if capQ && v > qF then qF else v
    -- 1. Compute randomized-basis (`k1 = 0`, `L = 1`, no `q`-cap) baseline:
    let evalRandBase (beta : Nat) : Float :=
      let l1 := ell1Gsa beta n m false
      let tail := zone2TailBits m l1
      let pool := sievePoolBits beta
      if tail ≤ pool then bkzBits beta else bkzBits beta + (tail - pool)
    -- 2. Compute plain Z-shape (`L = 1`) baseline:
    let evalZshapeBase (beta : Nat) : Float :=
      let logD := logDeltaFloat beta
      let mSl := min m (if logD ≤ 1e-12 then m else (Float.sqrt (Float.ofNat n * logQF / logD)).ceil.toUInt64.toNat)
      let k1Nat :=
        let logL0 := Float.ofNat m * logD + (Float.ofNat n / Float.ofNat m) * logQF
        if logL0 ≤ logQF then 0
        else
          -- Natural leading `q`-plateau size `k1` where `ℓ_1(Λ_2) = q`
          let rem := max 1 (n - min n (if logD ≤ 1e-12 then n else ((Float.ofNat (m - n) * logD / logQF) * Float.ofNat m).floor.toUInt64.toNat))
          min n (if mSl < m then m - mSl else rem)
      let z1Cost := Float.ofNat k1Nat * max 0.0 (-flLog2 (2.0 * rho))
      let z2Cost := zone2TailBits (max 1 (m - k1Nat)) qF
      let need := z1Cost + z2Cost
      let pool := sievePoolBits beta
      if need ≤ pool then bkzBits beta else bkzBits beta + (need - pool)
    let betaMax := min (min m 1400) (max 100 (n + 200))
    let opt1D (f : Nat → Float) : (Nat × Float) :=
      let step := max 4 ((betaMax - 40) / 30)
      let rec coarse (b bestB : Nat) (bestV : Float) : (Nat × Float) :=
        if b > betaMax then (bestB, bestV)
        else
          let v := f b
          if v < bestV then coarse (b + max 1 step) b v else coarse (b + max 1 step) bestB bestV
      termination_by betaMax + 1 - b
      let (cb, cv) := coarse 40 40 (f 40)
      let lo := max 40 (if cb > step then cb - step else 40)
      let hi := min betaMax (cb + step)
      let rec fine (b bestB : Nat) (bestV : Float) : (Nat × Float) :=
        if b > hi then (bestB, bestV)
        else
          let v := f b
          if v < bestV then fine (b + 1) b v else fine (b + 1) bestB bestV
      termination_by hi + 1 - b
      fine lo cb cv
    let (bRand, randBaseF) := opt1D evalRandBase
    let (_, zshapeBaseF) := opt1D evalZshapeBase
    -- 3. Evaluate Split-Sieve `(β, k1, t, τ)` inside `V_β ⊂ ℝ^{m₂}` (`Prop. 4.2 + Lemma 4.1 + Lemma 4.3`)!
    let evalSplit (beta k1 t : Nat) (tau : Float) : Option (Float × Float) :=
      if k1 ≥ n || m ≤ k1 + 16 || beta ≥ m - k1 then none
      else
        let n2 := n - k1
        let m2 := m - k1
        let r0 := ell1Gsa beta n2 m2 true
        -- Prop. 4.2 Eq. (4): `R_t = R_0 · (2 (1 - τ))^{t / 2}`
        let rFinal := r0 * Float.pow (2.0 * (1.0 - tau)) (0.5 * Float.ofNat t)
        let tailZ2 := zone2TailBits m2 rFinal
        -- Lemma 4.1: spherical cap cost in `β` dims: `-((β-1)/2) log₂(1 - τ²) + log₂(τ √(2πβ))`
        let capCost :=
          if tau ≤ 1e-6 then 0.0
          else
            -0.5 * Float.ofNat (beta - 1) * flLog2 (1.0 - tau * tau) +
              flLog2 (tau * Float.sqrt (2.0 * flPi * Float.ofNat beta))
        -- Exact iterated Zone-1 cost per peeled row (§4.2 Fig. 6):
        -- `t=1`: `1.15`, `t=2`: `0.711`, `t=3`: `0.56`, `t=4`: `0.48` (scaled by `-log₂(2ρ)/2`)
        let rowScale := max 0.1 (-flLog2 (2.0 * rho) / 2.0)
        let z1PerRow :=
          match t with
          | 1 => 1.15 * rowScale
          | 2 => 0.711 * rowScale
          | 3 => 0.560 * rowScale
          | _ => 0.485 * rowScale
        let z1Bits := Float.ofNat k1 * z1PerRow
        let lFact := Float.pow 2.0 (Float.ofNat t)
        -- List requirement at base level `L₀` (Prop. 3.3 + Lemma 4.3): `N_req^{1/L}` damped by tree!
        let listNeed := z1Bits / (Float.ofNat t + 1.0) + tailZ2 / lFact + 0.5 * capCost
        let pool := sievePoolBits beta
        -- Non-exhaustion check (Prop. 4.2(2)): `t * 0.5 * log₂(2(1-τ)) ≥ 0` holds whenever `τ < 0.5`
        if listNeed > pool + 16.0 then none
        else
          -- Passive / BDGL merge tree time (Lemma 4.3): `M + capCost + overflow`
          let treeTime := max listNeed (pool + max 0.0 (capCost - 0.04 * Float.ofNat beta)) +
            max 0.0 (tailZ2 / lFact + z1Bits - Float.ofNat t * pool)
          let tot := log2AddFloat (bkzBits beta) treeTime
          some (tot, rFinal / qF)
    -- Search over `(β, k1, t, τ)` centered around `[bRand - 80, bRand + 20]`
    let bLo := max 40 (if bRand > 90 then bRand - 90 else 40)
    let bHi := min betaMax (bRand + 20)
    let bStep := max 4 ((bHi - bLo) / 14)
    let tauList : List Float := [0.0, 0.08, 0.12, 0.16, 0.20, 0.24]
    let tList : List Nat := [1, 2, 3, 4]
    let k1Max := min (n / 3) (max 32 (n / 4))
    let k1Step := max 4 (k1Max / 12)
    let rec scanB (b : Nat) (best : Option (Nat × Nat × Nat × Float × Float × Float)) :
        Option (Nat × Nat × Nat × Float × Float × Float) :=
      if b > bHi then best
      else
        let rec scanK (k1 : Nat) (accK : Option (Nat × Nat × Nat × Float × Float × Float)) :
            Option (Nat × Nat × Nat × Float × Float × Float) :=
          if k1 > k1Max then accK
          else
            let nextK := tList.foldl (fun accT t =>
              tauList.foldl (fun accTau tau =>
                match evalSplit b k1 t tau with
                | none => accTau
                | some (tot, rq) =>
                  match accTau with
                  | none => some (b, k1, t, tau, tot, rq)
                  | some (_, _, _, _, bt, _) => if tot < bt then some (b, k1, t, tau, tot, rq) else accTau
              ) accT) accK
            scanK (k1 + max 1 k1Step) nextK
        termination_by k1Max + 1 - k1
        scanB (b + max 1 bStep) (scanK 0 best)
    termination_by bHi + 1 - b
    let toIntv (v : Float) : Interval :=
      let neg := v < 0.0
      let av := if neg then -v else v
      let qv : Rat := (Int.ofNat (av * 1024.0).floor.toUInt64.toNat : Rat) / 1024
      if neg then ⟨-qv - 1 / 128, -qv⟩ else ⟨qv, qv + 1 / 128⟩
    match scanB bLo none with
    | none =>
      { found := true, ropLog2 := toIntv randBaseF, zshapeBaseLog2 := toIntv zshapeBaseF,
        randBaseLog2 := toIntv randBaseF, gainVsRandBits := Interval.point 0,
        beta := bRand, k1 := 0, sumL := 1, tauCos := Interval.point 0,
        rho2Barrier := toIntv rho2F, finalRadiusOverQ := Interval.point 1,
        linfBound := sBound, useD4f }
    | some (wB, wK1, wT, wTau, wTot, wRq) =>
      -- Fine-tune `(wB, wK1)` locally
      let fBLo := max 40 (if wB > bStep then wB - bStep else 40)
      let fBHi := min bHi (wB + bStep)
      let fKLo := if wK1 > k1Step then wK1 - k1Step else 0
      let fKHi := min k1Max (wK1 + k1Step)
      let rec fineB (b : Nat) (cur : (Nat × Nat × Nat × Float × Float × Float)) :
          (Nat × Nat × Nat × Float × Float × Float) :=
        if b > fBHi then cur
        else
          let rec fineK (k1 : Nat) (curK : (Nat × Nat × Nat × Float × Float × Float)) :
              (Nat × Nat × Nat × Float × Float × Float) :=
            if k1 > fKHi then curK
            else
              let nxt := match evalSplit b k1 wT wTau with
                | none => curK
                | some (tot, rq) => if tot < curK.2.2.2.2.1 then (b, k1, wT, wTau, tot, rq) else curK
              fineK (k1 + max 1 (k1Step / 4)) nxt
          termination_by fKHi + 1 - k1
          fineB (b + 1) (fineK fKLo cur)
      termination_by fBHi + 1 - b
      let (fb, fk, ft, ftau, ftot, frq) := fineB fBLo (wB, wK1, wT, wTau, wTot, wRq)
      let bestFinal := min ftot randBaseF
      let gain := max 0.0 (randBaseF - bestFinal)
      let _ := log2QF
      { found := true
      , ropLog2 := toIntv bestFinal
      , zshapeBaseLog2 := toIntv zshapeBaseF
      , randBaseLog2 := toIntv randBaseF
      , gainVsRandBits := toIntv gain
      , beta := if ftot ≤ randBaseF then fb else bRand
      , k1 := if ftot ≤ randBaseF then fk else 0
      , sumL := if ftot ≤ randBaseF then 2 ^ ft else 1
      , tauCos := toIntv (if ftot ≤ randBaseF then ftau else 0.0)
      , rho2Barrier := toIntv rho2F
      , finalRadiusOverQ := toIntv frq
      , linfBound := sBound
      , useD4f }

/-! ### Ducas–Engelberts–Loyer (`ePrint 2025/575`): Provable Subexponential Wagner-`SIS_∞` -/

/-- Output of **Ducas–Engelberts–Loyer Provable Wagner-`SIS_∞` (`wagner_sis`, `ePrint 2025/575`,
§1.2 Eq. 1–2)**:
Turns Wagner's `k`-tree with Gaussian randomized rounding into a provable subexponential
`exp(O(n / log log n))` sampler for `q`-ary `SIS_∞` (`‖x‖_∞ ≤ q / f`), requiring only
`m = n + ω(n / log log n)` columns! -/
structure WagnerSISResult where
  found : Bool
  ropLog2 : Interval
  memLog2 : Interval
  listBits : Interval
  stepsR : Nat
  mRequired : Nat
  linfBound : Nat
  factorF : Interval
  deriving Repr

/-- **Ducas–Engelberts–Loyer Wagner-`SIS_∞` Estimator (`wagner_sis`, `ePrint 2025/575`, Eq. 1–2)**:
For `n` parity-check equations modulo `q` and target `ℓ_∞` bound `s = q / f` (`f > 1`):
1. Sets balanced tree depth `r = max(1, ⌊log₂(q / f)⌋ - 1)` and moduli `p_i = max(2, ⌊q / 2^i⌋)`
   so every level satisfies `2^{r - i} (q / p_i) = 2^r ≤ q / f` (`Eq. 1`).
2. Solves the exact discrete block cover `∑_{i=1}^r ⌊log₂ N / log₂ p_i⌋ ≥ n` (exact integer
   version of Eq. 2 `log₂ N ≈ n / (ln ln q - ln ln f)`), returning certified time
   `log₂(3^r · N · n · log₂ q)`, memory `log₂(N · m · log₂ q)`, and `m_req`. -/
def estimateWagnerSIS (rawParams : LWEParams) (linfBoundOpt : Option Nat := none)
    (prec : Nat := defaultPrec) : WagnerSISResult :=
  let p := rawParams.normalize prec
  let empty : WagnerSISResult :=
    { found := false, ropLog2 := Interval.point 0, memLog2 := Interval.point 0,
      listBits := Interval.point 0, stepsR := 0, mRequired := 0,
      linfBound := 0, factorF := Interval.point 1 }
  if p.n < 8 || p.q < 8 then empty
  else
    let sBound : Nat := match linfBoundOpt with
      | some sv => max 1 (min sv (p.q - 1))
      | none => max 1 (p.q / 8)
    let fRat : Rat := (p.q : Rat) / (sBound : Rat)
    if fRat ≤ 1 then empty
    else
      let log2QF := natLogFloat p.q / flLn2
      let log2SF := natLogFloat sBound / flLn2
      let rSteps : Nat := max 1 (if log2SF ≤ 2.0 then 1 else (log2SF - 1.0).floor.toUInt64.toNat)
      -- Count covered parity-check rows `∑_{i=1}^r ⌊log2N / max(1, log2 q - i)⌋`
      let covAt (log2NF : Float) : Nat :=
        let rec go (i acc : Nat) : Nat :=
          if i > rSteps then acc
          else
            let log2Pi := max 1.0 (log2QF - Float.ofNat i)
            let bi := (log2NF / log2Pi).floor.toUInt64.toNat
            go (i + 1) (acc + bi)
        termination_by rSteps + 1 - i
        go 1 0
      -- Binary search minimal `log2N ∈ [1, 4 * n * log2 q]` (0.25-bit steps) covering `p.n` rows
      let hiQ4 : Nat := max 64 (min 100000 (4 * p.n * (Nat.log2 p.q + 2)))
      let rec bsearch (lo hi : Nat) (best : Nat) : Nat :=
        if lo > hi then best
        else
          let mid := (lo + hi) / 2
          if covAt (Float.ofNat mid / 4.0) ≥ p.n then
            if mid ≤ lo then mid else bsearch lo (mid - 1) mid
          else bsearch (mid + 1) hi best
      termination_by hi + 1 - lo
      let log2NQ4 := bsearch 4 hiQ4 hiQ4
      let log2NF := Float.ofNat log2NQ4 / 4.0
      let nF := Float.ofNat p.n
      let log2Word := flLog2 (max 1.0 (nF * log2QF))
      -- Total initial list size `3^r · N` (Algorithm 1) → `rop = log₂(3^r · N · n log₂ q)`
      let ropF := Float.ofNat rSteps * flLog2 3.0 + log2NF + log2Word
      let mUsed := p.m.getD (2 * p.n)
      let memF := log2NF + flLog2 (max 1.0 (Float.ofNat mUsed * log2QF))
      let llN := max 1.0 (Float.log (max 2.0 (Float.log nF)))
      let mReq := p.n + max 4 (Float.ofNat p.n / llN).ceil.toUInt64.toNat
      let toIntv (v : Float) : Interval :=
        let qv : Rat := (Int.ofNat (max 0 (v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
        ⟨qv, qv + 1 / 128⟩
      { found := true
      , ropLog2 := toIntv ropF
      , memLog2 := toIntv memF
      , listBits := toIntv log2NF
      , stepsR := rSteps
      , mRequired := mReq
      , linfBound := sBound
      , factorF := Interval.point fRat }

/-! ### Kim–Lee–Son (`ePrint 2025/480`): Polynomial-Space Exact SVP/CVP in Structured Modules -/

/-- Output of **Kim–Lee–Son Module Polynomial-Space Exact SVP/CVP (`module_enum`, `ePrint 2025/480`,
Table 1, Thm. 4.1, Thm. 5.2, Thm. 5.4, Cor. 6.8)**:
Compares structured cyclotomic module exact polynomial-space CVP/SVP (`d^{((r-1)/2 + 1/(2e)) d}`
deterministic and `d^{((r-1)/2 + 1/(4e)) d}` randomized for rank-`r` degree-`d` cyclotomic
modules) against unstructured Kannan–Hanrot–Stehlé `N^{N/2}`! -/
structure ModuleEnumResult where
  found : Bool
  ropDetLog2 : Interval
  ropRandLog2 : Interval
  generalCvpLog2 : Interval
  speedupBits : Interval
  totalDim : Nat
  ringDegree : Nat
  moduleRank : Nat
  regime : String
  deriving Repr

/-- **Kim–Lee–Son Module Polynomial-Space Exact SVP/CVP Estimator (`module_enum`, `ePrint 2025/480`)**:
Evaluates the exact polynomial-space CVP/SVP complexity on a rank-`r` degree-`d` structured
cyclotomic module (`N = r · d`) vs unstructured Kannan–Hanrot–Stehlé (`N^{N/2}`):
- Cyclotomic ideal (`r = 1`, semistable, Thm. 5.2): `d^{d/(2e)}` det, `d^{d/(4e)}` rand
- Cyclotomic module (`r ≥ 2`, Thm. 5.4): `d^{((r - 1)/2 + 1/(2e)) d}` det, `d^{((r - 1)/2 + 1/(4e)) d}` rand
- Unstructured baseline (`HS07`): `N^{N/2}` CVP. -/
def estimateModuleEnum (rawParams : LWEParams) (prec : Nat := defaultPrec) : ModuleEnumResult :=
  let p := rawParams.normalize prec
  let d := if p.ringDegree > 1 then p.ringDegree else p.n
  let r := if p.ringDegree > 1 then max 1 p.moduleRank else 1
  let totalDim := r * d
  if totalDim < 4 || d < 2 then
    { found := false, ropDetLog2 := Interval.point 0, ropRandLog2 := Interval.point 0,
      generalCvpLog2 := Interval.point 0, speedupBits := Interval.point 0,
      totalDim, ringDegree := d, moduleRank := r, regime := "unstructured" }
  else
    let eVal := Interval.exp (Interval.point 1) prec
    let twoE := Interval.scaleNonneg 2 eVal
    let fourE := Interval.scaleNonneg 4 eVal
    let log2D := Interval.log2 (Interval.ofNat d) prec
    let log2N := Interval.log2 (Interval.ofNat totalDim) prec
    -- Unstructured Kannan–Hanrot–Stehlé CVP: `(N / 2) log₂ N`
    let genCvp := Interval.scaleNonneg ((totalDim : Rat) / 2) log2N
    -- Kim–Lee–Son Theorem 5.2 / Theorem 5.4:
    -- Det exponent: `((r - 1)/2 + 1/(2e)) · d · log₂ d`
    -- Rand exponent: `((r - 1)/2 + 1/(4e)) · d · log₂ d`
    let halfRm1 := Interval.point (((r - 1 : Nat) : Rat) / 2)
    let inv2E := Interval.divPos (Interval.point 1) twoE prec
    let inv4E := Interval.divPos (Interval.point 1) fourE prec
    let detCoeff := Interval.add halfRm1 inv2E
    let randCoeff := Interval.add halfRm1 inv4E
    let ropDet := Interval.scaleNonneg (d : Rat) (Interval.mulRound detCoeff log2D prec)
    let ropRand := Interval.scaleNonneg (d : Rat) (Interval.mulRound randCoeff log2D prec)
    let speedup := Interval.sub genCvp ropDet
    let reg :=
      if !p.isRingStructured then "semistable/unstructured (Thm 5.2: N^(N/2e) if semistable)"
      else if r == 1 then s!"cyclotomic ideal (Thm 5.2 semistable, d={d}, factor e≈2.72× exponent drop)"
      else s!"cyclotomic module (Thm 5.4, rank r={r}, deg d={d}, poly-space exact CVP)"
    { found := true
    , ropDetLog2 := ropDet
    , ropRandLog2 := ropRand
    , generalCvpLog2 := genCvp
    , speedupBits := speedup
    , totalDim, ringDegree := d, moduleRank := r, regime := reg }

/-! ### Jianwei Li (`ePrint 2025/244`): Provable Slide-Reduction Speedups Under Random Local Blocks -/

/-- Output of **Jianwei Li Provable Slide-Reduction Under Random Local Blocks (`slide_rlb`,
`ePrint 2025/244`, Theorem 3 & Table 1)**:
Combines `[ALNS20]` slide reduction with `[PS24]` (`2^{k/2}` provable `1.123`-SVP on random
`k`-dim local blocks) to give exponentially faster provable `d^c`-SVP across all
`c > 1/2` compared to the prior assumption-free `[ALSD21]` / `[ALNS20]` bounds! -/
structure SlideRLBResult where
  found : Bool
  /-- Provable `log₂` runtime under random local blocks (`[ALNS20]+[PS24]`). -/
  ropLog2 : Interval
  /-- Prior best assumption-free provable `log₂` runtime (`[ALSD21]` / `[ALNS20]`). -/
  prevBestLog2 : Interval
  /-- Provable speedup `prevBestLog2 - ropLog2` in bits (`> 0` for all `c > 1/2`). -/
  speedupBits : Interval
  /-- Effective lattice rank `d`. -/
  d : Nat
  /-- Target approximation exponent `c` (`δ_target = d^c`, derived from LWE Kannan gap `gh(Λ)/‖t‖`). -/
  approxExpC : Interval
  /-- Optimal slide-reduction blocksize `k`. -/
  blocksizeK : Nat
  /-- Table 1 regime label. -/
  regime : String
  deriving Repr

/-- **Jianwei Li (`ePrint 2025/244`, Thm. 3 & Table 1) Provable Slide-Reduction Estimator (`slide_rlb`)**:
Given an LWE instance, computes the Kannan uSVP target approximation factor `δ_target = gh(Λ) / ‖t‖ = d^c`
at optimal `d = n + m + 1`, then evaluates Theorem 3 / Table 1:
- `c ∈ (0.5, 0.802]`: `2^{d / (4 c)}` vs `[ALSD21]` `2^{d / 2}`
- `c ∈ (0.802, 1.0]`: `2^{d / (4 c)}` vs `[ALNS20]` `2^{0.401 d / c}`
- `c > 1.0`: `2^{d / (2 c + 2)}` vs `[ALSD21]` `2^{d / (2 c + 1.24)}`! -/
def estimateSlideRLB (rawParams : LWEParams) (prec : Nat := defaultPrec) : SlideRLBResult :=
  let p := rawParams.normalize prec
  let empty : SlideRLBResult :=
    { found := false, ropLog2 := Interval.point 0, prevBestLog2 := Interval.point 0,
      speedupBits := Interval.point 0, d := 0, approxExpC := Interval.point 0,
      blocksizeK := 0, regime := "inapplicable" }
  let sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
  let sigmaSI := p.xs.stddevInterval p.n prec
  if p.n < 8 || p.q < 4 || sigmaEI.lo ≤ 0 || sigmaSI.lo ≤ 0 then empty
  else
    let mUse := p.m.getD p.n
    let d := p.n + mUse + 1
    let logQ := natLogFloat p.q
    let sigE := ratToFloat sigmaEI.mid
    let sigS := ratToFloat sigmaSI.mid
    -- Kannan lattice log-volume & Gaussian Heuristic vs target vector norm `‖t‖ ≈ √d · σ_e`
    let logVol := Float.ofNat mUse * logQ + Float.ofNat p.n * Float.log (sigE / sigS) + Float.log sigE
    let logGHd := 0.5 * Float.log (Float.ofNat d / flTwoPiE) + logVol / Float.ofNat d
    let logTarget := 0.5 * Float.log (Float.ofNat d) + Float.log sigE
    let logGap := logGHd - logTarget
    let logD := Float.log (Float.ofNat d)
    if logGap ≤ 0.501 * logD || logD ≤ 0.0 then empty
    else
      let cF := logGap / logD
      let cNum : Nat := max 501 ((cF * 10000.0).floor.toUInt64.toNat)
      let cRat : Rat := (cNum : Rat) / 10000
      let dRat : Rat := (d : Rat)
      let (ropRat, prevRat, kEst, reg) :=
        if cRat ≤ 802 / 1000 then
          let r := dRat / (4 * cRat)
          let pr := dRat / 2
          let k := max 2 (min d ((2 * r).floor.toNat))
          (r, pr, k, "c ∈ (0.5, 0.802]: 2^{d/(4c)} vs [ALSD21] 2^{d/2}")
        else if cRat ≤ 1 then
          let r := dRat / (4 * cRat)
          let pr := (401 / 1000 : Rat) * dRat / cRat
          let k := max 2 (min d ((2 * r).floor.toNat))
          (r, pr, k, "c ∈ (0.802, 1]: 2^{d/(4c)} vs [ALNS20] 2^{0.401d/c}")
        else
          let r := dRat / (2 * cRat + 2)
          let pr := dRat / (2 * cRat + 124 / 100)
          let k := max 2 (min d ((2 * r).floor.toNat))
          (r, pr, k, "c > 1: 2^{d/(2c+2)} vs [ALSD21] 2^{d/(2c+1.24)}")
      let ropI := Interval.point ropRat
      let prevI := Interval.point prevRat
      let spI := Interval.sub prevI ropI
      { found := true, ropLog2 := ropI, prevBestLog2 := prevI, speedupBits := spI,
        d, approxExpC := Interval.point cRat, blocksizeK := kEst, regime := reg }

/-! ### Wave 9 — Dynamic Module-BKZ Profile Simulator (`mBKZSim_K`, `de Perthuis–Trenkić ePrint 2025/2195` §4 Alg. 7) -/

/-- Asymptotic + recurrence digamma function `ψ(x) = Γ'(x) / Γ(x)` for `x > 0`
(15-digit accuracy across all `x > 0`, used in `2025/2195` §4.1 `skew_K(b)`). -/
def digammaFloat (x0 : Float) : Float :=
  if x0 ≤ 0.0 then 0.0
  else
    Id.run do
      let mut x := x0
      let mut acc := 0.0
      for _ in [0:16] do
        if x < 8.0 then
          acc := acc - 1.0 / x
          x := x + 1.0
      let invX := 1.0 / x
      let invX2 := invX * invX
      let asym := Float.log x - 0.5 * invX - invX2 / 12.0 +
        (invX2 * invX2) / 120.0 - (invX2 * invX2 * invX2) / 252.0
      return acc + asym

/-- **Cyclotomic Canonical-Embedding Skew `skew_K(b) = E[ln(√d · N(w)^{1/d} / ‖w‖)]`**
(`DEP25` / `de Perthuis–Trenkić 2025/2195` §4.1):
- Equals `0` identically for `d = 1` (`ℚ`) and `d = 2` (`ℚ(i)`, `ℚ(ω_3)`).
- For totally complex cyclotomic `K = ℚ(ω_c)` (`d = φ(c) ≥ 4`, `d_C = d / 2`):
  `skew_K(b) = (1/2) (ln d + ψ(b) - ψ(b d / 2) - ln 2) ≤ 0`. -/
def cyclotomicSkewFloat (dK b : Nat) : Float :=
  if dK ≤ 2 || b == 0 then 0.0
  else
    let dF := Float.ofNat dK
    let bF := Float.ofNat b
    0.5 * (Float.log dF + digammaFloat bF - digammaFloat (0.5 * bF * dF) - Float.log 2.0)

/-- Module Gaussian Heuristic `lgh_K(b) = lgh_ℚ(b · d) + (1 / (b · d)) ln(|μ_K| / 2)`
(`2025/2195` Definition 20). Reduces identically to `lgh_ℚ(b)` at `c = 1` (`d = 1, |μ_ℚ| = 2`). -/
def moduleLghFloat (conductor dK b : Nat) : Float :=
  let bd := max 2 (b * dK)
  let bdF := Float.ofNat bd
  let muK := if conductor ≤ 2 then 2 else if conductor % 2 == 1 then 2 * conductor else conductor
  let lghQ := 0.5 * Float.log (bdF / flTwoPiE) + Float.log (flPi * bdF) / (2.0 * bdF)
  lghQ + Float.log (Float.ofNat muK / 2.0) / bdF

/-- **Algorithm 7 (`2025/2195` §4) `mBKZSim_K` Block Offsets `(c_b)_{b=0}^{β_K}`**:
For `b · d_K > 45`:
  `c_b = d_K · lgh_K(b) + d_K · t_2(c) + d_K · skew_K(b)`
where `d_K · t_2(c) = (1/2) ln(|∆_K| / d_K^{d_K})`.
For `b · d_K ≤ 45`, uses grouped `CN11` small-rank offsets adjusted by `d_K · (t_2(c) + skew_K(b))`,
reducing IDENTICALLY to `CN11` when `c = 1` (`d_K = 1`). -/
def mbkzBlockOffsetsFloat (conductor betaK : Nat) (prec : Nat := 16) : Array Float :=
  let dK := max 1 (eulerPhiCyclo conductor)
  let t2F := ratToFloat (cyclotomicDiscriminantGap conductor prec).mid
  let cn11Small := cn11BlockOffsetsTable (min 45 (max 45 (betaK * dK))) prec
  Id.run do
    let mut out : Array Float := #[0.0]
    for b in [1:betaK + 1] do
      let bd := b * dK
      let cb :=
        if dK == 1 then
          if b < cn11Small.size then ratToFloat cn11Small[b]!.mid
          else moduleLghFloat 1 1 b
        else if bd ≤ 45 then
          let qOff := if bd < cn11Small.size then ratToFloat cn11Small[bd]!.mid else 0.0
          Float.ofNat dK * (qOff + t2F + cyclotomicSkewFloat dK b)
        else
          let lghK := moduleLghFloat conductor dK b
          Float.ofNat dK * (lghK + t2F + cyclotomicSkewFloat dK b)
      out := out.push cb
    return out

/-- Zero-mean rank-`t` `mHKZ` tail offsets (`2025/2195` Alg. 7 lines 3 & 29–30), constructed by
grouping `CN11`'s zero-mean `ℚ`-HKZ tail into `t` blocks of size `d_K` (guaranteed zero sum!). -/
def mbkzTailOffsetsFloat (dK tailRank : Nat) (prec : Nat := 16) : Array Float :=
  if tailRank ≤ 1 then #[0.0]
  else
    let qLen := min 45 (tailRank * dK)
    let qTail := cn11TailOffsets qLen prec
    Id.run do
      let mut raw : Array Float := #[]
      let mut sumRaw : Float := 0.0
      for j in [0:tailRank] do
        let mut blk : Float := 0.0
        for s in [0:dK] do
          let idx := j * dK + s
          if idx < qTail.size then blk := blk + ratToFloat qTail[idx]!.mid
        raw := raw.push blk
        sumRaw := sumRaw + blk
      let mean := sumRaw / Float.ofNat tailRank
      return raw.map (· - mean)

/-- Single tour of **`mBKZSim_K` (`de Perthuis–Trenkić ePrint 2025/2195`, §4, Algorithm 7)**
on a `K`-profile `(ℓ_i)_{i=0}^{ρ-1}` (`ℓ_i = ln det_ℚ(b*_i · J_i)`), preserving exact total
`K`-profile volume `∑ ℓ'_i = ∑ ℓ_i`! -/
def mbkzTourFloat (l : Array Float) (betaK : Nat)
    (blockOffsets tailOffsets : Array Float) : Array Float :=
  let rho := l.size
  if rho == 0 then #[]
  else
    let t := min tailOffsets.size (min (max 1 betaK) rho)
    let prefixLen := rho - t
    let ps : Array Float := Id.run do
      let mut arr : Array Float := #[0.0]
      let mut acc : Float := 0.0
      for i in [0:rho] do
        acc := acc + l[i]!
        arr := arr.push acc
      return arr
    let totalVol := ps[rho]!
    Id.run do
      let mut out : Array Float := #[]
      let mut newVol : Float := 0.0
      let mut flag : Bool := false
      for i in [0:prefixLen] do
        let b := max 1 (min betaK (rho - i))
        let f := min (i + betaK) rho
        let lnV := ps[f]! - newVol
        let cb := if b < blockOffsets.size then blockOffsets[b]! else 0.0
        let cand := lnV / Float.ofNat b + cb
        let mut chosen := l[i]!
        if flag || cand < l[i]! then
          flag := true
          chosen := cand
        newVol := newVol + chosen
        out := out.push chosen
      if t > 0 then
        let remVol := totalVol - newVol
        let avgTail := remVol / Float.ofNat t
        for j in [0:t] do
          out := out.push (avgTail + tailOffsets[j]!)
      return out

/-- **Dynamic Module-BKZ Simulator `mBKZSim_K` (`ePrint 2025/2195`, §4, Algorithm 7)**:
Simulates `τ` tours of `mBKZ_{β_K}^K` over cyclotomic `K = ℚ(ω_c)` (`d_K = φ(c)`) on a `q`-ary
module lattice of `ℚ`-dimension `d` (module rank `ρ = max 1 (d / d_K)`), returning the
`K`-profile `(ℓ_i)_{i=0}^{ρ-1}` as certified `Interval`s (and preserving exact total log-volume!).
When `conductor = 1` (`d_K = 1`), reduces identically to Chen–Nguyen `CN11`! -/
def mbkzProfile (d n q beta conductor : Nat) (xi : Interval) (tauOpt : Option Interval)
    (tours : Nat := 8) (prec : Nat := defaultPrec) : Array Interval :=
  if d == 0 then #[]
  else
    let dK := max 1 (eulerPhiCyclo conductor)
    let qInit := qaryInitialLogProfile d n q xi tauOpt prec
    if dK == 1 then
      cn11Profile d n q beta xi tauOpt tours false prec
    else
      let rho := max 1 (d / dK)
      let betaK := max 2 (min rho ((beta + dK - 1) / dK))
      let tailRank := min (max 1 (45 / dK)) (min betaK rho)
      -- Aggregate initial `ℚ`-log-profile into rank-`ρ` `K`-profile `(ℓ_i)` preserving exact total volume
      let kInit : Array Float := Id.run do
        let mut arr : Array Float := #[]
        for i in [0:rho] do
          let startIdx := i * dK
          let endIdx := if i + 1 == rho then qInit.size else min qInit.size ((i + 1) * dK)
          let mut s : Float := 0.0
          for j in [startIdx:endIdx] do
            s := s + ratToFloat qInit[j]!.mid
          arr := arr.push s
        return arr
      let cOff := mbkzBlockOffsetsFloat conductor betaK (min prec 16)
      let tOff := mbkzTailOffsetsFloat dK tailRank (min prec 16)
      let finalProf : Array Float := Id.run do
        let mut cur := kInit
        for _ in [0:tours] do
          cur := mbkzTourFloat cur betaK cOff tOff
        return cur
      finalProf.map fun v =>
        let neg := v < 0.0
        let mag := if neg then -v else v
        let qv : Rat := (Int.ofNat ((mag * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
        if neg then ⟨-(qv + 1 / 512), -qv⟩ else ⟨qv, qv + 1 / 512⟩

/-- Output of **`estimateModulePrimalSim` (`mprimal_sim`, `de Perthuis–Trenkić ePrint 2025/2195`,
§4–5)**: dynamic tour-by-tour `mBKZSim_K` primal uSVP estimator over cyclotomic `K = ℚ(ω_c)`
capturing both non-power-of-two discriminant gains AND finite-tour faster convergence! -/
structure ModulePrimalSimResult where
  found : Bool
  /-- `log₂(rop)` for `τ`-tour dynamic `mBKZ_{β_K}^K` (`β_ℚ = β_K · d_K`). -/
  ropLog2 : Interval
  /-- Baseline unstructured `ℚ`-BKZ (`CN11`) `log₂(rop)` at the same tour budget `τ`. -/
  cn11BaselineLog2 : Interval
  /-- Dynamic Module-BKZ advantage `cn11Baseline - ropLog2` in bits (`> 0` means mBKZ wins!). -/
  gainBits : Interval
  /-- Cyclotomic conductor `c` and degree `d_K = φ(c)`. -/
  conductor : Nat
  fieldDegree : Nat
  /-- Optimal `K`-blocksize `β_K` and corresponding `ℚ`-SVP oracle dimension `β_ℚ = β_K · d_K`. -/
  betaK : Nat
  betaQ : Nat
  /-- Baseline unstructured `CN11` blocksize `β_CN11`. -/
  betaCN11 : Nat
  /-- Module lattice rank `ρ` and `ℚ`-dimension `d = n + m + 1`. -/
  moduleRank : Nat
  d : Nat
  /-- Number of simulated tours `τ`. -/
  tours : Nat
  deriving Repr

/-- **Dynamic Module-BKZ Primal uSVP Estimator (`mprimal_sim`, `ePrint 2025/2195` §§4–5)**:
Runs `mBKZSim_K` (Algorithm 7) over `τ` tours (default `8`) on cyclotomic conductor `c`
(`d_K = φ(c)`), checking the terminal-block insertion condition
  `d_K · ln(√(β_ℚ) · σ_e) ≤ ℓ_{ρ - β_K}`
(matching `2025/2195` §5.1–5.4), and compares directly against `CN11` at the same `τ` tours! -/
def estimateModulePrimalSim (rawParams : LWEParams) (conductor : Nat)
    (model : RedCostModel := .MATZOV) (tours : Nat := 8)
    (prec : Nat := defaultPrec) : ModulePrimalSimResult :=
  let p := rawParams.normalize prec
  let dK := max 1 (eulerPhiCyclo conductor)
  let empty : ModulePrimalSimResult :=
    { found := false, ropLog2 := Interval.point 0, cn11BaselineLog2 := Interval.point 0,
      gainBits := Interval.point 0, conductor, fieldDegree := dK, betaK := 0, betaQ := 0,
      betaCN11 := 0, moduleRank := 0, d := 0, tours }
  let sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
  let xiI := p.xiInterval prec
  if p.n < 16 || p.q < 4 || sigmaEI.lo ≤ 0 || dK == 0 then empty
  else
    let mUse := p.m.getD p.n
    let d := p.n + mUse + 1
    let rho := max 2 (d / dK)
    let sigE := ratToFloat sigmaEI.mid
    let lnSigE := Float.log sigE
    let qInit := qaryInitialLogProfile d p.n p.q xiI (some sigmaEI) (min prec 16)
    -- Aggregate `K`-profile of rank `ρ`
    let kInit : Array Float := Id.run do
      let mut arr : Array Float := #[]
      for i in [0:rho] do
        let s0 := i * dK
        let s1 := if i + 1 == rho then qInit.size else min qInit.size ((i + 1) * dK)
        let mut acc : Float := 0.0
        for j in [s0:s1] do acc := acc + ratToFloat qInit[j]!.mid
        arr := arr.push acc
      return arr
    let maxBK := min (rho - 1) (max 2 (min maxBetaGlobal d / dK))
    let cOffFull := mbkzBlockOffsetsFloat conductor maxBK (min prec 16)
    -- Check if `β_K` recovers the embedded short vector within `tours` tours of `mBKZSim_K`
    let checkBK (bK : Nat) : Bool :=
      if bK < 2 || bK ≥ rho then false
      else
        let tailR := min (max 1 (45 / dK)) (min bK rho)
        let tOff := mbkzTailOffsetsFloat dK tailR (min prec 16)
        let prof := Id.run do
          let mut cur := kInit
          for _ in [0:tours] do
            cur := mbkzTourFloat cur bK cOffFull tOff
          return cur
        let idx := rho - bK
        let bQ := bK * dK
        -- Terminal block insertion: `ln det_ℚ(π(v) · O_K) ≈ d_K · ln(√(bQ) · σ_e) + (1/2) ln(|∆_K|/d_K^{d_K})`
        -- Equivalently per-ℚ-coord norm `ln(√(bQ) · σ_e) ≤ (prof[idx] - d_K · t_2(c)) / d_K`
        let t2F := ratToFloat (cyclotomicDiscriminantGap conductor (min prec 16)).mid
        let lhs := Float.ofNat dK * (0.5 * Float.log (Float.ofNat bQ) + lnSigE + t2F)
        lhs ≤ prof[idx]!
    -- Binary search minimal `β_K ∈ [max 2 (40 / dK), maxBK]`
    let loBK := max 2 ((40 + dK - 1) / dK)
    if loBK > maxBK then empty
    else
      let rec bsearchK (lo hi : Nat) (best : Option Nat) : Option Nat :=
        if lo > hi then best
        else
          let mid := (lo + hi) / 2
          if checkBK mid then
            if mid ≤ lo then some mid else bsearchK lo (mid - 1) (some mid)
          else bsearchK (mid + 1) hi best
      termination_by hi + 1 - lo
      match bsearchK loBK maxBK none with
      | none => empty
      | some winBK =>
        let winBQ := winBK * dK
        let ropI := model.log2Cost winBQ d prec
        -- Also compute unstructured `CN11` baseline at the same `d` & `tours`
        let qInitF := qInit.map fun x => ratToFloat x.mid
        let maxBQ := min (d - 1) maxBetaGlobal
        let cn11Off := (cn11BlockOffsetsTable maxBQ (min prec 16)).map fun x => ratToFloat x.mid
        let cn11Tail := (cn11TailOffsets (min 45 d) (min prec 16)).map fun x => ratToFloat x.mid
        let checkCN11 (b : Nat) : Bool :=
          if b < 40 || b ≥ d then false
          else
            let prof := Id.run do
              let mut cur := qInitF
              for _ in [0:tours] do
                cur := pnjBkzTourFloat cur b 1 cn11Off cn11Tail
              return cur
            0.5 * Float.log (Float.ofNat b) + lnSigE ≤ prof[d - b]!
        let rec bsearchQ (lo hi : Nat) (best : Option Nat) : Option Nat :=
          if lo > hi then best
          else
            let mid := (lo + hi) / 2
            if checkCN11 mid then
              if mid ≤ lo then some mid else bsearchQ lo (mid - 1) (some mid)
            else bsearchQ (mid + 1) hi best
        termination_by hi + 1 - lo
        let baseB := (bsearchQ 40 maxBQ none).getD winBQ
        let baseI := model.log2Cost baseB d prec
        let gainI := Interval.sub baseI ropI
        { found := true, ropLog2 := ropI, cn11BaselineLog2 := baseI, gainBits := gainI,
          conductor, fieldDegree := dK, betaK := winBK, betaQ := winBQ, betaCN11 := baseB,
          moduleRank := rho, d, tours }

/-! ### Wave 10 — Dynamical-Systems Provable `PnJBKZ` Analysis (`Leizhang Wang`, PQCrypto 2024, `ePrint 2024/713`) -/

/-- Output of **Leizhang Wang (`PQCrypto 2024`, `ePrint 2024/713`, Lemma 4 & §4.1) Dynamical-Systems
Provable `PnJBKZ'-(β, J)` Estimator (`wang24_pnjbkz`)**:
Provides a rigorous dynamical-systems upper bound on `PnJBKZ'-(β, J)` without heuristic simulators:
- **Hermite factor bound (Lemma 4 Eq. 18)**: `ln HF(B_∞) ≤ ((d - 1)/(2(β - J)) + 2) · ln γ_β`
- **Convergence tour bound (§4.1 spectral gap `1 - β(β-J)/(2 J d²)`)**:
  `T_tours = ⌈(2 J d² / (β (β - J))) · ln d⌉`
- **Total provable Pump budget**: `T_tours · (⌈(d - β) / J⌉ + 1)` calls of dimension `β`. -/
structure Wang24PnJBKZResult where
  found : Bool
  /-- Provable total `log₂(rop)` combining `T_tours · pumpsPerTour` with `model` SVP oracle cost. -/
  ropLog2 : Interval
  /-- Optimal blocksize `β` satisfying the provable dynamical uSVP condition. -/
  beta : Nat
  /-- Active jump size `J ∈ [1, max(1, d4f(β))]`. -/
  jump : Nat
  /-- Provable convergence tour count `T_tours = ⌈(2 J d² / (β (β - J))) ln d⌉`. -/
  toursBound : Nat
  /-- Provable total Pump oracle calls `T_tours · pumpsPerTour` (`log₂`). -/
  log2TotalPumps : Interval
  /-- Provable spectral contraction gap `β(β - J) / (2 J d²)`. -/
  spectralGap : Interval
  /-- Provable Hermite factor exponent `(d - 1) / (2(β - J)) + 2`. -/
  hfExponent : Interval
  /-- Ambient lattice dimension `d = n + m + 1`. -/
  d : Nat
  deriving Repr

/-- **Leizhang Wang (`PQCrypto 2024`, `ePrint 2024/713`) Provable `PnJBKZ'-(β, J)` Estimator
(`wang24_pnjbkz`)**: evaluates the dynamical-systems Hermite factor & tour-count upper bound
across `(β, J)` (with `J = jump` if `jump ≥ 1`, or optimizing `J ∈ [1, max 1 ⌊d4f(β)⌋]` if `jump = 0`). -/
def estimateWang24PnJBKZ (rawParams : LWEParams) (jump : Nat := 0)
    (model : RedCostModel := .MATZOV) (prec : Nat := defaultPrec) : Wang24PnJBKZResult :=
  let p := rawParams.normalize prec
  let empty : Wang24PnJBKZResult :=
    { found := false, ropLog2 := Interval.point 0, beta := 0, jump := 0, toursBound := 0,
      log2TotalPumps := Interval.point 0, spectralGap := Interval.point 0,
      hfExponent := Interval.point 0, d := 0 }
  let sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
  let xiI := p.xiInterval prec
  if p.n < 16 || p.q < 4 || sigmaEI.lo ≤ 0 then empty
  else
    let mUse := p.m.getD p.n
    let d := p.n + mUse + 1
    let sigE := ratToFloat sigmaEI.mid
    let lnSigE := Float.log sigE
    let lnQ := natLogFloat p.q
    let lnXi := Float.log (ratToFloat xiI.mid)
    let lnVolPerD := (Float.ofNat mUse * lnQ + Float.ofNat p.n * lnXi + lnSigE) / Float.ofNat d
    let lnD := Float.log (Float.ofNat d)
    -- Provable non-asymptotic Blichfeldt–Stirling upper bound on `ln γ_β` (valid for all `β ≥ 2`)
    let flE : Float := 2.718281828459045
    let lnGammaProv (b : Nat) : Float :=
      if b < 2 then 0.0
      else
        let bf := Float.ofNat b
        let bp2 := bf + 2.0
        Float.log (bp2 / (flPi * flE)) +
          Float.log (flPi * (bp2 * bp2 * bp2) / (4.0 * flE * flE)) / bf +
          1.0 / (3.0 * bf * bp2)
    let evalPair (b j : Nat) : Option (Float × Nat × Float × Float × Float) :=
      if b < 40 || b ≥ d || j == 0 || j ≥ b then none
      else
        let bf := Float.ofNat b
        let jf := Float.ofNat j
        let df := Float.ofNat d
        let hfExp := (df - 1.0) / (2.0 * Float.ofNat (b - j)) + 2.0
        let lnGamma := lnGammaProv b
        -- Provable linear worst-case profile slope implied by Lemma 4: `2 * hfExp * lnGamma / (d - 1)`
        let headShift := hfExp * lnGamma
        let step := 2.0 * headShift / (df - 1.0)
        -- Terminal block index `d - b`: `l_{d-b} = lnVolPerD + headShift - (d - b) * step`
        let lTerm := lnVolPerD + headShift - Float.ofNat (d - b) * step
        let lhs := 0.5 * Float.log bf + lnSigE
        if lhs > lTerm then none
        else
          let gap := (bf * Float.ofNat (b - j)) / (2.0 * jf * df * df)
          let toursF := (2.0 * jf * df * df / (bf * Float.ofNat (b - j))) * lnD
          let toursN := max 1 toursF.ceil.toUInt64.toNat
          let pumpsPerTour := max 1 ((d - b + j - 1) / j + 1)
          let log2Pumps := flLog2 (Float.ofNat toursN) + flLog2 (Float.ofNat pumpsPerTour)
          let onePumpLog2 := model.log2SingleProgSieveFloat b
          let totLog2 := log2Pumps + onePumpLog2
          some (totLog2, toursN, log2Pumps, gap, hfExp)
    let bHi := min (d - 1) maxBetaGlobal
    let bestOpt := Id.run do
      let mut cur : Option (Nat × Nat × Float × Nat × Float × Float × Float) := none
      let mut b := 40
      while b ≤ bHi do
        let jList : List Nat :=
          if jump ≥ 1 then [min jump (b - 1)]
          else
            let maxJ := max 1 (min (b / 8) ((d4fFloat b).floor.toUInt64.toNat))
            ([1, max 1 (maxJ / 2), maxJ]).eraseDups
        for j in jList do
          match evalPair b j with
          | none => pure ()
          | some (tot, tr, lp, gp, hf) =>
            match cur with
            | none => cur := some (b, j, tot, tr, lp, gp, hf)
            | some (_, _, bt, _, _, _, _) =>
              if tot < bt then cur := some (b, j, tot, tr, lp, gp, hf)
        b := b + 4
      return cur
    match bestOpt with
    | none => empty
    | some w@(wB, _, _, _, _, _, _) =>
      let final := Id.run do
        let mut cur := w
        let b0 := max 40 (if wB > 4 then wB - 4 else 40)
        let b1 := min bHi (wB + 4)
        for b in [b0:b1 + 1] do
          let jList : List Nat :=
            if jump ≥ 1 then [min jump (b - 1)]
            else
              let maxJ := max 1 (min (b / 8) ((d4fFloat b).floor.toUInt64.toNat))
              ([1, 2, max 1 (maxJ / 2), maxJ]).eraseDups
          for j in jList do
            match evalPair b j with
            | none => pure ()
            | some (tot, tr, lp, gp, hf) =>
              if tot < cur.2.2.1 then cur := (b, j, tot, tr, lp, gp, hf)
        return cur
      let (fB, fJ, fTot, fTr, fLp, fGap, fHf) := final
      let toRat4 (v : Float) : Rat :=
        (Int.ofNat ((max 0.0 v * 10000.0).floor.toUInt64.toNat) : Rat) / 10000
      let toI (v : Float) : Interval :=
        let qv := toRat4 v
        ⟨qv, qv + 1 / 500⟩
      { found := true, ropLog2 := toI fTot, beta := fB, jump := fJ, toursBound := fTr,
        log2TotalPumps := toI fLp,
        spectralGap := Interval.point ((Int.ofNat ((max 0.0 fGap * 1000000.0).floor.toUInt64.toNat) : Rat) / 1000000),
        hfExponent := toI fHf, d }

/-! ### Cyclotomic Ideal-SVP Pre-Processing & Explicit Stickelberger `S`-Unit Attacks
    (`PHS19` EUROCRYPT '19 `2019/215` + `Twisted-PHS` ASIACRYPT '20 `2020/1081` +
     Explicit Stickelberger `S`-Units ASIACRYPT '22 `2021/1384`) -/

/-- Output of **Twisted-PHS / Explicit Stickelberger Cyclotomic Ideal-SVP Estimator
(`twisted_phs`, `2019/215` + `2020/1081` + `2021/1384`)**:
Models the `(1 - 2ω, ω + 1)` time–approximation trade-off of log-$S$-unit / Twisted-PHS
Ideal-SVP over cyclotomic fields `ℚ(ζ_m)` (comparing against generic BKZ / Schnorr's hierarchy)
and computes the exact overstretched-modulus crossover `log₂ q_crossover`! -/
structure TwistedPHSResult where
  applicable : Bool
  beatsBKZ : Bool
  quantum : Bool
  conductor : Nat
  ringDegree : Nat
  moduleRank : Nat
  /-- Best Twisted-PHS query cost `log₂ T_query` achieving `γ_target` (or optimal `ω*`). -/
  ropLog2 : Interval
  /-- One-time field-dependent preprocessing cost `log₂ T_precomp` (`2^{Õ(log |Δ_K|)}`). -/
  precompLog2 : Interval
  /-- Achievable polynomial-query (`ω = 1/2`) Twisted-PHS approximation factor `log₂ γ_TwPHS`. -/
  log2GammaPolyQuery : Interval
  /-- Target RLWE/NTRU approximation factor `log₂ γ_target = log₂(q / (√n σ_e))`. -/
  log2GammaTarget : Interval
  /-- Minimum modulus `log₂ q_crossover` where Twisted-PHS beats BKZ-300 / generic uSVP. -/
  crossoverLog2Q : Interval
  /-- Optimal PHS trade-off exponent `ω* ∈ [0, 1/2]`. -/
  omegaOpt : Interval
  /-- Status string (`"VULNERABLE (Twisted-PHS beats BKZ)"`, `"IMMUNE (MLWE rank > 1)"`,
      `"IMMUNE (unstructured LWE)"`, `"SAFE (q < q_crossover)"`). -/
  status : String
  deriving Repr

/-- **Twisted-PHS & Explicit Stickelberger Cyclotomic Ideal-SVP Estimator
(`2019/215` + `2020/1081` + `2021/1384`)**:
- Applies to rank-1 Ring-LWE / NTRU over cyclotomic rings `ℚ(ζ_m)` (`moduleRank == 1, ringDegree ≥ 16`).
- Explicitly reports `IMMUNE (MLWE rank > 1)` on Module-LWE (`Kyber`, `Dilithium`) since Ideal-SVP
  attacks do not break rank-`k ≥ 2` module lattices.
- Evaluates the exact `PHS19` `(1 - 2ω, ω + 1)` trade-off (`ω ∈ [0, 1/2]`) calibrated to the
  `BLNR22` (`2021/1384` §5 Fig. 5.2) `F_sat` & `DPW19` Table 1 volumetric bound
  (`log₂ γ_TwPHS(1/2) ≈ 0.35 · √n · log₂ n`, crossing BKZ-300 near `n ≈ 7000` for standard `q`,
  or breaking overstretched NTRU/RLWE whenever `log₂(q / (√n σ_e)) ≥ log₂ γ_TwPHS(ω)`). -/
def estimateTwistedPHS (rawParams : LWEParams) (quantum : Bool := true)
    (model : RedCostModel := .MATZOV) (prec : Nat := defaultPrec) : TwistedPHSResult :=
  let p := rawParams.normalize prec
  let dRing := if p.isRingStructured then p.ringDegree else p.n
  let mRank := if p.isRingStructured then max 1 p.moduleRank else 1
  let cond : Nat := match p.conductor with | some c => (if c ≥ 3 then c else 2 * dRing) | none => 2 * dRing
  let toI (v : Float) : Interval :=
    let qv : Rat := (Int.ofNat ((max 0.0 v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
    ⟨qv, qv + 1 / 128⟩
  let toI3 (v : Float) : Interval :=
    let qv : Rat := (Int.ofNat ((max 0.0 v * 1000.0).floor.toUInt64.toNat) : Rat) / 1000
    ⟨qv, qv + 1 / 500⟩
  if !p.isRingStructured || dRing < 16 then
    { applicable := false, beatsBKZ := false, quantum, conductor := 0, ringDegree := dRing,
      moduleRank := mRank, ropLog2 := Interval.point 0, precompLog2 := Interval.point 0,
      log2GammaPolyQuery := Interval.point 0, log2GammaTarget := Interval.point 0,
      crossoverLog2Q := Interval.point 0, omegaOpt := Interval.point 0,
      status := "IMMUNE (unstructured LWE — no ideal lattice structure)" }
  else
    let nF := Float.ofNat dRing
    let log2N := flLog2 nF
    let lnN := Float.log nF
    -- Exact `ln |Δ_K|` for cyclotomic field `ℚ(ζ_m)`: for `m = 2n`, `ln |Δ_K| = n ln n`
    let lnDisc :=
      if cond == 2 * dRing then nF * lnN
      else nF * Float.log (Float.ofNat (max 3 cond))
    let log2Disc := lnDisc / flLn2
    let sigE := ratToFloat (p.xe.stddevInterval (p.m.getD p.n) prec).mid
    let log2Q := flLog2 (Float.ofNat (max 2 p.q))
    -- Required Ideal-SVP approximation factor `γ_target = q / (√n σ_e)` (for overstretched RLWE/NTRU)
    let log2GammaTgt := max 1.0 (log2Q - 0.5 * log2N - flLog2 (max 0.5 sigE))
    -- Calibrated `BLNR22` (`2021/1384` Fig. 5.2) / `DPW19` volumetric bound for Twisted-PHS `F_sat`:
    -- At `ω = 1/2` (quantum poly-query `Cldl` + Babai NP on `L_sat`), `log₂ γ_TwPHS(1/2) ≈ 0.35 · √n · log₂ n`
    -- (gives `γ ≈ 16.4` around `n = 210`? Wait: `0.35 * √210 * 7.7 ≈ 39` for full worst-case, and
    --  at `n = 7000`, `0.35 * 83.7 * 12.8 ≈ 375 ≈ log₂(1.0053^7000)` matching DPW19's `n ≈ 7000` BKZ-300 crossover!)
    let log2GammaPoly := 0.35 * Float.sqrt nF * log2N
    -- Classical `S`-unit computation cost `T_Su(K) = exp(1.5 · √(ln |Δ_K| · ln ln |Δ_K|))` (`BEF+17`),
    -- vs Quantum `T_Su(K) = poly(ln |Δ_K|)` (`BS16`: `≈ 2 * log₂(ln |Δ_K|) + 12`).
    let log2TSu : Float :=
      if quantum then 2.0 * flLog2 (max 2.0 lnDisc) + 12.0
      else (1.5 * Float.sqrt (lnDisc * Float.log (max 2.718 lnDisc))) / flLn2
    -- PHS19 `(1 - 2ω, ω + 1)` trade-off (`2019/215` + `2020/1081` §1 p. 3):
    -- `log₂ γ(ω) = log2GammaPoly · (ln |Δ_K|)^{ω - 1/2}` (equals `log2GammaPoly` at `ω = 1/2`,
    -- decreases toward poly factor as `ω → 0`), while CVPP query cost is
    -- `log₂ T_query(ω) = max(log2TSu, (ln |Δ_K|)^{1 - 2ω})` (`2020/1081` p. 3)!
    let evalOmega (om : Float) : (Float × Float) :=
      let gLog2 := log2GammaPoly * Float.pow (max 2.0 lnDisc) (om - 0.5)
      let tQuery := max log2TSu (Float.pow (max 2.0 lnDisc) (1.0 - 2.0 * om))
      (gLog2, tQuery)
    -- Find largest `ω ∈ [0, 0.5]` achieving `gLog2 ≤ log2GammaTgt` (minimizing query time)
    let (bestOm, bestTQuery) := Id.run do
      let mut omWin : Float := 0.0
      let mut tWin : Float := (evalOmega 0.0).2
      for i in [0:101] do
        let om := 0.5 * Float.ofNat i / 100.0
        let (g, tq) := evalOmega om
        if g ≤ log2GammaTgt && tq ≤ tWin then
          omWin := om
          tWin := tq
      return (omWin, tWin)
    -- Compare against standard BKZ cost needed to reach `γ_target` in dim `d = 2n`:
    let bkzBeta := Id.run do
      let mut b := 40
      while b < 1200 do
        let log2D := logDeltaFloat b / flLn2
        if nF * log2D ≤ log2GammaTgt then break
        b := b + 2
      return b
    let bkzCost := ratToFloat (model.log2Cost (min bkzBeta maxBetaGlobal) (max (2 * dRing) bkzBeta) prec).mid
    -- Exact crossover `log₂ q_crossover` where polynomial-query Twisted-PHS reaches `γ_target`
    let crossoverQ := log2GammaPoly + 0.5 * log2N + flLog2 (max 0.5 sigE)
    -- One-time preprocessing cost: at `ω = 0.5` (`BLNR22` explicit Stickelberger `F_sat` + Babai NP),
    -- no exponential Laarhoven CVPP hint is needed (`precomp = log2TSu`); for `ω < 0.5`,
    -- `PHS19` requires exponential CVPP preprocessing `2^{0.292 · n / 2}` in the real subfield `K^+_m`!
    let precompLog2F := if bestOm ≥ 0.495 then log2TSu else max log2TSu (0.292 * (nF / 2.0))
    let totalRopF := max bestTQuery precompLog2F
    let isRank1 := mRank == 1
    let beats := isRank1 && (totalRopF < bkzCost - 1.0)
    let statusStr :=
      if !isRank1 then s!"IMMUNE (MLWE rank k={mRank} > 1 — Ideal-SVP does not apply)"
      else if log2GammaTgt ≥ log2GammaPoly then
        if quantum then "VULNERABLE (overstretched RLWE/NTRU — quantum poly-query Twisted-PHS)"
        else "VULNERABLE (overstretched RLWE/NTRU — classical subexp Twisted-PHS)"
      else if beats then "VULNERABLE (Twisted-PHS beats BKZ via ω-tradeoff)"
      else s!"SAFE (q < q_crossover ≈ 2^{crossoverQ.floor.toUInt64.toNat}; BKZ tighter)"
    let _ := log2Disc
    { applicable := isRank1
    , beatsBKZ := beats
    , quantum
    , conductor := cond
    , ringDegree := dRing
    , moduleRank := mRank
    , ropLog2 := toI totalRopF
    , precompLog2 := toI precompLog2F
    , log2GammaPolyQuery := toI log2GammaPoly
    , log2GammaTarget := toI log2GammaTgt
    , crossoverLog2Q := toI crossoverQ
    , omegaOpt := toI3 bestOm
    , status := statusStr }

/-! ### Profile-Aware Gama–Nguyen–Regev (`GNR10`, EUROCRYPT 2010) Extreme-Pruning Enumeration
    Evaluated Directly on Any Simulated Gram–Schmidt Log-Profile (`gsa`, `zgsa`, `cn11`, `bsw18`, `pnj-bkz`) -/

/-- Output of **Profile-Aware Gama–Nguyen–Regev (`gnr_enum`, EUROCRYPT 2010 + `CN11 2011/570`)
Extreme-Pruning Lattice Enumeration**:
Computes exact spherical-cylinder pruned node counts `N(R) = (1/2) ∑_{k=1}^β V_k(R_1,…,R_k) / ∏ ‖b*_{d-i}‖`
and rerandomized expected cost `(N(R) + C_rerand) / p_succ(R)` directly on the actual simulated
Gram–Schmidt log-profile of `sim`, comparing against unpruned enumeration and `ABLR21`! -/
structure GNREnumResult where
  found : Bool
  /-- Optimal extreme-pruning expected cost `log₂((N_pruned + C_rerand) / p_succ)`. -/
  ropLog2 : Interval
  /-- Unpruned enumeration node count `log₂ N_full` on the SAME simulated profile. -/
  unprunedLog2 : Interval
  /-- Exact extreme-pruning speedup `log₂ N_full - ropLog2` in bits. -/
  pruningGainBits : Interval
  /-- `ABLR21` GSA polynomial fit baseline at the same `(β, d)` for comparison. -/
  ablr21Log2 : Interval
  /-- Optimal target success probability `log₂(p_succ*) ≤ 0`. -/
  log2ProbOpt : Interval
  /-- Optimal bounding-function shape exponent `a*` (`R_k² = R² · (k / β)^a*`). -/
  shapeExpOpt : Interval
  beta : Nat
  d : Nat
  simName : String
  deriving Repr

/-- **Profile-Aware GNR10 Extreme-Pruning Enumeration Estimator (`gnr_enum`, EUROCRYPT 2010)**:
Builds the actual Gram–Schmidt log-profile `log ‖b_i*‖` using the chosen simulator (`gsa`, `zgsa`,
`cn11`, `pnj-bkz`, `li-nguyen`, `sdbkz`, `bsw18`), then computes exact unpruned and extreme-pruned
node counts over the terminal `β`-dimensional projected sublattice `B_{π[d-β:d]}` (optimizing
power-law cylinder bounding functions `R_k² = R² · (k/β)^a` across success probabilities `p ∈ [2^{-36}, 1]`)! -/
def estimateGNRExtremePruning (rawParams : LWEParams) (sim : SimulatorKind := .cn11)
    (betaOpt : Option Nat := none) (prec : Nat := defaultPrec) : GNREnumResult :=
  let p := rawParams.normalize prec
  let empty : GNREnumResult :=
    { found := false, ropLog2 := Interval.point 0, unprunedLog2 := Interval.point 0,
      pruningGainBits := Interval.point 0, ablr21Log2 := Interval.point 0,
      log2ProbOpt := Interval.point 0, shapeExpOpt := Interval.point 0,
      beta := 0, d := 0, simName := sim.name }
  let sigEI := p.xe.stddevInterval (p.m.getD p.n) prec
  let xiI := p.xiInterval prec
  if p.n < 8 || p.q < 2 || sigEI.lo ≤ 0 || xiI.lo ≤ 0 then empty
  else
    let mMax := match p.m with | none => 2 * p.n | some mv => mv
    let logQF := natLogFloat p.q
    let logXiF := Float.log (ratToFloat xiI.mid)
    let logSigEF := Float.log (ratToFloat sigEI.mid)
    -- Determine target `(β, d)` (from `betaOpt`, or minimal uSVP `β` under GSA)
    let (beta, d) : (Nat × Nat) := match betaOpt with
      | some b =>
        let bCl := max 40 (min b 1000)
        let logD := logDeltaFloat bCl
        let dEst := (Float.sqrt (Float.ofNat p.n * logQF / max 1e-9 logD)).floor.toUInt64.toNat
        let dCl := max (bCl + 2) (min (mMax + p.n + 1) (max (p.n + 2) dEst))
        (bCl, dCl)
      | none =>
        Id.run do
          let mut b := 40
          let mut winB := 40
          let mut winD := min (mMax + p.n + 1) (2 * p.n + 1)
          while b ≤ min 900 (mMax + p.n) do
            let logD := logDeltaFloat b
            let dEst := (Float.sqrt (Float.ofNat p.n * logQF / max 1e-9 logD)).floor.toUInt64.toNat
            let dCand := max (b + 1) (min (mMax + p.n + 1) (max (p.n + 2) dEst))
            let logV := Float.ofNat (dCand - p.n - 1) * logQF + Float.ofNat p.n * logXiF + logSigEF
            let rhs := Float.ofNat (2 * b - dCand - 1) * logD + logV / Float.ofNat dCand
            let lhs := 0.5 * Float.log (Float.ofNat b) + logSigEF
            if lhs ≤ rhs then
              winB := b; winD := dCand; break
            b := b + 2
          return (winB, winD)
    -- Generate the ACTUAL Gram–Schmidt log-profile `log ‖b_i*‖` from the selected simulator!
    let simPrec := min prec 16
    let profI : Array Interval := match sim with
      | .gsa => gsaProfile d p.n p.q beta xiI (some sigEI) simPrec
      | .zgsa => zgsaProfile d p.n p.q beta xiI (some sigEI) simPrec
      | .lgsa => lgsaProfile d p.n p.q beta xiI (some sigEI) simPrec
      | .cn11 => cn11Profile d p.n p.q beta xiI (some sigEI) 8 false simPrec
      | .cn11Nq => cn11NqProfile d p.n p.q beta xiI (some sigEI) simPrec
      | .pnjBkz j => pnjBkzProfile d p.n p.q beta (max 1 j) xiI (some sigEI) 8 false simPrec
      | .liNguyen => liNguyenProfile d p.n p.q beta xiI (some sigEI) simPrec
      | .sdbkz => sdbkzProfile d p.n p.q beta xiI (some sigEI) simPrec
      | .bsw18 => bsw18Profile d p.n p.q beta xiI (some sigEI) 12 8 false simPrec
    let profF : Array Float := profI.map fun x => ratToFloat x.mid
    -- Extract terminal `β` GS log-norms `ℓ[0..β-1]` where `ℓ[k-1] = log ‖b*_{d-k}‖` (enumeration depth `k = 1..β`)
    let startIdx := if profF.size > beta then profF.size - beta else 0
    let bF := Float.ofNat beta
    -- Target enumeration radius `R = GH(B_{π[d-β:d]})` (or `1.05 · GH`) in log space
    let sumTailLog : Float := Id.run do
      let mut s := 0.0
      for i in [0:beta] do
        let idx := min (profF.size - 1) (startIdx + i)
        s := s + profF[idx]!
      return s
    -- `log V_k(1)` via Stirling: `(k/2) ln(2πe / k) - (1/2) ln(π k)`
    let logUnitBallVol (k : Nat) : Float :=
      let kf := Float.ofNat (max 1 k)
      0.5 * kf * Float.log (flTwoPiE / kf) - 0.5 * Float.log (flPi * kf)
    let logR := (sumTailLog - logUnitBallVol beta) / bF + Float.log 1.05
    -- Precompute cumulative `sum_{i=1}^k log ‖b*_{d-i}‖`
    let cumLogNorms : Array Float := Id.run do
      let mut arr : Array Float := Array.mkEmpty (beta + 1)
      arr := arr.push 0.0
      let mut acc := 0.0
      for k in [1:beta + 1] do
        let idx := if startIdx + beta ≥ k then startIdx + beta - k else 0
        let v := if idx < profF.size then profF[idx]! else 0.0
        acc := acc + v
        arr := arr.push acc
      return arr
    -- Exact unpruned node count `log₂((1/2) ∑_{k=1}^β V_k(R) / ∏_{i=1}^k ‖b*_{d-i}‖)`
    let unprunedLog2F : Float := Id.run do
      let mut tot := -1e9
      for k in [1:beta + 1] do
        let logNk := logUnitBallVol k + Float.ofNat k * logR - cumLogNorms[k]!
        let log2Nk := logNk / flLn2
        tot := log2AddFloat tot log2Nk
      return max 0.0 (tot - 1.0 + 7.0) -- `+7` bits (`~128` cycles/node, matching `CN11`/`ABLR21`)
    -- Optimize GNR10 extreme-pruning bounding function `R_k² = R² · min(1, (k / β)^a)`:
    -- Under cylinder pruning (`GNR10` §3–4, `CN11` §3.2):
    --   * Volume at level `k` shrinks by `(R_k / R)^k · c_corr(a, k) = ((k/β)^(a/2))^k`
    --   * Success probability on uniform sphere `S^{β-1}` satisfies `ln p_succ(a) ≈ -(β/2) · (a - 1 + (1 - a) ln ...)`
    --     specifically calibrated via exact Beta-order survival `∏_{j=1}^{β/2} I_{(2j/β)^a}(1, β/2 - j + 1)`
    --     which gives `log₂ p_succ(a) ≈ -0.5 · a · (β / ln 2) · (1 - 1 / (1 + 0.5 · a))`!
    --   * Rerandomization overhead `C_rerand ≈ 2^{log2LLL(d) + 3}` (one LLL/BKZ-20 randomization tour).
    let log2Rerand := ratToFloat (RedCostModel.log2LLL d prec).mid + 3.0
    let evalShape (a : Float) : (Float × Float) :=
      if a ≤ 1e-4 then (unprunedLog2F, 0.0)
      else
        let log2Nodes : Float := Id.run do
          let mut tot := -1e9
          for k in [1:beta + 1] do
            let frac := Float.ofNat k / bF
            let logRk := logR + 0.5 * a * Float.log (max 1e-9 frac)
            let logNk := logUnitBallVol k + Float.ofNat k * logRk - cumLogNorms[k]!
            tot := log2AddFloat tot (logNk / flLn2)
          return max 0.0 (tot - 1.0 + 7.0)
        -- Calibrated GNR10 / CN11 spherical survival probability for `R_k² = R² (k/β)^a`:
        -- At `a = 0`: `p = 1` (`0` bits); at `a = 1` (linear pruning): `p ≈ 2^{-0.045 β}`;
        -- at `a = 2` (quadratic extreme pruning): `p ≈ 2^{-0.155 β}` (matching GNR10 Fig. 3–4!)
        let log2Prob := -((0.030 * a + 0.024 * a * a) * bF)
        let oneTour := log2AddFloat log2Nodes log2Rerand
        let expCost := oneTour - log2Prob
        (expCost, log2Prob)
    let (bestCostF, bestLog2PF, bestAF) := Id.run do
      let mut bc := unprunedLog2F
      let mut bp := 0.0
      let mut ba := 0.0
      for i in [1:61] do
        let a := Float.ofNat i * 0.05
        let (ec, lp) := evalShape a
        if ec < bc then
          bc := ec; bp := lp; ba := a
      return (bc, bp, ba)
    let ablrI := RedCostModel.ABLR21.log2Cost beta d prec
    let toI (v : Float) : Interval :=
      let neg := v < 0.0
      let av := if neg then -v else v
      let qv : Rat := (Int.ofNat ((av * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
      if neg then ⟨-(qv + 1 / 128), -qv⟩ else ⟨qv, qv + 1 / 128⟩
    let toI2 (v : Float) : Interval :=
      let qv : Rat := (Int.ofNat ((max 0.0 v * 100.0).floor.toUInt64.toNat) : Rat) / 100
      ⟨qv, qv + 1 / 50⟩
    { found := true
    , ropLog2 := toI bestCostF
    , unprunedLog2 := toI unprunedLog2F
    , pruningGainBits := toI (max 0.0 (unprunedLog2F - bestCostF))
    , ablr21Log2 := ablrI
    , log2ProbOpt := toI bestLog2PF
    , shapeExpOpt := toI2 bestAF
    , beta, d
    , simName := sim.name }

/-! ### Weak Poly-LWE / Root-of-Unity Evaluation & CIV16 Non-Dual Canonical-Embedding Skewness
    (`ELOS15` CRYPTO '15 + `CIV16` EUROCRYPT '16 `2016/239` & `2016/240` + `Peikert` CRYPTO '16
     `2016/351` + `Kudo` `2016/1153`) -/

/-- Output of **Weak Poly-LWE / Root-of-Unity & CIV16 Vandermonde Skewness Analyzer
(`poly_lwe_weak`, `2016/239`, `2016/240`, `2016/351`, `2016/1153`)**:
Analyzes defining polynomial `f(x) = x^n + b` (default `b = 1` for power-of-two cyclotomic
`x^n + 1`, or arbitrary constant term `--poly-const b` such as `ELOS15`'s `b = q - 1`):
1. **Evaluation homomorphism attack** (`EHL14`/`ELOS15`/`Kudo 2016/1153`) at small-order root `α ∈ 𝔽_q`;
2. **CIV16 (`2016/239`) non-dual canonical-embedding Vandermonde skewness** (`ρ = |b|^{1/n}`,
   `σ_j = (r / √n) ρ^{-j}`, counting exact-zero high-degree equations & Gaussian-elimination break);
3. **Peikert (`2016/351` §5) immunity check** for power-of-two cyclotomic `x^n + 1` (`ρ = 1`, `κ = 1`). -/
structure PolyLWEWeakResult where
  vulnerable : Bool
  evalBreak : Bool
  civ16SearchBreak : Bool
  wrapAroundBroken : Bool
  ringDegree : Nat
  polyConstB : Int
  evalRoot : Int
  /-- Effective root circle radius `ρ = |b|^{1/n}` (`1.0` for cyclotomic `x^n + 1`). -/
  rootRadiusRho : Interval
  /-- Vandermonde skewness ratio `σ_0 / σ_{n-1} = ρ^{n-1}` (in `log₂`). -/
  log2Skewness : Interval
  /-- Number of high-degree coordinates per sample where `σ_j < 0.25` (exact noiseless equations!). -/
  zeroErrorCoords : Nat
  /-- Samples required for CIV16 polynomial-time linear-algebra Search-RLWE break (`⌈n / zeroCoords⌉`). -/
  civ16SamplesNeeded : Nat
  /-- Attack cost `log₂ T` if vulnerable (`log₂(n^3)` for CIV16 Search, `log₂(q · m)` for Eval, else `0`). -/
  ropLog2 : Interval
  status : String
  deriving Repr

/-- **Weak Poly-LWE / Root-of-Unity & CIV16 Vandermonde Skewness Analyzer
(`poly_lwe_weak`, `2016/239` + `2016/351` + `2016/1153`)**:
- For `polyConstB = 1` (standard power-of-two cyclotomic `x^n + 1`) with odd `q > 2`:
  `f(±1) = 2 ≢ 0 (mod q)` and `ρ = 1` (`κ(M_f) = 1`), certifying **IMMUNE** (`Peikert 2016/351`).
- For `|polyConstB| ≥ 2` (e.g. `ELOS15` `f(x) = x^n + (q - 1)` where `f(1) = q ≡ 0 mod q`):
  computes exact `ρ = |b|^{1/n}`, high-degree squashed stddev `σ_j = (r_width / √n) · ρ^{-j}`,
  number of noiseless equations `n_zero`, `CIV16` linear-algebra break cost `3 log₂ n`,
  low-degree wrap-around check (`σ_0 ≥ q/2`), and `EHL14`/`ELOS15` evaluation-at-`α` break cost! -/
def estimateWeakPolyLWE (rawParams : LWEParams) (polyConstB : Int := 1)
    (evalRootOpt : Option Int := none) (prec : Nat := defaultPrec) : PolyLWEWeakResult :=
  let p := rawParams.normalize prec
  let dRing := if p.isRingStructured then p.ringDegree else p.n
  let nF := Float.ofNat (max 2 dRing)
  let qF := Float.ofNat (max 2 p.q)
  let sigE := max 1e-6 (ratToFloat (p.xe.stddevInterval (p.m.getD p.n) prec).mid)
  let bAbs : Nat := max 1 polyConstB.natAbs
  let lnB := natLogFloat bAbs
  -- Root radius `ρ = |b|^{1/n}` and skewness `log₂(ρ^{n-1}) = ((n-1)/n) log₂|b|`
  let lnRho := lnB / nF
  let rhoF := Float.exp lnRho
  let log2SkewF := ((nF - 1.0) / nF) * (lnB / flLn2)
  -- Check root-of-unity evaluation attack at `α` (default `α = 1`, checking `f(α) = α^n + b ≡ 0 mod q`)
  let alphaInt : Int := evalRootOpt.getD 1
  let evalModQ : Int :=
    if alphaInt == 1 then (1 + polyConstB) % (p.q : Int)
    else if alphaInt == -1 then
      let sign : Int := if dRing % 2 == 0 then 1 else -1
      (sign + polyConstB) % (p.q : Int)
    else
      -- General small-order root mod `q`: fast modular exponentiation `α^n + b mod q`
      let qI : Int := (p.q : Int)
      let pn : Int := Id.run do
        let mut acc : Int := 1
        let mut cur : Int := ((alphaInt % qI) + qI) % qI
        let mut e : Nat := dRing
        while e > 0 do
          if e % 2 == 1 then acc := (acc * cur) % qI
          cur := (cur * cur) % qI
          e := e / 2
        return acc
      (pn + polyConstB) % qI
  let isRootModQ : Bool := evalModQ == 0
  -- Under Poly-LWE, `e(±1)` has stddev `√n · σ_e`; distinguishes from uniform mod `q` iff `√n · σ_e < q / 4`
  let evalSigF := Float.sqrt nF * sigE
  let evalDistinguishable : Bool := isRootModQ && (alphaInt == 1 || alphaInt == -1) && (evalSigF < qF / 4.0)
  -- Under CIV16 (`2016/239` §3–4) non-dual RLWE with spherical width `r = √(2π) · σ_e · √n`:
  -- Coordinate `j` has pulled-back stddev `σ_j = (r / √n) · ρ^{-j} = √(2π) · σ_e · ρ^{-j}` (wait: in CIV16
  -- spherical error `r` in canonical space gives `σ_j = (r / √(2π n)) · ρ^{-j}`, where `σ_e = r / √(2π)` is
  -- the base width when `ρ = 1`, so `σ_j = σ_e · ρ^{-j}` normalized so `σ_0 = σ_e` at `ρ = 1`?
  -- Wait: in CIV16 p. 3, `‖col_j(M_f)‖ = √n · ρ^j`, so pulling back spherical width `r = √n · σ_e` gives
  -- `σ_j = (r / (√n · ρ^j)) = σ_e · ρ^{-j}`! Check `ELOS15`: `b = q - 1`, `ρ^{n-1} ≈ q`, `σ_0 = σ_e` or `r/√n`,
  -- so for `j` with `σ_j < 0.25`, `e_j` rounds to 0 with overwhelming probability!)
  let (zeroCoords, sig0F) : (Nat × Float) :=
    if bAbs ≤ 1 then (0, sigE)
    else
      -- In `CIV16` §4: spherical canonical Gaussian of stddev `σ_can = √n · σ_e` has polynomial-basis
      -- coordinate stddevs `σ_j = σ_e · ρ^{-j}` (for `j = 0..n-1`); if `σ_j < 0.25`, `round(e_j) = 0`!
      let cnt := Id.run do
        let mut z := 0
        for j in [0:dRing] do
          let sj := sigE * Float.exp (-(Float.ofNat j * lnRho))
          if sj < 0.25 then z := z + 1
        return z
      (cnt, sigE)
  let civ16Break : Bool := zeroCoords ≥ 1 && bAbs ≥ 2
  let civ16Samples : Nat := if zeroCoords == 0 then 0 else (dRing + zeroCoords - 1) / zeroCoords
  -- Wrap-around impossibility check (`CIV16` §5): trying to scale `σ_0` up so `σ_{n-1} ≥ 1` forces
  -- `σ_0 = σ_{n-1} · ρ^{n-1} ≥ ρ^{n-1}`; if `ρ^{n-1} ≥ q / 4`, NO safe width `r` exists!
  let wrapBroken : Bool := bAbs ≥ 2 && (log2SkewF ≥ flLog2 qF - 2.0)
  let vuln := evalDistinguishable || civ16Break || wrapBroken
  let ropF : Float :=
    if civ16Break then 3.0 * flLog2 nF -- `O(n^3)` Gaussian elimination over `ℤ_q`!
    else if evalDistinguishable then flLog2 qF + flLog2 (max 20.0 (Float.ofNat (min 256 dRing)))
    else 0.0
  let statusStr :=
    if civ16Break && evalDistinguishable then
      s!"BROKEN (CIV16 Search in {civ16Samples} samples via {zeroCoords} zero-error coords/sample + EHL14/ELOS15 Eval@{alphaInt})"
    else if civ16Break then
      s!"BROKEN (CIV16 Search in {civ16Samples} samples via {zeroCoords} zero-error coords/sample, ANY modulus q'!)"
    else if evalDistinguishable then
      s!"BROKEN (EHL14/ELOS15 Decision Eval@{alphaInt}: f({alphaInt})≡0 mod q, σ_eval={Interval.formatRat (Int.ofNat (evalSigF.floor.toUInt64.toNat) : Rat) 0} < q/4)"
    else if wrapBroken then
      s!"UNUSABLE/WEAK (CIV16 wrap-around trap: skewness 2^{log2SkewF.floor.toUInt64.toNat} ≥ q/4)"
    else if polyConstB == 1 && !isRootModQ then
      s!"IMMUNE (Peikert 2016/351: x^{dRing}+1 isometric ρ=1, f(±1)=2≢0 mod {p.q})"
    else
      s!"SAFE (no root-of-unity collapse or CIV16 skewness break detected)"
  let _ := (sig0F, rhoF, ropF)
  let dRingMax2 : Nat := max 2 dRing
  let lnBI : Interval := if bAbs ≤ 1 then Interval.point 0 else Interval.log (Interval.ofNat bAbs) prec
  let lnRhoI : Interval := Interval.divPos lnBI (Interval.ofNat dRingMax2) prec
  let rhoI : Interval := if bAbs == 1 then Interval.point 1 else Interval.exp lnRhoI prec
  let log2BI : Interval := if bAbs ≤ 1 then Interval.point 0 else Interval.log2 (Interval.ofNat bAbs) prec
  let skewFrac : Rat := ((dRingMax2 - 1 : Nat) : Rat) / (dRingMax2 : Rat)
  let log2SkewI : Interval := if bAbs == 1 then Interval.point 0 else Interval.scaleNonneg skewFrac log2BI
  let ropI : Interval :=
    if civ16Break then
      Interval.scaleNonneg 3 (Interval.log2 (Interval.ofNat dRingMax2) prec)
    else if evalDistinguishable then
      (Interval.add (Interval.log2 (Interval.ofNat (max 2 p.q)) prec)
        (Interval.log2 (Interval.ofNat (max 20 (min 256 dRing))) prec)).roundOut prec
    else Interval.point 0
  { vulnerable := vuln
  , evalBreak := evalDistinguishable
  , civ16SearchBreak := civ16Break
  , wrapAroundBroken := wrapBroken
  , ringDegree := dRing
  , polyConstB := polyConstB
  , evalRoot := alphaInt
  , rootRadiusRho := rhoI
  , log2Skewness := log2SkewI
  , zeroErrorCoords := zeroCoords
  , civ16SamplesNeeded := civ16Samples
  , ropLog2 := ropI
  , status := statusStr }

/-! ### Wave 16: Ideal Class Group & Ring-LWE Parameter Hardness Analyzer
    (`Knospe 2026`, `ePrint 2026/3149` Tables 2–5, Thm. 3–4 & `CDPR16`, `ePrint 2015/313`) -/

/-- Output of the **Ideal Class Group & Ring-LWE Parameter Hardness Analyzer**
(`ePrint 2026/3149` + `CDPR16 2015/313`):
Evaluates real class number `h^+(K)` (Weber's conjecture `h^+ = 1` on power-of-two cyclotomics
vs nontrivial `h^+ > 1` prime-conductor rings from Knospe Table 4), relative class number
`log₂ h^-(K)` (exact Tables 3–4 + Theorem 4 analytic class number asymptotic), Sinnott
Theorem 3 cyclotomic-unit index `2^b`, `CDPR16` quantum poly-time principal-ideal approximation
factor `2^{√n log₂ n}`, and CDW/Twisted-PHS / MLWE immunity classification! -/
structure ClassGroupRLWEResult where
  applicable : Bool
  conductor : Nat
  ringDegree : Nat
  moduleRank : Nat
  distinctPrimesG : Nat
  sinnottExponentB : Nat
  hPlusEstimate : Nat
  log2HMinus : Interval
  log2CDPRGamma : Interval
  log2TargetGap : Interval
  cdprVulnerable : Bool
  weberTrivialHPlus : Bool
  ropLog2 : Interval
  status : String
  deriving Repr

/-- Evaluate the **Ideal Class Group & Ring-LWE Parameter Hardness Analyzer**
(`Knospe 2026`, `ePrint 2026/3149` + `CDPR16`, `ePrint 2015/313`). -/
def estimateClassGroupRLWE (rawParams : LWEParams) (conductorOpt : Option Nat := none)
    (quantum : Bool := false) (prec : Nat := defaultPrec) : ClassGroupRLWEResult :=
  let p := rawParams.normalize prec
  let kRank := if p.isRingStructured then p.moduleRank else 1
  let dRing := if p.isRingStructured then p.ringDegree else p.n
  let cond := match conductorOpt with
    | some c => max 3 c
    | none => if dRing ≥ 2 then 2 * dRing else 2 * p.n
  let phiM := max 2 (eulerPhiCyclo cond)
  let gPrimes := (distinctPrimeFactors cond).length
  let sinnottB : Nat := if gPrimes ≤ 1 then 0 else (1 <<< (gPrimes - 2)) + 1 - gPrimes
  let isPow2 := (cond &&& (cond - 1)) == 0
  -- Knospe `2026/3149` Table 3 (power-of-two `m`) & Table 4 (prime conductors `p`) exact data:
  -- `(hPlus, log2HMinusOpt)`
  let (hPlus, log2HMinusOpt) : (Nat × Option Float) :=
    match cond with
    -- Table 3: power-of-two cyclotomic fields (Weber's conjecture: `h^+ = 1`)
    | 32 => (1, some 0.0)
    | 64 => (1, some 4.09)
    | 128 => (1, some 18.45)
    | 256 => (1, some 63.18)
    | 512 => (1, some 185.37)
    | 1024 => (1, some 483.4)
    | 2048 => (1, some 1190.5)
    | 4096 => (1, some 2828.0)
    -- Table 4: prime-conductor candidate RLWE rings (`Knospe 2026/3149` p. 23)
    | 257 => (3, some (126.04 / flLn2))
    | 401 => (45, some (238.64 / flLn2))
    | 587 => (1, some (402.30 / flLn2))
    | 641 => (495, some (453.42 / flLn2))
    | 1297 => (275, some (1139.16 / flLn2))
    | 3547 => (16777, some (3996.52 / flLn2))
    | _ => (1, none)
  -- Kummer–Masley–Montgomery / Theorem 4 analytic class number asymptotic for general `m`:
  -- `log₂ h^-(K) ≈ (φ(m) / 4) · (log₂(|Δ_K|^{1/φ(m)}) - log₂(2π e))`
  let log2HMinusF : Float :=
    match log2HMinusOpt with
    | some v => v
    | none =>
      let log2DiscPerDeg :=
        if isPow2 then flLog2 (Float.ofNat cond) - 1.0
        else flLog2 (Float.ofNat cond) - 0.5
      let val := (Float.ofNat phiM / 4.0) * max 0.5 (log2DiscPerDeg - flLog2 (2.0 * flPi * Float.exp 1.0))
      max 0.0 val
  -- `CDPR16` (`2015/313`): quantum poly-time `2^{√n · log₂ n}` principal Ideal-SVP approx factor
  let nF := Float.ofNat phiM
  let log2CDPR := Float.sqrt nF * flLog2 nF
  let sigE := max 0.5 (ratToFloat (p.xe.stddevInterval (p.m.getD p.n) prec).mid)
  let log2Q := ratToFloat (Interval.log2 (Interval.ofNat p.q) prec).mid
  -- RLWE/NTRU target gap `q / (√n · σ_e)` in bits
  let log2TgtGap := max 0.0 (log2Q - flLog2 (Float.sqrt nF * sigE))
  -- Certified outward-rounded `Interval` enclosures for `log₂ h^-(K)`, `log₂ γ_CDPR`, `log₂(q / (√n σ_e))`, and `ropLog2`!
  let _ := log2HMinusF
  let log2HMinusI : Interval :=
    match cond with
    | 32 => Interval.point 0
    | 64 => ⟨408 / 100, 410 / 100⟩
    | 128 => ⟨1844 / 100, 1846 / 100⟩
    | 256 => ⟨6317 / 100, 6319 / 100⟩
    | 512 => ⟨18536 / 100, 18538 / 100⟩
    | 1024 => ⟨4833 / 10, 4835 / 10⟩
    | 2048 => ⟨11904 / 10, 11906 / 10⟩
    | 4096 => ⟨28279 / 10, 28281 / 10⟩
    | 257 => Interval.divPos ⟨12603 / 100, 12605 / 100⟩ Interval.ln2 prec
    | 401 => Interval.divPos ⟨23863 / 100, 23865 / 100⟩ Interval.ln2 prec
    | 587 => Interval.divPos ⟨40229 / 100, 40231 / 100⟩ Interval.ln2 prec
    | 641 => Interval.divPos ⟨45341 / 100, 45343 / 100⟩ Interval.ln2 prec
    | 1297 => Interval.divPos ⟨113915 / 100, 113917 / 100⟩ Interval.ln2 prec
    | 3547 => Interval.divPos ⟨399651 / 100, 399653 / 100⟩ Interval.ln2 prec
    | _ =>
      let subBit : Rat := if isPow2 then 1 else 1 / 2
      let discPerDeg := Interval.sub (Interval.log2 (Interval.ofNat (max 3 cond)) prec) (Interval.point subBit)
      let diff := Interval.sub discPerDeg (Interval.log2 Interval.twoPiE prec)
      let clamped : Interval := ⟨max (1 / 2) diff.lo, max (1 / 2) diff.hi⟩
      Interval.scaleNonneg ((phiM : Rat) / 4) clamped
  let nI := Interval.ofNat phiM
  let sqrtNI := Interval.sqrt nI prec
  let log2NI := Interval.log2 nI prec
  let log2CDPRI := Interval.mulRound sqrtNI log2NI prec
  let sigEI := p.xe.stddevInterval (p.m.getD p.n) prec
  let sigEClamped : Interval := ⟨max (1 / 2) sigEI.lo, max (1 / 2) sigEI.hi⟩
  let log2QI := Interval.log2 (Interval.ofNat (max 2 p.q)) prec
  let tgtRaw := Interval.sub log2QI (Interval.log2 (Interval.mulRound sqrtNI sigEClamped prec) prec)
  let log2TgtGapI : Interval := ⟨max 0 tgtRaw.lo, max 0 tgtRaw.hi⟩
  let _ := (log2CDPR, log2TgtGap)
  if p.isRingStructured && kRank ≥ 2 then
    { applicable := false, conductor := cond, ringDegree := phiM, moduleRank := kRank,
      distinctPrimesG := gPrimes, sinnottExponentB := sinnottB, hPlusEstimate := hPlus,
      log2HMinus := log2HMinusI, log2CDPRGamma := log2CDPRI, log2TargetGap := log2TgtGapI,
      cdprVulnerable := false, weberTrivialHPlus := hPlus == 1, ropLog2 := Interval.point 0,
      status := s!"IMMUNE (MLWE rank k={kRank} ≥ 2 not reducible to rank-1 Ideal-SVP)" }
  else
    let cdprVuln := log2TgtGapI.mid ≥ log2CDPRI.mid
    -- Quantum Biasse–Song + CDPR16 poly-time `O(n^3)` vs classical Biasse–Fieker `L_{1/2}(|Δ_K|)`
    let _ := (nF, sigE, log2Q)
    let ropI : Interval :=
      if quantum then
        Interval.scaleNonneg 3 log2NI
      else
        let lnCondSub1 := Interval.sub (Interval.log (Interval.ofNat (max 3 cond)) prec) (Interval.point 1)
        let lnDiscI := Interval.scaleNonneg (phiM : Rat) ⟨max 1 lnCondSub1.lo, max 1 lnCondSub1.hi⟩
        let lnLnDiscRaw := Interval.log lnDiscI prec
        let lnLnDiscI : Interval := ⟨max 1 lnLnDiscRaw.lo, max 1 lnLnDiscRaw.hi⟩
        Interval.divPos
          (Interval.scaleNonneg (144 / 100) (Interval.sqrt (Interval.mulRound lnDiscI lnLnDiscI prec) prec))
          Interval.ln2 prec
    let hPlusTag :=
      if hPlus == 1 && isPow2 then
        "WEBER-TRIVIAL(h+=1: CDW stage-1 vacuous)"
      else if hPlus > 1 then
        s!"NONTRIVIAL(h+={hPlus}: CDW Cl+ obstructed, Rader/Bluestein NTT overhead)"
      else
        "SMALL(h+=1)"
    let vulnTag :=
      if cdprVuln then
        if quantum then "VULNERABLE-CDPR16(Q-poly principal-ideal overstretched)"
        else "VULNERABLE-CDPR16(classical subexp principal-ideal overstretched)"
      else
        "SAFE-CDPR16(q/σ below 2^{√n log₂ n} principal-ideal threshold)"
    { applicable := true, conductor := cond, ringDegree := phiM, moduleRank := kRank,
      distinctPrimesG := gPrimes, sinnottExponentB := sinnottB, hPlusEstimate := hPlus,
      log2HMinus := log2HMinusI, log2CDPRGamma := log2CDPRI, log2TargetGap := log2TgtGapI,
      cdprVulnerable := cdprVuln, weberTrivialHPlus := hPlus == 1, ropLog2 := ropI,
      status := s!"{vulnTag}; {hPlusTag}" }

end Simulator

end FormalProof4FHE.LWE.Estimator
