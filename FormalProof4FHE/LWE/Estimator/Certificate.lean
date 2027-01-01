/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Estimate
public import FormalProof4FHE.LWE.Estimator.NTRU
public import FormalProof4FHE.LWE.Estimator.SIS
public import FormalProof4FHE.LWE.Estimator.LPN
public import FormalProof4FHE.LWE.Estimator.LPNReductions

@[expose] public section

/-!
# Lean Security Certificate Generator for LWE Parameters

Generates a standalone Lean 4 certificate file that invokes `PrimalUSVP.certifyLowerBound`
with kernel-checked `decide` and combines it with `PrimalUSVP.certifyLowerBound_sound`
from `FormalProof4FHE.LWE.Estimator.PrimalUSVPTheory`.
-/

namespace FormalProof4FHE.LWE.Estimator.Certificate

def ratLiteral (q : Rat) : String :=
  if q.den == 1 then s!"({q.num} : Rat)"
  else s!"(({q.num} : Rat) / ({q.den} : Rat))"

def distLiteral : NoiseDist → String
  | .discreteGaussian s μ => s!".discreteGaussian {ratLiteral s} {ratLiteral μ}"
  | .discreteGaussianAlpha α q μ => s!".discreteGaussianAlpha {ratLiteral α} {q} {ratLiteral μ}"
  | .centeredBinomial η => s!".centeredBinomial {η}"
  | .uniform a b => s!".uniform ({a} : Int) ({b} : Int)"
  | .tUniform b => s!".tUniform {b}"
  | .sparseTernary p m => s!".sparseTernary {p} {m}"
  | .sparseBinomial η hw => s!".sparseBinomial {η} {hw}"
  | .blockBinary k b => s!".blockBinary {k} {b}"
  | .blockTernary k b => s!".blockTernary {k} {b}"

def paramsLiteral (p : LWEParams) : String :=
  let mStr := match p.m with
    | none => "none"
    | some m => s!"some {m}"
  let ringStr :=
    if p.ringDegree > 1 || p.moduleRank > 0 then
      s!", ringDegree := {p.ringDegree}, moduleRank := {p.moduleRank}"
    else ""
  let condStr := match p.conductor with
    | none => ""
    | some c => s!", conductor := some {c}"
  let galStr := if p.galoisOrder != 1 then s!", galoisOrder := {p.galoisOrder}" else ""
  let spStr := match p.matrixSparsity with
    | none => ""
    | some k => s!", matrixSparsity := some {k}"
  let tgtStr := if p.numTargets != 1 then s!", numTargets := {p.numTargets}" else ""
  "{" ++ s!" n := {p.n}, q := {p.q}, xs := {distLiteral p.xs}, xe := {distLiteral p.xe}, m := {mStr}{ringStr}{condStr}{galStr}{spStr}{tgtStr}, tag := \"{p.tag}\" " ++ "}"

def twoStepSegmentsLiteral (segs : List (Nat × Nat × Nat × Nat)) : String :=
  "[" ++ String.intercalate ", " (segs.map fun (mLo, mHi, bStop, dSvp) =>
    s!"({mLo}, {mHi}, {bStop}, {dSvp})") ++ "]"

def twoStepSegments3Literal (segs : List (Nat × Nat × Nat)) : String :=
  "[" ++ String.intercalate ", " (segs.map fun (mLo, mHi, dSvp) =>
    s!"({mLo}, {mHi}, {dSvp})") ++ "]"

def modelLiteral : RedCostModel → String
  | .ADPS16 .classical => ".ADPS16 .classical"
  | .ADPS16 .quantum => ".ADPS16 .quantum"
  | .ADPS16 .paranoid => ".ADPS16 .paranoid"
  | .ChaLoy21 => ".ChaLoy21"
  | .ChaLoy21_d4f => ".ChaLoy21_d4f"
  | .BCSS23 => ".BCSS23"
  | .BCSS23_d4f => ".BCSS23_d4f"
  | .AGPS20_G => ".AGPS20_G"
  | .AGPS20_GE19 => ".AGPS20_GE19"
  | .BDGL16 => ".BDGL16"
  | .LaaMosPol14 => ".LaaMosPol14"
  | .HK3Sieve => ".HK3Sieve"
  | .HK4Sieve => ".HK4Sieve"
  | .CL23_C3 => ".CL23_C3"
  | .CL23_C4 => ".CL23_C4"
  | .Q3Sieve => ".Q3Sieve"
  | .CL23_Q4_opt => ".CL23_Q4_opt"
  | .CL23_Q4 => ".CL23_Q4"
  | .GDD26 => ".GDD26"
  | .BGJ15_Stream => ".BGJ15_Stream"
  | .G6K => ".G6K"
  | .SubSieve => ".SubSieve"
  | .Jaq24_3D => ".Jaq24_3D"
  | .Jaq24_2D => ".Jaq24_2D"
  | .Duc22 => ".Duc22"
  | .CheNgu12 => ".CheNgu12"
  | .ABFKSW20 => ".ABFKSW20"
  | .ABLR21 => ".ABLR21"
  | .QEnum none => ".QEnum none"
  | .QEnum (some dLim) => s!".QEnum (some {dLim})"
  | .Kyber => ".Kyber"
  | .GJ21 => ".GJ21"
  | .MATZOV => ".MATZOV"

/-- Whether `model` is one of the 27 `d`-monotone models (`0 < model.linearSlopeLower`)
covered by `certifyLowerBound_linearSlope_sound`, `certifyBDDLowerBound_linearSlope_sound`,
`certifyDualLowerBound_linearSlope_sound`, and `certifyDualHybridLowerBound_linearSlope_sound`. -/
def hasLinearSlope (m : RedCostModel) : Bool :=
  decide (0 < m.linearSlopeLower)

def isSieveModel (m : RedCostModel) : Bool :=
  hasLinearSlope m

/-- Emit the `.blockBinary k B` free-hint dimension-reduction equivalence
(`blockBinary_free_hint_lwe_equiv`) AND secondary kernel-checked primal uSVP certificate on the
reduced `(k * (B - 1))`-dimensional instance `pBB = params.blockBinaryCertParams` whenever
`params.xs = .blockBinary numBlocks blockLen` (`blockLen ≥ 2`)! Returns `(sectionBody, axioms)`. -/
def emitBlockBinaryFreeHintSection (params : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (unbounded : Bool) (maxBeta blockStep prec : Nat)
    (unboundedD : Bool := false) : (String × String) :=
  match params.xs, params.blockBinaryCertParams with
  | .blockBinary numBlocks blockLen, some pBB =>
    if blockLen < 2 then ("", "")
    else
      let bSub := blockLen - 1
      let equivBlock :=
        s!"
section BlockBinaryFreeHints

local instance : NeZero targetParams.q := ⟨by decide +kernel⟩

theorem block_binary_free_hint_equiv \{m : ℕ}
    (Ps : (Fin {numBlocks} × Fin ({bSub} + 1) → ZMod targetParams.q) → ℝ)
    (hSupp : ∀ s : Fin {numBlocks} × Fin ({bSub} + 1) → ZMod targetParams.q,
      (¬ ∀ i : Fin {numBlocks}, ∑ j : Fin ({bSub} + 1), s (i, j) = 1) → Ps s = 0)
    (Pe : (Fin m → ZMod targetParams.q) → ℝ) :
    Function.Bijective (blockBinarySecretEquiv {numBlocks} {bSub} targetParams.q) ∧
    (∀ (A : Matrix (Fin {numBlocks} × Fin ({bSub} + 1)) (Fin m) (ZMod targetParams.q))
       (s : Fin {numBlocks} × Fin ({bSub} + 1) → ZMod targetParams.q)
       (_hs : ∀ i : Fin {numBlocks}, ∑ j : Fin ({bSub} + 1), s (i, j) = 1)
       (e : Fin m → ZMod targetParams.q),
       let b := Matrix.vecMul s A + e
       let A' : Matrix (Fin {numBlocks} × Fin {bSub}) (Fin m) (ZMod targetParams.q) :=
         Matrix.of fun ij r => A (ij.1, ij.2.castSucc) r - A (ij.1, Fin.last {bSub}) r
       let b' : Fin m → ZMod targetParams.q := fun r => b r - ∑ i : Fin {numBlocks}, A (i, Fin.last {bSub}) r
       let s' : Fin {numBlocks} × Fin {bSub} → ZMod targetParams.q := fun ij => s (ij.1, ij.2.castSucc)
       b' = Matrix.vecMul s' A' + e) ∧
    (∀ (M' : Matrix (Fin {numBlocks} × Fin {bSub}) (Fin m) (ZMod targetParams.q)) (v' : Fin m → ZMod targetParams.q),
       let uA : ℝ := 1 / (Fintype.card (Matrix (Fin {numBlocks} × Fin ({bSub} + 1)) (Fin m) (ZMod targetParams.q)) : ℝ)
       let uA' : ℝ := 1 / (Fintype.card (Matrix (Fin {numBlocks} × Fin {bSub}) (Fin m) (ZMod targetParams.q)) : ℝ)
       (∑ A : Matrix (Fin {numBlocks} × Fin ({bSub} + 1)) (Fin m) (ZMod targetParams.q),
         ∑ s : Fin {numBlocks} × Fin ({bSub} + 1) → ZMod targetParams.q,
           ∑ e : Fin m → ZMod targetParams.q,
             let b := Matrix.vecMul s A + e
             let A' : Matrix (Fin {numBlocks} × Fin {bSub}) (Fin m) (ZMod targetParams.q) :=
               Matrix.of fun ij r => A (ij.1, ij.2.castSucc) r - A (ij.1, Fin.last {bSub}) r
             let b' : Fin m → ZMod targetParams.q := fun r => b r - ∑ i : Fin {numBlocks}, A (i, Fin.last {bSub}) r
             if A' = M' ∧ b' = v' then uA * Ps s * Pe e else 0) =
       uA' * ∑ s' : Fin {numBlocks} × Fin {bSub} → ZMod targetParams.q, ∑ e : Fin m → ZMod targetParams.q,
         if Matrix.vecMul s' M' + e = v' then Ps (blockBinaryExtendSecret s') * Pe e else 0) :=
  blockBinary_free_hint_lwe_equiv (k := {numBlocks}) (B := {bSub}) (m := m) (q := targetParams.q) Ps hSupp Pe

end BlockBinaryFreeHints
"
      if unbounded then
        let okUnbD := unboundedD &&
          PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded pBB model targetBits true blockStep prec
        let okBndD := !okUnbD &&
          PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded pBB model targetBits false blockStep prec
        if okUnbD then
          (s!"{equivBlock}
def blockBinaryParams : LWEParams :=
  {paramsLiteral pBB}

theorem block_binary_pre_unbounded_d_ok :
    PrimalUSVP.precomputeGuard \{ blockBinaryParams with m := none } {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem usvp_block_binary_free_hints_cert :
    PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded blockBinaryParams targetModel targetBits true {blockStep} {prec} = true := by
  decide +kernel

theorem usvp_block_binary_free_hints_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams \{ blockBinaryParams with m := none } {prec} block_binary_pre_unbounded_d_ok
    ∀ beta d : ℕ, 2 ≤ beta →
      max (P.n + 1) beta ≤ d → P.succeeds beta d →
      (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBoundAllModelsUnboundedD_sound
    (by omega) block_binary_pre_unbounded_d_ok usvp_block_binary_free_hints_cert

",
           "#print axioms block_binary_free_hint_equiv\n#print axioms usvp_block_binary_free_hints_real_bound\n")
        else if okBndD then
          (s!"{equivBlock}
def blockBinaryParams : LWEParams :=
  {paramsLiteral pBB}

theorem block_binary_pre_ok :
    PrimalUSVP.precomputeGuard blockBinaryParams {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem usvp_block_binary_free_hints_cert :
    PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded blockBinaryParams targetModel targetBits false {blockStep} {prec} = true := by
  decide +kernel

theorem usvp_block_binary_free_hints_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams blockBinaryParams {prec} block_binary_pre_ok
    ∀ beta d : ℕ, 2 ≤ beta →
      PrimalUSVP.validDim P beta d → P.succeeds beta d →
      (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded_sound
    (by omega) block_binary_pre_ok usvp_block_binary_free_hints_cert

",
           "#print axioms block_binary_free_hint_equiv\n#print axioms usvp_block_binary_free_hints_real_bound\n")
        else ("", "")
      else
        if PrimalUSVP.certifyLowerBound pBB model targetBits maxBeta prec then
          (s!"{equivBlock}
def blockBinaryParams : LWEParams :=
  {paramsLiteral pBB}

theorem block_binary_pre_ok :
    PrimalUSVP.precomputeGuard blockBinaryParams {prec} = true := by
  decide +kernel

theorem usvp_block_binary_free_hints_cert :
    PrimalUSVP.certifyLowerBound blockBinaryParams targetModel targetBits {maxBeta} {prec} = true := by
  decide +kernel

theorem usvp_block_binary_free_hints_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams blockBinaryParams {prec} block_binary_pre_ok
    ∀ beta d : ℕ, 40 ≤ beta → beta ≤ {maxBeta} →
      PrimalUSVP.validDim P beta d → P.succeeds beta d →
      (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBound_allModels_sound
    (by omega) block_binary_pre_ok usvp_block_binary_free_hints_cert

",
           "#print axioms block_binary_free_hint_equiv\n#print axioms usvp_block_binary_free_hints_real_bound\n")
        else ("", "")
  | _, _ => ("", "")

/-- Emit a standalone **TRULY UNBOUNDED (`∀ β ≥ 2`)** Lean 4 kernel certificate for Primal uSVP
supporting **ALL 31/31 `RedCostModel`s** (including `.ABFKSW20`, `.ABLR21`, `.QEnum`, `.CheNgu12`,
and all 27 sieves)! -/
def emitUSVPUnboundedCertificate (params : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (blockStep : Nat := 16) (prec : Nat := 16)
    (unboundedD : Bool := true) : String :=
  let name := if params.tag.isEmpty then "CustomLWE" else params.tag
  let fastModel := hasLinearSlope model && model.progCGuard prec
  let useUnbD :=
    unboundedD &&
      (if fastModel then PrimalUSVP.certifyLowerBoundTrulyUnbounded params model targetBits true blockStep prec
       else PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded params model targetBits true blockStep prec)
  let body :=
    if fastModel then
      if useUnbD then
        s!"theorem pre_unbounded_d_ok :
    PrimalUSVP.precomputeGuard \{ targetParams with m := none } {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem usvp_unbounded_certified :
    PrimalUSVP.certifyLowerBoundTrulyUnbounded targetParams targetModel targetBits true {blockStep} {prec} = true := by
  decide +kernel

theorem usvp_security_lower_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams \{ targetParams with m := none } {prec} pre_unbounded_d_ok
    ∀ beta d : ℕ, 2 ≤ beta →
      max (P.n + 1) beta ≤ d → P.succeeds beta d →
      (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBoundUnboundedD_noProg_sound
    (by decide +kernel) (by omega) pre_unbounded_d_ok usvp_unbounded_certified"
      else
        s!"theorem pre_ok :
    PrimalUSVP.precomputeGuard targetParams {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem usvp_unbounded_certified :
    PrimalUSVP.certifyLowerBoundTrulyUnbounded targetParams targetModel targetBits false {blockStep} {prec} = true := by
  decide +kernel

theorem usvp_security_lower_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams targetParams {prec} pre_ok
    ∀ beta d : ℕ, 2 ≤ beta →
      PrimalUSVP.validDim P beta d → P.succeeds beta d →
      (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBoundTrulyUnbounded_noProg_sound
    (by decide +kernel) (by omega) pre_ok usvp_unbounded_certified"
    else
      if useUnbD then
        s!"theorem pre_unbounded_d_ok :
    PrimalUSVP.precomputeGuard \{ targetParams with m := none } {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem usvp_unbounded_certified :
    PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded targetParams targetModel targetBits true {blockStep} {prec} = true := by
  decide +kernel

theorem usvp_security_lower_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams \{ targetParams with m := none } {prec} pre_unbounded_d_ok
    ∀ beta d : ℕ, 2 ≤ beta →
      max (P.n + 1) beta ≤ d → P.succeeds beta d →
      (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBoundAllModelsUnboundedD_sound
    (by omega) pre_unbounded_d_ok usvp_unbounded_certified"
      else
        s!"theorem pre_ok :
    PrimalUSVP.precomputeGuard targetParams {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem usvp_unbounded_certified :
    PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded targetParams targetModel targetBits false {blockStep} {prec} = true := by
  decide +kernel

theorem usvp_security_lower_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams targetParams {prec} pre_ok
    ∀ beta d : ℕ, 2 ≤ beta →
      PrimalUSVP.validDim P beta d → P.succeeds beta d →
      (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded_sound
    (by omega) pre_ok usvp_unbounded_certified"
  let (bbSection, bbAxiom) := emitBlockBinaryFreeHintSection params model targetBits true maxBetaGlobal blockStep prec useUnbD
  s!"/-
  Auto-generated FormalLWEestimator TRULY UNBOUNDED End-to-End Primal uSVP Certificate (All 31/31 Models)
  Instance : {name} (n={params.n}, q={params.q})
  Model    : {model.name} (GSA, TRULY UNBOUNDED ∀ β ≥ 2{if useUnbD then ", ∀ d" else ""}!)
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.PrimalUSVPTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalLWEUSVPUnboundedCertificate

set_option maxRecDepth 200000

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

{body}
{bbSection}
#print axioms usvp_security_lower_bound
{bbAxiom}
end FormalLWEUSVPUnboundedCertificate
"

/-- Emit a standalone Lean 4 certificate file verifying via Lean's kernel (`decide +kernel`)
that `PrimalUSVP.certifyLowerBound` certifies at least `targetBits` of security under `model`
for `params` up to `maxBeta`. Emits the end-to-end real-valued theorem `usvp_security_lower_bound`
over `ℝ` for **ALL 31/31 `RedCostModel`s** (including `.CheNgu12`, `.ABFKSW20`, `.ABLR21`, `.QEnum`,
and all 27 sieves) via `PrimalUSVP.certifyLowerBound_allModels_sound`! -/
def emitUSVPCertificate (params : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (maxBeta : Nat := maxBetaGlobal) (prec : Nat := defaultPrec) : String :=
  let name := if params.tag.isEmpty then "CustomLWE" else params.tag
  let (bbSection, bbAxiom) := emitBlockBinaryFreeHintSection params model targetBits false maxBeta 16 prec false
  s!"/-
  Auto-generated FormalLWEestimator End-to-End Real-Valued Security Certificate (All 31/31 Models)
  Instance : {name} (n={params.n}, q={params.q})
  Model    : {model.name} (GSA)
  Target   : ≥ {Interval.formatRat targetBits 2} bits over β ∈ [40, {maxBeta}]
-/

import FormalProof4FHE.LWE.Estimator.PrimalUSVPTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalLWECertificate

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

/-- Kernel-checked exhaustive uSVP lower-bound certificate across all β ∈ [40, {maxBeta}]. -/
theorem usvp_certified :
    PrimalUSVP.certifyLowerBound targetParams targetModel targetBits {maxBeta} {prec} = true := by
  decide +kernel

theorem pre_ok :
    PrimalUSVP.precomputeGuard targetParams {prec} = true := by
  decide +kernel

/-- End-to-end real-valued security theorem over `ℝ` (ALL 31/31 `RedCostModel`s): EVERY valid `(β, d)`
with `40 ≤ β ≤ {maxBeta}` satisfying the continuous GSA uSVP condition has real cost
`log2CostReal targetModel β d ≥ targetBits`! -/
theorem usvp_security_lower_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams targetParams {prec} pre_ok
    ∀ beta d : ℕ, 40 ≤ beta → beta ≤ {maxBeta} →
      PrimalUSVP.validDim P beta d → P.succeeds beta d →
      (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBound_allModels_sound
    (by omega) pre_ok usvp_certified
{bbSection}
#print axioms usvp_security_lower_bound
{bbAxiom}
end FormalLWECertificate
"

/-- Emit a standalone multi-attack Lean 4 certificate file verifying uSVP, Classic Dual
(over ALL `m ≥ 1`), and Unbounded BKW (over ALL `b ≥ 2, t ≥ 1`) simultaneously via
`decide +kernel` and connecting each to its real-valued soundness theorem over `ℝ`! -/
def emitCoreCertificate (params : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (maxBeta : Nat := maxBetaGlobal)
    (perCoordGuessBits : Rat := 1) (targetProb : Rat := 99 / 100)
    (prec : Nat := defaultPrec) : String :=
  let name := if params.tag.isEmpty then "CustomLWE" else params.tag
  let pNorm := params.normalize prec
  let hasMinEntBridge : Bool :=
    0 ≤ (pNorm.xs.varianceInterval pNorm.n prec).lo &&
    perCoordGuessBits ≤ pNorm.xs.jointMinEntropyBits pNorm.n prec
  let minEntBlock :=
    if hasMinEntBridge then
      s!"set_option maxHeartbeats 0 in
theorem min_entropy_real_cert :
    (({ratLiteral perCoordGuessBits} : ℚ) : ℝ) ≤
      (targetParams.normalize {prec}).xs.jointMinEntropyReal (targetParams.normalize {prec}).n :=
  le_trans
    (by exact_mod_cast (by decide +kernel : ({ratLiteral perCoordGuessBits} : ℚ) ≤
      (targetParams.normalize {prec}).xs.jointMinEntropyBits (targetParams.normalize {prec}).n {prec}))
    (jointMinEntropyBits_le_jointMinEntropyReal (targetParams.normalize {prec}).xs (targetParams.normalize {prec}).n {prec} (by decide +kernel))

"
    else ""
  let minEntAxiom := if hasMinEntBridge then "#print axioms min_entropy_real_cert\n" else ""
  let realGuessExpr :=
    if hasMinEntBridge then "(p.xs.jointMinEntropyReal p.n)"
    else s!"(({ratLiteral perCoordGuessBits} : ℚ) : ℝ)"
  let guessBridgeProof := if hasMinEntBridge then "min_entropy_real_cert" else "le_rfl"
  let (bbSection, bbAxiom) := emitBlockBinaryFreeHintSection params model targetBits false maxBeta 16 prec false
  s!"/-
  Auto-generated FormalLWEestimator Multi-Attack End-to-End Security Certificate (All 31/31 Models)
  Instance : {name} (n={params.n}, q={params.q})
  Model    : {model.name} (GSA)
  Attacks  : Primal uSVP + Classic Dual (∀ m ≥ 1) + Unbounded BKW (∀ b ≥ 1, t ≥ 1)
  Target   : ≥ {Interval.formatRat targetBits 2} bits over β ∈ [40, {maxBeta}]
-/

import FormalProof4FHE.LWE.Estimator.PrimalUSVPTheory
import FormalProof4FHE.LWE.Estimator.DualTheory
import FormalProof4FHE.LWE.Estimator.CodedBKWTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalLWECoreCertificate

set_option maxRecDepth 200000

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

{minEntBlock}theorem usvp_cert :
    PrimalUSVP.certifyLowerBound targetParams targetModel targetBits {maxBeta} {prec} = true := by
  decide +kernel

theorem dual_cert :
    Dual.certifyDualLowerBound targetParams targetModel targetBits {maxBeta} ({ratLiteral targetProb}) {prec} = true := by
  decide +kernel

theorem bkw_cert :
    CodedBKW.certifyLowerBound targetParams targetBits ({ratLiteral perCoordGuessBits}) ({ratLiteral targetProb}) {prec} = true := by
  decide +kernel

theorem pre_ok :
    PrimalUSVP.precomputeGuard targetParams {prec} = true := by
  decide +kernel

theorem usvp_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams targetParams {prec} pre_ok
    ∀ beta d : ℕ, 40 ≤ beta → beta ≤ {maxBeta} →
      PrimalUSVP.validDim P beta d → P.succeeds beta d →
      (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBound_allModels_sound
    (by omega) pre_ok usvp_cert

theorem dual_real_bound :
    let p := targetParams.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      40 ≤ beta → beta ≤ {maxBeta} → 1 ≤ mUsed → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualLog2CostReal targetModel p.n mUsed beta (({ratLiteral targetProb} : ℚ) : ℝ) rho sigmaS c :=
  certifyDualLowerBound_allModels_noProg_sound
    (by omega) (by norm_num) (by norm_num)
    (by decide +kernel) dual_cert

theorem bkw_real_bound :
    let p := targetParams.normalize {prec}
    ∀ b t : ℕ, 1 ≤ b → 1 ≤ t →
      (targetBits : ℝ) ≤
        bkwLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (({ratLiteral targetProb} : ℚ) : ℝ) ({realGuessExpr}) b t :=
  fun b t hb1 ht1 =>
    le_trans
      (CodedBKW.certifyLowerBound_sound
        (by norm_num) (by norm_num) (by decide +kernel) bkw_cert b t hb1 ht1)
      (bkwLowerCostReal_mono_entropy {guessBridgeProof})
{bbSection}
{minEntAxiom}#print axioms usvp_real_bound
#print axioms dual_real_bound
#print axioms bkw_real_bound
{bbAxiom}
end FormalLWECoreCertificate
"

/-- Emit a standalone full-suite Lean 4 certificate file verifying ALL certified attacks
(uSVP, Primal BDD, Classic Dual, Dual Hybrid, and Unbounded BKW) via `decide +kernel` and
connecting EVERY ONE of them to its end-to-end real-valued soundness theorem over `ℝ`
across ALL 31/31 `RedCostModel`s! -/
def emitAllCertificate (params : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (maxBeta : Nat := maxBetaGlobal) (maxSvp : Nat := 120)
    (perCoordSplitBits : Rat := 1) (targetProb : Rat := 99 / 100)
    (prec : Nat := 16) : String :=
  let name := if params.tag.isEmpty then "CustomLWE" else params.tag
  let pNorm := params.normalize prec
  let hasMinEntBridge : Bool :=
    0 ≤ (pNorm.xs.varianceInterval pNorm.n prec).lo &&
    perCoordSplitBits ≤ pNorm.xs.jointMinEntropyBits pNorm.n prec
  let minEntBlock :=
    if hasMinEntBridge then
      s!"set_option maxHeartbeats 0 in
theorem min_entropy_real_cert :
    (({ratLiteral perCoordSplitBits} : ℚ) : ℝ) ≤
      (targetParams.normalize {prec}).xs.jointMinEntropyReal (targetParams.normalize {prec}).n :=
  le_trans
    (by exact_mod_cast (by decide +kernel : ({ratLiteral perCoordSplitBits} : ℚ) ≤
      (targetParams.normalize {prec}).xs.jointMinEntropyBits (targetParams.normalize {prec}).n {prec}))
    (jointMinEntropyBits_le_jointMinEntropyReal (targetParams.normalize {prec}).xs (targetParams.normalize {prec}).n {prec} (by decide +kernel))

"
    else ""
  let minEntAxiom := if hasMinEntBridge then "#print axioms min_entropy_real_cert\n" else ""
  let realSplitExpr :=
    if hasMinEntBridge then "(p.xs.jointMinEntropyReal p.n)"
    else s!"(({ratLiteral perCoordSplitBits} : ℚ) : ℝ)"
  let splitBridgeProof := if hasMinEntBridge then "min_entropy_real_cert" else "le_rfl"
  let (bbSection, bbAxiom) := emitBlockBinaryFreeHintSection params model targetBits false maxBeta 16 prec false
  s!"/-
  Auto-generated FormalLWEestimator Full-Suite End-to-End Security Certificate (All 31/31 Models)
  Instance : {name} (n={params.n}, q={params.q})
  Model    : {model.name} (GSA)
  Attacks  : Primal uSVP + Primal BDD + Classic Dual + Dual Hybrid + Unbounded BKW
  Target   : ≥ {Interval.formatRat targetBits 2} bits over β ∈ [40, {maxBeta}], svpDim ∈ [2, {maxSvp}]
-/

import FormalProof4FHE.LWE.Estimator.PrimalUSVPTheory
import FormalProof4FHE.LWE.Estimator.PrimalHybridTheory
import FormalProof4FHE.LWE.Estimator.DualTheory
import FormalProof4FHE.LWE.Estimator.CodedBKWTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalLWEAllCertificate

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

{minEntBlock}theorem usvp_cert :
    PrimalUSVP.certifyLowerBound targetParams targetModel targetBits {maxBeta} {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem bdd_cert :
    PrimalHybrid.certifyBDDLowerBound targetParams targetModel targetBits {maxBeta} {maxSvp} {prec} = true := by
  decide +kernel

theorem dual_cert :
    Dual.certifyDualLowerBound targetParams targetModel targetBits {maxBeta} ({ratLiteral targetProb}) {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem dual_hybrid_cert :
    Dual.certifyDualHybridLowerBound targetParams targetModel targetBits {maxBeta} ({ratLiteral perCoordSplitBits}) ({ratLiteral targetProb}) {prec} = true := by
  decide +kernel

theorem bkw_cert :
    CodedBKW.certifyLowerBound targetParams targetBits ({ratLiteral perCoordSplitBits}) ({ratLiteral targetProb}) {prec} = true := by
  decide +kernel

theorem pre_ok :
    PrimalUSVP.precomputeGuard targetParams {prec} = true := by
  decide +kernel

theorem usvp_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams targetParams {prec} pre_ok
    ∀ beta d : ℕ, 40 ≤ beta → beta ≤ {maxBeta} →
      PrimalUSVP.validDim P beta d → P.succeeds beta d →
      (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBound_allModels_sound
    (by omega) pre_ok usvp_cert

theorem bdd_real_bound :
    let p := targetParams.normalize {prec}
    ∀ beta svpDim d : ℕ, 40 ≤ beta → beta ≤ {maxBeta} → 2 ≤ svpDim → svpDim ≤ {maxSvp} →
      bddValidDim p.n (p.primalMaxDim {prec}) beta svpDim d →
      bddSucceedsReal d p.n p.q beta svpDim p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
      (targetBits : ℝ) ≤ bddLog2CostReal targetModel beta d svpDim :=
  certifyBDDLowerBound_allModels_sound
    (by omega) pre_ok bdd_cert

theorem dual_real_bound :
    let p := targetParams.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      40 ≤ beta → beta ≤ {maxBeta} → 1 ≤ mUsed → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualLog2CostReal targetModel p.n mUsed beta (({ratLiteral targetProb} : ℚ) : ℝ) rho sigmaS c :=
  certifyDualLowerBound_allModels_noProg_sound
    (by omega) (by norm_num) (by norm_num)
    (by decide +kernel) dual_cert

theorem dual_hybrid_real_bound :
    let p := targetParams.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 40 ≤ beta → beta ≤ {maxBeta} → 1 ≤ mUsed → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualHybridLog2CostReal targetModel p.n kLat mUsed beta
        ({realSplitExpr}) (({ratLiteral targetProb} : ℚ) : ℝ) rho sigmaS c :=
  fun kLat beta mUsed rho hk hb40 hbMax hm1 hrho =>
    le_trans
      (certifyDualHybridLowerBound_allModels_noProg_sound
        (by omega) (by norm_num) (by norm_num)
        (by decide +kernel) dual_hybrid_cert kLat beta mUsed rho hk hb40 hbMax hm1 hrho)
      (dualHybridLog2CostReal_mono_entropy {splitBridgeProof})

theorem bkw_real_bound :
    let p := targetParams.normalize {prec}
    ∀ b t : ℕ, 1 ≤ b → 1 ≤ t →
      (targetBits : ℝ) ≤
        bkwLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (({ratLiteral targetProb} : ℚ) : ℝ) ({realSplitExpr}) b t :=
  fun b t hb1 ht1 =>
    le_trans
      (CodedBKW.certifyLowerBound_sound
        (by norm_num) (by norm_num) (by decide +kernel) bkw_cert b t hb1 ht1)
      (bkwLowerCostReal_mono_entropy {splitBridgeProof})
{bbSection}
{minEntAxiom}#print axioms usvp_real_bound
#print axioms bdd_real_bound
#print axioms dual_real_bound
#print axioms dual_hybrid_real_bound
#print axioms bkw_real_bound
{bbAxiom}
end FormalLWEAllCertificate
"

/-- Emit a unified full-suite Lean 4 kernel certificate upgrading the primal branch with
Xia et al.'s (`ePrint 2024/067`, Alg. 4) Conservative Two-Step Lower Bound (`+5–6b` over
Core-SVP) alongside Primal BDD, Classic Dual, Dual Hybrid, Unbounded BKW, and (when Core-SVP
also passes at `targetBits`) Primal uSVP — all kernel-verified in ONE standalone Lean file! -/
def emitAllWithTwoStepCertificate (params : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (m betaStop dSvp : Nat) (useD4f : Bool := false)
    (includeCoreUsvp : Bool := true) (maxBeta : Nat := maxBetaGlobal) (maxSvp : Nat := 120)
    (perCoordSplitBits : Rat := 1) (targetProb : Rat := 99 / 100)
    (prec : Nat := 16) (tsPrec : Nat := 24) : String :=
  let name := if params.tag.isEmpty then "CustomLWE" else params.tag
  let pNorm := params.normalize prec
  let hasMinEntBridge : Bool :=
    0 ≤ (pNorm.xs.varianceInterval pNorm.n prec).lo &&
    perCoordSplitBits ≤ pNorm.xs.jointMinEntropyBits pNorm.n prec
  let minEntBlock :=
    if hasMinEntBridge then
      s!"set_option maxHeartbeats 0 in
theorem min_entropy_real_cert :
    (({ratLiteral perCoordSplitBits} : ℚ) : ℝ) ≤
      (targetParams.normalize {prec}).xs.jointMinEntropyReal (targetParams.normalize {prec}).n :=
  le_trans
    (by exact_mod_cast (by decide +kernel : ({ratLiteral perCoordSplitBits} : ℚ) ≤
      (targetParams.normalize {prec}).xs.jointMinEntropyBits (targetParams.normalize {prec}).n {prec}))
    (jointMinEntropyBits_le_jointMinEntropyReal (targetParams.normalize {prec}).xs (targetParams.normalize {prec}).n {prec} (by decide +kernel))

"
    else ""
  let minEntAxiom := if hasMinEntBridge then "#print axioms min_entropy_real_cert\n" else ""
  let realSplitExpr :=
    if hasMinEntBridge then "(p.xs.jointMinEntropyReal p.n)"
    else s!"(({ratLiteral perCoordSplitBits} : ℚ) : ℝ)"
  let splitBridgeProof := if hasMinEntBridge then "min_entropy_real_cert" else "le_rfl"
  let (bbSection, bbAxiom) := emitBlockBinaryFreeHintSection params model targetBits false maxBeta 16 prec false
  let usvpBlock :=
    if includeCoreUsvp then
      s!"theorem usvp_cert :
    PrimalUSVP.certifyLowerBound targetParams targetModel targetBits {maxBeta} {prec} = true := by
  decide +kernel

theorem usvp_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams targetParams {prec} pre_ok
    ∀ beta d : ℕ, 40 ≤ beta → beta ≤ {maxBeta} →
      PrimalUSVP.validDim P beta d → P.succeeds beta d →
      (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBound_allModels_sound
    (by omega) pre_ok usvp_cert

"
    else ""
  let usvpAxiom := if includeCoreUsvp then "#print axioms usvp_real_bound\n" else ""
  s!"/-
  Auto-generated FormalLWEestimator Unified Full-Suite + Two-Step Security Certificate (All 31/31 Models)
  Instance : {name} (n={params.n}, q={params.q})
  Model    : {model.name} (GSA + Two-Step Alg. 4 witness m={m}, β_stop={betaStop}, d_svp={dSvp}, d4f={useD4f})
  Attacks  : Two-Step Primal LB (2024/067) + Primal BDD + Classic Dual + Dual Hybrid + Unbounded BKW{if includeCoreUsvp then " + Primal uSVP" else ""}
  Target   : ≥ {Interval.formatRat targetBits 2} bits over β ∈ [40, {maxBeta}], svpDim ∈ [2, {maxSvp}]
-/

import FormalProof4FHE.LWE.Estimator.TwoStepTheory
import FormalProof4FHE.LWE.Estimator.PrimalUSVPTheory
import FormalProof4FHE.LWE.Estimator.PrimalHybridTheory
import FormalProof4FHE.LWE.Estimator.DualTheory
import FormalProof4FHE.LWE.Estimator.CodedBKWTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalLWEAllTwoStepCertificate

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

{minEntBlock}set_option maxHeartbeats 0 in
theorem two_step_lb_cert :
    TwoStep.certifyTwoStepLowerBound targetParams {m} {betaStop} {dSvp} targetBits {useD4f} targetModel {tsPrec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem bdd_cert :
    PrimalHybrid.certifyBDDLowerBound targetParams targetModel targetBits {maxBeta} {maxSvp} {prec} = true := by
  decide +kernel

theorem dual_cert :
    Dual.certifyDualLowerBound targetParams targetModel targetBits {maxBeta} ({ratLiteral targetProb}) {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem dual_hybrid_cert :
    Dual.certifyDualHybridLowerBound targetParams targetModel targetBits {maxBeta} ({ratLiteral perCoordSplitBits}) ({ratLiteral targetProb}) {prec} = true := by
  decide +kernel

theorem bkw_cert :
    CodedBKW.certifyLowerBound targetParams targetBits ({ratLiteral perCoordSplitBits}) ({ratLiteral targetProb}) {prec} = true := by
  decide +kernel

theorem pre_ok :
    PrimalUSVP.precomputeGuard targetParams {prec} = true := by
  decide +kernel

theorem ts_pre_ok :
    PrimalUSVP.precomputeGuard targetParams {tsPrec} = true := by
  decide +kernel

theorem two_step_lb_real_bound :
    let p := targetParams.normalize {tsPrec}
    let d := {m} + p.n + 1
    let sigmaER := p.xe.stddevReal (p.m.getD p.n)
    let xiR := p.xiReal
    let logVolPerDR := (({m} : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
    let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
    (targetBits : ℝ) ≤ twoStepSieveCostReal targetModel {useD4f} {dSvp} ∧
    ({dSvp} : ℝ) ≤ minSieveDimReal d (logDeltaReal {betaStop}) logVolPerDR logMR ∧
    ∀ bp k : ℕ, {betaStop} + 1 ≤ bp → bp ≤ {dSvp} →
      minSieveDimReal d (logRhfTourReal d (logDeltaReal {betaStop}) bp) logVolPerDR logMR ≤ (k : ℝ) →
      twoStepSieveCostReal targetModel {useD4f} {dSvp} ≤
        log2AddReal (twoStepBkzCostReal targetModel {useD4f} d bp) (twoStepSieveCostReal targetModel {useD4f} k) :=
  certifyTwoStepLowerBound_alg4_sound (by omega) ts_pre_ok two_step_lb_cert

{usvpBlock}theorem bdd_real_bound :
    let p := targetParams.normalize {prec}
    ∀ beta svpDim d : ℕ, 40 ≤ beta → beta ≤ {maxBeta} → 2 ≤ svpDim → svpDim ≤ {maxSvp} →
      bddValidDim p.n (p.primalMaxDim {prec}) beta svpDim d →
      bddSucceedsReal d p.n p.q beta svpDim p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
      (targetBits : ℝ) ≤ bddLog2CostReal targetModel beta d svpDim :=
  certifyBDDLowerBound_allModels_sound
    (by omega) pre_ok bdd_cert

theorem dual_real_bound :
    let p := targetParams.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      40 ≤ beta → beta ≤ {maxBeta} → 1 ≤ mUsed → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualLog2CostReal targetModel p.n mUsed beta (({ratLiteral targetProb} : ℚ) : ℝ) rho sigmaS c :=
  certifyDualLowerBound_allModels_noProg_sound
    (by omega) (by norm_num) (by norm_num)
    (by decide +kernel) dual_cert

theorem dual_hybrid_real_bound :
    let p := targetParams.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 40 ≤ beta → beta ≤ {maxBeta} → 1 ≤ mUsed → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualHybridLog2CostReal targetModel p.n kLat mUsed beta
        ({realSplitExpr}) (({ratLiteral targetProb} : ℚ) : ℝ) rho sigmaS c :=
  fun kLat beta mUsed rho hk hb40 hbMax hm1 hrho =>
    le_trans
      (certifyDualHybridLowerBound_allModels_noProg_sound
        (by omega) (by norm_num) (by norm_num)
        (by decide +kernel) dual_hybrid_cert kLat beta mUsed rho hk hb40 hbMax hm1 hrho)
      (dualHybridLog2CostReal_mono_entropy {splitBridgeProof})

theorem bkw_real_bound :
    let p := targetParams.normalize {prec}
    ∀ b t : ℕ, 1 ≤ b → 1 ≤ t →
      (targetBits : ℝ) ≤
        bkwLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (({ratLiteral targetProb} : ℚ) : ℝ) ({realSplitExpr}) b t :=
  fun b t hb1 ht1 =>
    le_trans
      (CodedBKW.certifyLowerBound_sound
        (by norm_num) (by norm_num) (by decide +kernel) bkw_cert b t hb1 ht1)
      (bkwLowerCostReal_mono_entropy {splitBridgeProof})
{bbSection}
{minEntAxiom}#print axioms two_step_lb_real_bound
{usvpAxiom}#print axioms bdd_real_bound
#print axioms dual_real_bound
#print axioms dual_hybrid_real_bound
#print axioms bkw_real_bound
{bbAxiom}
end FormalLWEAllTwoStepCertificate
"

/-- Emit a fast, **TRULY UNBOUNDED** (`∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ d, ∀ mUsed ≥ 1, ∀ b ≥ 1, t ≥ 1`)
standalone Lean 4 kernel certificate verifying ALL attacks in ~2–5 seconds via block-interval
enclosures, `deltaSmall` hull monotonicity, and analytic `betaCutoff` tail discharge, optionally
paired with Xia et al.'s (`2024/067`) Algorithm 4 Two-Step Lower Bound and Unbounded Primal Hybrid! -/
def emitAllUnboundedCertificate (params : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (twoStepOpt : Option (Nat × Nat × Nat × Bool))
    (includeCoreUsvp : Bool := true)
    (perCoordSplitBits : Rat := 1) (targetProb : Rat := 99 / 100)
    (kStep : Nat := 8) (svpStep : Nat := 16) (blockStep : Nat := 16)
    (prec : Nat := 16) (tsPrec : Nat := 24)
    (includeAroraGB : Bool := false) (includeSupport : Bool := false)
    (amortizedOpt : Option (Rat × Rat × Rat × Rat) := none)
    (quantumCert : Bool := false)
    (includeMSLSCRot : Bool := false)
    (unboundedD : Bool := true)
    (includePrimalHybrid : Bool := false) : String :=
  let name := if params.tag.isEmpty then "CustomLWE" else params.tag
  let pNorm := params.normalize prec
  let normBlock :=
    if !params.xeNarrowerThanXs prec then
      s!"theorem normalize_id_cert :
    targetParams.normalize {prec} = targetParams :=
  normalize_eq_self_of_not_narrower (by decide +kernel)

"
    else
      s!"theorem normalize_structural_cert :
    let p := targetParams.normalize {prec}
    p.n = targetParams.n ∧ p.q = targetParams.q ∧
    p.ringDegree = targetParams.ringDegree ∧ p.moduleRank = targetParams.moduleRank ∧
    (p = targetParams ∨
     (targetParams.xeNarrowerThanXs {prec} = true ∧
       ((targetParams.m = none ∧ p = \{ targetParams with xs := targetParams.xe }) ∨
        (∃ mVal, targetParams.m = some mVal ∧ targetParams.n < mVal ∧
          p = \{ targetParams with xs := targetParams.xe, m := some (mVal - targetParams.n) }) ∨
        (targetParams.m = some targetParams.n ∧
          p = \{ targetParams with xs := targetParams.xe, xe := targetParams.xs })))) :=
  normalize_structural_spec targetParams {prec}

"
  let normAxiom :=
    if !params.xeNarrowerThanXs prec then "#print axioms normalize_id_cert\n"
    else "#print axioms normalize_structural_cert\n"
  let rawSplitHyb : Rat := if quantumCert then 2 * perCoordSplitBits else perCoordSplitBits
  let hasMinEntBridge : Bool :=
    0 ≤ (pNorm.xs.varianceInterval pNorm.n prec).lo &&
    rawSplitHyb ≤ pNorm.xs.jointMinEntropyBits pNorm.n prec
  let effMinEntSubBlock :=
    if hasMinEntBridge && quantumCert then
      s!"theorem eff_min_entropy_real_cert :
    (({ratLiteral perCoordSplitBits} : ℚ) : ℝ) ≤
      (1 / 2 : ℝ) * (targetParams.normalize {prec}).xs.jointMinEntropyReal (targetParams.normalize {prec}).n :=
  le_trans
    (by norm_num : (({ratLiteral perCoordSplitBits} : ℚ) : ℝ) ≤ (1 / 2 : ℝ) * (({ratLiteral rawSplitHyb} : ℚ) : ℝ))
    (mul_le_mul_of_nonneg_left min_entropy_real_cert (by norm_num))

"
    else ""
  let minEntBlock :=
    if hasMinEntBridge then
      s!"set_option maxHeartbeats 0 in
theorem min_entropy_real_cert :
    (({ratLiteral rawSplitHyb} : ℚ) : ℝ) ≤
      (targetParams.normalize {prec}).xs.jointMinEntropyReal (targetParams.normalize {prec}).n :=
  le_trans
    (by exact_mod_cast (by decide +kernel : ({ratLiteral rawSplitHyb} : ℚ) ≤
      (targetParams.normalize {prec}).xs.jointMinEntropyBits (targetParams.normalize {prec}).n {prec}))
    (jointMinEntropyBits_le_jointMinEntropyReal (targetParams.normalize {prec}).xs (targetParams.normalize {prec}).n {prec} (by decide +kernel))

{effMinEntSubBlock}"
    else ""
  let minEntAxiom :=
    if hasMinEntBridge then
      "#print axioms min_entropy_real_cert\n" ++
        (if quantumCert then "#print axioms eff_min_entropy_real_cert\n" else "")
    else ""
  let realSplitExpr : String :=
    if !hasMinEntBridge then s!"(({ratLiteral perCoordSplitBits} : ℚ) : ℝ)"
    else if quantumCert then "(1 / 2 : ℝ) * (p.xs.jointMinEntropyReal p.n)"
    else "(p.xs.jointMinEntropyReal p.n)"
  let splitBridgeProof : String :=
    if !hasMinEntBridge then "le_rfl"
    else if quantumCert then "eff_min_entropy_real_cert"
    else "min_entropy_real_cert"
  let realRawSplitExpr : String :=
    if hasMinEntBridge then "(p.xs.jointMinEntropyReal p.n)"
    else s!"(({ratLiteral rawSplitHyb} : ℚ) : ℝ)"
  let rawSplitBridgeProof : String :=
    if hasMinEntBridge then "min_entropy_real_cert" else "le_rfl"
  let tsBlock := match twoStepOpt with
    | none => ""
    | some (m, betaStop, dSvp, useD4f) =>
      let effUseD4f := useD4f || TwoStep.modelUsesD4f model
      let allBeta1Opt :=
        match TwoStep.buildTwoStepAllBeta1Witness params targetBits effUseD4f model tsPrec with
        | some (mCut, segs3, tailDs) =>
          if TwoStep.certifyTwoStepAllBeta1 params mCut segs3 tailDs targetBits effUseD4f model tsPrec then
            some (mCut, segs3, tailDs)
          else none
        | none => none
      match allBeta1Opt with
      | some (mCut, segs3, tailDs) =>
        s!"theorem ts_pre_ok :
    PrimalUSVP.precomputeGuard targetParams {tsPrec} = true := by
  decide +kernel

def tsSegments3 : List (Nat × Nat × Nat) :=
  {twoStepSegments3Literal segs3}

set_option maxHeartbeats 0 in
theorem two_step_lb_cert :
    TwoStep.certifyTwoStepAllBeta1 targetParams {mCut} tsSegments3 {tailDs} targetBits {effUseD4f} targetModel {tsPrec} = true := by
  decide +kernel

theorem two_step_lb_real_bound :
    let p := targetParams.normalize {tsPrec}
    ∀ m : ℕ, 1 ≤ m → (∀ M, p.m = some M → m ≤ M) →
      let d := m + p.n + 1
      let sigmaER := p.xe.stddevReal (p.m.getD p.n)
      let xiR := p.xiReal
      let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
      let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
      ∀ beta1 : ℕ, 2 ≤ beta1 →
        ∀ k : ℕ, minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR ≤ (k : ℝ) →
          (targetBits : ℝ) ≤
            log2AddReal (twoStepBkzCostReal targetModel {effUseD4f} d beta1) (twoStepSieveCostReal targetModel {effUseD4f} k) :=
  certifyTwoStepAllBeta1_uniform_noProg_sound (by omega) ts_pre_ok two_step_lb_cert

"
      | none =>
      let unbOpt :=
        match TwoStep.buildTwoStepUnboundedWitness params targetBits effUseD4f model tsPrec with
        | some (mCut, segs, tailB, tailDs) =>
          if TwoStep.certifyTwoStepTrulyUnbounded params mCut segs tailB tailDs targetBits effUseD4f model tsPrec then
            some (mCut, segs, tailB, tailDs)
          else none
        | none => none
      match unbOpt with
      | some (mCut, segs, tailB, tailDs) =>
        s!"theorem ts_pre_ok :
    PrimalUSVP.precomputeGuard targetParams {tsPrec} = true := by
  decide +kernel

def tsSegments : List (Nat × Nat × Nat × Nat) :=
  {twoStepSegmentsLiteral segs}

set_option maxHeartbeats 0 in
theorem two_step_lb_cert :
    TwoStep.certifyTwoStepTrulyUnbounded targetParams {mCut} tsSegments {tailB} {tailDs} targetBits {effUseD4f} targetModel {tsPrec} = true := by
  decide +kernel

theorem two_step_lb_real_bound :
    let p := targetParams.normalize {tsPrec}
    ∀ m : ℕ, 1 ≤ m → (∀ M, p.m = some M → m ≤ M) →
      let d := m + p.n + 1
      let sigmaER := p.xe.stddevReal (p.m.getD p.n)
      let xiR := p.xiReal
      let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
      let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
      ∃ betaStop dSvp : ℕ,
        (targetBits : ℝ) ≤ twoStepSieveCostReal targetModel {effUseD4f} dSvp ∧
        ∀ bp : ℕ, 2 ≤ bp →
          (bp ≤ betaStop →
            (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ∧
            ∀ k : ℕ, minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ≤ (k : ℝ) →
              (targetBits : ℝ) ≤ twoStepSieveCostReal targetModel {effUseD4f} k) ∧
          (betaStop + 1 ≤ bp → bp ≤ dSvp →
            ∀ k : ℕ, minSieveDimReal d (logRhfTourReal d (logDeltaReal betaStop) bp) logVolPerDR logMR ≤ (k : ℝ) →
              (targetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal targetModel {effUseD4f} d bp) (twoStepSieveCostReal targetModel {effUseD4f} k)) ∧
          (dSvp < bp → ∀ d' : ℕ, max (p.n + 1) bp ≤ d' →
            (targetBits : ℝ) ≤ log2CostReal targetModel bp d') :=
  certifyTwoStepTrulyUnbounded_noProg_sound (by omega) ts_pre_ok two_step_lb_cert

"
      | none =>
        if TwoStep.certifyTwoStepAllBpUnbounded params m betaStop dSvp targetBits effUseD4f model tsPrec then
          s!"theorem ts_pre_ok :
    PrimalUSVP.precomputeGuard targetParams {tsPrec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem two_step_lb_cert :
    TwoStep.certifyTwoStepAllBpUnbounded targetParams {m} {betaStop} {dSvp} targetBits {effUseD4f} targetModel {tsPrec} = true := by
  decide +kernel

theorem two_step_lb_real_bound :
    let p := targetParams.normalize {tsPrec}
    let d := {m} + p.n + 1
    let sigmaER := p.xe.stddevReal (p.m.getD p.n)
    let xiR := p.xiReal
    let logVolPerDR := (({m} : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
    let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
    (targetBits : ℝ) ≤ twoStepSieveCostReal targetModel {effUseD4f} {dSvp} ∧
    ∀ bp : ℕ, 2 ≤ bp →
      (bp ≤ {betaStop} →
        ({dSvp} : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ∧
        ∀ k : ℕ, minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ≤ (k : ℝ) →
          (targetBits : ℝ) ≤ twoStepSieveCostReal targetModel {effUseD4f} k) ∧
      ({betaStop} + 1 ≤ bp → bp ≤ {dSvp} →
        ∀ k : ℕ, minSieveDimReal d (logRhfTourReal d (logDeltaReal {betaStop}) bp) logVolPerDR logMR ≤ (k : ℝ) →
          (targetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal targetModel {effUseD4f} d bp) (twoStepSieveCostReal targetModel {effUseD4f} k)) ∧
      ({dSvp} < bp → ∀ d' : ℕ, max (p.n + 1) bp ≤ d' →
        (targetBits : ℝ) ≤ log2CostReal targetModel bp d') :=
  certifyTwoStepAllBpUnbounded_noProg_sound (by omega) ts_pre_ok two_step_lb_cert

"
        else
          s!"theorem ts_pre_ok :
    PrimalUSVP.precomputeGuard targetParams {tsPrec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem two_step_lb_cert :
    TwoStep.certifyTwoStepLowerBound targetParams {m} {betaStop} {dSvp} targetBits {effUseD4f} targetModel {tsPrec} = true := by
  decide +kernel

theorem two_step_lb_real_bound :
    let p := targetParams.normalize {tsPrec}
    let d := {m} + p.n + 1
    let sigmaER := p.xe.stddevReal (p.m.getD p.n)
    let xiR := p.xiReal
    let logVolPerDR := (({m} : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
    let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
    (targetBits : ℝ) ≤ twoStepSieveCostReal targetModel {effUseD4f} {dSvp} ∧
    ({dSvp} : ℝ) ≤ minSieveDimReal d (logDeltaReal {betaStop}) logVolPerDR logMR ∧
    ∀ bp k : ℕ, {betaStop} + 1 ≤ bp → bp ≤ {dSvp} →
      minSieveDimReal d (logRhfTourReal d (logDeltaReal {betaStop}) bp) logVolPerDR logMR ≤ (k : ℝ) →
      twoStepSieveCostReal targetModel {effUseD4f} {dSvp} ≤
        log2AddReal (twoStepBkzCostReal targetModel {effUseD4f} d bp) (twoStepSieveCostReal targetModel {effUseD4f} k) :=
  certifyTwoStepLowerBound_alg4_sound (by omega) ts_pre_ok two_step_lb_cert

"
  let tsAxiom := match twoStepOpt with
    | none => ""
    | some _ => "#print axioms two_step_lb_real_bound\n"
  let usvpFast := hasLinearSlope model && model.progCGuard prec
  let usvpBlock :=
    if !includeCoreUsvp then ""
    else if usvpFast && unboundedD then
      s!"theorem pre_unbounded_d_ok :
    PrimalUSVP.precomputeGuard \{ targetParams with m := none } {prec} = true := by
  decide +kernel

theorem usvp_unbounded_cert :
    PrimalUSVP.certifyLowerBoundTrulyUnbounded targetParams targetModel targetBits true {blockStep} {prec} = true := by
  decide +kernel

theorem usvp_unbounded_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams \{ targetParams with m := none } {prec} pre_unbounded_d_ok
    ∀ beta d : ℕ, 2 ≤ beta →
      max (P.n + 1) beta ≤ d → P.succeeds beta d →
      (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBoundUnboundedD_noProg_sound
    (by decide +kernel) (by omega) pre_unbounded_d_ok usvp_unbounded_cert

"
    else if usvpFast then
      s!"theorem usvp_unbounded_cert :
    PrimalUSVP.certifyLowerBoundTrulyUnbounded targetParams targetModel targetBits false {blockStep} {prec} = true := by
  decide +kernel

theorem usvp_unbounded_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams targetParams {prec} pre_ok
    ∀ beta d : ℕ, 2 ≤ beta →
      PrimalUSVP.validDim P beta d → P.succeeds beta d →
      (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBoundTrulyUnbounded_noProg_sound
    (by decide +kernel) (by omega) pre_ok usvp_unbounded_cert

"
    else if unboundedD then
      s!"theorem pre_unbounded_d_ok :
    PrimalUSVP.precomputeGuard \{ targetParams with m := none } {prec} = true := by
  decide +kernel

theorem usvp_unbounded_cert :
    PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded targetParams targetModel targetBits true {blockStep} {prec} = true := by
  decide +kernel

theorem usvp_unbounded_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams \{ targetParams with m := none } {prec} pre_unbounded_d_ok
    ∀ beta d : ℕ, 2 ≤ beta →
      max (P.n + 1) beta ≤ d → P.succeeds beta d →
      (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBoundAllModelsUnboundedD_sound
    (by omega) pre_unbounded_d_ok usvp_unbounded_cert

"
    else
      s!"theorem usvp_unbounded_cert :
    PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded targetParams targetModel targetBits false {blockStep} {prec} = true := by
  decide +kernel

theorem usvp_unbounded_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams targetParams {prec} pre_ok
    ∀ beta d : ℕ, 2 ≤ beta →
      PrimalUSVP.validDim P beta d → P.succeeds beta d →
      (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded_sound
    (by omega) pre_ok usvp_unbounded_cert

"
  let (bbBlock, bbAxiom) := emitBlockBinaryFreeHintSection params model targetBits true maxBetaGlobal blockStep prec unboundedD
  let usvpAxiom := (if includeCoreUsvp then "#print axioms usvp_unbounded_real_bound\n" else "") ++ bbAxiom
  let gbOmega : Nat := if quantumCert then 1 else 2
  let gbAmpScale : Rat := if quantumCert then 1 / 2 else 1
  let gbGuessScale : Rat := if quantumCert then 1 / 2 else 1
  let (gbBlockBinOk, gbBBNumBlocks, gbBBBlockLen, gbBBHBlockBits) : (Bool × Nat × Nat × Rat) :=
    match pNorm.xs with
    | .blockBinary numBlocks blockLen =>
      if 0 < numBlocks && 2 ≤ blockLen && AroraGB.isDiscreteGaussian pNorm.xe &&
         0 ≤ (pNorm.xe.varianceInterval (pNorm.m.getD pNorm.n) prec).lo then
        let hBlk := ((Interval.ofNat blockLen).log2 prec).lo
        if 0 < hBlk then
          let ok := AroraGB.certifyBlockBinaryTailCutGBLowerBound params numBlocks blockLen
            targetBits hBlk gbGuessScale (gbOmega : Rat) gbAmpScale prec
          (ok, numBlocks, blockLen, hBlk)
        else (false, 0, 0, 0)
      else (false, 0, 0, 0)
    | _ => (false, 0, 0, 0)
  let gbTailCutOk := !includeAroraGB &&
    AroraGB.isDiscreteGaussian pNorm.xe &&
    0 ≤ (pNorm.xe.varianceInterval (pNorm.m.getD pNorm.n) prec).lo &&
    AroraGB.certifyTailCutGaussianAlgebraicLowerBound params targetBits perCoordSplitBits 1 (gbOmega : Rat) gbAmpScale prec
  let gbFiniteTailCutOk := !includeAroraGB && !gbTailCutOk &&
    AroraGB.isDiscreteGaussian pNorm.xe &&
    0 ≤ (pNorm.xe.varianceInterval (pNorm.m.getD pNorm.n) prec).lo &&
    AroraGB.certifyFiniteSampleTailCutGBLowerBound params targetBits perCoordSplitBits 1 (gbOmega : Rat) gbAmpScale none prec
  let gbBoundedPlainOk := includeAroraGB &&
    AroraGB.certifyBoundedLowerBound params targetBits (gbOmega : Rat) none prec
  let gbImport := if includeAroraGB || gbTailCutOk || gbFiniteTailCutOk || gbBlockBinOk then "import FormalProof4FHE.LWE.Estimator.AroraGBTheory\n" else ""
  let anyGuessOk := !includeSupport &&
    Guess.certifyAnySecretGuessLowerBound params targetBits rawSplitHyb quantumCert prec
  let guessDistOk :=
    0 ≤ (pNorm.xe.varianceInterval (pNorm.m.getD 1) prec).lo &&
    Guess.certifyDistinguishLowerBound params targetBits targetProb prec
  let suppImport := if includeSupport || anyGuessOk || guessDistOk then "import FormalProof4FHE.LWE.Estimator.GuessTheory\n" else ""
  let gbFullOk := includeAroraGB &&
    AroraGB.certifySteinerHybridGBFullLowerBound params targetBits perCoordSplitBits 1 (gbOmega : Rat) none prec
  let gbMacaulayOk := includeAroraGB &&
    AroraGB.certifyAssumptionFreeAlgebraicLowerBound params targetBits perCoordSplitBits 1 (gbOmega : Rat) prec
  let gbBlockBinSub :=
    if gbBlockBinOk then
      s!"

theorem arora_gb_block_binary_hblock_cert :
    (({ratLiteral gbBBHBlockBits} : ℚ) : ℝ) ≤ Real.log ({gbBBBlockLen} : ℝ) / Real.log 2 :=
  le_trans
    (by exact_mod_cast (by decide +kernel : ({ratLiteral gbBBHBlockBits} : ℚ) ≤ ((Interval.ofNat {gbBBBlockLen}).log2 {prec}).lo))
    ((Interval.ofNat_contains {gbBBBlockLen}).log2 (by decide +kernel) {prec}).1

set_option maxHeartbeats 0 in
theorem arora_gb_block_binary_tailcut_cert :
    AroraGB.certifyBlockBinaryTailCutGBLowerBound targetParams {gbBBNumBlocks} {gbBBBlockLen} targetBits ({ratLiteral gbBBHBlockBits}) ({ratLiteral gbGuessScale}) {gbOmega} ({ratLiteral gbAmpScale}) {prec} = true := by
  decide +kernel

theorem arora_gb_block_binary_tailcut_real_bound :
    let p := targetParams.normalize {prec}
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    AroraGB.isDiscreteGaussian p.xe = true ∧
      ∀ kGuess B dSolv : ℕ, kGuess ≤ {gbBBNumBlocks} → 2 * B + 1 ≤ dSolv →
        (targetBits : ℝ) ≤
          blockBinaryTailCutAlgebraicCostLowerReal {gbBBNumBlocks} {gbBBBlockLen} kGuess B dSolv
            sigmaE (Real.log ({gbBBBlockLen} : ℝ) / Real.log 2) (({ratLiteral gbGuessScale} : ℚ) : ℝ) (({gbOmega} : ℚ) : ℝ) (({ratLiteral gbAmpScale} : ℚ) : ℝ) ∧
        (targetBits : ℝ) ≤
          blockBinaryTailCutPMFAlgebraicCostLowerReal {gbBBNumBlocks} {gbBBBlockLen} kGuess B dSolv
            sigmaE (Real.log ({gbBBBlockLen} : ℝ) / Real.log 2) (({ratLiteral gbGuessScale} : ℚ) : ℝ) (({gbOmega} : ℚ) : ℝ) (({ratLiteral gbAmpScale} : ℚ) : ℝ) :=
  AroraGB.certifyBlockBinaryTailCutGBLowerBound_sound arora_gb_block_binary_hblock_cert (by decide +kernel) arora_gb_block_binary_tailcut_cert"
    else ""
  let gbBoundedPlainSub :=
    if gbBoundedPlainOk then
      s!"

set_option maxHeartbeats 0 in
theorem arora_gb_bounded_cert :
    AroraGB.certifyBoundedLowerBound targetParams targetBits {gbOmega} none {prec} = true := by
  decide +kernel

theorem arora_gb_bounded_real_bound :
    let p := targetParams.normalize {prec}
    let dLim := min (2 * p.n) 256
    ∃ D : List (ℕ × ℕ), AroraGB.boundedEquations p {prec} = some D ∧
      ∀ dreg : ℕ, AroraGB.isValidRegDegree p.n D dLim dreg →
        (targetBits : ℝ) ≤
          (({gbOmega} : ℚ) : ℝ) * (Real.log ((Nat.choose (p.n + dreg) dreg : ℕ) : ℝ) / Real.log 2) :=
  AroraGB.certifyBoundedLowerBound_sound arora_gb_bounded_cert"
    else ""
  let gbMacaulaySub :=
    if gbMacaulayOk then
      s!"

set_option maxHeartbeats 0 in
theorem arora_gb_assumption_free_cert :
    AroraGB.certifyAssumptionFreeAlgebraicLowerBound targetParams targetBits ({ratLiteral perCoordSplitBits}) 1 {gbOmega} {prec} = true := by
  decide +kernel

theorem arora_gb_assumption_free_real_bound :
    let p := targetParams.normalize {prec}
    let maxVarExp := AroraGB.secretMaxVarExp p.xs
    ∃ a b : ℤ, p.xe.bounds = some (a, b) ∧ 1 ≤ (b - a + 1).toNat ∧
      ∀ kGuess dSolv : ℕ, kGuess ≤ p.n → (b - a + 1).toNat ≤ dSolv →
        (targetBits : ℝ) ≤ (1 : ℝ) * (kGuess : ℝ) * ({realSplitExpr}) +
          (({gbOmega} : ℚ) : ℝ) * (Real.log ((AroraGB.natMonomialCount maxVarExp (p.n - kGuess) dSolv : ℕ) : ℝ) / Real.log 2) :=
  AroraGB.certifyAssumptionFreeAlgebraicLowerBound_sound {splitBridgeProof} arora_gb_assumption_free_cert"
    else ""
  let gbBlock :=
    (if !includeAroraGB then
      if gbTailCutOk then
        s!"
set_option maxHeartbeats 0 in
theorem arora_gb_tailcut_cert :
    AroraGB.certifyTailCutGaussianAlgebraicLowerBound targetParams targetBits ({ratLiteral perCoordSplitBits}) 1 {gbOmega} ({ratLiteral gbAmpScale}) {prec} = true := by
  decide +kernel

theorem arora_gb_tailcut_real_bound :
    let p := targetParams.normalize {prec}
    let maxExpOpt := AroraGB.secretMaxVarExp p.xs
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    AroraGB.isDiscreteGaussian p.xe = true ∧
      ∀ kGuess B dSolv : ℕ, kGuess ≤ p.n → 2 * B + 1 ≤ dSolv →
        (targetBits : ℝ) ≤
          tailCutAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
            sigmaE ({realSplitExpr}) (1 : ℝ) (({gbOmega} : ℚ) : ℝ) (({ratLiteral gbAmpScale} : ℚ) : ℝ) ∧
        (targetBits : ℝ) ≤
          tailCutPMFAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
            sigmaE ({realSplitExpr}) (1 : ℝ) (({gbOmega} : ℚ) : ℝ) (({ratLiteral gbAmpScale} : ℚ) : ℝ) :=
  AroraGB.certifyTailCutGaussianAlgebraicLowerBound_sound {splitBridgeProof} (by decide +kernel) arora_gb_tailcut_cert
"
      else if gbFiniteTailCutOk then
        s!"
set_option maxHeartbeats 0 in
theorem arora_gb_finite_tailcut_cert :
    AroraGB.certifyFiniteSampleTailCutGBLowerBound targetParams targetBits ({ratLiteral perCoordSplitBits}) 1 {gbOmega} ({ratLiteral gbAmpScale}) none {prec} = true := by
  decide +kernel

theorem arora_gb_finite_tailcut_real_bound :
    let p := targetParams.normalize {prec}
    let dLim := min (2 * p.n) 64
    let maxExpOpt := AroraGB.secretMaxVarExp p.xs
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    AroraGB.isDiscreteGaussian p.xe = true ∧
      ∀ kGuess B dSolv : ℕ, kGuess ≤ p.n → 2 * B + 1 ≤ dSolv →
        AroraGB.isValidRegDegree (p.n - kGuess)
          (AroraGB.tailCutBoundedEquationsAt p B (p.n - kGuess) {prec}) dLim dSolv →
        (targetBits : ℝ) ≤
          tailCutAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
            sigmaE ({realSplitExpr}) (1 : ℝ) (({gbOmega} : ℚ) : ℝ) (({ratLiteral gbAmpScale} : ℚ) : ℝ) ∧
        (targetBits : ℝ) ≤
          tailCutPMFAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
            sigmaE ({realSplitExpr}) (1 : ℝ) (({gbOmega} : ℚ) : ℝ) (({ratLiteral gbAmpScale} : ℚ) : ℝ) :=
  AroraGB.certifyFiniteSampleTailCutGBLowerBound_sound {splitBridgeProof} (by decide +kernel) arora_gb_finite_tailcut_cert
"
      else ""
    else if gbFullOk then
      s!"
set_option maxHeartbeats 0 in
theorem arora_gb_cert :
    AroraGB.certifySteinerHybridGBFullLowerBound targetParams targetBits ({ratLiteral perCoordSplitBits}) 1 {gbOmega} none {prec} = true := by
  decide +kernel

theorem arora_gb_real_bound :
    let p := targetParams.normalize {prec}
    let dLim := min (2 * p.n) 64
    let maxVarExp := AroraGB.secretMaxVarExp p.xs
    ∀ kGuess : ℕ, kGuess ≤ p.n →
      ∃ D, AroraGB.boundedEquationsAt p (p.n - kGuess) {prec} = some D ∧
        ∀ dreg : ℕ, AroraGB.isValidRegDegree (p.n - kGuess) D dLim dreg →
          (targetBits : ℝ) ≤ (1 : ℝ) * (kGuess : ℝ) * ({realSplitExpr}) +
            (({gbOmega} : ℚ) : ℝ) * (Real.log ((AroraGB.natMonomialCount maxVarExp (p.n - kGuess) dreg : ℕ) : ℝ) / Real.log 2) :=
  AroraGB.certifySteinerHybridGBFullLowerBound_sound {splitBridgeProof} arora_gb_cert{gbMacaulaySub}{gbBoundedPlainSub}
"
    else
      s!"
set_option maxHeartbeats 0 in
theorem arora_gb_cert :
    AroraGB.certifySteinerHybridGBLowerBound targetParams targetBits ({ratLiteral perCoordSplitBits}) 1 {gbOmega} none {prec} = true := by
  decide +kernel

theorem arora_gb_real_bound :
    let p := targetParams.normalize {prec}
    let dLim := min (2 * p.n) 64
    let maxVarExp := AroraGB.secretMaxVarExp p.xs
    ∀ kGuess : ℕ, kGuess < p.n →
      ∃ D, AroraGB.boundedEquationsAt p (p.n - kGuess) {prec} = some D ∧
        ∀ dreg : ℕ, AroraGB.isValidRegDegree (p.n - kGuess) D dLim dreg →
          (targetBits : ℝ) ≤ (1 : ℝ) * (kGuess : ℝ) * ({realSplitExpr}) +
            (({gbOmega} : ℚ) : ℝ) * (Real.log ((AroraGB.natMonomialCount maxVarExp (p.n - kGuess) dreg : ℕ) : ℝ) / Real.log 2) :=
  AroraGB.certifySteinerHybridGBLowerBound_sound {splitBridgeProof} arora_gb_cert{gbMacaulaySub}{gbBoundedPlainSub}
") ++ gbBlockBinSub
  let gbAxiom :=
    (if includeAroraGB then "#print axioms arora_gb_real_bound\n" else "") ++
    (if gbMacaulayOk then "#print axioms arora_gb_assumption_free_real_bound\n" else "") ++
    (if gbBoundedPlainOk then "#print axioms arora_gb_bounded_real_bound\n" else "") ++
    (if gbTailCutOk then "#print axioms arora_gb_tailcut_real_bound\n" else "") ++
    (if gbFiniteTailCutOk then "#print axioms arora_gb_finite_tailcut_real_bound\n" else "") ++
    (if gbBlockBinOk then "#print axioms arora_gb_block_binary_tailcut_real_bound\n" else "")
  let hybAmpScale : Rat := if quantumCert || model.isQuantum then 1 / 2 else 1
  let probBabaiOk := includePrimalHybrid &&
    PrimalHybrid.certifyProbBabaiHybridUnbounded params model targetBits rawSplitHyb (1 / 2) hybAmpScale true 16 blockStep prec
  let probBabaiSub :=
    if probBabaiOk then
      s!"

set_option maxHeartbeats 0 in
theorem prob_babai_hybrid_unbounded_cert :
    PrimalHybrid.certifyProbBabaiHybridUnbounded targetParams targetModel targetBits ({ratLiteral rawSplitHyb}) (1 / 2) ({ratLiteral hybAmpScale}) true 16 {blockStep} {prec} = true := by
  decide +kernel

theorem prob_babai_hybrid_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    ∀ svpZeta beta d : ℕ,
      svpZeta < p.n → 2 ≤ beta →
      max (p.n - svpZeta + 1) beta ≤ d →
      (targetBits : ℝ) ≤ probBabaiHybridLog2CostReal targetModel beta d svpZeta p.n p.q p.ringDegree
        p.xiReal (p.xe.stddevReal (p.m.getD p.n)) ({realRawSplitExpr}) ((1 / 2 : ℚ) : ℝ) (({ratLiteral hybAmpScale} : ℚ) : ℝ) true :=
  certifyProbBabaiHybridUnbounded_sound
    {rawSplitBridgeProof} (by omega) pre_ok prob_babai_hybrid_unbounded_cert"
    else ""
  let hybBlock :=
    if includePrimalHybrid then
      s!"
set_option maxHeartbeats 0 in
theorem primal_hybrid_unbounded_cert :
    PrimalHybrid.certifyPrimalHybridCompleteUnbounded targetParams targetModel targetBits ({ratLiteral rawSplitHyb}) (1 / 2) true 16 {svpStep} {blockStep} {prec} ({ratLiteral hybAmpScale}) = true := by
  decide +kernel

theorem primal_hybrid_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    (targetBits : ℝ) ≤ primalHybridPureGuessLog2CostReal p.n p.ringDegree
      ({realRawSplitExpr}) ((1 / 2 : ℚ) : ℝ) true (rotScaleReal (({ratLiteral hybAmpScale} : ℚ) : ℝ)) ∧
    ∀ zeta beta svpDim d : ℕ,
      zeta < p.n → 2 ≤ beta → 2 ≤ svpDim →
      max (p.n - zeta + 1) (max beta (svpDim - 1)) ≤ d →
      bddSucceedsReal d (p.n - zeta) p.q beta svpDim p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
      (targetBits : ℝ) ≤ primalHybridLog2CostReal targetModel beta d svpDim zeta p.ringDegree
        ({realRawSplitExpr}) ((1 / 2 : ℚ) : ℝ) true (({ratLiteral hybAmpScale} : ℚ) : ℝ) :=
  certifyPrimalHybridCompleteUnbounded_sound
    {rawSplitBridgeProof} (by omega) pre_ok primal_hybrid_unbounded_cert{probBabaiSub}
"
    else ""
  let hybAxiom :=
    (if includePrimalHybrid then "#print axioms primal_hybrid_unbounded_real_bound\n" else "") ++
    (if probBabaiOk then "#print axioms prob_babai_hybrid_unbounded_real_bound\n" else "")
  let mitmRep0Ok := includeSupport && !quantumCert &&
    Guess.certifyMITMAndRep0LowerBound params targetBits prec
  let qMitmRep0Ok := includeSupport && quantumCert &&
    Guess.certifyQuantumMITMAndRep0LowerBound params targetBits prec
  let mitmRep0Sub :=
    if mitmRep0Ok then
      s!"

set_option maxHeartbeats 0 in
theorem secret_mitm_rep0_cert :
    Guess.certifyMITMAndRep0LowerBound targetParams targetBits {prec} = true := by
  decide +kernel

theorem secret_mitm_rep0_real_bound :
    let p := targetParams.normalize {prec}
    (targetBits : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (exactSupportCardReal p.xs p.n) / Real.log 2) ∧
      (∀ posCnt negCnt : ℕ, p.xs = .sparseTernary posCnt negCnt →
        posCnt + negCnt ≤ p.n ∧
          ∀ eps : ℕ,
            2 * eps ≤ p.n - (posCnt + negCnt) →
            (posCnt - posCnt / 2) + eps + (negCnt - negCnt / 2) + eps ≤ p.n →
            (targetBits : ℝ) ≤
              log2AddReal ((1 / 2 : ℝ) * may21Rep0Log2L1Real p.n posCnt negCnt eps)
                (may21Rep0Log2L1Real p.n posCnt negCnt eps -
                  may21Rep0Log2RReal p.n posCnt negCnt eps)) :=
  Guess.certifyMITMAndRep0LowerBound_sound secret_mitm_rep0_cert

theorem secret_mitm_rep0_card_real_bound :
    let p := targetParams.normalize {prec}
    (targetBits : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (exactSupportCardReal p.xs p.n) / Real.log 2) ∧
      (∀ (posCnt negCnt : ℕ), p.xs = .sparseTernary posCnt negCnt →
        posCnt + negCnt ≤ p.n ∧
          ∀ (s : Fin p.n → ℤ),
            (∀ i : Fin p.n, s i = 1 ∨ s i = -1 ∨ s i = 0) →
            (Finset.univ.filter (fun i => s i = 1)).card = posCnt →
            (Finset.univ.filter (fun i => s i = -1)).card = negCnt →
            ∀ eps : ℕ,
              2 * eps ≤ p.n - (posCnt + negCnt) →
              (posCnt - posCnt / 2) + eps + (negCnt - negCnt / 2) + eps ≤ p.n →
              let log2L1 := Real.log (((may21Rep0HalfSpace p.n
                ((posCnt - posCnt / 2) + eps) ((negCnt - negCnt / 2) + eps)).card : ℕ) : ℝ) /
                  Real.log 2
              let log2R := Real.log (((may21Rep0Fiber s (posCnt / 2) (negCnt / 2) eps).card : ℕ) : ℝ) /
                  Real.log 2
              (targetBits : ℝ) ≤ log2AddReal ((1 / 2 : ℝ) * log2L1) (log2L1 - log2R)) :=
  Guess.certifyMITMAndRep0LowerBound_card_sound secret_mitm_rep0_cert"
    else ""
  let qMitmRep0Sub :=
    if qMitmRep0Ok then
      s!"

set_option maxHeartbeats 0 in
theorem secret_quantum_mitm_rep0_cert :
    Guess.certifyQuantumMITMAndRep0LowerBound targetParams targetBits {prec} = true := by
  decide +kernel

theorem secret_quantum_mitm_rep0_real_bound :
    let p := targetParams.normalize {prec}
    (targetBits : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (exactSupportCardReal p.xs p.n) / Real.log 2) ∧
      (∀ posCnt negCnt : ℕ, p.xs = .sparseTernary posCnt negCnt →
        posCnt + negCnt ≤ p.n ∧
          ∀ eps : ℕ,
            2 * eps ≤ p.n - (posCnt + negCnt) →
            (posCnt - posCnt / 2) + eps + (negCnt - negCnt / 2) + eps ≤ p.n →
            (targetBits : ℝ) ≤
              (1 / 2 : ℝ) *
                log2AddReal ((1 / 2 : ℝ) * may21Rep0Log2L1Real p.n posCnt negCnt eps)
                  (may21Rep0Log2L1Real p.n posCnt negCnt eps -
                    may21Rep0Log2RReal p.n posCnt negCnt eps)) :=
  Guess.certifyQuantumMITMAndRep0LowerBound_sound secret_quantum_mitm_rep0_cert

theorem secret_quantum_mitm_rep0_card_real_bound :
    let p := targetParams.normalize {prec}
    (targetBits : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (exactSupportCardReal p.xs p.n) / Real.log 2) ∧
      (∀ (posCnt negCnt : ℕ), p.xs = .sparseTernary posCnt negCnt →
        posCnt + negCnt ≤ p.n ∧
          ∀ (s : Fin p.n → ℤ),
            (∀ i : Fin p.n, s i = 1 ∨ s i = -1 ∨ s i = 0) →
            (Finset.univ.filter (fun i => s i = 1)).card = posCnt →
            (Finset.univ.filter (fun i => s i = -1)).card = negCnt →
            ∀ eps : ℕ,
              2 * eps ≤ p.n - (posCnt + negCnt) →
              (posCnt - posCnt / 2) + eps + (negCnt - negCnt / 2) + eps ≤ p.n →
              let log2L1 := Real.log (((may21Rep0HalfSpace p.n
                ((posCnt - posCnt / 2) + eps) ((negCnt - negCnt / 2) + eps)).card : ℕ) : ℝ) /
                  Real.log 2
              let log2R := Real.log (((may21Rep0Fiber s (posCnt / 2) (negCnt / 2) eps).card : ℕ) : ℝ) /
                  Real.log 2
              (targetBits : ℝ) ≤
                (1 / 2 : ℝ) * log2AddReal ((1 / 2 : ℝ) * log2L1) (log2L1 - log2R)) :=
  Guess.certifyQuantumMITMAndRep0LowerBound_card_sound secret_quantum_mitm_rep0_cert"
    else ""
  let guessDistSub :=
    if guessDistOk then
      s!"

theorem guess_distinguish_cert :
    Guess.certifyDistinguishLowerBound targetParams targetBits ({ratLiteral targetProb}) {prec} = true := by
  decide +kernel

theorem guess_distinguish_real_bound :
    let p := targetParams.normalize {prec}
    (targetBits : ℝ) ≤
      dualLog2SamplesReal (({ratLiteral targetProb} : ℚ) : ℝ)
        (Real.sqrt (2 * Real.pi) * p.xe.stddevReal (p.m.getD 1) / (p.q : ℝ)) :=
  Guess.certifyDistinguishLowerBound_sound
    (by norm_num) (by norm_num) (by decide +kernel) guess_distinguish_cert
"
    else ""
  let suppBlock :=
    (if includeSupport then
      if quantumCert then
        s!"
set_option maxHeartbeats 0 in
theorem secret_support_cert :
    Guess.certifySupportLowerBound targetParams targetBits true {prec} = true := by
  decide +kernel

theorem secret_support_real_bound :
    let p := targetParams.normalize {prec}
    (targetBits : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (exactSupportCardReal p.xs p.n) / Real.log 2) := by
  simpa using Guess.certifySupportLowerBound_sound secret_support_cert{qMitmRep0Sub}
"
      else
        s!"
set_option maxHeartbeats 0 in
theorem secret_support_cert :
    Guess.certifySupportLowerBound targetParams targetBits false {prec} = true := by
  decide +kernel

theorem secret_support_real_bound :
    let p := targetParams.normalize {prec}
    (targetBits : ℝ) ≤ Real.log (exactSupportCardReal p.xs p.n) / Real.log 2 := by
  simpa using Guess.certifySupportLowerBound_sound secret_support_cert{mitmRep0Sub}
"
    else if anyGuessOk then
      s!"
set_option maxHeartbeats 0 in
theorem secret_any_guess_cert :
    Guess.certifyAnySecretGuessLowerBound targetParams targetBits ({ratLiteral rawSplitHyb}) {quantumCert} {prec} = true := by
  decide +kernel

theorem secret_any_guess_real_bound :
    let p := targetParams.normalize {prec}
    (targetBits : ℝ) ≤
      (if {quantumCert} then (1 / 2 : ℝ) else 1) * (p.n : ℝ) * ({realRawSplitExpr}) :=
  Guess.certifyAnySecretGuessLowerBound_sound {rawSplitBridgeProof} secret_any_guess_cert
"
    else "") ++ guessDistSub
  let suppAxiom :=
    (if includeSupport then "#print axioms secret_support_real_bound\n" else "") ++
    (if mitmRep0Ok then "#print axioms secret_mitm_rep0_real_bound\n#print axioms secret_mitm_rep0_card_real_bound\n" else "") ++
    (if qMitmRep0Ok then "#print axioms secret_quantum_mitm_rep0_real_bound\n#print axioms secret_quantum_mitm_rep0_card_real_bound\n" else "") ++
    (if anyGuessOk then "#print axioms secret_any_guess_real_bound\n" else "") ++
    (if guessDistOk then "#print axioms guess_distinguish_real_bound\n" else "")
  let shanScale : Rat := if quantumCert then 1 / 2 else 1
  let (dualCertBlock, dualRealBlock, shanAxiom) := match amortizedOpt with
    | none =>
      (s!"set_option maxHeartbeats 0 in
theorem dual_unbounded_cert :
    Dual.certifyDualAllModelsTrulyUnbounded targetParams targetModel targetBits ({ratLiteral targetProb}) {blockStep} {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem dual_hybrid_unbounded_cert :
    Dual.certifyDualHybridAllModelsTrulyUnbounded targetParams targetModel targetBits ({ratLiteral perCoordSplitBits}) ({ratLiteral targetProb}) {kStep} {blockStep} {prec} = true := by
  decide +kernel",
       s!"theorem dual_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualLog2CostReal targetModel p.n mUsed beta (({ratLiteral targetProb} : ℚ) : ℝ) rho sigmaS c :=
  certifyDualAllModelsTrulyUnbounded_sound
    (by omega) (by norm_num) (by norm_num)
    (by decide +kernel) dual_unbounded_cert

theorem dual_hybrid_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualHybridLog2CostReal targetModel p.n kLat mUsed beta
        ({realSplitExpr}) (({ratLiteral targetProb} : ℚ) : ℝ) rho sigmaS c :=
  fun kLat beta mUsed rho hk hb2 hm1 hmMax hrho =>
    le_trans
      (certifyDualHybridAllModelsTrulyUnbounded_sound
        (by omega) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) dual_hybrid_unbounded_cert kLat beta mUsed rho hk hb2 hm1 hmMax hrho)
      (dualHybridLog2CostReal_mono_entropy {splitBridgeProof})",
       "")
    | some (hShan, mPen, pExp, rhoMin) =>
      let hasShanReal :=
        0 ≤ (pNorm.xs.varianceInterval pNorm.n prec).lo &&
        hShan ≤ shanScale * max (pNorm.xs.jointMinEntropyBits pNorm.n prec)
          (pNorm.xs.jointShannonLowerBits pNorm.n prec)
      let shanRealThm :=
        if hasShanReal then
          s!"

set_option maxHeartbeats 0 in
theorem shannon_entropy_real_cert :
    (({ratLiteral hShan} : ℚ) : ℝ) ≤
      (({ratLiteral shanScale} : ℚ) : ℝ) *
        (targetParams.normalize {prec}).xs.jointShannonLowerReal (targetParams.normalize {prec}).n := by
  have hmaxR :
      ((max ((targetParams.normalize {prec}).xs.jointMinEntropyBits (targetParams.normalize {prec}).n {prec})
            ((targetParams.normalize {prec}).xs.jointShannonLowerBits (targetParams.normalize {prec}).n {prec}) : ℚ) : ℝ) ≤
        (targetParams.normalize {prec}).xs.jointShannonLowerReal (targetParams.normalize {prec}).n := by
    rw [Rat.cast_max]
    exact max_le
      (le_trans
        (jointMinEntropyBits_le_jointMinEntropyReal (targetParams.normalize {prec}).xs (targetParams.normalize {prec}).n {prec} (by decide +kernel))
        (jointMinEntropyReal_le_jointShannonLowerReal (targetParams.normalize {prec}).xs (targetParams.normalize {prec}).n))
      (jointShannonLowerBits_le_jointShannonLowerReal (targetParams.normalize {prec}).xs (targetParams.normalize {prec}).n {prec} (by decide +kernel))
  have hq : ({ratLiteral hShan} : ℚ) ≤
      ({ratLiteral shanScale} : ℚ) *
        max ((targetParams.normalize {prec}).xs.jointMinEntropyBits (targetParams.normalize {prec}).n {prec})
            ((targetParams.normalize {prec}).xs.jointShannonLowerBits (targetParams.normalize {prec}).n {prec}) := by
    decide +kernel
  have hqR : (({ratLiteral hShan} : ℚ) : ℝ) ≤
      (({ratLiteral shanScale} : ℚ) : ℝ) *
        ((max ((targetParams.normalize {prec}).xs.jointMinEntropyBits (targetParams.normalize {prec}).n {prec})
              ((targetParams.normalize {prec}).xs.jointShannonLowerBits (targetParams.normalize {prec}).n {prec}) : ℚ) : ℝ) := by
    simpa only [Rat.cast_mul] using (show (({ratLiteral hShan} : ℚ) : ℝ) ≤ _ by exact_mod_cast hq)
  exact le_trans hqR (mul_le_mul_of_nonneg_left hmaxR (by norm_num))"
        else ""
      let realShanExpr : String :=
        if hasShanReal then
          s!"(({ratLiteral shanScale} : ℚ) : ℝ) * (p.xs.jointShannonLowerReal p.n)"
        else s!"(({ratLiteral hShan} : ℚ) : ℝ)"
      let shanBridgeProof : String := if hasShanReal then "shannon_entropy_real_cert" else "le_rfl"
      let shanAx :=
        "#print axioms shannon_lower_cert\n" ++
          (if hasShanReal then "#print axioms shannon_entropy_real_cert\n" else "")
      let allRhoDualOk :=
        Dual.certifyDualAllRhoAllModelsTrulyUnbounded params model targetBits pExp 1 targetProb blockStep prec &&
        Dual.certifyDualHybridAllRhoAllModelsTrulyUnbounded params model targetBits perCoordSplitBits hShan mPen pExp 1 targetProb kStep blockStep prec
      if allRhoDualOk then
        (s!"set_option maxHeartbeats 0 in
theorem shannon_lower_cert :
    ({ratLiteral hShan} : Rat) ≤
      ({ratLiteral shanScale} : Rat) *
        max ({ratLiteral rawSplitHyb})
          ((targetParams.normalize {prec}).xs.jointShannonLowerBits (targetParams.normalize {prec}).n {prec}) := by
  decide +kernel{shanRealThm}

set_option maxHeartbeats 0 in
theorem dual_unbounded_cert :
    Dual.certifyDualAllRhoAllModelsTrulyUnbounded targetParams targetModel targetBits ({ratLiteral pExp}) 1 ({ratLiteral targetProb}) {blockStep} {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem dual_hybrid_unbounded_cert :
    Dual.certifyDualHybridAllRhoAllModelsTrulyUnbounded targetParams targetModel targetBits ({ratLiteral perCoordSplitBits}) ({ratLiteral hShan}) ({ratLiteral mPen}) ({ratLiteral pExp}) 1 ({ratLiteral targetProb}) {kStep} {blockStep} {prec} = true := by
  decide +kernel",
         s!"theorem dual_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualLog2CostAmortizedReal targetModel p.n mUsed beta
        (dualEffectivePoolExpReal (({ratLiteral pExp} : ℚ) : ℝ) ((1 : ℚ) : ℝ) rho)
        (({ratLiteral targetProb} : ℚ) : ℝ) rho sigmaS c :=
  fun _ _ _ hb2 hm1 hmMax hrho =>
  certifyDualAllRhoAllModelsTrulyUnbounded_sound
    (by omega) (by norm_num) (by norm_num)
    (by decide +kernel) dual_unbounded_cert hb2 hm1 hmMax hrho

theorem dual_hybrid_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualHybridLog2CostAmortizedReal targetModel p.n kLat mUsed beta
        ({realSplitExpr}) ({realShanExpr})
        (({ratLiteral mPen} : ℚ) : ℝ)
        (dualEffectivePoolExpReal (({ratLiteral pExp} : ℚ) : ℝ) ((1 : ℚ) : ℝ) rho)
        (({ratLiteral targetProb} : ℚ) : ℝ) rho sigmaS c :=
  fun _ _ _ _ hk hb2 hm1 hmMax hrho =>
    le_trans
      (certifyDualHybridAllRhoAllModelsTrulyUnbounded_sound
        (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) dual_hybrid_unbounded_cert hk hb2 hm1 hmMax hrho)
      (dualHybridLog2CostAmortizedReal_mono_entropy {splitBridgeProof} {shanBridgeProof})",
         shanAx)
      else
        (s!"set_option maxHeartbeats 0 in
theorem shannon_lower_cert :
    ({ratLiteral hShan} : Rat) ≤
      ({ratLiteral shanScale} : Rat) *
        max ({ratLiteral rawSplitHyb})
          ((targetParams.normalize {prec}).xs.jointShannonLowerBits (targetParams.normalize {prec}).n {prec}) := by
  decide +kernel{shanRealThm}

set_option maxHeartbeats 0 in
theorem dual_unbounded_cert :
    Dual.certifyDualLowerBoundAmortizedTrulyUnbounded targetParams targetModel targetBits ({ratLiteral pExp}) ({ratLiteral targetProb}) {blockStep} {prec} ({ratLiteral rhoMin}) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem dual_hybrid_unbounded_cert :
    Dual.certifyDualHybridLowerBoundAmortizedTrulyUnbounded targetParams targetModel targetBits ({ratLiteral perCoordSplitBits}) ({ratLiteral hShan}) ({ratLiteral mPen}) ({ratLiteral pExp}) ({ratLiteral targetProb}) {kStep} {blockStep} {prec} ({ratLiteral rhoMin}) = true := by
  decide +kernel",
         s!"theorem dual_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → (({ratLiteral rhoMin} : ℚ) : ℝ) ≤ rho →
      (targetBits : ℝ) ≤ dualLog2CostAmortizedReal targetModel p.n mUsed beta (({ratLiteral pExp} : ℚ) : ℝ) (({ratLiteral targetProb} : ℚ) : ℝ) rho sigmaS c :=
  fun _ _ _ hb2 hm1 hmMax hrho =>
  certifyDualLowerBoundAmortizedAllModelsTrulyUnbounded_sound
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) dual_unbounded_cert hb2 hm1 hmMax hrho

theorem dual_hybrid_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → (({ratLiteral rhoMin} : ℚ) : ℝ) ≤ rho →
      (targetBits : ℝ) ≤ dualHybridLog2CostAmortizedReal targetModel p.n kLat mUsed beta
        ({realSplitExpr}) ({realShanExpr})
        (({ratLiteral mPen} : ℚ) : ℝ) (({ratLiteral pExp} : ℚ) : ℝ)
        (({ratLiteral targetProb} : ℚ) : ℝ) rho sigmaS c :=
  fun _ _ _ _ hk hb2 hm1 hmMax hrho =>
    le_trans
      (certifyDualHybridLowerBoundAmortizedAllModelsTrulyUnbounded_sound
        (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) dual_hybrid_unbounded_cert hk hb2 hm1 hmMax hrho)
      (dualHybridLog2CostAmortizedReal_mono_entropy {splitBridgeProof} {shanBridgeProof})",
         shanAx)
  let rawFolded : Rat := pNorm.xs.foldedModMinEntropyBits pNorm.n prec
  let rawFoldedGe3 : Rat := pNorm.xs.foldedModGe3MinEntropyBits pNorm.n prec
  let foldedBits : Rat := if rawFolded ≤ 0 then 1 / 1000000 else rawFolded
  let foldedGe3Bits : Rat := if rawFoldedGe3 ≤ 0 then 1 / 1000000 else rawFoldedGe3
  let effFoldedBits : Rat := if quantumCert then foldedBits / 2 else foldedBits
  let mslscQuantCap : Rat := if quantumCert then 1 / 2 else 1
  let mslscQuantMin : Rat := min effFoldedBits mslscQuantCap
  let mslscHScale : Rat := if quantumCert then 1 / 2 else 1
  let hasFoldedBridge : Bool :=
    0 ≤ (pNorm.xs.varianceInterval pNorm.n prec).lo && foldedBits ≤ rawFolded
  let hasFoldedCoupledBridge : Bool :=
    hasFoldedBridge && foldedGe3Bits ≤ rawFoldedGe3
  let mslscRhoMin : Rat := if model.sieveRhoLower > 1 then model.sieveRhoLower else 1
  let mslscPoolExp : Rat := 2076 / 10000
  let mslscCoupledOk := includeMSLSCRot &&
    Dual.certifyDualMSLSCRotCoupledAllRhoAllModelsTrulyUnbounded params model targetBits
      foldedBits foldedGe3Bits mslscHScale mslscPoolExp 1 targetProb kStep blockStep prec
  let mslscAllRhoOk := includeMSLSCRot && !mslscCoupledOk &&
    Dual.certifyDualMSLSCRotAllRhoAllModelsTrulyUnbounded params model targetBits mslscQuantMin mslscPoolExp 1 targetProb kStep blockStep prec
  let realFoldedExpr : String :=
    if quantumCert then "((1 / 2 : ℝ) * (p.xs.foldedModMinEntropyReal p.n))"
    else "(p.xs.foldedModMinEntropyReal p.n)"
  let mslscQuantRealExpr : String :=
    if hasFoldedBridge then s!"(min {realFoldedExpr} (({ratLiteral mslscQuantCap} : ℚ) : ℝ))"
    else s!"(({ratLiteral mslscQuantMin} : ℚ) : ℝ)"
  let mslscCoupledBridgeThm : String :=
    if mslscCoupledOk && hasFoldedCoupledBridge then
      s!"
set_option maxHeartbeats 0 in
theorem mslsc_hmod2_real_cert :
    let p := targetParams.normalize {prec}
    (({ratLiteral foldedBits} : ℚ) : ℝ) ≤ p.xs.foldedModMinEntropyReal p.n := by
  intro p
  exact le_trans
    (by exact_mod_cast (by decide +kernel : ({ratLiteral foldedBits} : ℚ) ≤
      (targetParams.normalize {prec}).xs.foldedModMinEntropyBits (targetParams.normalize {prec}).n {prec}))
    (foldedModMinEntropyBits_le_foldedModMinEntropyReal p.xs p.n {prec} (by decide +kernel))

set_option maxHeartbeats 0 in
theorem mslsc_hmodge3_real_cert :
    let p := targetParams.normalize {prec}
    (({ratLiteral foldedGe3Bits} : ℚ) : ℝ) ≤ p.xs.foldedModGe3MinEntropyReal p.n := by
  intro p
  exact le_trans
    (by exact_mod_cast (by decide +kernel : ({ratLiteral foldedGe3Bits} : ℚ) ≤
      (targetParams.normalize {prec}).xs.foldedModGe3MinEntropyBits (targetParams.normalize {prec}).n {prec}))
    (foldedModGe3MinEntropyBits_le_foldedModGe3MinEntropyReal p.xs p.n {prec} (by decide +kernel))
"
    else ""
  let mslscQuantBridgeThm : String :=
    if includeMSLSCRot && !mslscCoupledOk && hasFoldedBridge then
      if quantumCert then
        s!"
set_option maxHeartbeats 0 in
theorem mslsc_quant_entropy_real_cert :
    let p := targetParams.normalize {prec}
    (({ratLiteral mslscQuantMin} : ℚ) : ℝ) ≤
      min ((1 / 2 : ℝ) * (p.xs.foldedModMinEntropyReal p.n)) (({ratLiteral mslscQuantCap} : ℚ) : ℝ) := by
  intro p
  have h1 : (({ratLiteral mslscQuantMin} : ℚ) : ℝ) ≤
      (1 / 2 : ℝ) * ((p.xs.foldedModMinEntropyBits p.n {prec} : ℚ) : ℝ) := by
    have hq : ({ratLiteral mslscQuantMin} : ℚ) ≤
        (1 / 2 : ℚ) * (targetParams.normalize {prec}).xs.foldedModMinEntropyBits (targetParams.normalize {prec}).n {prec} := by
      decide +kernel
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (show (({ratLiteral mslscQuantMin} : ℚ) : ℝ) ≤ _ by exact_mod_cast hq)
  have h2 : (({ratLiteral mslscQuantMin} : ℚ) : ℝ) ≤ (({ratLiteral mslscQuantCap} : ℚ) : ℝ) := by
    exact_mod_cast (by decide +kernel : ({ratLiteral mslscQuantMin} : ℚ) ≤ ({ratLiteral mslscQuantCap} : ℚ))
  exact le_min (le_trans h1 (mul_le_mul_of_nonneg_left
    (foldedModMinEntropyBits_le_foldedModMinEntropyReal p.xs p.n {prec} (by decide +kernel)) (by norm_num))) h2
"
      else
        s!"
set_option maxHeartbeats 0 in
theorem mslsc_quant_entropy_real_cert :
    let p := targetParams.normalize {prec}
    (({ratLiteral mslscQuantMin} : ℚ) : ℝ) ≤
      min (p.xs.foldedModMinEntropyReal p.n) (({ratLiteral mslscQuantCap} : ℚ) : ℝ) := by
  intro p
  have h1 : (({ratLiteral mslscQuantMin} : ℚ) : ℝ) ≤
      ((p.xs.foldedModMinEntropyBits p.n {prec} : ℚ) : ℝ) := by
    exact_mod_cast (by decide +kernel : ({ratLiteral mslscQuantMin} : ℚ) ≤
      (targetParams.normalize {prec}).xs.foldedModMinEntropyBits (targetParams.normalize {prec}).n {prec})
  have h2 : (({ratLiteral mslscQuantMin} : ℚ) : ℝ) ≤ (({ratLiteral mslscQuantCap} : ℚ) : ℝ) := by
    exact_mod_cast (by decide +kernel : ({ratLiteral mslscQuantMin} : ℚ) ≤ ({ratLiteral mslscQuantCap} : ℚ))
  exact le_min (le_trans h1 (foldedModMinEntropyBits_le_foldedModMinEntropyReal p.xs p.n {prec} (by decide +kernel))) h2
"
    else ""
  let mslscQuantBridgeProof : String :=
    if hasFoldedBridge then "mslsc_quant_entropy_real_cert" else "le_rfl"
  let mslscCoupledH2Expr : String :=
    if hasFoldedCoupledBridge then "(p.xs.foldedModMinEntropyReal p.n)" else s!"(({ratLiteral foldedBits} : ℚ) : ℝ)"
  let mslscCoupledHGe3Expr : String :=
    if hasFoldedCoupledBridge then "(p.xs.foldedModGe3MinEntropyReal p.n)" else s!"(({ratLiteral foldedGe3Bits} : ℚ) : ℝ)"
  let mslscCoupledH2Proof : String := if hasFoldedCoupledBridge then "mslsc_hmod2_real_cert" else "le_rfl"
  let mslscCoupledHGe3Proof : String := if hasFoldedCoupledBridge then "mslsc_hmodge3_real_cert" else "le_rfl"
  let mslscBlock :=
    if !includeMSLSCRot then ""
    else if mslscCoupledOk then
      s!"{mslscCoupledBridgeThm}
set_option maxHeartbeats 0 in
theorem dual_ms_lsc_rot_coupled_cert :
    Dual.certifyDualMSLSCRotCoupledAllRhoAllModelsTrulyUnbounded targetParams targetModel targetBits ({ratLiteral foldedBits}) ({ratLiteral foldedGe3Bits}) ({ratLiteral mslscHScale}) ({ratLiteral mslscPoolExp}) 1 ({ratLiteral targetProb}) {kStep} {blockStep} {prec} = true := by
  decide +kernel

theorem dual_ms_lsc_rot_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed pMod : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) →
      1 ≤ rho → 2 ≤ pMod →
      (targetBits : ℝ) ≤ dualMSLSCRotCoupledLog2CostReal targetModel p.n kLat mUsed beta p.ringDegree pMod
        (({ratLiteral mslscHScale} : ℚ) : ℝ) {mslscCoupledH2Expr} {mslscCoupledHGe3Expr}
        (dualEffectivePoolExpReal (({ratLiteral mslscPoolExp} : ℚ) : ℝ) ((1 : ℚ) : ℝ) rho)
        (({ratLiteral targetProb} : ℚ) : ℝ) rho sigmaS c :=
  fun _ _ _ _ _ hk hb2 hm1 hmMax hrho hpMod =>
    certifyDualMSLSCRotCoupledAllRhoAllModelsTrulyUnbounded_sound
      {mslscCoupledH2Proof} {mslscCoupledHGe3Proof}
      (by omega) (by norm_num) (by norm_num)
      (by decide +kernel) dual_ms_lsc_rot_coupled_cert hk hb2 hm1 hmMax hrho hpMod
"
    else if mslscAllRhoOk then
      s!"{mslscQuantBridgeThm}
set_option maxHeartbeats 0 in
theorem dual_ms_lsc_rot_unbounded_cert :
    Dual.certifyDualMSLSCRotAllRhoAllModelsTrulyUnbounded targetParams targetModel targetBits ({ratLiteral mslscQuantMin}) ({ratLiteral mslscPoolExp}) 1 ({ratLiteral targetProb}) {kStep} {blockStep} {prec} = true := by
  decide +kernel

theorem dual_ms_lsc_rot_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) →
      1 ≤ rho →
      (targetBits : ℝ) ≤ dualMSLSCRotLog2CostReal targetModel p.n kLat mUsed beta p.ringDegree
        {mslscQuantRealExpr}
        (dualEffectivePoolExpReal (({ratLiteral mslscPoolExp} : ℚ) : ℝ) ((1 : ℚ) : ℝ) rho)
        (({ratLiteral targetProb} : ℚ) : ℝ) rho sigmaS c :=
  fun _ _ _ _ hk hb2 hm1 hmMax hrho =>
    le_trans
      (certifyDualMSLSCRotAllRhoAllModelsTrulyUnbounded_sound
        (by omega) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) dual_ms_lsc_rot_unbounded_cert hk hb2 hm1 hmMax hrho)
      (dualMSLSCRotLog2CostReal_mono_entropy {mslscQuantBridgeProof})
"
    else
      s!"{mslscQuantBridgeThm}
set_option maxHeartbeats 0 in
theorem dual_ms_lsc_rot_unbounded_cert :
    Dual.certifyDualMSLSCRotTrulyUnbounded targetParams targetModel targetBits ({ratLiteral mslscQuantMin}) ({ratLiteral mslscPoolExp}) ({ratLiteral targetProb}) {kStep} {blockStep} {prec} ({ratLiteral mslscRhoMin}) = true := by
  decide +kernel

theorem dual_ms_lsc_rot_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) →
      (({ratLiteral mslscRhoMin} : ℚ) : ℝ) ≤ rho →
      (targetBits : ℝ) ≤ dualMSLSCRotLog2CostReal targetModel p.n kLat mUsed beta p.ringDegree
        {mslscQuantRealExpr} (({ratLiteral mslscPoolExp} : ℚ) : ℝ)
        (({ratLiteral targetProb} : ℚ) : ℝ) rho sigmaS c :=
  fun _ _ _ _ hk hb2 hm1 hmMax hrho =>
    le_trans
      (certifyDualMSLSCRotAllModelsTrulyUnbounded_sound
        (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) dual_ms_lsc_rot_unbounded_cert hk hb2 hm1 hmMax hrho)
      (dualMSLSCRotLog2CostReal_mono_entropy {mslscQuantBridgeProof})
"
  let mslscAxiom :=
    (if mslscCoupledOk && hasFoldedCoupledBridge then "#print axioms mslsc_hmod2_real_cert\n#print axioms mslsc_hmodge3_real_cert\n"
     else if includeMSLSCRot && !mslscCoupledOk && hasFoldedBridge then "#print axioms mslsc_quant_entropy_real_cert\n"
     else "") ++
    (if includeMSLSCRot then "#print axioms dual_ms_lsc_rot_unbounded_real_bound\n" else "")
  let bannerKind := if quantumCert then "QUANTUM TRULY UNBOUNDED" else "TRULY UNBOUNDED"
  let bkwSplitBits : Rat := if quantumCert then 2 * perCoordSplitBits else perCoordSplitBits
  let bkwVarWidthOk := !quantumCert &&
    CodedBKW.certifyVariableWidthBKWLowerBound params targetBits perCoordSplitBits targetProb prec
  let bkwQVarWidthOk := quantumCert &&
    CodedBKW.certifyQuantumVariableWidthBKWLowerBound params targetBits bkwSplitBits targetProb prec
  let bkwQuantOk := !quantumCert &&
    CodedBKW.certifyQuantizedBKWLowerBound params targetBits perCoordSplitBits targetProb prec
  let bkwQuantCertSub :=
    if bkwQuantOk then
      s!"

set_option maxHeartbeats 0 in
theorem bkw_quantized_cert :
    CodedBKW.certifyQuantizedBKWLowerBound targetParams targetBits ({ratLiteral perCoordSplitBits}) ({ratLiteral targetProb}) {prec} = true := by
  decide +kernel"
    else ""
  let bkwQuantRealSub :=
    if bkwQuantOk then
      s!"

theorem bkw_quantized_real_bound :
    let p := targetParams.normalize {prec}
    ∀ b t pQuant : ℕ, 1 ≤ b → 1 ≤ t → 2 ≤ pQuant →
      (targetBits : ℝ) ≤
        bkwQuantizedLowerCostReal p.n p.q
          (p.xe.varianceReal (p.m.getD p.n)) (p.xs.varianceReal p.n)
          (({ratLiteral targetProb} : ℚ) : ℝ) ({realSplitExpr}) b t pQuant := by
  intro p b t pQuant hb1 ht1 hp2
  refine le_trans (CodedBKW.certifyQuantizedBKWLowerBound_sound
    (by norm_num) (by norm_num) (by decide +kernel) bkw_quantized_cert b t pQuant hb1 ht1 hp2) ?_
  unfold bkwQuantizedLowerCostReal
  exact log2AddReal_mono le_rfl (mul_le_mul_of_nonneg_left {splitBridgeProof} (Nat.cast_nonneg _))"
    else ""
  let bkwKf15Ok :=
    CodedBKW.certifyKF15ProgBKWLowerBound params targetBits bkwSplitBits quantumCert targetProb prec
  let bkwKf15CertSub :=
    if bkwKf15Ok then
      s!"

set_option maxHeartbeats 0 in
theorem bkw_kf15_prog_cert :
    CodedBKW.certifyKF15ProgBKWLowerBound targetParams targetBits ({ratLiteral bkwSplitBits}) {quantumCert} ({ratLiteral targetProb}) {prec} = true := by
  decide +kernel"
    else ""
  let bkwKf15RealSub :=
    if bkwKf15Ok then
      s!"

theorem bkw_kf15_prog_real_bound :
    let p := targetParams.normalize {prec}
    ∀ steps : List (ℕ × ℕ), (∀ bp ∈ steps, 1 ≤ bp.1 ∧ 2 ≤ bp.2) →
      (targetBits : ℝ) ≤
        kf15ProgLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (p.xs.varianceReal p.n) (({ratLiteral targetProb} : ℚ) : ℝ) ({realRawSplitExpr}) {quantumCert} steps :=
  CodedBKW.certifyKF15ProgBKWLowerBound_sound
    {rawSplitBridgeProof} (by norm_num) (by norm_num) (by decide +kernel) bkw_kf15_prog_cert"
    else ""
  let bkwQVarCertSub :=
    if bkwQVarWidthOk then
      s!"

theorem bkw_quantum_variable_width_cert :
    CodedBKW.certifyQuantumVariableWidthBKWLowerBound targetParams targetBits ({ratLiteral bkwSplitBits}) ({ratLiteral targetProb}) {prec} = true := by
  decide +kernel"
    else ""
  let bkwQVarRealSub :=
    if bkwQVarWidthOk then
      s!"

theorem bkw_quantum_variable_width_real_bound :
    let p := targetParams.normalize {prec}
    ∀ steps : List ℕ, (∀ b ∈ steps, 1 ≤ b) →
      (targetBits : ℝ) ≤
        bkwQuantumVariableWidthLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (({ratLiteral targetProb} : ℚ) : ℝ) ({realRawSplitExpr}) steps := by
  intro p steps hsteps
  refine le_trans (CodedBKW.certifyQuantumVariableWidthBKWLowerBound_sound
    (by norm_num) (by norm_num) (by decide +kernel) bkw_quantum_variable_width_cert steps hsteps) ?_
  have hguess : (1 / 2 : ℝ) * (((p.n - steps.sum : ℕ) : ℝ) * (({ratLiteral bkwSplitBits} : ℚ) : ℝ)) ≤
      (1 / 2 : ℝ) * (((p.n - steps.sum : ℕ) : ℝ) * ({realRawSplitExpr})) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left {rawSplitBridgeProof} (Nat.cast_nonneg _)) (by norm_num)
  unfold bkwQuantumVariableWidthLowerCostReal
  cases steps <;> exact log2AddReal_mono le_rfl hguess"
    else ""
  let bkwCertBlock :=
    if quantumCert then
      s!"theorem bkw_cert :
    CodedBKW.certifyQuantumLowerBound targetParams targetBits ({ratLiteral bkwSplitBits}) ({ratLiteral targetProb}) {prec} = true := by
  decide +kernel{bkwQVarCertSub}{bkwKf15CertSub}"
    else if bkwVarWidthOk then
      s!"theorem bkw_cert :
    CodedBKW.certifyLowerBound targetParams targetBits ({ratLiteral perCoordSplitBits}) ({ratLiteral targetProb}) {prec} = true := by
  decide +kernel

theorem bkw_variable_width_cert :
    CodedBKW.certifyVariableWidthBKWLowerBound targetParams targetBits ({ratLiteral perCoordSplitBits}) ({ratLiteral targetProb}) {prec} = true := by
  decide +kernel{bkwQuantCertSub}{bkwKf15CertSub}"
    else
      s!"theorem bkw_cert :
    CodedBKW.certifyLowerBound targetParams targetBits ({ratLiteral perCoordSplitBits}) ({ratLiteral targetProb}) {prec} = true := by
  decide +kernel{bkwQuantCertSub}{bkwKf15CertSub}"
  let bkwRealBlock :=
    if quantumCert then
      s!"theorem bkw_real_bound :
    let p := targetParams.normalize {prec}
    ∀ b t : ℕ, 1 ≤ b → 1 ≤ t →
      (targetBits : ℝ) ≤
        bkwQuantumLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (({ratLiteral targetProb} : ℚ) : ℝ) ({realRawSplitExpr}) b t :=
  fun b t hb1 ht1 =>
    le_trans
      (CodedBKW.certifyQuantumLowerBound_sound
        (by norm_num) (by norm_num) (by decide +kernel) bkw_cert b t hb1 ht1)
      (bkwQuantumLowerCostReal_mono_entropy {rawSplitBridgeProof}){bkwQVarRealSub}{bkwKf15RealSub}"
    else if bkwVarWidthOk then
      s!"theorem bkw_real_bound :
    let p := targetParams.normalize {prec}
    ∀ b t : ℕ, 1 ≤ b → 1 ≤ t →
      (targetBits : ℝ) ≤
        bkwLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (({ratLiteral targetProb} : ℚ) : ℝ) ({realRawSplitExpr}) b t :=
  fun b t hb1 ht1 =>
    le_trans
      (CodedBKW.certifyLowerBound_sound
        (by norm_num) (by norm_num) (by decide +kernel) bkw_cert b t hb1 ht1)
      (bkwLowerCostReal_mono_entropy {rawSplitBridgeProof})

theorem bkw_variable_width_real_bound :
    let p := targetParams.normalize {prec}
    ∀ steps : List ℕ, (∀ b ∈ steps, 1 ≤ b) →
      (targetBits : ℝ) ≤
        bkwVariableWidthLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (({ratLiteral targetProb} : ℚ) : ℝ) ({realSplitExpr}) steps := by
  intro p steps hsteps
  refine le_trans (CodedBKW.certifyVariableWidthBKWLowerBound_sound
    (by norm_num) (by norm_num) (by decide +kernel) bkw_variable_width_cert steps hsteps) ?_
  have hguess : ((p.n - steps.sum : ℕ) : ℝ) * (({ratLiteral perCoordSplitBits} : ℚ) : ℝ) ≤
      ((p.n - steps.sum : ℕ) : ℝ) * ({realSplitExpr}) :=
    mul_le_mul_of_nonneg_left {splitBridgeProof} (Nat.cast_nonneg _)
  unfold bkwVariableWidthLowerCostReal
  cases steps <;> exact log2AddReal_mono le_rfl hguess{bkwQuantRealSub}{bkwKf15RealSub}"
    else
      s!"theorem bkw_real_bound :
    let p := targetParams.normalize {prec}
    ∀ b t : ℕ, 1 ≤ b → 1 ≤ t →
      (targetBits : ℝ) ≤
        bkwLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (({ratLiteral targetProb} : ℚ) : ℝ) ({realRawSplitExpr}) b t :=
  fun b t hb1 ht1 =>
    le_trans
      (CodedBKW.certifyLowerBound_sound
        (by norm_num) (by norm_num) (by decide +kernel) bkw_cert b t hb1 ht1)
      (bkwLowerCostReal_mono_entropy {rawSplitBridgeProof}){bkwQuantRealSub}{bkwKf15RealSub}"
  let bkwVarAxiom :=
    (if bkwVarWidthOk then "#print axioms bkw_variable_width_real_bound\n" else "") ++
    (if bkwQVarWidthOk then "#print axioms bkw_quantum_variable_width_real_bound\n" else "") ++
    (if bkwQuantOk then "#print axioms bkw_quantized_real_bound\n" else "") ++
    (if bkwKf15Ok then "#print axioms bkw_kf15_prog_real_bound\n" else "")
  let bddCertAndReal :=
    if hasLinearSlope model then
      (s!"set_option maxHeartbeats 0 in
theorem bdd_unbounded_cert :
    PrimalHybrid.certifyBDDLowerBoundTrulyUnbounded targetParams targetModel targetBits {unboundedD} {svpStep} {blockStep} {prec} = true := by
  decide +kernel",
       s!"theorem bdd_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    let mEmb := if {unboundedD} then none else p.primalMaxDim {prec}
    ∀ beta svpDim d : ℕ, 2 ≤ beta → 2 ≤ svpDim →
      bddValidDim p.n mEmb beta svpDim d →
      bddSucceedsReal d p.n p.q beta svpDim p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
      (targetBits : ℝ) ≤ bddLog2CostReal targetModel beta d svpDim :=
  certifyBDDLowerBoundTrulyUnbounded_sound
    (by decide +kernel) (by omega) pre_ok bdd_unbounded_cert")
    else
      (s!"set_option maxHeartbeats 0 in
theorem bdd_unbounded_cert :
    PrimalHybrid.certifyBDDLowerBoundAllModelsTrulyUnbounded targetParams targetModel targetBits {unboundedD} {svpStep} {blockStep} {prec} = true := by
  decide +kernel",
       s!"theorem bdd_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    let mEmb := if {unboundedD} then none else p.primalMaxDim {prec}
    ∀ beta svpDim d : ℕ, 2 ≤ beta → 2 ≤ svpDim →
      bddValidDim p.n mEmb beta svpDim d →
      bddSucceedsReal d p.n p.q beta svpDim p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
      (targetBits : ℝ) ≤ bddLog2CostReal targetModel beta d svpDim :=
  certifyBDDLowerBoundAllModelsTrulyUnbounded_sound
    (by omega) pre_ok bdd_unbounded_cert")
  s!"/-
  Auto-generated FormalLWEestimator {bannerKind} End-to-End Security Certificate
  Instance : {name} (n={params.n}, q={params.q})
  Model    : {model.name} (UNBOUNDED ∀ β ≥ 2, ∀ svpDim ≥ 2, unboundedD={unboundedD}, ∀ mUsed ≥ 1, ∀ b ≥ 1, t ≥ 1)
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.TwoStepTheory
import FormalProof4FHE.LWE.Estimator.PrimalUSVPTheory
import FormalProof4FHE.LWE.Estimator.PrimalHybridTheory
import FormalProof4FHE.LWE.Estimator.DualTheory
import FormalProof4FHE.LWE.Estimator.CodedBKWTheory
{gbImport}{suppImport}
open FormalProof4FHE.LWE.Estimator

namespace FormalLWEUnboundedCertificate

set_option maxRecDepth 200000

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

{normBlock}{minEntBlock}theorem pre_ok :
    PrimalUSVP.precomputeGuard targetParams {prec} = true := by
  decide +kernel

{tsBlock}{usvpBlock}{bbBlock}{bddCertAndReal.1}

{dualCertBlock}

{bkwCertBlock}

{bddCertAndReal.2}

{dualRealBlock}

{bkwRealBlock}
{mslscBlock}{hybBlock}{gbBlock}{suppBlock}
{normAxiom}{minEntAxiom}{tsAxiom}{usvpAxiom}{shanAxiom}#print axioms bdd_unbounded_real_bound
#print axioms dual_unbounded_real_bound
#print axioms dual_hybrid_unbounded_real_bound
#print axioms bkw_real_bound
{bkwVarAxiom}{mslscAxiom}{hybAxiom}{gbAxiom}{suppAxiom}
end FormalLWEUnboundedCertificate
"

def lwrParamsLiteral (lwr : LWR.LWRParams) : String :=
  let mStr := match lwr.m with
    | none => "none"
    | some m => s!"some {m}"
  let xsStr := match lwr.xs with
    | none => "none"
    | some d => s!"some ({distLiteral d})"
  let addStr := match lwr.addedNoise with
    | none => "none"
    | some d => s!"some ({distLiteral d})"
  "{" ++ s!" n := {lwr.n}, q := {lwr.q}, p := {lwr.p}, m := {mStr}, offset := ({lwr.offset} : Int), xs := {xsStr}, addedNoise := {addStr}, ringDegree := {lwr.ringDegree}, moduleRank := {lwr.moduleRank}, tag := \"{lwr.tag}\" " ++ "}"

def lwrModeLiteral : LWR.ReductionMode → String
  | .oneUnknown => ".oneUnknown"
  | .moduleOneUnknown => ".moduleOneUnknown"
  | .shortSecret g => s!".shortSecret {g}"
  | .fewMoreUnknowns psi jOpt =>
    let jStr := match jOpt with | none => "none" | some j => s!"some {j}"
    s!".fewMoreUnknowns ({distLiteral psi}) ({jStr})"
  | .sameDimension psi usePartB => s!".sameDimension ({distLiteral psi}) {usePartB}"
  | .heuristicDirect => ".heuristicDirect"

def emitLWRConcreteModeBlock (lwr : LWR.LWRParams) (mode : LWR.ReductionMode) (prec : Nat)
    (canEmitTarget : Bool := false) : (String × String) :=
  match mode with
  | .oneUnknown =>
    if 2 ≤ lwr.p && lwr.p ≤ lwr.q && lwr.q % lwr.p == 0 && 2 ≤ lwr.n then
      let (pmfSub, pmfAx) :=
        if !lwr.hasUniformSecret then ("", "")
        else if lwr.addedNoise.isNone then
          let tgtPmf :=
            if canEmitTarget then
              s!"

set_option maxHeartbeats 0 in
theorem lwr_target_pmf_security_bound \{m : ℕ}
    (D : Matrix (Fin m) (Fin ((targetLWR.n - 1) + 1)) (ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) →
      (Fin m → ZMod targetLWR.p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let n := targetLWR.n - 1
    let k := targetLWR.q / targetLWR.p
    let q := k * targetLWR.p
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → ZMod q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → ZMod targetLWR.p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → Fin k) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin n → ZMod q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (n + 1) → ZMod q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin n) (ZMod q)) (b : Fin m → ZMod q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → ZMod targetLWR.p, ∑ z : Fin n → ZMod q,
        D (rowRepairMatrix A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z) w
    let Exp_LWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ s' : Fin (n + 1) → ZMod q,
        D A' (fun i => roundToZMod q targetLWR.p targetLWR.offset ((A' *ᵥ s') i))
    let Exp_LWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ w : Fin m → ZMod targetLWR.p,
        D A' w
    let Exp_LWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ s : Fin n → ZMod q,
        ∑ idx : Fin m → Fin k,
          D_red A (A *ᵥ s + fun i => ((lwrRoundingErrorZ targetLWR.p targetLWR.offset (idx i) : ℤ) : ZMod q))
    let Exp_LWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ b : Fin m → ZMod q,
        D_red A b
    (|Exp_LWE_Real - Exp_LWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Real - Exp_LWR_Unif| ≤ (2 : ℝ) ^ (-(targetLwrBits : ℝ))) :=
  fun hLwe => lwr_achieved_bits_le_target (lwr_pmf_game_transfer_closed D hD0 hD1 hLwe) (by decide +kernel)"
            else ""
          let tgtPmfAx := if canEmitTarget then "#print axioms lwr_target_pmf_security_bound\n" else ""
          (s!"
section OneUnknownPMF

open scoped Matrix

local instance : NeZero ((targetLWR.q / targetLWR.p) * targetLWR.p) := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
theorem lwr_pmf_game_transfer_closed \{m : ℕ}
    (D : Matrix (Fin m) (Fin ((targetLWR.n - 1) + 1)) (ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) →
      (Fin m → ZMod targetLWR.p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let n := targetLWR.n - 1
    let k := targetLWR.q / targetLWR.p
    let q := k * targetLWR.p
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → ZMod q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → ZMod targetLWR.p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → Fin k) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin n → ZMod q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (n + 1) → ZMod q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin n) (ZMod q)) (b : Fin m → ZMod q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → ZMod targetLWR.p, ∑ z : Fin n → ZMod q,
        D (rowRepairMatrix A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z) w
    let Exp_LWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ s' : Fin (n + 1) → ZMod q,
        D A' (fun i => roundToZMod q targetLWR.p targetLWR.offset ((A' *ᵥ s') i))
    let Exp_LWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ w : Fin m → ZMod targetLWR.p,
        D A' w
    let Exp_LWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ s : Fin n → ZMod q,
        ∑ idx : Fin m → Fin k,
          D_red A (A *ᵥ s + fun i => ((lwrRoundingErrorZ targetLWR.p targetLWR.offset (idx i) : ℤ) : ZMod q))
    let Exp_LWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ b : Fin m → ZMod q,
        D_red A b
    (|Exp_LWE_Real - Exp_LWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Real - Exp_LWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ))) :=
  reduceLWR_oneUnknown_pmf_transfer_closed (lwr := targetLWR) (m := m) (prec := {prec})
    (lweTargetBits := lweTargetBits)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) D hD0 hD1{tgtPmf}

end OneUnknownPMF
",
           "#print axioms lwr_pmf_game_transfer_closed\n" ++ tgtPmfAx)
        else
          let tgtPmf :=
            if canEmitTarget then
              s!"

set_option maxHeartbeats 0 in
theorem lwr_target_pmf_security_bound \{m : ℕ}
    (ψ : (Fin m → ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) → ℝ)
    (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : Fin m → ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p), ψ e' = 1)
    (D : Matrix (Fin m) (Fin ((targetLWR.n - 1) + 1)) (ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) →
      (Fin m → ZMod targetLWR.p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let n := targetLWR.n - 1
    let k := targetLWR.q / targetLWR.p
    let q := k * targetLWR.p
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → ZMod q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → ZMod targetLWR.p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → Fin k) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin n → ZMod q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (n + 1) → ZMod q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin n) (ZMod q)) (b : Fin m → ZMod q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → ZMod targetLWR.p, ∑ z : Fin n → ZMod q,
        D (rowRepairMatrix A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z) w
    let Exp_RLWE_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ s' : Fin (n + 1) → ZMod q,
        ∑ e' : Fin m → ZMod q, ψ e' * D A' (fun i => roundToZMod q targetLWR.p targetLWR.offset ((A' *ᵥ s' + e') i))
    let Exp_RLWE_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ w : Fin m → ZMod targetLWR.p,
        D A' w
    let Exp_LWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ s : Fin n → ZMod q,
        ∑ idx : Fin m → Fin k, ∑ e' : Fin m → ZMod q,
          ψ e' * D_red A (A *ᵥ s + ((fun i => ((lwrRoundingErrorZ targetLWR.p targetLWR.offset (idx i) : ℤ) : ZMod q)) + e'))
    let Exp_LWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ b : Fin m → ZMod q,
        D_red A b
    (|Exp_LWE_Real - Exp_LWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_RLWE_Real - Exp_RLWE_Unif| ≤ (2 : ℝ) ^ (-(targetLwrBits : ℝ))) :=
  fun hLwe => lwr_achieved_bits_le_target
    (lwr_noise_pmf_game_transfer_closed ψ hψ0 hψ1 D hD0 hD1 hLwe) (by decide +kernel)"
            else ""
          let tgtPmfAx := if canEmitTarget then "#print axioms lwr_target_pmf_security_bound\n" else ""
          (s!"
section OneUnknownNoisePMF

open scoped Matrix

local instance : NeZero ((targetLWR.q / targetLWR.p) * targetLWR.p) := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
theorem lwr_noise_pmf_game_transfer_closed \{m : ℕ}
    (ψ : (Fin m → ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) → ℝ)
    (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : Fin m → ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p), ψ e' = 1)
    (D : Matrix (Fin m) (Fin ((targetLWR.n - 1) + 1)) (ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) →
      (Fin m → ZMod targetLWR.p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let n := targetLWR.n - 1
    let k := targetLWR.q / targetLWR.p
    let q := k * targetLWR.p
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → ZMod q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → ZMod targetLWR.p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → Fin k) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin n → ZMod q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (n + 1) → ZMod q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin n) (ZMod q)) (b : Fin m → ZMod q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → ZMod targetLWR.p, ∑ z : Fin n → ZMod q,
        D (rowRepairMatrix A ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b) z) w
    let Exp_RLWE_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ s' : Fin (n + 1) → ZMod q,
        ∑ e' : Fin m → ZMod q, ψ e' * D A' (fun i => roundToZMod q targetLWR.p targetLWR.offset ((A' *ᵥ s' + e') i))
    let Exp_RLWE_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q), ∑ w : Fin m → ZMod targetLWR.p,
        D A' w
    let Exp_LWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ s : Fin n → ZMod q,
        ∑ idx : Fin m → Fin k, ∑ e' : Fin m → ZMod q,
          ψ e' * D_red A (A *ᵥ s + ((fun i => ((lwrRoundingErrorZ targetLWR.p targetLWR.offset (idx i) : ℤ) : ZMod q)) + e'))
    let Exp_LWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin n) (ZMod q), ∑ b : Fin m → ZMod q,
        D_red A b
    (|Exp_LWE_Real - Exp_LWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_RLWE_Real - Exp_RLWE_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ))) :=
  reduceLWR_oneUnknown_noise_pmf_transfer_closed (lwr := targetLWR) (m := m) (prec := {prec})
    (lweTargetBits := lweTargetBits)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ψ hψ0 hψ1 D hD0 hD1{tgtPmf}

end OneUnknownNoisePMF
",
           "#print axioms lwr_noise_pmf_game_transfer_closed\n" ++ tgtPmfAx)
      (s!"
theorem reduction_concrete_stat_bound :
    (1 - (Nat.totient targetLWR.q : ℝ) / (targetLWR.q : ℝ)) ^ (targetLWR.n - 1) ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)) :=
  (reduceLWR_oneUnknown_stat_bound (lwr := targetLWR) (prec := {prec})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2.2.2.2.2

theorem lwr_concrete_advantage_transfer
    \{ε_LWE ε_LWR : ℝ}
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hThm34 : ε_LWR ≤ ε_LWE + (1 - (Nat.totient targetLWR.q : ℝ) / (targetLWR.q : ℝ)) ^ (targetLWR.n - 1))
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ)) :=
  reduceLWR_oneUnknown_transfer_closed (lwr := targetLWR) (prec := {prec})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hLwe hThm34 hLeOne
{pmfSub}",
       "#print axioms reduction_concrete_stat_bound\n#print axioms lwr_concrete_advantage_transfer\n" ++ pmfAx)
    else ("", "")
  | .moduleOneUnknown =>
    if 2 ≤ lwr.p && lwr.p ≤ lwr.q && lwr.q % lwr.p == 0 && 1 < lwr.ringDegree &&
       2 ≤ lwr.moduleRank && lwr.moduleRank * lwr.ringDegree == lwr.n then
      let e := lwr.q.log2
      let r := lwr.ringDegree.log2
      let isTwoPow := 1 ≤ e && 1 ≤ r && lwr.q == 2 ^ e && lwr.ringDegree == 2 ^ r
      let isSingleNttPrime := !isTwoPow && 2 ≤ lwr.q &&
        LWR.smallestPrimeFactor lwr.q == lwr.q && (lwr.q - 1) % (2 * lwr.ringDegree) == 0
      let rnsPrimesOpt := if isTwoPow then none else LWR.oddPrimeFactors lwr.q
      let isRnsNtt := match rnsPrimesOpt with
        | some primes => primes.all (fun p => (p - 1) % (2 * lwr.ringDegree) == 0)
        | none => false
      let (densityThm, densityAx) :=
        if isTwoPow then
          (s!"
theorem ring_nonunit_exact_density_cert :
    let N := 2 ^ {r}
    let idVec := lwrNegacyclicId (ZMod (2 ^ {e})) N
    (∀ f : Fin N → ZMod (2 ^ {e}),
      (∃ g : Fin N → ZMod (2 ^ {e}), lwrNegacyclicMul f g = idVec) ↔
        negacyclicParitySum f = 1) ∧
    ((Nat.card \{f : Fin N → ZMod (2 ^ {e}) //
        ¬ ∃ g : Fin N → ZMod (2 ^ {e}), lwrNegacyclicMul f g = idVec} : ℚ) /
      (Fintype.card (Fin N → ZMod (2 ^ {e})) : ℚ) =
      LWR.ringNonUnitFraction (2 ^ {e}) (2 ^ {r})) :=
  ringNonUnitFraction_two_pow_exact_nonunit_density (by omega) (by omega)
",
           "#print axioms ring_nonunit_exact_density_cert\n")
        else
          match LWR.oddPrimeFactors lwr.q with
          | some primes =>
            let primesStr := "[" ++ String.intercalate ", " (primes.map toString) ++ "]"
            (s!"
def rnsPrimes : List ℕ := {primesStr}

theorem rnsPrimes_spec :
    2 ≤ rnsPrimes.length ∧
    rnsPrimes.Pairwise (· < ·) ∧
    (∀ p ∈ rnsPrimes, p.Prime ∧ 2 < p) ∧
    rnsPrimes.prod = targetLWR.q :=
  (oddPrimeFactors_spec targetLWR.q rnsPrimes).mp (by decide +kernel)

theorem ring_nonunit_rns_density_cert
    \{R_q : Type} [CommRing R_q] [Fintype R_q] [DecidablePred (IsUnit : R_q → Prop)]
    (φ : R_q ≃+* ∀ i : Fin rnsPrimes.length, (Fin targetLWR.ringDegree → ZMod (rnsPrimes.get i))) :
    ((Fintype.card \{x : R_q // ¬ IsUnit x} : ℚ) / (Fintype.card R_q : ℚ)) =
      1 - (∏ i : Fin rnsPrimes.length, (1 - 1 / (rnsPrimes.get i : ℚ))) ^ targetLWR.ringDegree ∧
    ((Fintype.card \{x : R_q // ¬ IsUnit x} : ℚ) / (Fintype.card R_q : ℚ)) ≤
      LWR.ringNonUnitFraction targetLWR.q targetLWR.ringDegree := by
  obtain ⟨hLen, hPw, hPrimes, hProd⟩ := rnsPrimes_spec
  rw [← hProd]
  exact ringNonUnitFraction_multi_prime_ntt_sound (hPw.imp ne_of_lt) hLen hPrimes φ
",
             "#print axioms ring_nonunit_rns_density_cert\n")
          | none =>
            if isSingleNttPrime then
              (s!"
theorem ring_nonunit_ntt_prime_density_cert
    \{R_q : Type} [CommRing R_q] [Fintype R_q] [DecidablePred (IsUnit : R_q → Prop)]
    (φ : R_q ≃+* (Fin targetLWR.ringDegree → ZMod targetLWR.q)) :
    ((Fintype.card \{x : R_q // ¬ IsUnit x} : ℚ) / (Fintype.card R_q : ℚ)) =
      1 - (1 - 1 / (targetLWR.q : ℚ)) ^ targetLWR.ringDegree ∧
    ((Fintype.card \{x : R_q // ¬ IsUnit x} : ℚ) / (Fintype.card R_q : ℚ)) ≤
      LWR.ringNonUnitFraction targetLWR.q targetLWR.ringDegree := by
  have hqPrime : targetLWR.q.Prime := by
    have h := (smallestPrimeFactor_prime (by decide +kernel : 2 ≤ targetLWR.q)).1
    rwa [(by decide +kernel : LWR.smallestPrimeFactor targetLWR.q = targetLWR.q)] at h
  exact ringNonUnitFraction_ntt_prime_sound hqPrime (by decide +kernel) (by decide +kernel) φ
",
               "#print axioms ring_nonunit_ntt_prime_density_cert\n")
            else ("", "")
      let (modPmfThm, modPmfAx) :=
        if !(lwr.addedNoise.isNone && lwr.hasUniformSecret) then ("", "")
        else if isTwoPow then
          let tgtPmf :=
            if canEmitTarget then
              s!"

set_option maxHeartbeats 0 in
theorem lwr_target_pmf_security_bound \{m : ℕ}
    (D : (Matrix (Fin m) (Fin ((targetLWR.moduleRank - 1) + 1)) (LWRNegacyclicRing targetLWR.q targetLWR.ringDegree) ×
      (Fin m → Fin targetLWR.ringDegree → ZMod targetLWR.p)) → ℝ)
    (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∀ x, D x ≤ 1) :
    let R_q := LWRNegacyclicRing targetLWR.q targetLWR.ringDegree
    let R_p := Fin targetLWR.ringDegree → ZMod targetLWR.p
    let mult := targetLWR.q / targetLWR.p
    let ErrIdx := Fin targetLWR.ringDegree → Fin mult
    let k := targetLWR.moduleRank - 1
    let roundFn (x : R_q) : R_p := fun j => roundToZMod targetLWR.q targetLWR.p targetLWR.offset (x.coeffs j)
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod targetLWR.q) * ((w j).val : ZMod targetLWR.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ targetLWR.p targetLWR.offset (idx j) : ℤ) : ZMod targetLWR.q)⟩
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → R_q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → R_p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → ErrIdx) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin k → R_q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (k + 1) → R_q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin k) R_q) (b : Fin m → R_q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
        D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w)
    let Exp_MLWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ s' : Fin (k + 1) → R_q,
        D (A', fun i => roundFn ((A' *ᵥ s') i))
    let Exp_MLWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ w : Fin m → R_p,
        D (A', w)
    let Exp_MLWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ s : Fin k → R_q,
        ∑ idx : Fin m → ErrIdx,
          D_red A (A *ᵥ s + fun i => errMap (idx i))
    let Exp_MLWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ b : Fin m → R_q,
        D_red A b
    (|Exp_MLWE_Real - Exp_MLWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_MLWR_Real - Exp_MLWR_Unif| ≤ (2 : ℝ) ^ (-(targetLwrBits : ℝ))) :=
  fun hLwe => lwr_achieved_bits_le_target
    (mlwr_two_pow_pmf_game_transfer_closed D hD0 hD1 hLwe) (by decide +kernel)"
            else ""
          let tgtPmfAx := if canEmitTarget then "#print axioms lwr_target_pmf_security_bound\n" else ""
          (s!"
section ModuleOneUnknownPMF

open scoped Matrix

local instance : NeZero targetLWR.q := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩
noncomputable local instance : DecidablePred (IsUnit : LWRNegacyclicRing targetLWR.q targetLWR.ringDegree → Prop) :=
  Classical.decPred _

set_option maxHeartbeats 0 in
theorem mlwr_two_pow_pmf_game_transfer_closed \{m : ℕ}
    (D : (Matrix (Fin m) (Fin ((targetLWR.moduleRank - 1) + 1)) (LWRNegacyclicRing targetLWR.q targetLWR.ringDegree) ×
      (Fin m → Fin targetLWR.ringDegree → ZMod targetLWR.p)) → ℝ)
    (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∀ x, D x ≤ 1) :
    let R_q := LWRNegacyclicRing targetLWR.q targetLWR.ringDegree
    let R_p := Fin targetLWR.ringDegree → ZMod targetLWR.p
    let mult := targetLWR.q / targetLWR.p
    let ErrIdx := Fin targetLWR.ringDegree → Fin mult
    let k := targetLWR.moduleRank - 1
    let roundFn (x : R_q) : R_p := fun j => roundToZMod targetLWR.q targetLWR.p targetLWR.offset (x.coeffs j)
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod targetLWR.q) * ((w j).val : ZMod targetLWR.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ targetLWR.p targetLWR.offset (idx j) : ℤ) : ZMod targetLWR.q)⟩
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → R_q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → R_p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → ErrIdx) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin k → R_q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (k + 1) → R_q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin k) R_q) (b : Fin m → R_q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
        D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w)
    let Exp_MLWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ s' : Fin (k + 1) → R_q,
        D (A', fun i => roundFn ((A' *ᵥ s') i))
    let Exp_MLWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ w : Fin m → R_p,
        D (A', w)
    let Exp_MLWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ s : Fin k → R_q,
        ∑ idx : Fin m → ErrIdx,
          D_red A (A *ᵥ s + fun i => errMap (idx i))
    let Exp_MLWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ b : Fin m → R_q,
        D_red A b
    (|Exp_MLWE_Real - Exp_MLWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_MLWR_Real - Exp_MLWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ))) :=
  reduceLWR_moduleOneUnknown_two_pow_pmf_transfer_closed (lwr := targetLWR) (e := {e}) (r := {r})
    (m := m) (prec := {prec}) (lweTargetBits := lweTargetBits)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    D hD0 hD1{tgtPmf}

end ModuleOneUnknownPMF
",
           "#print axioms mlwr_two_pow_pmf_game_transfer_closed\n" ++ tgtPmfAx)
        else if isSingleNttPrime then
          let tgtPmf :=
            if canEmitTarget then
              s!"

set_option maxHeartbeats 0 in
theorem lwr_target_pmf_security_bound \{m : ℕ}
    (D : (Matrix (Fin m) (Fin ((targetLWR.moduleRank - 1) + 1)) (LWRNegacyclicRing targetLWR.q targetLWR.ringDegree) ×
      (Fin m → Fin targetLWR.ringDegree → ZMod targetLWR.p)) → ℝ)
    (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∀ x, D x ≤ 1) :
    let R_q := LWRNegacyclicRing targetLWR.q targetLWR.ringDegree
    let R_p := Fin targetLWR.ringDegree → ZMod targetLWR.p
    let mult := targetLWR.q / targetLWR.p
    let ErrIdx := Fin targetLWR.ringDegree → Fin mult
    let k := targetLWR.moduleRank - 1
    let roundFn (x : R_q) : R_p := fun j => roundToZMod targetLWR.q targetLWR.p targetLWR.offset (x.coeffs j)
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod targetLWR.q) * ((w j).val : ZMod targetLWR.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ targetLWR.p targetLWR.offset (idx j) : ℤ) : ZMod targetLWR.q)⟩
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → R_q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → R_p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → ErrIdx) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin k → R_q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (k + 1) → R_q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin k) R_q) (b : Fin m → R_q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
        D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w)
    let Exp_MLWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ s' : Fin (k + 1) → R_q,
        D (A', fun i => roundFn ((A' *ᵥ s') i))
    let Exp_MLWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ w : Fin m → R_p,
        D (A', w)
    let Exp_MLWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ s : Fin k → R_q,
        ∑ idx : Fin m → ErrIdx,
          D_red A (A *ᵥ s + fun i => errMap (idx i))
    let Exp_MLWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ b : Fin m → R_q,
        D_red A b
    (|Exp_MLWE_Real - Exp_MLWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_MLWR_Real - Exp_MLWR_Unif| ≤ (2 : ℝ) ^ (-(targetLwrBits : ℝ))) :=
  fun hLwe => lwr_achieved_bits_le_target
    (mlwr_ntt_prime_pmf_game_transfer_closed D hD0 hD1 hLwe) (by decide +kernel)"
            else ""
          let tgtPmfAx := if canEmitTarget then "#print axioms lwr_target_pmf_security_bound\n" else ""
          (s!"
section ModuleOneUnknownPMF

open scoped Matrix

local instance : NeZero targetLWR.q := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩
noncomputable local instance : DecidablePred (IsUnit : LWRNegacyclicRing targetLWR.q targetLWR.ringDegree → Prop) :=
  Classical.decPred _

set_option maxHeartbeats 0 in
theorem mlwr_ntt_prime_pmf_game_transfer_closed \{m : ℕ}
    (D : (Matrix (Fin m) (Fin ((targetLWR.moduleRank - 1) + 1)) (LWRNegacyclicRing targetLWR.q targetLWR.ringDegree) ×
      (Fin m → Fin targetLWR.ringDegree → ZMod targetLWR.p)) → ℝ)
    (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∀ x, D x ≤ 1) :
    let R_q := LWRNegacyclicRing targetLWR.q targetLWR.ringDegree
    let R_p := Fin targetLWR.ringDegree → ZMod targetLWR.p
    let mult := targetLWR.q / targetLWR.p
    let ErrIdx := Fin targetLWR.ringDegree → Fin mult
    let k := targetLWR.moduleRank - 1
    let roundFn (x : R_q) : R_p := fun j => roundToZMod targetLWR.q targetLWR.p targetLWR.offset (x.coeffs j)
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod targetLWR.q) * ((w j).val : ZMod targetLWR.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ targetLWR.p targetLWR.offset (idx j) : ℤ) : ZMod targetLWR.q)⟩
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → R_q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → R_p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → ErrIdx) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin k → R_q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (k + 1) → R_q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin k) R_q) (b : Fin m → R_q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
        D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w)
    let Exp_MLWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ s' : Fin (k + 1) → R_q,
        D (A', fun i => roundFn ((A' *ᵥ s') i))
    let Exp_MLWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ w : Fin m → R_p,
        D (A', w)
    let Exp_MLWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ s : Fin k → R_q,
        ∑ idx : Fin m → ErrIdx,
          D_red A (A *ᵥ s + fun i => errMap (idx i))
    let Exp_MLWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ b : Fin m → R_q,
        D_red A b
    (|Exp_MLWE_Real - Exp_MLWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_MLWR_Real - Exp_MLWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ))) :=
  reduceLWR_moduleOneUnknown_ntt_prime_pmf_transfer_closed (lwr := targetLWR)
    (m := m) (prec := {prec}) (lweTargetBits := lweTargetBits)
    (by
      have h := (smallestPrimeFactor_prime (by decide +kernel : 2 ≤ targetLWR.q)).1
      rwa [(by decide +kernel : LWR.smallestPrimeFactor targetLWR.q = targetLWR.q)] at h)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    D hD0 hD1{tgtPmf}

end ModuleOneUnknownPMF
",
           "#print axioms mlwr_ntt_prime_pmf_game_transfer_closed\n" ++ tgtPmfAx)
        else if isRnsNtt then
          let primesStr := match rnsPrimesOpt with
            | some primes => "[" ++ String.intercalate ", " (primes.map toString) ++ "]"
            | none => "[]"
          let tgtPmf :=
            if canEmitTarget then
              s!"

set_option maxHeartbeats 0 in
theorem lwr_target_pmf_security_bound \{m : ℕ}
    (D : (Matrix (Fin m) (Fin ((targetLWR.moduleRank - 1) + 1)) (LWRNegacyclicRing targetLWR.q targetLWR.ringDegree) ×
      (Fin m → Fin targetLWR.ringDegree → ZMod targetLWR.p)) → ℝ)
    (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∀ x, D x ≤ 1) :
    let R_q := LWRNegacyclicRing targetLWR.q targetLWR.ringDegree
    let R_p := Fin targetLWR.ringDegree → ZMod targetLWR.p
    let mult := targetLWR.q / targetLWR.p
    let ErrIdx := Fin targetLWR.ringDegree → Fin mult
    let k := targetLWR.moduleRank - 1
    let roundFn (x : R_q) : R_p := fun j => roundToZMod targetLWR.q targetLWR.p targetLWR.offset (x.coeffs j)
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod targetLWR.q) * ((w j).val : ZMod targetLWR.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ targetLWR.p targetLWR.offset (idx j) : ℤ) : ZMod targetLWR.q)⟩
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → R_q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → R_p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → ErrIdx) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin k → R_q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (k + 1) → R_q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin k) R_q) (b : Fin m → R_q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
        D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w)
    let Exp_MLWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ s' : Fin (k + 1) → R_q,
        D (A', fun i => roundFn ((A' *ᵥ s') i))
    let Exp_MLWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ w : Fin m → R_p,
        D (A', w)
    let Exp_MLWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ s : Fin k → R_q,
        ∑ idx : Fin m → ErrIdx,
          D_red A (A *ᵥ s + fun i => errMap (idx i))
    let Exp_MLWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ b : Fin m → R_q,
        D_red A b
    (|Exp_MLWE_Real - Exp_MLWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_MLWR_Real - Exp_MLWR_Unif| ≤ (2 : ℝ) ^ (-(targetLwrBits : ℝ))) :=
  fun hLwe => lwr_achieved_bits_le_target
    (mlwr_rns_pmf_game_transfer_closed D hD0 hD1 hLwe) (by decide +kernel)"
            else ""
          let tgtPmfAx := if canEmitTarget then "#print axioms lwr_target_pmf_security_bound\n" else ""
          (s!"
section ModuleOneUnknownPMF

open scoped Matrix

local instance : NeZero targetLWR.q := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩
noncomputable local instance : DecidablePred (IsUnit : LWRNegacyclicRing targetLWR.q targetLWR.ringDegree → Prop) :=
  Classical.decPred _

set_option maxHeartbeats 0 in
theorem mlwr_rns_pmf_game_transfer_closed \{m : ℕ}
    (D : (Matrix (Fin m) (Fin ((targetLWR.moduleRank - 1) + 1)) (LWRNegacyclicRing targetLWR.q targetLWR.ringDegree) ×
      (Fin m → Fin targetLWR.ringDegree → ZMod targetLWR.p)) → ℝ)
    (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∀ x, D x ≤ 1) :
    let R_q := LWRNegacyclicRing targetLWR.q targetLWR.ringDegree
    let R_p := Fin targetLWR.ringDegree → ZMod targetLWR.p
    let mult := targetLWR.q / targetLWR.p
    let ErrIdx := Fin targetLWR.ringDegree → Fin mult
    let k := targetLWR.moduleRank - 1
    let roundFn (x : R_q) : R_p := fun j => roundToZMod targetLWR.q targetLWR.p targetLWR.offset (x.coeffs j)
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod targetLWR.q) * ((w j).val : ZMod targetLWR.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ targetLWR.p targetLWR.offset (idx j) : ℤ) : ZMod targetLWR.q)⟩
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → R_q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → R_p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → ErrIdx) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin k → R_q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (k + 1) → R_q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin k) R_q) (b : Fin m → R_q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
        D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w)
    let Exp_MLWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ s' : Fin (k + 1) → R_q,
        D (A', fun i => roundFn ((A' *ᵥ s') i))
    let Exp_MLWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ w : Fin m → R_p,
        D (A', w)
    let Exp_MLWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ s : Fin k → R_q,
        ∑ idx : Fin m → ErrIdx,
          D_red A (A *ᵥ s + fun i => errMap (idx i))
    let Exp_MLWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ b : Fin m → R_q,
        D_red A b
    (|Exp_MLWE_Real - Exp_MLWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_MLWR_Real - Exp_MLWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ))) :=
  reduceLWR_moduleOneUnknown_rns_pmf_transfer_closed (lwr := targetLWR) (primes := {primesStr})
    (m := m) (prec := {prec}) (lweTargetBits := lweTargetBits)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    D hD0 hD1{tgtPmf}

end ModuleOneUnknownPMF
",
           "#print axioms mlwr_rns_pmf_game_transfer_closed\n" ++ tgtPmfAx)
        else
          let tgtPmf :=
            if canEmitTarget then
              s!"

set_option maxHeartbeats 0 in
theorem lwr_target_pmf_security_bound \{m : ℕ}
    (hRingNonUnit :
      (Fintype.card \{r : LWRNegacyclicRing targetLWR.q targetLWR.ringDegree // ¬ IsUnit r} : ℝ) /
        (Fintype.card (LWRNegacyclicRing targetLWR.q targetLWR.ringDegree) : ℝ) ≤
        (LWR.ringNonUnitFraction targetLWR.q targetLWR.ringDegree : ℝ))
    (D : (Matrix (Fin m) (Fin ((targetLWR.moduleRank - 1) + 1)) (LWRNegacyclicRing targetLWR.q targetLWR.ringDegree) ×
      (Fin m → Fin targetLWR.ringDegree → ZMod targetLWR.p)) → ℝ)
    (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∀ x, D x ≤ 1) :
    let R_q := LWRNegacyclicRing targetLWR.q targetLWR.ringDegree
    let R_p := Fin targetLWR.ringDegree → ZMod targetLWR.p
    let mult := targetLWR.q / targetLWR.p
    let ErrIdx := Fin targetLWR.ringDegree → Fin mult
    let k := targetLWR.moduleRank - 1
    let roundFn (x : R_q) : R_p := fun j => roundToZMod targetLWR.q targetLWR.p targetLWR.offset (x.coeffs j)
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod targetLWR.q) * ((w j).val : ZMod targetLWR.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ targetLWR.p targetLWR.offset (idx j) : ℤ) : ZMod targetLWR.q)⟩
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → R_q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → R_p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → ErrIdx) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin k → R_q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (k + 1) → R_q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin k) R_q) (b : Fin m → R_q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
        D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w)
    let Exp_MLWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ s' : Fin (k + 1) → R_q,
        D (A', fun i => roundFn ((A' *ᵥ s') i))
    let Exp_MLWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ w : Fin m → R_p,
        D (A', w)
    let Exp_MLWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ s : Fin k → R_q,
        ∑ idx : Fin m → ErrIdx,
          D_red A (A *ᵥ s + fun i => errMap (idx i))
    let Exp_MLWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ b : Fin m → R_q,
        D_red A b
    (|Exp_MLWE_Real - Exp_MLWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_MLWR_Real - Exp_MLWR_Unif| ≤ (2 : ℝ) ^ (-(targetLwrBits : ℝ))) :=
  fun hLwe => lwr_achieved_bits_le_target
    (mlwr_negacyclic_pmf_game_transfer_closed hRingNonUnit D hD0 hD1 hLwe) (by decide +kernel)"
            else ""
          let tgtPmfAx := if canEmitTarget then "#print axioms lwr_target_pmf_security_bound\n" else ""
          (s!"
section ModuleOneUnknownPMF

open scoped Matrix

local instance : NeZero targetLWR.q := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩
noncomputable local instance : DecidablePred (IsUnit : LWRNegacyclicRing targetLWR.q targetLWR.ringDegree → Prop) :=
  Classical.decPred _

set_option maxHeartbeats 0 in
theorem mlwr_negacyclic_pmf_game_transfer_closed \{m : ℕ}
    (hRingNonUnit :
      (Fintype.card \{r : LWRNegacyclicRing targetLWR.q targetLWR.ringDegree // ¬ IsUnit r} : ℝ) /
        (Fintype.card (LWRNegacyclicRing targetLWR.q targetLWR.ringDegree) : ℝ) ≤
        (LWR.ringNonUnitFraction targetLWR.q targetLWR.ringDegree : ℝ))
    (D : (Matrix (Fin m) (Fin ((targetLWR.moduleRank - 1) + 1)) (LWRNegacyclicRing targetLWR.q targetLWR.ringDegree) ×
      (Fin m → Fin targetLWR.ringDegree → ZMod targetLWR.p)) → ℝ)
    (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∀ x, D x ≤ 1) :
    let R_q := LWRNegacyclicRing targetLWR.q targetLWR.ringDegree
    let R_p := Fin targetLWR.ringDegree → ZMod targetLWR.p
    let mult := targetLWR.q / targetLWR.p
    let ErrIdx := Fin targetLWR.ringDegree → Fin mult
    let k := targetLWR.moduleRank - 1
    let roundFn (x : R_q) : R_p := fun j => roundToZMod targetLWR.q targetLWR.p targetLWR.offset (x.coeffs j)
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod targetLWR.q) * ((w j).val : ZMod targetLWR.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ targetLWR.p targetLWR.offset (idx j) : ℤ) : ZMod targetLWR.q)⟩
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → R_q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → R_p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → ErrIdx) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin k → R_q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (k + 1) → R_q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin k) R_q) (b : Fin m → R_q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
        D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w)
    let Exp_MLWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ s' : Fin (k + 1) → R_q,
        D (A', fun i => roundFn ((A' *ᵥ s') i))
    let Exp_MLWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ w : Fin m → R_p,
        D (A', w)
    let Exp_MLWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ s : Fin k → R_q,
        ∑ idx : Fin m → ErrIdx,
          D_red A (A *ᵥ s + fun i => errMap (idx i))
    let Exp_MLWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ b : Fin m → R_q,
        D_red A b
    (|Exp_MLWE_Real - Exp_MLWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_MLWR_Real - Exp_MLWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ))) :=
  reduceLWR_moduleOneUnknown_negacyclic_pmf_transfer_closed (lwr := targetLWR)
    (m := m) (prec := {prec}) (lweTargetBits := lweTargetBits)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hRingNonUnit D hD0 hD1{tgtPmf}

set_option maxHeartbeats 0 in
theorem mlwr_pmf_game_transfer_closed
    \{R_q R_p ErrIdx : Type*} [CommRing R_q] [Fintype R_q] [DecidableEq R_q]
    [DecidablePred (IsUnit : R_q → Prop)] [Fintype R_p] [Fintype ErrIdx]
    \{m : ℕ}
    (roundFn : R_q → R_p) (scaleW : R_p → R_q) (errMap : ErrIdx → R_q)
    (hTilingBij : Function.Bijective (fun wi : R_p × ErrIdx => scaleW wi.1 - errMap wi.2))
    (hTilingRound : ∀ w idx, roundFn (scaleW w - errMap idx) = w)
    (hRingNonUnit :
      (Fintype.card \{r : R_q // ¬ IsUnit r} : ℝ) / (Fintype.card R_q : ℝ) ≤
        (LWR.ringNonUnitFraction targetLWR.q targetLWR.ringDegree : ℝ))
    (D : (Matrix (Fin m) (Fin ((targetLWR.moduleRank - 1) + 1)) R_q × (Fin m → R_p)) → ℝ)
    (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∀ x, D x ≤ 1) :
    let k := targetLWR.moduleRank - 1
    let N_A : ℝ := (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ)
    let N_A' : ℝ := (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ)
    let N_b : ℝ := (Fintype.card (Fin m → R_q) : ℝ)
    let N_w : ℝ := (Fintype.card (Fin m → R_p) : ℝ)
    let N_e : ℝ := (Fintype.card (Fin m → ErrIdx) : ℝ)
    let N_s : ℝ := (Fintype.card (Fin k → R_q) : ℝ)
    let N_s' : ℝ := (Fintype.card (Fin (k + 1) → R_q) : ℝ)
    let D_red (A : Matrix (Fin m) (Fin k) R_q) (b : Fin m → R_q) : ℝ :=
      (1 / (N_w * N_s)) * ∑ w : Fin m → R_p, ∑ z : Fin k → R_q,
        D (mlwrRowRepairMatrix A ((fun i => scaleW (w i)) - b) z, w)
    let Exp_MLWR_Real : ℝ :=
      (1 / (N_A' * N_s')) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ s' : Fin (k + 1) → R_q,
        D (A', fun i => roundFn ((A' *ᵥ s') i))
    let Exp_MLWR_Unif : ℝ :=
      (1 / (N_A' * N_w)) * ∑ A' : Matrix (Fin m) (Fin (k + 1)) R_q, ∑ w : Fin m → R_p,
        D (A', w)
    let Exp_MLWE_Real : ℝ :=
      (1 / (N_A * N_s * N_e)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ s : Fin k → R_q,
        ∑ idx : Fin m → ErrIdx,
          D_red A (A *ᵥ s + fun i => errMap (idx i))
    let Exp_MLWE_Unif : ℝ :=
      (1 / (N_A * N_b)) * ∑ A : Matrix (Fin m) (Fin k) R_q, ∑ b : Fin m → R_q,
        D_red A b
    (|Exp_MLWE_Real - Exp_MLWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_MLWR_Real - Exp_MLWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ))) :=
  reduceLWR_moduleOneUnknown_pmf_transfer_closed (lwr := targetLWR)
    (m := m) (prec := {prec}) (lweTargetBits := lweTargetBits)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) roundFn scaleW errMap hTilingBij hTilingRound hRingNonUnit D hD0 hD1

end ModuleOneUnknownPMF
",
           "#print axioms mlwr_negacyclic_pmf_game_transfer_closed\n#print axioms mlwr_pmf_game_transfer_closed\n" ++ tgtPmfAx)
      (s!"
theorem reduction_concrete_stat_bound :
    (((LWR.ringNonUnitFraction targetLWR.q targetLWR.ringDegree : ℚ) : ℝ) ^ (targetLWR.moduleRank - 1)) ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)) :=
  (reduceLWR_moduleOneUnknown_stat_bound (lwr := targetLWR) (prec := {prec})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).2.2.2.2.2.2.2

theorem lwr_concrete_advantage_transfer
    \{ε_LWE ε_LWR : ℝ}
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hModRed : ε_LWR ≤ ε_LWE +
      ((LWR.ringNonUnitFraction targetLWR.q targetLWR.ringDegree : ℚ) : ℝ) ^ (targetLWR.moduleRank - 1))
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ)) :=
  reduceLWR_moduleOneUnknown_transfer_closed (lwr := targetLWR) (prec := {prec})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hLwe hModRed hLeOne
{densityThm}{modPmfThm}",
       "#print axioms reduction_concrete_stat_bound\n#print axioms lwr_concrete_advantage_transfer\n" ++ densityAx ++ modPmfAx)
    else ("", "")
  | .shortSecret g =>
    let nuXi := LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs
    if 2 ≤ lwr.p && lwr.p ≤ lwr.q && lwr.q % lwr.p == 0 && 2 ≤ lwr.q / lwr.p && LWR.isPrimePower lwr.q &&
       2 ≤ lwr.n && 1 ≤ g && lwr.shortSecretMatchesError prec && 0 < nuXi && nuXi < 1 then
      let (nonUnitThm, nonUnitAx) := match lwr.xs with
        | none =>
          if 2 ≤ lwr.q / lwr.p then
            (s!"
section ShortSecretNonUnit

local instance : NeZero targetLWR.q := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩
noncomputable local instance : DecidablePred (IsUnit : ZMod targetLWR.q → Prop) :=
  Classical.decPred _

theorem short_secret_nonunit_upper_cert
    (ψ : ZMod targetLWR.q → ℝ) (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : ZMod targetLWR.q, ψ e' = 1) :
    (1 / ((targetLWR.q / targetLWR.p : ℕ) : ℝ)) *
      ∑ idx : Fin (targetLWR.q / targetLWR.p), ∑ e' : ZMod targetLWR.q,
        ψ e' * (if ¬ IsUnit (((lwrRoundingErrorZ targetLWR.p targetLWR.offset idx : ℤ) : ZMod targetLWR.q) + e') then (1 : ℝ) else 0) ≤
    (LWR.shortSecretNonUnitUpper targetLWR.q targetLWR.n (targetLWR.q / targetLWR.p) none : ℝ) :=
  shortSecretNonUnitUpper_none_sound (q := targetLWR.q) (n := targetLWR.n)
    (k := targetLWR.q / targetLWR.p) (p := targetLWR.p)
    (by decide +kernel) ((isPrimePower_iff_isPrimePow targetLWR.q).mp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) targetLWR.offset ψ hψ0 hψ1

end ShortSecretNonUnit
",
             "#print axioms short_secret_nonunit_upper_cert\n")
          else ("", "")
        | some (.uniform a b) =>
          if a ≤ b then
            (s!"
theorem short_secret_nonunit_upper_cert :
    let r : ℤ := (LWR.smallestPrimeFactor targetLWR.q : ℤ)
    ((Finset.card ((Finset.Icc ({a} : ℤ) ({b} : ℤ)).filter (fun z : ℤ => r ∣ z)) : ℚ) /
      (Finset.card (Finset.Icc ({a} : ℤ) ({b} : ℤ)) : ℚ)) =
      LWR.shortSecretNonUnitUpper targetLWR.q targetLWR.n (targetLWR.q / targetLWR.p) (some (.uniform ({a} : ℤ) ({b} : ℤ))) :=
  shortSecretNonUnitUpper_uniform_sound (q := targetLWR.q) (n := targetLWR.n)
    (k := targetLWR.q / targetLWR.p) (a := {a}) (b := {b}) (by decide +kernel) (by decide +kernel)
",
             "#print axioms short_secret_nonunit_upper_cert\n")
          else ("", "")
        | some (.centeredBinomial η) =>
          if 1 ≤ η then
            (s!"
theorem short_secret_nonunit_upper_cert :
    let r := LWR.smallestPrimeFactor targetLWR.q
    (∑ j ∈ (Finset.range (2 * {η} + 1)).filter (fun j : ℕ => (r : ℤ) ∣ ((j : ℤ) - ({η} : ℤ))),
      (Nat.choose (2 * {η}) j : ℚ)) / ((4 ^ {η} : ℕ) : ℚ) ≤
    LWR.shortSecretNonUnitUpper targetLWR.q targetLWR.n (targetLWR.q / targetLWR.p) (some (.centeredBinomial {η})) :=
  shortSecretNonUnitUpper_centeredBinomial_sound (q := targetLWR.q) (n := targetLWR.n)
    (k := targetLWR.q / targetLWR.p) (η := {η}) (by decide +kernel) (by decide +kernel)
",
             "#print axioms short_secret_nonunit_upper_cert\n")
          else ("", "")
        | some (.tUniform b) =>
          (s!"
theorem short_secret_nonunit_upper_cert :
    (∑ z ∈ (Finset.Icc (-((2 ^ {b} : ℕ) : ℤ)) ((2 ^ {b} : ℕ) : ℤ)).filter (fun z : ℤ => (LWR.smallestPrimeFactor targetLWR.q : ℤ) ∣ z), tUniformPMF {b} z) =
      (LWR.shortSecretNonUnitUpper targetLWR.q targetLWR.n (targetLWR.q / targetLWR.p) (some (.tUniform {b})) : ℝ) :=
  shortSecretNonUnitUpper_tUniform_sound (q := targetLWR.q) (n := targetLWR.n)
    (k := targetLWR.q / targetLWR.p) (b := {b}) (by decide +kernel)
",
           "#print axioms short_secret_nonunit_upper_cert\n")
        | some (.sparseTernary pPos mNeg) =>
          if pPos + mNeg ≤ lwr.n then
            (s!"
theorem short_secret_nonunit_upper_cert
    (s : Fin targetLWR.n → ℤ)
    (hvals : ∀ i : Fin targetLWR.n, s i = 0 ∨ s i = 1 ∨ s i = -1)
    (hpos : (Finset.univ.filter (fun i : Fin targetLWR.n => s i = 1)).card = {pPos})
    (hneg : (Finset.univ.filter (fun i : Fin targetLWR.n => s i = -1)).card = {mNeg}) :
    let r : ℤ := (LWR.smallestPrimeFactor targetLWR.q : ℤ)
    ((Finset.univ.filter (fun i : Fin targetLWR.n => r ∣ s i)).card : ℚ) / (targetLWR.n : ℚ) =
      LWR.shortSecretNonUnitUpper targetLWR.q targetLWR.n (targetLWR.q / targetLWR.p) (some (.sparseTernary {pPos} {mNeg})) :=
  shortSecretNonUnitUpper_sparseTernary_sound (q := targetLWR.q) (n := targetLWR.n)
    (k := targetLWR.q / targetLWR.p) (pPos := {pPos}) (mNeg := {mNeg})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s hvals hpos hneg
",
             "#print axioms short_secret_nonunit_upper_cert\n")
          else ("", "")
        | some (.blockBinary nb bl) =>
          if nb * bl == lwr.n && nb ≤ lwr.n then
            (s!"
theorem short_secret_nonunit_upper_cert
    (s : Fin targetLWR.n → ℤ)
    (hvals : ∀ i : Fin targetLWR.n, s i = 0 ∨ s i = 1)
    (hones : (Finset.univ.filter (fun i : Fin targetLWR.n => s i = 1)).card = {nb}) :
    let r : ℤ := (LWR.smallestPrimeFactor targetLWR.q : ℤ)
    ((Finset.univ.filter (fun i : Fin targetLWR.n => r ∣ s i)).card : ℚ) / (targetLWR.n : ℚ) =
      LWR.shortSecretNonUnitUpper targetLWR.q targetLWR.n (targetLWR.q / targetLWR.p) (some (.blockBinary {nb} {bl})) :=
  shortSecretNonUnitUpper_blockBinary_sound (q := targetLWR.q) (n := targetLWR.n)
    (k := targetLWR.q / targetLWR.p) (nb := {nb}) (bl := {bl})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s hvals hones
",
             "#print axioms short_secret_nonunit_upper_cert\n")
          else ("", "")
        | some (.blockTernary nb bl) =>
          if nb * bl == lwr.n && nb ≤ lwr.n then
            (s!"
theorem short_secret_nonunit_upper_cert
    (s : Fin targetLWR.n → ℤ)
    (hvals : ∀ i : Fin targetLWR.n, s i = 0 ∨ s i = 1 ∨ s i = -1)
    (hnz : (Finset.univ.filter (fun i : Fin targetLWR.n => s i ≠ 0)).card = {nb}) :
    let r : ℤ := (LWR.smallestPrimeFactor targetLWR.q : ℤ)
    ((Finset.univ.filter (fun i : Fin targetLWR.n => r ∣ s i)).card : ℚ) / (targetLWR.n : ℚ) =
      LWR.shortSecretNonUnitUpper targetLWR.q targetLWR.n (targetLWR.q / targetLWR.p) (some (.blockTernary {nb} {bl})) :=
  shortSecretNonUnitUpper_blockTernary_sound (q := targetLWR.q) (n := targetLWR.n)
    (k := targetLWR.q / targetLWR.p) (nb := {nb}) (bl := {bl})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s hvals hnz
",
             "#print axioms short_secret_nonunit_upper_cert\n")
          else ("", "")
        | _ => ("", "")
      let (ssPmfThm, ssPmfAx) :=
        if lwr.xs.isNone && 2 ≤ lwr.q / lwr.p then
          let tgtPmf :=
            if canEmitTarget then
              s!"

set_option maxHeartbeats 0 in
theorem lwr_target_pmf_security_bound \{m : ℕ}
    (ψ : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p) → ℝ)
    (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p), ψ e' = 1)
    (D : Matrix (Fin m) (Fin ((targetLWR.n - 1) + 1)) (ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) →
      (Fin m → ZMod targetLWR.p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let n := targetLWR.n - 1
    let k := targetLWR.q / targetLWR.p
    let q := k * targetLWR.p
    let φ := lwrConvolvedErrorPMF targetLWR.offset ψ
    let split := lwrShortSecretRowEquiv m n {g}
    let D_red (A_tot : Matrix (Fin (m + n + 2 * {g})) (Fin n) (ZMod q))
        (b_tot : Fin (m + n + 2 * {g}) → ZMod q) : ℝ :=
      let A₁ : Matrix (Fin ({g} + n)) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inl i)) j
      let b₁ : Fin ({g} + n) → ZMod q := fun i => b_tot (split (Sum.inl i))
      let A₂ : Matrix (Fin {g}) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inr (Sum.inl i))) j
      let b₂ : Fin {g} → ZMod q := fun i => b_tot (split (Sum.inr (Sum.inl i)))
      let A₃ : Matrix (Fin m) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inr (Sum.inr i))) j
      let b₃ : Fin m → ZMod q := fun i => b_tot (split (Sum.inr (Sum.inr i)))
      let E := lwrEliminate A₁
      if E.succeeded = true then
        let B := E.inverse
        let b₁' := b₁ ∘ E.rows
        let Z := -(A₂ * B)
        let h := Z *ᵥ b₁' + b₂
        let A_sub := -(A₃ * B)
        let b_sub := A_sub *ᵥ b₁' + b₃
        let j₀ : Fin {g} := (lwrPivotOrder (N := {g} - 1) (h ∘ finCongr (by omega)) 0).cast (by omega)
        if IsUnit (h j₀) then
          lwrUnifEx (fun w : Fin m → ZMod targetLWR.p =>
            D (rowRepairMatrixUnit A_sub ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b_sub) (Z j₀) (h j₀)) w)
        else 0
      else 0
    let Exp_LWR_Short_Real : ℝ :=
      lwrPmfEx (lwrIidPMF φ) (fun s' : Fin (n + 1) → ZMod q =>
        lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
          lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
            D A' (fun i => roundToZMod q targetLWR.p targetLWR.offset ((A' *ᵥ s' + e') i)))))
    let Exp_LWR_Short_Unif : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
        lwrUnifEx (fun w : Fin m → ZMod targetLWR.p => D A' w))
    let Exp_LWE_Real : ℝ :=
      lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * {g})) (Fin n) (ZMod q) =>
        lwrUnifEx (fun s : Fin n → ZMod q =>
          lwrPmfEx (lwrIidPMF φ) (fun e_tot : Fin (m + n + 2 * {g}) → ZMod q =>
            D_red A_tot (A_tot *ᵥ s + e_tot))))
    let Exp_LWE_Unif : ℝ :=
      lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * {g})) (Fin n) (ZMod q) =>
        lwrUnifEx (fun b_tot : Fin (m + n + 2 * {g}) → ZMod q => D_red A_tot b_tot))
    (|Exp_LWE_Real - Exp_LWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Short_Real - Exp_LWR_Short_Unif| ≤ (2 : ℝ) ^ (-(targetLwrBits : ℝ))) :=
  fun hLwe => lwr_achieved_bits_le_target
    (lwr_short_secret_pmf_transfer_closed ψ hψ0 hψ1 D hD0 hD1 hLwe) (by decide +kernel)"
            else ""
          let tgtPmfAx := if canEmitTarget then "#print axioms lwr_target_pmf_security_bound\n" else ""
          (s!"
section ShortSecretPMF

open scoped Matrix

local instance : NeZero ((targetLWR.q / targetLWR.p) * targetLWR.p) := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
theorem lwr_short_secret_pmf_transfer_closed \{m : ℕ}
    (ψ : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p) → ℝ)
    (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p), ψ e' = 1)
    (D : Matrix (Fin m) (Fin ((targetLWR.n - 1) + 1)) (ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) →
      (Fin m → ZMod targetLWR.p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let n := targetLWR.n - 1
    let k := targetLWR.q / targetLWR.p
    let q := k * targetLWR.p
    let φ := lwrConvolvedErrorPMF targetLWR.offset ψ
    let split := lwrShortSecretRowEquiv m n {g}
    let D_red (A_tot : Matrix (Fin (m + n + 2 * {g})) (Fin n) (ZMod q))
        (b_tot : Fin (m + n + 2 * {g}) → ZMod q) : ℝ :=
      let A₁ : Matrix (Fin ({g} + n)) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inl i)) j
      let b₁ : Fin ({g} + n) → ZMod q := fun i => b_tot (split (Sum.inl i))
      let A₂ : Matrix (Fin {g}) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inr (Sum.inl i))) j
      let b₂ : Fin {g} → ZMod q := fun i => b_tot (split (Sum.inr (Sum.inl i)))
      let A₃ : Matrix (Fin m) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inr (Sum.inr i))) j
      let b₃ : Fin m → ZMod q := fun i => b_tot (split (Sum.inr (Sum.inr i)))
      let E := lwrEliminate A₁
      if E.succeeded = true then
        let B := E.inverse
        let b₁' := b₁ ∘ E.rows
        let Z := -(A₂ * B)
        let h := Z *ᵥ b₁' + b₂
        let A_sub := -(A₃ * B)
        let b_sub := A_sub *ᵥ b₁' + b₃
        let j₀ : Fin {g} := (lwrPivotOrder (N := {g} - 1) (h ∘ finCongr (by omega)) 0).cast (by omega)
        if IsUnit (h j₀) then
          lwrUnifEx (fun w : Fin m → ZMod targetLWR.p =>
            D (rowRepairMatrixUnit A_sub ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b_sub) (Z j₀) (h j₀)) w)
        else 0
      else 0
    let Exp_LWR_Short_Real : ℝ :=
      lwrPmfEx (lwrIidPMF φ) (fun s' : Fin (n + 1) → ZMod q =>
        lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
          lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
            D A' (fun i => roundToZMod q targetLWR.p targetLWR.offset ((A' *ᵥ s' + e') i)))))
    let Exp_LWR_Short_Unif : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
        lwrUnifEx (fun w : Fin m → ZMod targetLWR.p => D A' w))
    let Exp_LWE_Real : ℝ :=
      lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * {g})) (Fin n) (ZMod q) =>
        lwrUnifEx (fun s : Fin n → ZMod q =>
          lwrPmfEx (lwrIidPMF φ) (fun e_tot : Fin (m + n + 2 * {g}) → ZMod q =>
            D_red A_tot (A_tot *ᵥ s + e_tot))))
    let Exp_LWE_Unif : ℝ :=
      lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * {g})) (Fin n) (ZMod q) =>
        lwrUnifEx (fun b_tot : Fin (m + n + 2 * {g}) → ZMod q => D_red A_tot b_tot))
    (|Exp_LWE_Real - Exp_LWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Short_Real - Exp_LWR_Short_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ))) :=
  reduceLWR_shortSecret_pmf_transfer_closed (lwr := targetLWR) (m := m) (g := {g}) (prec := {prec})
    (lweTargetBits := lweTargetBits)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ψ hψ0 hψ1 D hD0 hD1{tgtPmf}

end ShortSecretPMF
",
           "#print axioms lwr_short_secret_pmf_transfer_closed\n" ++ tgtPmfAx)
        else if lwr.shortSecretMatchesError prec then
          let tgtPmf :=
            if canEmitTarget then
              s!"

set_option maxHeartbeats 0 in
theorem lwr_target_pmf_security_bound \{m : ℕ}
    (ψ : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p) → ℝ)
    (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p), ψ e' = 1)
    (hnuPhi :
      (∑ x : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p),
        lwrConvolvedErrorPMF targetLWR.offset ψ x * if ¬ IsUnit x then (1 : ℝ) else 0) ≤
      (LWR.shortSecretNonUnitUpper targetLWR.q targetLWR.n (targetLWR.q / targetLWR.p) targetLWR.xs : ℝ))
    (D : Matrix (Fin m) (Fin ((targetLWR.n - 1) + 1)) (ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) →
      (Fin m → ZMod targetLWR.p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let n := targetLWR.n - 1
    let k := targetLWR.q / targetLWR.p
    let q := k * targetLWR.p
    let φ := lwrConvolvedErrorPMF targetLWR.offset ψ
    let split := lwrShortSecretRowEquiv m n {g}
    let D_red (A_tot : Matrix (Fin (m + n + 2 * {g})) (Fin n) (ZMod q))
        (b_tot : Fin (m + n + 2 * {g}) → ZMod q) : ℝ :=
      let A₁ : Matrix (Fin ({g} + n)) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inl i)) j
      let b₁ : Fin ({g} + n) → ZMod q := fun i => b_tot (split (Sum.inl i))
      let A₂ : Matrix (Fin {g}) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inr (Sum.inl i))) j
      let b₂ : Fin {g} → ZMod q := fun i => b_tot (split (Sum.inr (Sum.inl i)))
      let A₃ : Matrix (Fin m) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inr (Sum.inr i))) j
      let b₃ : Fin m → ZMod q := fun i => b_tot (split (Sum.inr (Sum.inr i)))
      let E := lwrEliminate A₁
      if E.succeeded = true then
        let B := E.inverse
        let b₁' := b₁ ∘ E.rows
        let Z := -(A₂ * B)
        let h := Z *ᵥ b₁' + b₂
        let A_sub := -(A₃ * B)
        let b_sub := A_sub *ᵥ b₁' + b₃
        let j₀ : Fin {g} := (lwrPivotOrder (N := {g} - 1) (h ∘ finCongr (by omega)) 0).cast (by omega)
        if IsUnit (h j₀) then
          lwrUnifEx (fun w : Fin m → ZMod targetLWR.p =>
            D (rowRepairMatrixUnit A_sub ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b_sub) (Z j₀) (h j₀)) w)
        else 0
      else 0
    let Exp_LWR_Short_Real : ℝ :=
      lwrPmfEx (lwrIidPMF φ) (fun s' : Fin (n + 1) → ZMod q =>
        lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
          lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
            D A' (fun i => roundToZMod q targetLWR.p targetLWR.offset ((A' *ᵥ s' + e') i)))))
    let Exp_LWR_Short_Unif : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
        lwrUnifEx (fun w : Fin m → ZMod targetLWR.p => D A' w))
    let Exp_LWE_Real : ℝ :=
      lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * {g})) (Fin n) (ZMod q) =>
        lwrUnifEx (fun s : Fin n → ZMod q =>
          lwrPmfEx (lwrIidPMF φ) (fun e_tot : Fin (m + n + 2 * {g}) → ZMod q =>
            D_red A_tot (A_tot *ᵥ s + e_tot))))
    let Exp_LWE_Unif : ℝ :=
      lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * {g})) (Fin n) (ZMod q) =>
        lwrUnifEx (fun b_tot : Fin (m + n + 2 * {g}) → ZMod q => D_red A_tot b_tot))
    (|Exp_LWE_Real - Exp_LWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Short_Real - Exp_LWR_Short_Unif| ≤ (2 : ℝ) ^ (-(targetLwrBits : ℝ))) :=
  fun hLwe => lwr_achieved_bits_le_target
    (lwr_short_secret_general_pmf_transfer_closed ψ hψ0 hψ1 hnuPhi D hD0 hD1 hLwe) (by decide +kernel)"
            else ""
          let tgtPmfAx := if canEmitTarget then "#print axioms lwr_target_pmf_security_bound\n" else ""
          (s!"
section ShortSecretPMF

open scoped Matrix

local instance : NeZero ((targetLWR.q / targetLWR.p) * targetLWR.p) := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
theorem lwr_short_secret_general_pmf_transfer_closed \{m : ℕ}
    (ψ : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p) → ℝ)
    (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p), ψ e' = 1)
    (hnuPhi :
      (∑ x : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p),
        lwrConvolvedErrorPMF targetLWR.offset ψ x * if ¬ IsUnit x then (1 : ℝ) else 0) ≤
      (LWR.shortSecretNonUnitUpper targetLWR.q targetLWR.n (targetLWR.q / targetLWR.p) targetLWR.xs : ℝ))
    (D : Matrix (Fin m) (Fin ((targetLWR.n - 1) + 1)) (ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) →
      (Fin m → ZMod targetLWR.p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let n := targetLWR.n - 1
    let k := targetLWR.q / targetLWR.p
    let q := k * targetLWR.p
    let φ := lwrConvolvedErrorPMF targetLWR.offset ψ
    let split := lwrShortSecretRowEquiv m n {g}
    let D_red (A_tot : Matrix (Fin (m + n + 2 * {g})) (Fin n) (ZMod q))
        (b_tot : Fin (m + n + 2 * {g}) → ZMod q) : ℝ :=
      let A₁ : Matrix (Fin ({g} + n)) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inl i)) j
      let b₁ : Fin ({g} + n) → ZMod q := fun i => b_tot (split (Sum.inl i))
      let A₂ : Matrix (Fin {g}) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inr (Sum.inl i))) j
      let b₂ : Fin {g} → ZMod q := fun i => b_tot (split (Sum.inr (Sum.inl i)))
      let A₃ : Matrix (Fin m) (Fin n) (ZMod q) := fun i j => A_tot (split (Sum.inr (Sum.inr i))) j
      let b₃ : Fin m → ZMod q := fun i => b_tot (split (Sum.inr (Sum.inr i)))
      let E := lwrEliminate A₁
      if E.succeeded = true then
        let B := E.inverse
        let b₁' := b₁ ∘ E.rows
        let Z := -(A₂ * B)
        let h := Z *ᵥ b₁' + b₂
        let A_sub := -(A₃ * B)
        let b_sub := A_sub *ᵥ b₁' + b₃
        let j₀ : Fin {g} := (lwrPivotOrder (N := {g} - 1) (h ∘ finCongr (by omega)) 0).cast (by omega)
        if IsUnit (h j₀) then
          lwrUnifEx (fun w : Fin m → ZMod targetLWR.p =>
            D (rowRepairMatrixUnit A_sub ((fun i => (k : ZMod q) * ((w i).val : ZMod q)) - b_sub) (Z j₀) (h j₀)) w)
        else 0
      else 0
    let Exp_LWR_Short_Real : ℝ :=
      lwrPmfEx (lwrIidPMF φ) (fun s' : Fin (n + 1) → ZMod q =>
        lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
          lwrPmfEx (lwrIidPMF ψ) (fun e' : Fin m → ZMod q =>
            D A' (fun i => roundToZMod q targetLWR.p targetLWR.offset ((A' *ᵥ s' + e') i)))))
    let Exp_LWR_Short_Unif : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin m) (Fin (n + 1)) (ZMod q) =>
        lwrUnifEx (fun w : Fin m → ZMod targetLWR.p => D A' w))
    let Exp_LWE_Real : ℝ :=
      lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * {g})) (Fin n) (ZMod q) =>
        lwrUnifEx (fun s : Fin n → ZMod q =>
          lwrPmfEx (lwrIidPMF φ) (fun e_tot : Fin (m + n + 2 * {g}) → ZMod q =>
            D_red A_tot (A_tot *ᵥ s + e_tot))))
    let Exp_LWE_Unif : ℝ :=
      lwrUnifEx (fun A_tot : Matrix (Fin (m + n + 2 * {g})) (Fin n) (ZMod q) =>
        lwrUnifEx (fun b_tot : Fin (m + n + 2 * {g}) → ZMod q => D_red A_tot b_tot))
    (|Exp_LWE_Real - Exp_LWE_Unif| ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Short_Real - Exp_LWR_Short_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ))) :=
  reduceLWR_shortSecret_general_pmf_transfer_closed (lwr := targetLWR) (m := m) (g := {g}) (prec := {prec})
    (lweTargetBits := lweTargetBits)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    ψ hψ0 hψ1 hnuPhi D hD0 hD1{tgtPmf}

end ShortSecretPMF
",
           "#print axioms lwr_short_secret_general_pmf_transfer_closed\n" ++ tgtPmfAx)
        else ("", "")
      (s!"
theorem reduction_concrete_stat_bound :
    (1 / (1 - (1 / ((2 : ℝ) ^ {g}))) ^ 2) ≤ (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) ∧
    (((LWR.shortSecretNonUnitUpper targetLWR.q targetLWR.n (targetLWR.q / targetLWR.p) targetLWR.xs : ℚ) : ℝ) ^
      (targetLWR.n - 1)) ≤ (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)) :=
  (reduceLWR_shortSecret_general_stat_bound (lwr := targetLWR) (g := {g}) (prec := {prec})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).2.2.2.2.2

theorem lwr_concrete_advantage_transfer
    \{ε_LWE ε_LWR : ℝ}
    (hεNn : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hThm52 : ε_LWR ≤ (1 / (1 - (1 / ((2 : ℝ) ^ {g}))) ^ 2) * ε_LWE +
      ((LWR.shortSecretNonUnitUpper targetLWR.q targetLWR.n (targetLWR.q / targetLWR.p) targetLWR.xs : ℚ) : ℝ) ^
        (targetLWR.n - 1) / (1 - (2 : ℝ) ^ (-({g} : ℤ))) ^ 2)
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ)) := by
  have hStat := reduceLWR_shortSecret_general_stat_bound (lwr := targetLWR) (g := {g}) (prec := {prec})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have hStatDiv := reduceLWR_shortSecret_general_stat_bound_div (lwr := targetLWR) (g := {g}) (prec := {prec})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h2g : (2 : ℝ) ^ (-({g} : ℤ)) = 1 / ((2 : ℝ) ^ {g}) := by
    simp [zpow_neg, one_div]
  rw [h2g] at hThm52
  exact translateSecurityBits_closed_linear reduction lweTargetBits hStat.2.1 hStat.2.2.1 hLwe
    (le_trans hThm52 (add_le_add (mul_le_mul_of_nonneg_right hStat.2.2.2.2.2.1 hεNn) hStatDiv)) hLeOne
{nonUnitThm}{ssPmfThm}",
       "#print axioms reduction_concrete_stat_bound\n#print axioms lwr_concrete_advantage_transfer\n" ++ nonUnitAx ++ ssPmfAx)
    else ("", "")
  | .fewMoreUnknowns psi (some J) =>
    match lwr.m, LWR.narrowBound psi with
    | some mVal, some eta =>
      let k := lwr.q / lwr.p
      let pCorner : Rat := ((2 * eta : Nat) : Rat) / (k : Rat)
      let ratio : Rat :=
        if pCorner ≥ 1 then 1
        else (((mVal - (J + 1) : Nat) : Rat) / ((J + 2 : Nat) : Rat)) * (pCorner / (1 - pCorner))
      if 2 ≤ lwr.p && lwr.p ≤ lwr.q && lwr.q % lwr.p == 0 && 1 ≤ eta && 2 * eta < k &&
         1 ≤ J && J + 2 ≤ lwr.n && J ≤ lwr.n - J - 1 && J < mVal && ratio < 1 then
        let (fmPmfThm, fmPmfAx) :=
          if !lwr.hasUniformSecret then ("", "")
          else
            let tgtPmf :=
              if canEmitTarget then
                s!"

set_option maxHeartbeats 0 in
theorem lwr_target_pmf_security_bound
    (ψ : Fin (2 * {eta} + 1) → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * {eta} + 1), ψ i = 1)
    (D : Matrix (Fin {mVal}) (Fin (((targetLWR.n - {J} - 1) + {J}) + 1)) (ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) →
      (Fin {mVal} → ZMod targetLWR.p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let mVal := {mVal}
    let nLwe := targetLWR.n - {J} - 1
    let k := targetLWR.q / targetLWR.p
    let q := k * targetLWR.p
    let ψMod := lwrNarrowModPMF (q := q) ψ
    let D_red := lwrFewMoreRed (J := {J}) targetLWR.offset ψ D
    let Exp_LWR_Real : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin mVal) (Fin ((nLwe + {J}) + 1)) (ZMod q) =>
        lwrUnifEx (fun s' : Fin ((nLwe + {J}) + 1) → ZMod q =>
          D A' (fun i => roundToZMod q targetLWR.p targetLWR.offset ((A' *ᵥ s') i))))
    let Exp_LWR_Unif : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin mVal) (Fin ((nLwe + {J}) + 1)) (ZMod q) =>
        lwrUnifEx (fun w : Fin mVal → ZMod targetLWR.p => D A' w))
    (|lwrUnifEx (fun A : Matrix (Fin mVal) (Fin nLwe) (ZMod q) =>
        lwrUnifEx (fun s : Fin nLwe → ZMod q =>
          lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin mVal → ZMod q => D_red A (A *ᵥ s + e)))) -
      lwrUnifEx (fun A : Matrix (Fin mVal) (Fin nLwe) (ZMod q) =>
        lwrUnifEx (fun b : Fin mVal → ZMod q => D_red A b))| ≤
      (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Real - Exp_LWR_Unif| ≤ (2 : ℝ) ^ (-(targetLwrBits : ℝ))) :=
  fun hLwe => lwr_achieved_bits_le_target
    ((lwr_few_more_pmf_transfer_closed ψ hψ0 hψ1 D hD0 hD1).2 hLwe) (by decide +kernel)"
              else ""
            let tgtPmfAx := if canEmitTarget then "#print axioms lwr_target_pmf_security_bound\n" else ""
            (s!"
section FewMorePMF

open scoped Matrix

local instance : NeZero ((targetLWR.q / targetLWR.p) * targetLWR.p) := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
theorem lwr_few_more_pmf_transfer_closed
    (ψ : Fin (2 * {eta} + 1) → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * {eta} + 1), ψ i = 1)
    (D : Matrix (Fin {mVal}) (Fin (((targetLWR.n - {J} - 1) + {J}) + 1)) (ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) →
      (Fin {mVal} → ZMod targetLWR.p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let mVal := {mVal}
    let nLwe := targetLWR.n - {J} - 1
    let k := targetLWR.q / targetLWR.p
    let q := k * targetLWR.p
    let ψMod := lwrNarrowModPMF (q := q) ψ
    let D_red := lwrFewMoreRed (J := {J}) targetLWR.offset ψ D
    let Exp_LWR_Real : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin mVal) (Fin ((nLwe + {J}) + 1)) (ZMod q) =>
        lwrUnifEx (fun s' : Fin ((nLwe + {J}) + 1) → ZMod q =>
          D A' (fun i => roundToZMod q targetLWR.p targetLWR.offset ((A' *ᵥ s') i))))
    let Exp_LWR_Unif : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin mVal) (Fin ((nLwe + {J}) + 1)) (ZMod q) =>
        lwrUnifEx (fun w : Fin mVal → ZMod targetLWR.p => D A' w))
    (∀ A b, 0 ≤ D_red A b ∧ D_red A b ≤ 1) ∧
    ((|lwrUnifEx (fun A : Matrix (Fin mVal) (Fin nLwe) (ZMod q) =>
        lwrUnifEx (fun s : Fin nLwe → ZMod q =>
          lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin mVal → ZMod q => D_red A (A *ᵥ s + e)))) -
      lwrUnifEx (fun A : Matrix (Fin mVal) (Fin nLwe) (ZMod q) =>
        lwrUnifEx (fun b : Fin mVal → ZMod q => D_red A b))| ≤
      (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Real - Exp_LWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ)))) :=
  reduceLWR_fewMoreUnknowns_pmf_transfer_closed (lwr := targetLWR) (psi := {distLiteral psi})
    (mVal := {mVal}) (eta := {eta}) (J := {J}) (prec := {prec}) (lweTargetBits := lweTargetBits)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ψ hψ0 hψ1 D hD0 hD1{tgtPmf}

end FewMorePMF
",
             "#print axioms lwr_few_more_pmf_transfer_closed\n" ++ tgtPmfAx)
        (s!"
theorem reduction_concrete_stat_bound :
    let mVal := {mVal}
    let pCornerR : ℝ := ((2 * {eta} : ℕ) : ℝ) / ((targetLWR.q / targetLWR.p : ℕ) : ℝ)
    let nuR : ℝ := 1 - (Nat.totient targetLWR.q : ℝ) / (targetLWR.q : ℝ)
    (∑ j ∈ Finset.Icc ({J} + 1) mVal, binomPmfReal mVal pCornerR j) +
      ((2 * {J} + 1 : ℕ) : ℝ) * nuR ^ ((targetLWR.n - {J} - 1) - {J} + 1) ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)) :=
  (reduceLWR_fewMoreUnknowns_stat_bound (lwr := targetLWR) (psi := {distLiteral psi}) (mVal := {mVal}) (eta := {eta}) (J := {J}) (prec := {prec})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2.2.2.2.2

theorem lwr_concrete_advantage_transfer
    \{ε_LWE ε_LWR : ℝ}
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hProp61 :
      let mVal := {mVal}
      let pCornerR : ℝ := ((2 * {eta} : ℕ) : ℝ) / ((targetLWR.q / targetLWR.p : ℕ) : ℝ)
      let nuR : ℝ := 1 - (Nat.totient targetLWR.q : ℝ) / (targetLWR.q : ℝ)
      ε_LWR ≤ ε_LWE + (∑ j ∈ Finset.Icc ({J} + 1) mVal, binomPmfReal mVal pCornerR j) +
        ((2 * {J} + 1 : ℕ) : ℝ) * nuR ^ ((targetLWR.n - {J} - 1) - {J} + 1))
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ)) :=
  reduceLWR_fewMoreUnknowns_transfer_closed (lwr := targetLWR) (psi := {distLiteral psi}) (mVal := {mVal}) (eta := {eta}) (J := {J}) (prec := {prec})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hLwe hProp61 hLeOne
{fmPmfThm}",
         "#print axioms reduction_concrete_stat_bound\n#print axioms lwr_concrete_advantage_transfer\n" ++ fmPmfAx)
      else ("", "")
    | _, _ => ("", "")
  | .fewMoreUnknowns psi none =>
    match lwr.m, LWR.narrowBound psi with
    | some mVal, some eta =>
      let k := lwr.q / lwr.p
      let pCorner : Rat := ((2 * eta : Nat) : Rat) / (k : Rat)
      let J := LWR.pickFewMoreJ lwr.n mVal pCorner prec
      let ratio : Rat :=
        if pCorner ≥ 1 then 1
        else (((mVal - (J + 1) : Nat) : Rat) / ((J + 2 : Nat) : Rat)) * (pCorner / (1 - pCorner))
      if 2 ≤ lwr.p && lwr.p ≤ lwr.q && lwr.q % lwr.p == 0 && 1 ≤ eta && 2 * eta < k &&
         1 ≤ J && J + 2 ≤ lwr.n && J ≤ lwr.n - J - 1 && J < mVal && ratio < 1 then
        let (fmAutoPmfThm, fmAutoPmfAx) :=
          if !lwr.hasUniformSecret then ("", "")
          else
            let tgtPmf :=
              if canEmitTarget then
                s!"

set_option maxHeartbeats 0 in
theorem lwr_target_pmf_security_bound
    (ψ : Fin (2 * {eta} + 1) → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * {eta} + 1), ψ i = 1)
    (D :
      let J := LWR.pickFewMoreJ targetLWR.n {mVal}
        (((2 * {eta} : ℕ) : ℚ) / ((targetLWR.q / targetLWR.p : ℕ) : ℚ)) {prec}
      Matrix (Fin {mVal}) (Fin (((targetLWR.n - J - 1) + J) + 1)) (ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) →
        (Fin {mVal} → ZMod targetLWR.p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let mVal := {mVal}
    let pCorner : ℚ := ((2 * {eta} : ℕ) : ℚ) / ((targetLWR.q / targetLWR.p : ℕ) : ℚ)
    let J := LWR.pickFewMoreJ targetLWR.n mVal pCorner {prec}
    let nLwe := targetLWR.n - J - 1
    let k := targetLWR.q / targetLWR.p
    let q := k * targetLWR.p
    let ψMod := lwrNarrowModPMF (q := q) ψ
    let D_red := lwrFewMoreRed (J := J) targetLWR.offset ψ D
    let Exp_LWR_Real : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin mVal) (Fin ((nLwe + J) + 1)) (ZMod q) =>
        lwrUnifEx (fun s' : Fin ((nLwe + J) + 1) → ZMod q =>
          D A' (fun i => roundToZMod q targetLWR.p targetLWR.offset ((A' *ᵥ s') i))))
    let Exp_LWR_Unif : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin mVal) (Fin ((nLwe + J) + 1)) (ZMod q) =>
        lwrUnifEx (fun w : Fin mVal → ZMod targetLWR.p => D A' w))
    (|lwrUnifEx (fun A : Matrix (Fin mVal) (Fin nLwe) (ZMod q) =>
        lwrUnifEx (fun s : Fin nLwe → ZMod q =>
          lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin mVal → ZMod q => D_red A (A *ᵥ s + e)))) -
      lwrUnifEx (fun A : Matrix (Fin mVal) (Fin nLwe) (ZMod q) =>
        lwrUnifEx (fun b : Fin mVal → ZMod q => D_red A b))| ≤
      (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Real - Exp_LWR_Unif| ≤ (2 : ℝ) ^ (-(targetLwrBits : ℝ))) :=
  fun hLwe => lwr_achieved_bits_le_target
    ((lwr_few_more_auto_pmf_transfer_closed ψ hψ0 hψ1 D hD0 hD1).2 hLwe) (by decide +kernel)"
              else ""
            let tgtPmfAx := if canEmitTarget then "#print axioms lwr_target_pmf_security_bound\n" else ""
            (s!"
section FewMoreAutoPMF

open scoped Matrix

local instance : NeZero ((targetLWR.q / targetLWR.p) * targetLWR.p) := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
theorem lwr_few_more_auto_pmf_transfer_closed
    (ψ : Fin (2 * {eta} + 1) → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * {eta} + 1), ψ i = 1)
    (D :
      let J := LWR.pickFewMoreJ targetLWR.n {mVal}
        (((2 * {eta} : ℕ) : ℚ) / ((targetLWR.q / targetLWR.p : ℕ) : ℚ)) {prec}
      Matrix (Fin {mVal}) (Fin (((targetLWR.n - J - 1) + J) + 1)) (ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) →
        (Fin {mVal} → ZMod targetLWR.p) → ℝ)
    (hD0 : ∀ A' w, 0 ≤ D A' w) (hD1 : ∀ A' w, D A' w ≤ 1) :
    let mVal := {mVal}
    let pCorner : ℚ := ((2 * {eta} : ℕ) : ℚ) / ((targetLWR.q / targetLWR.p : ℕ) : ℚ)
    let J := LWR.pickFewMoreJ targetLWR.n mVal pCorner {prec}
    let nLwe := targetLWR.n - J - 1
    let k := targetLWR.q / targetLWR.p
    let q := k * targetLWR.p
    let ψMod := lwrNarrowModPMF (q := q) ψ
    let D_red := lwrFewMoreRed (J := J) targetLWR.offset ψ D
    let Exp_LWR_Real : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin mVal) (Fin ((nLwe + J) + 1)) (ZMod q) =>
        lwrUnifEx (fun s' : Fin ((nLwe + J) + 1) → ZMod q =>
          D A' (fun i => roundToZMod q targetLWR.p targetLWR.offset ((A' *ᵥ s') i))))
    let Exp_LWR_Unif : ℝ :=
      lwrUnifEx (fun A' : Matrix (Fin mVal) (Fin ((nLwe + J) + 1)) (ZMod q) =>
        lwrUnifEx (fun w : Fin mVal → ZMod targetLWR.p => D A' w))
    (∀ A b, 0 ≤ D_red A b ∧ D_red A b ≤ 1) ∧
    ((|lwrUnifEx (fun A : Matrix (Fin mVal) (Fin nLwe) (ZMod q) =>
        lwrUnifEx (fun s : Fin nLwe → ZMod q =>
          lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin mVal → ZMod q => D_red A (A *ᵥ s + e)))) -
      lwrUnifEx (fun A : Matrix (Fin mVal) (Fin nLwe) (ZMod q) =>
        lwrUnifEx (fun b : Fin mVal → ZMod q => D_red A b))| ≤
      (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Real - Exp_LWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ)))) :=
  reduceLWR_fewMoreUnknowns_auto_pmf_transfer_closed (lwr := targetLWR) (psi := {distLiteral psi})
    (mVal := {mVal}) (eta := {eta}) (prec := {prec}) (lweTargetBits := lweTargetBits)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ψ hψ0 hψ1 D hD0 hD1{tgtPmf}

end FewMoreAutoPMF
",
             "#print axioms lwr_few_more_auto_pmf_transfer_closed\n" ++ tgtPmfAx)
        (s!"
theorem reduction_concrete_stat_bound :
    let mVal := {mVal}
    let pCorner : ℚ := ((2 * {eta} : ℕ) : ℚ) / ((targetLWR.q / targetLWR.p : ℕ) : ℚ)
    let J := LWR.pickFewMoreJ targetLWR.n mVal pCorner {prec}
    let pCornerR : ℝ := ((2 * {eta} : ℕ) : ℝ) / ((targetLWR.q / targetLWR.p : ℕ) : ℝ)
    let nuR : ℝ := 1 - (Nat.totient targetLWR.q : ℝ) / (targetLWR.q : ℝ)
    (∑ j ∈ Finset.Icc (J + 1) mVal, binomPmfReal mVal pCornerR j) +
      ((2 * J + 1 : ℕ) : ℝ) * nuR ^ ((targetLWR.n - J - 1) - J + 1) ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)) :=
  (reduceLWR_fewMoreUnknowns_auto_stat_bound (lwr := targetLWR) (psi := {distLiteral psi}) (mVal := {mVal}) (eta := {eta}) (prec := {prec})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2.2.2.2.2

theorem lwr_concrete_advantage_transfer
    \{ε_LWE ε_LWR : ℝ}
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hProp61 :
      let mVal := {mVal}
      let pCorner : ℚ := ((2 * {eta} : ℕ) : ℚ) / ((targetLWR.q / targetLWR.p : ℕ) : ℚ)
      let J := LWR.pickFewMoreJ targetLWR.n mVal pCorner {prec}
      let pCornerR : ℝ := ((2 * {eta} : ℕ) : ℝ) / ((targetLWR.q / targetLWR.p : ℕ) : ℝ)
      let nuR : ℝ := 1 - (Nat.totient targetLWR.q : ℝ) / (targetLWR.q : ℝ)
      ε_LWR ≤ ε_LWE + (∑ j ∈ Finset.Icc (J + 1) mVal, binomPmfReal mVal pCornerR j) +
        ((2 * J + 1 : ℕ) : ℝ) * nuR ^ ((targetLWR.n - J - 1) - J + 1))
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ)) :=
  reduceLWR_fewMoreUnknowns_auto_transfer_closed (lwr := targetLWR) (psi := {distLiteral psi}) (mVal := {mVal}) (eta := {eta}) (prec := {prec})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hLwe hProp61 hLeOne
{fmAutoPmfThm}",
         "#print axioms reduction_concrete_stat_bound\n#print axioms lwr_concrete_advantage_transfer\n" ++ fmAutoPmfAx)
      else ("", "")
    | _, _ => ("", "")
  | .sameDimension psi usePartB =>
    match lwr.m, LWR.narrowBound psi with
    | some mVal, some eta =>
      if 2 ≤ lwr.p && lwr.p ≤ lwr.q && 2 ≤ lwr.n && 1 ≤ mVal &&
         LWR.isMedianZeroNoiseDist psi && 2 * mVal * eta * lwr.p ≤ lwr.q then
        let (sdPmfThm, sdPmfAx) :=
          if !lwr.hasUniformSecret then ("", "")
          else
            let tgtPmf :=
              if canEmitTarget then
                s!"

set_option maxHeartbeats 0 in
theorem lwr_target_pmf_security_bound
    (ψ : Fin (2 * {eta} + 1) → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * {eta} + 1), ψ i = 1)
    (hmed : LWRMedianZero ψ)
    (x₀ : ZMod targetLWR.q)
    (hpeak : {usePartB} = false →
      1 / (LWR.peakInverseMass ({distLiteral psi}) {eta} : ℝ) ≤ lwrNarrowModPMF (q := targetLWR.q) ψ x₀)
    (D : Matrix (Fin {mVal}) (Fin targetLWR.n) (ZMod targetLWR.q) → (Fin {mVal} → ZMod targetLWR.p) → ℝ)
    (hD0 : ∀ A w, 0 ≤ D A w) (hD1 : ∀ A w, D A w ≤ 1) :
    let mTot := if {usePartB} then {mVal} else {mVal} + 3
    let ψMod := lwrNarrowModPMF (q := targetLWR.q) ψ
    let D_red := lwrSameDimRed {usePartB} targetLWR.offset x₀ D
    let Exp_LWR_Real : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin {mVal}) (Fin targetLWR.n) (ZMod targetLWR.q) =>
        lwrUnifEx (fun s : Fin targetLWR.n → ZMod targetLWR.q => D A (fun i => roundToZMod targetLWR.q targetLWR.p targetLWR.offset ((A *ᵥ s) i))))
    let Exp_LWR_Unif : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin {mVal}) (Fin targetLWR.n) (ZMod targetLWR.q) =>
        lwrUnifEx (fun v : Fin {mVal} → ZMod targetLWR.q => D A (fun i => roundToZMod targetLWR.q targetLWR.p targetLWR.offset (v i))))
    (|lwrUnifEx (fun A : Matrix (Fin mTot) (Fin targetLWR.n) (ZMod targetLWR.q) =>
        lwrUnifEx (fun s : Fin targetLWR.n → ZMod targetLWR.q =>
          lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin mTot → ZMod targetLWR.q => D_red A (A *ᵥ s + e)))) -
      lwrUnifEx (fun A : Matrix (Fin mTot) (Fin targetLWR.n) (ZMod targetLWR.q) =>
        lwrUnifEx (fun b : Fin mTot → ZMod targetLWR.q => D_red A b))| ≤
      (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Real - Exp_LWR_Unif| ≤ (2 : ℝ) ^ (-(targetLwrBits : ℝ))) :=
  fun hLwe => lwr_achieved_bits_le_target
    ((lwr_same_dim_pmf_transfer_closed ψ hψ0 hψ1 hmed x₀ hpeak D hD0 hD1).2 hLwe) (by decide +kernel)"
              else ""
            let tgtPmfAx := if canEmitTarget then "#print axioms lwr_target_pmf_security_bound\n" else ""
            (s!"
section SameDimPMF

open scoped Matrix

local instance : NeZero targetLWR.q := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
theorem lwr_same_dim_pmf_transfer_closed
    (ψ : Fin (2 * {eta} + 1) → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∑ i : Fin (2 * {eta} + 1), ψ i = 1)
    (hmed : LWRMedianZero ψ)
    (x₀ : ZMod targetLWR.q)
    (hpeak : {usePartB} = false →
      1 / (LWR.peakInverseMass ({distLiteral psi}) {eta} : ℝ) ≤ lwrNarrowModPMF (q := targetLWR.q) ψ x₀)
    (D : Matrix (Fin {mVal}) (Fin targetLWR.n) (ZMod targetLWR.q) → (Fin {mVal} → ZMod targetLWR.p) → ℝ)
    (hD0 : ∀ A w, 0 ≤ D A w) (hD1 : ∀ A w, D A w ≤ 1) :
    let mTot := if {usePartB} then {mVal} else {mVal} + 3
    let ψMod := lwrNarrowModPMF (q := targetLWR.q) ψ
    let D_red := lwrSameDimRed {usePartB} targetLWR.offset x₀ D
    let Exp_LWR_Real : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin {mVal}) (Fin targetLWR.n) (ZMod targetLWR.q) =>
        lwrUnifEx (fun s : Fin targetLWR.n → ZMod targetLWR.q => D A (fun i => roundToZMod targetLWR.q targetLWR.p targetLWR.offset ((A *ᵥ s) i))))
    let Exp_LWR_Unif : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin {mVal}) (Fin targetLWR.n) (ZMod targetLWR.q) =>
        lwrUnifEx (fun v : Fin {mVal} → ZMod targetLWR.q => D A (fun i => roundToZMod targetLWR.q targetLWR.p targetLWR.offset (v i))))
    (∀ A b, 0 ≤ D_red A b ∧ D_red A b ≤ 1) ∧
    ((|lwrUnifEx (fun A : Matrix (Fin mTot) (Fin targetLWR.n) (ZMod targetLWR.q) =>
        lwrUnifEx (fun s : Fin targetLWR.n → ZMod targetLWR.q =>
          lwrPmfEx (lwrIidPMF ψMod) (fun e : Fin mTot → ZMod targetLWR.q => D_red A (A *ᵥ s + e)))) -
      lwrUnifEx (fun A : Matrix (Fin mTot) (Fin targetLWR.n) (ZMod targetLWR.q) =>
        lwrUnifEx (fun b : Fin mTot → ZMod targetLWR.q => D_red A b))| ≤
      (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Real - Exp_LWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ)))) :=
  reduceLWR_sameDimension_pmf_transfer_closed (lwr := targetLWR) (psi := {distLiteral psi}) (usePartB := {usePartB})
    (mVal := {mVal}) (eta := {eta}) (prec := {prec}) (lweTargetBits := lweTargetBits)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ψ hψ0 hψ1 hmed x₀ hpeak D hD0 hD1{tgtPmf}

end SameDimPMF
",
             "#print axioms lwr_same_dim_pmf_transfer_closed\n" ++ tgtPmfAx)
        (s!"
theorem reduction_concrete_stat_bound :
    let nuR : ℝ := 1 - (Nat.totient targetLWR.q : ℝ) / (targetLWR.q : ℝ)
    let thetaQ : ℚ := if {usePartB} then (targetLWR.q : ℚ) else LWR.peakInverseMass ({distLiteral psi}) {eta}
    (Real.sqrt (8 * (thetaQ : ℝ) ^ 3) / (1 - nuR)) ≤ (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) ∧
    ((Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (2 * nuR ^ (targetLWR.n - 1))) + nuR ^ targetLWR.n) / (1 - nuR)) ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)) :=
  (reduceLWR_sameDimension_stat_bound (lwr := targetLWR) (psi := {distLiteral psi}) (usePartB := {usePartB})
    (mVal := {mVal}) (eta := {eta}) (prec := {prec})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2.2.2.2

theorem lwr_concrete_advantage_transfer
    \{ε_LWE ε_LWR : ℝ}
    (hεNn : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hThm62 :
      let nuR : ℝ := 1 - (Nat.totient targetLWR.q : ℝ) / (targetLWR.q : ℝ)
      let thetaQ : ℚ := if {usePartB} then (targetLWR.q : ℚ) else LWR.peakInverseMass ({distLiteral psi}) {eta}
      ε_LWR ≤ (Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (ε_LWE + 2 * nuR ^ (targetLWR.n - 1))) + nuR ^ targetLWR.n) /
        (1 - nuR))
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ)) :=
  reduceLWR_sameDimension_transfer_closed (lwr := targetLWR) (psi := {distLiteral psi}) (usePartB := {usePartB})
    (mVal := {mVal}) (eta := {eta}) (prec := {prec})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hεNn hLwe hThm62 hLeOne
{sdPmfThm}",
         "#print axioms reduction_concrete_stat_bound\n#print axioms lwr_concrete_advantage_transfer\n" ++ sdPmfAx)
      else ("", "")
    | some mVal, none =>
      let sigI := psi.stddevInterval mVal prec
      let sig2I := Interval.mulRound sigI sigI prec
      if 2 ≤ lwr.p && lwr.p ≤ lwr.q && 2 ≤ lwr.n && 1 ≤ mVal && LWR.isMedianZeroNoiseDist psi &&
         1 ≤ lwr.q / (2 * mVal * lwr.p) && 0 ≤ (psi.varianceInterval mVal prec).lo && 0 < sig2I.lo then
        let (sdGPmfThm, sdGPmfAx) :=
          if !lwr.hasUniformSecret then ("", "")
          else
            let tgtPmf :=
              if canEmitTarget then
                s!"

set_option maxHeartbeats 0 in
theorem lwr_target_pmf_security_bound
    (D : Matrix (Fin {mVal}) (Fin targetLWR.n) (ZMod targetLWR.q) → (Fin {mVal} → ZMod targetLWR.p) → ℝ)
    (hD0 : ∀ A w, 0 ≤ D A w) (hD1 : ∀ A w, D A w ≤ 1) :
    let mTot := if {usePartB} then {mVal} else {mVal} + 3
    let σ := ({distLiteral psi} : NoiseDist).stddevReal {mVal}
    let gaussMod := lwrDiscreteGaussianModPMF targetLWR.q σ
    let D_red := lwrSameDimRed {usePartB} targetLWR.offset 0 D
    let Exp_LWR_Real : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin {mVal}) (Fin targetLWR.n) (ZMod targetLWR.q) =>
        lwrUnifEx (fun s : Fin targetLWR.n → ZMod targetLWR.q => D A (fun i => roundToZMod targetLWR.q targetLWR.p targetLWR.offset ((A *ᵥ s) i))))
    let Exp_LWR_Unif : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin {mVal}) (Fin targetLWR.n) (ZMod targetLWR.q) =>
        lwrUnifEx (fun v : Fin {mVal} → ZMod targetLWR.q => D A (fun i => roundToZMod targetLWR.q targetLWR.p targetLWR.offset (v i))))
    (|lwrUnifEx (fun A : Matrix (Fin mTot) (Fin targetLWR.n) (ZMod targetLWR.q) =>
        lwrUnifEx (fun s : Fin targetLWR.n → ZMod targetLWR.q =>
          lwrPmfEx (lwrIidPMF gaussMod) (fun e : Fin mTot → ZMod targetLWR.q => D_red A (A *ᵥ s + e)))) -
      lwrUnifEx (fun A : Matrix (Fin mTot) (Fin targetLWR.n) (ZMod targetLWR.q) =>
        lwrUnifEx (fun b : Fin mTot → ZMod targetLWR.q => D_red A b))| ≤
      (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Real - Exp_LWR_Unif| ≤ (2 : ℝ) ^ (-(targetLwrBits : ℝ))) :=
  fun hLwe => lwr_achieved_bits_le_target
    ((lwr_same_dim_gaussian_pmf_transfer_closed D hD0 hD1).2 hLwe) (by decide +kernel)"
              else ""
            let tgtPmfAx := if canEmitTarget then "#print axioms lwr_target_pmf_security_bound\n" else ""
            (s!"
section SameDimGaussianPMF

open scoped Matrix

local instance : NeZero targetLWR.q := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
theorem lwr_same_dim_gaussian_pmf_transfer_closed
    (D : Matrix (Fin {mVal}) (Fin targetLWR.n) (ZMod targetLWR.q) → (Fin {mVal} → ZMod targetLWR.p) → ℝ)
    (hD0 : ∀ A w, 0 ≤ D A w) (hD1 : ∀ A w, D A w ≤ 1) :
    let mTot := if {usePartB} then {mVal} else {mVal} + 3
    let σ := ({distLiteral psi} : NoiseDist).stddevReal {mVal}
    let gaussMod := lwrDiscreteGaussianModPMF targetLWR.q σ
    let D_red := lwrSameDimRed {usePartB} targetLWR.offset 0 D
    let Exp_LWR_Real : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin {mVal}) (Fin targetLWR.n) (ZMod targetLWR.q) =>
        lwrUnifEx (fun s : Fin targetLWR.n → ZMod targetLWR.q => D A (fun i => roundToZMod targetLWR.q targetLWR.p targetLWR.offset ((A *ᵥ s) i))))
    let Exp_LWR_Unif : ℝ :=
      lwrUnifEx (fun A : Matrix (Fin {mVal}) (Fin targetLWR.n) (ZMod targetLWR.q) =>
        lwrUnifEx (fun v : Fin {mVal} → ZMod targetLWR.q => D A (fun i => roundToZMod targetLWR.q targetLWR.p targetLWR.offset (v i))))
    (∀ A b, 0 ≤ D_red A b ∧ D_red A b ≤ 1) ∧
    ((|lwrUnifEx (fun A : Matrix (Fin mTot) (Fin targetLWR.n) (ZMod targetLWR.q) =>
        lwrUnifEx (fun s : Fin targetLWR.n → ZMod targetLWR.q =>
          lwrPmfEx (lwrIidPMF gaussMod) (fun e : Fin mTot → ZMod targetLWR.q => D_red A (A *ᵥ s + e)))) -
      lwrUnifEx (fun A : Matrix (Fin mTot) (Fin targetLWR.n) (ZMod targetLWR.q) =>
        lwrUnifEx (fun b : Fin mTot → ZMod targetLWR.q => D_red A b))| ≤
      (2 : ℝ) ^ (-(lweTargetBits : ℝ))) →
    (|Exp_LWR_Real - Exp_LWR_Unif| ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ)))) :=
  reduceLWR_sameDimension_gaussian_pmf_transfer_closed (lwr := targetLWR) (psi := {distLiteral psi}) (usePartB := {usePartB})
    (mVal := {mVal}) (prec := {prec}) (lweTargetBits := lweTargetBits)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    D hD0 hD1{tgtPmf}

end SameDimGaussianPMF
",
             "#print axioms lwr_same_dim_gaussian_pmf_transfer_closed\n" ++ tgtPmfAx)
        (s!"
theorem reduction_concrete_stat_bound :
    let maxEta := targetLWR.q / (2 * {mVal} * targetLWR.p)
    let mTot := if {usePartB} then {mVal} else {mVal} + 3
    let nuR : ℝ := 1 - (Nat.totient targetLWR.q : ℝ) / (targetLWR.q : ℝ)
    let thetaQ : ℚ := if {usePartB} then (targetLWR.q : ℚ) else ((2 * maxEta + 1 : ℕ) : ℚ)
    let sigR : ℝ := ({distLiteral psi} : NoiseDist).stddevReal {mVal}
    let tailR : ℝ := ((2 * mTot : ℕ) : ℝ) * Real.exp (-(((maxEta + 1 : ℕ) : ℝ) ^ 2 / (2 * sigR ^ 2)))
    (Real.sqrt (8 * (thetaQ : ℝ) ^ 3) / (1 - nuR)) ≤ (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) ∧
    ((Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (2 * nuR ^ (targetLWR.n - 1) + tailR)) + nuR ^ targetLWR.n) / (1 - nuR)) ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)) :=
  (reduceLWR_sameDimension_gaussian_stat_bound (lwr := targetLWR) (psi := {distLiteral psi}) (usePartB := {usePartB})
    (mVal := {mVal}) (prec := {prec})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2.2.2.2

theorem lwr_concrete_advantage_transfer
    \{ε_LWE ε_LWR : ℝ}
    (hεNn : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hThm62G :
      let maxEta := targetLWR.q / (2 * {mVal} * targetLWR.p)
      let mTot := if {usePartB} then {mVal} else {mVal} + 3
      let nuR : ℝ := 1 - (Nat.totient targetLWR.q : ℝ) / (targetLWR.q : ℝ)
      let thetaQ : ℚ := if {usePartB} then (targetLWR.q : ℚ) else ((2 * maxEta + 1 : ℕ) : ℚ)
      let sigR : ℝ := ({distLiteral psi} : NoiseDist).stddevReal {mVal}
      let tailR : ℝ := ((2 * mTot : ℕ) : ℝ) * Real.exp (-(((maxEta + 1 : ℕ) : ℝ) ^ 2 / (2 * sigR ^ 2)))
      ε_LWR ≤ (Real.sqrt (8 * (thetaQ : ℝ) ^ 3 * (ε_LWE + 2 * nuR ^ (targetLWR.n - 1) + tailR)) + nuR ^ targetLWR.n) /
        (1 - nuR))
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ)) :=
  reduceLWR_sameDimension_gaussian_transfer_closed (lwr := targetLWR) (psi := {distLiteral psi}) (usePartB := {usePartB})
    (mVal := {mVal}) (prec := {prec})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hεNn hLwe hThm62G hLeOne
{sdGPmfThm}",
         "#print axioms reduction_concrete_stat_bound\n#print axioms lwr_concrete_advantage_transfer\n" ++ sdGPmfAx)
      else ("", "")
    | _, _ => ("", "")
  | _ => ("", "")

/-- Emit a standalone end-to-end LWR security certificate combining:
1. Kernel-checked validity of `LWR.reduceLWR targetLWR mode prec`,
2. Kernel-checked uSVP + Dual + BKW lower bounds at `lweTargetBits` on `red.sourceLWE`,
3. Composed real-valued LWR advantage bound via `translateSecurityBits_sound_linear`
   (or `translateSecurityBits_sound_sqrt` for Theorem 6.2) from `LWRTheory`! -/
def emitLWRCertificate (lwr : LWR.LWRParams) (mode : LWR.ReductionMode)
    (model : RedCostModel) (lweTargetBits : Rat) (maxBeta : Nat := maxBetaGlobal)
    (prec : Nat := defaultPrec) (targetLwrBitsOpt : Option Rat := none) : String :=
  let red := LWR.reduceLWR lwr mode prec
  let lwrBits := LWR.translateSecurityBits red (Interval.point lweTargetBits) prec
  let name := if lwr.tag.isEmpty then "CustomLWR" else lwr.tag
  let pSrc := red.sourceLWE.normalize prec
  let rawSplit : Rat := pSrc.xs.jointMinEntropyBits pSrc.n prec
  let splitBits : Rat := if rawSplit ≤ 0 then 1 / 1000000 else rawSplit
  let hasSrcMinEnt : Bool :=
    0 ≤ (pSrc.xs.varianceInterval pSrc.n prec).lo && splitBits ≤ rawSplit
  let srcEntBlock :=
    if hasSrcMinEnt then
      s!"
set_option maxHeartbeats 0 in
theorem source_min_entropy_real_cert :
    (({ratLiteral splitBits} : ℚ) : ℝ) ≤
      (reduction.sourceLWE.normalize {prec}).xs.jointMinEntropyReal (reduction.sourceLWE.normalize {prec}).n :=
  le_trans
    (by exact_mod_cast (by decide +kernel : ({ratLiteral splitBits} : ℚ) ≤
      (reduction.sourceLWE.normalize {prec}).xs.jointMinEntropyBits (reduction.sourceLWE.normalize {prec}).n {prec}))
    (jointMinEntropyBits_le_jointMinEntropyReal (reduction.sourceLWE.normalize {prec}).xs (reduction.sourceLWE.normalize {prec}).n {prec} (by decide +kernel))
"
    else ""
  let srcEntAxiom := if hasSrcMinEnt then "#print axioms source_min_entropy_real_cert\n" else ""
  let srcSplitExpr := if hasSrcMinEnt then "(p.xs.jointMinEntropyReal p.n)" else s!"(({ratLiteral splitBits} : ℚ) : ℝ)"
  let srcSplitProof := if hasSrcMinEnt then "source_min_entropy_real_cert" else "le_rfl"
  let canEmitTarget : Bool := match targetLwrBitsOpt with
    | some tgt => red.certGuard && tgt ≤ lwrBits.lo
    | none => false
  let targetLwrDef := match targetLwrBitsOpt with
    | some tgt => if canEmitTarget then s!"\ndef targetLwrBits : Rat := {ratLiteral tgt}\n" else ""
    | none => ""
  let (concreteModeBlock, concreteModeAxiom) := emitLWRConcreteModeBlock lwr mode prec canEmitTarget
  let isSqrt := red.epsExponent == (1 / 2 : Rat)
  let (targetThm, targetAxiom) := match targetLwrBitsOpt with
    | none => ("", "")
    | some _ =>
      if canEmitTarget then
        if isSqrt then
          (s!"

theorem lwr_target_security_bound
    \{ε_LWE ε_LWR δ₁ δ₂ : ℝ}
    (hε : 0 ≤ ε_LWE) (hδ₁ : 0 ≤ δ₁)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hStat : (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * Real.sqrt δ₁ + δ₂ ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)))
    (hRed : ε_LWR ≤ (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * Real.sqrt (ε_LWE + δ₁) + δ₂)
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-(targetLwrBits : ℝ)) :=
  lwr_achieved_bits_le_target
    (lwr_advantage_transfer hε hδ₁ hLwe hStat hRed hLeOne)
    (by decide +kernel)",
           "#print axioms lwr_target_security_bound\n")
        else
          (s!"

theorem lwr_target_security_bound
    \{ε_LWE ε_LWR : ℝ}
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hRed : ε_LWR ≤ (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * ε_LWE +
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)))
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-(targetLwrBits : ℝ)) :=
  lwr_achieved_bits_le_target
    (lwr_advantage_transfer hLwe hRed hLeOne)
    (by decide +kernel)",
           "#print axioms lwr_target_security_bound\n")
      else ("", "")
  let (transferThm, transferAxiom) :=
    if !red.certGuard then ("", "")
    else if isSqrt then
      (s!"theorem reduction_cert_guard : reduction.certGuard = true := by
  decide +kernel

theorem lwr_advantage_transfer
    \{ε_LWE ε_LWR δ₁ δ₂ : ℝ}
    (hε : 0 ≤ ε_LWE) (hδ₁ : 0 ≤ δ₁)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hStat : (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * Real.sqrt δ₁ + δ₂ ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)))
    (hRed : ε_LWR ≤ (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * Real.sqrt (ε_LWE + δ₁) + δ₂)
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ)) :=
  translateSecurityBits_closed_sqrt reduction lweTargetBits reduction_cert_guard
    (by decide +kernel) hε hδ₁ hLwe hStat hRed hLeOne{targetThm}",
       "#print axioms lwr_advantage_transfer\n")
    else
      (s!"theorem reduction_cert_guard : reduction.certGuard = true := by
  decide +kernel

theorem lwr_advantage_transfer
    \{ε_LWE ε_LWR : ℝ}
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hRed : ε_LWR ≤ (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * ε_LWE +
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)))
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ)) :=
  translateSecurityBits_closed_linear reduction lweTargetBits reduction_cert_guard
    (by decide +kernel) hLwe hRed hLeOne{targetThm}",
       "#print axioms lwr_advantage_transfer\n")
  s!"/-
  Auto-generated FormalLWEestimator End-to-End LWR Security Certificate
  Target LWR : {name} (n={lwr.n}, q={lwr.q}, p={lwr.p}, o={lwr.offset})
  Reduction  : {red.theoremName}
  Model      : {model.name} (GSA)
  Source LWE : ≥ {Interval.formatRat lweTargetBits 2} bits → Certified LWR ≥ {Interval.formatRat lwrBits.lo 2} bits
-/

import FormalProof4FHE.LWE.Estimator.LWRTheory
import FormalProof4FHE.LWE.Estimator.PrimalUSVPTheory
import FormalProof4FHE.LWE.Estimator.DualTheory
import FormalProof4FHE.LWE.Estimator.CodedBKWTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalLWRCertificate

set_option maxRecDepth 200000

def targetLWR : LWR.LWRParams :=
  {lwrParamsLiteral lwr}

def reductionMode : LWR.ReductionMode :=
  {lwrModeLiteral mode}

def reduction : LWR.LWRReduction :=
  LWR.reduceLWR targetLWR reductionMode {prec}

def targetModel : RedCostModel := {modelLiteral model}

def lweTargetBits : Rat := {ratLiteral lweTargetBits}
{targetLwrDef}
theorem reduction_valid : reduction.valid = true := by
  decide +kernel

theorem lwr_bits_ge :
    ({ratLiteral lwrBits.lo} : Rat) ≤
      (LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo := by
  decide +kernel
{srcEntBlock}
theorem source_usvp_cert :
    PrimalUSVP.certifyLowerBound reduction.sourceLWE targetModel lweTargetBits {maxBeta} {prec} = true := by
  decide +kernel

theorem source_dual_cert :
    Dual.certifyDualLowerBound reduction.sourceLWE targetModel lweTargetBits {maxBeta} (99 / 100) {prec} = true := by
  decide +kernel

theorem source_bkw_cert :
    CodedBKW.certifyLowerBound reduction.sourceLWE lweTargetBits ({ratLiteral splitBits}) (99 / 100) {prec} = true := by
  decide +kernel

theorem source_pre_ok :
    PrimalUSVP.precomputeGuard reduction.sourceLWE {prec} = true := by
  decide +kernel

theorem source_usvp_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams reduction.sourceLWE {prec} source_pre_ok
    ∀ beta d : ℕ, 40 ≤ beta → beta ≤ {maxBeta} →
      PrimalUSVP.validDim P beta d → P.succeeds beta d →
      (lweTargetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBound_allModels_sound
    (by omega) source_pre_ok source_usvp_cert

theorem source_dual_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      40 ≤ beta → beta ≤ {maxBeta} → 1 ≤ mUsed → 1 ≤ rho →
      (lweTargetBits : ℝ) ≤ dualLog2CostReal targetModel p.n mUsed beta ((99 / 100 : ℚ) : ℝ) rho sigmaS c :=
  certifyDualLowerBound_allModels_noProg_sound
    (by omega) (by norm_num) (by norm_num)
    (by decide +kernel) source_dual_cert

theorem source_bkw_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    ∀ b t : ℕ, 1 ≤ b → 1 ≤ t →
      (lweTargetBits : ℝ) ≤
        bkwLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          ((99 / 100 : ℚ) : ℝ) ({srcSplitExpr}) b t :=
  fun b t hb1 ht1 =>
    le_trans
      (CodedBKW.certifyLowerBound_sound
        (by norm_num) (by norm_num) (by decide +kernel) source_bkw_cert b t hb1 ht1)
      (bkwLowerCostReal_mono_entropy {srcSplitProof})
{concreteModeBlock}
{transferThm}

#print axioms reduction_valid
{srcEntAxiom}#print axioms source_usvp_real_bound
#print axioms source_dual_real_bound
#print axioms source_bkw_real_bound
{concreteModeAxiom}{transferAxiom}{targetAxiom}
end FormalLWRCertificate
"

/-- Shared helper emitting all-31-model unbounded source-LWE attack certificates + real bounds +
optional `KF15` progressive BKW, quantum variable-width BKW, `AroraGB` (`Steiner` or `TailCutGaussian`),
and `Guess` (`MITM/Rep-0` or `AnySecret`) blocks for `emitLWRUnboundedCertificate` and
`emitLWRRenyiUnboundedCertificate` (supporting both classical and `--quantum` modes!).
Returns `(extraImports, sourceBody, sourceAxioms)`. -/
def emitSourceLWEUnboundedBlocks (srcLWE : LWEParams) (model : RedCostModel)
    (lweTargetBits splitBits rawSplit : Rat)
    (srcSplitExpr srcSplitProof : String)
    (hasTwoStep : Bool) (prec : Nat) (quantumCert : Bool := false) : (String × String × String) :=
  let pSrc := srcLWE.normalize prec
  let effSplitBits : Rat := if quantumCert then splitBits / 2 else splitBits
  let hasSrcMinEnt : Bool := srcSplitProof != "le_rfl"
  let srcEffSplitExpr : String :=
    if !hasSrcMinEnt then s!"(({ratLiteral effSplitBits} : ℚ) : ℝ)"
    else if quantumCert then "(1 / 2 : ℝ) * (p.xs.jointMinEntropyReal p.n)"
    else srcSplitExpr
  let srcEffSplitProof : String :=
    if !hasSrcMinEnt then "le_rfl"
    else if quantumCert then "source_eff_min_entropy_real_cert"
    else srcSplitProof
  let effEntSubThm : String :=
    if quantumCert && hasSrcMinEnt then
      s!"theorem source_eff_min_entropy_real_cert :
    (({ratLiteral effSplitBits} : ℚ) : ℝ) ≤
      (1 / 2 : ℝ) * (reduction.sourceLWE.normalize {prec}).xs.jointMinEntropyReal (reduction.sourceLWE.normalize {prec}).n :=
  le_trans
    (by norm_num : (({ratLiteral effSplitBits} : ℚ) : ℝ) ≤ (1 / 2 : ℝ) * (({ratLiteral splitBits} : ℚ) : ℝ))
    (mul_le_mul_of_nonneg_left source_min_entropy_real_cert (by norm_num))

"
    else ""
  let effEntAx : String :=
    if quantumCert && hasSrcMinEnt then "#print axioms source_eff_min_entropy_real_cert\n" else ""
  let fastUsvp := hasLinearSlope model && model.progCGuard prec
  let usvpUnbD :=
    if fastUsvp then PrimalUSVP.certifyLowerBoundTrulyUnbounded srcLWE model lweTargetBits true 16 prec
    else PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded srcLWE model lweTargetBits true 16 prec
  let usvpBndD := !usvpUnbD &&
    (if fastUsvp then PrimalUSVP.certifyLowerBoundTrulyUnbounded srcLWE model lweTargetBits false 16 prec
     else PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded srcLWE model lweTargetBits false 16 prec)
  let includeUsvp := usvpUnbD || usvpBndD || !hasTwoStep
  let (usvpBody, usvpAx) :=
    if !includeUsvp then ("", "")
    else if fastUsvp && (usvpUnbD || !usvpBndD) then
      (s!"theorem source_pre_unbounded_d_ok :
    PrimalUSVP.precomputeGuard \{ reduction.sourceLWE with m := none } {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem source_usvp_unbounded_cert :
    PrimalUSVP.certifyLowerBoundTrulyUnbounded reduction.sourceLWE targetModel lweTargetBits true 16 {prec} = true := by
  decide +kernel

theorem source_usvp_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams \{ reduction.sourceLWE with m := none } {prec} source_pre_unbounded_d_ok
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      P.succeeds beta d → (lweTargetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBoundUnboundedD_noProg_sound
    (by decide +kernel) (by omega) source_pre_unbounded_d_ok source_usvp_unbounded_cert
",
       "#print axioms source_usvp_real_bound\n")
    else if fastUsvp then
      (s!"set_option maxHeartbeats 0 in
theorem source_usvp_unbounded_cert :
    PrimalUSVP.certifyLowerBoundTrulyUnbounded reduction.sourceLWE targetModel lweTargetBits false 16 {prec} = true := by
  decide +kernel

theorem source_usvp_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams reduction.sourceLWE {prec} source_pre_ok
    ∀ beta d : ℕ, 2 ≤ beta → PrimalUSVP.validDim P beta d →
      P.succeeds beta d → (lweTargetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBoundTrulyUnbounded_noProg_sound
    (by decide +kernel) (by omega) source_pre_ok source_usvp_unbounded_cert
",
       "#print axioms source_usvp_real_bound\n")
    else if usvpUnbD || !usvpBndD then
      (s!"theorem source_pre_unbounded_d_ok :
    PrimalUSVP.precomputeGuard \{ reduction.sourceLWE with m := none } {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem source_usvp_unbounded_cert :
    PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded reduction.sourceLWE targetModel lweTargetBits true 16 {prec} = true := by
  decide +kernel

theorem source_usvp_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams \{ reduction.sourceLWE with m := none } {prec} source_pre_unbounded_d_ok
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      P.succeeds beta d → (lweTargetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBoundAllModelsUnboundedD_sound
    (by omega) source_pre_unbounded_d_ok source_usvp_unbounded_cert
",
       "#print axioms source_usvp_real_bound\n")
    else
      (s!"set_option maxHeartbeats 0 in
theorem source_usvp_unbounded_cert :
    PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded reduction.sourceLWE targetModel lweTargetBits false 16 {prec} = true := by
  decide +kernel

theorem source_usvp_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams reduction.sourceLWE {prec} source_pre_ok
    ∀ beta d : ℕ, 2 ≤ beta → PrimalUSVP.validDim P beta d →
      P.succeeds beta d → (lweTargetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded_sound
    (by omega) source_pre_ok source_usvp_unbounded_cert
",
       "#print axioms source_usvp_real_bound\n")
  let bddUnbD :=
    if hasLinearSlope model then
      PrimalHybrid.certifyBDDLowerBoundTrulyUnbounded srcLWE model lweTargetBits true 16 16 prec
    else
      PrimalHybrid.certifyBDDLowerBoundAllModelsTrulyUnbounded srcLWE model lweTargetBits true 16 16 prec
  let bddBody :=
    if hasLinearSlope model then
      s!"set_option maxHeartbeats 0 in
theorem source_bdd_unbounded_cert :
    PrimalHybrid.certifyBDDLowerBoundTrulyUnbounded reduction.sourceLWE targetModel lweTargetBits {bddUnbD} 16 16 {prec} = true := by
  decide +kernel

theorem source_bdd_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    let mEmb := if {bddUnbD} then none else p.primalMaxDim {prec}
    ∀ beta svpDim d : ℕ, 2 ≤ beta → 2 ≤ svpDim →
      bddValidDim p.n mEmb beta svpDim d →
      bddSucceedsReal d p.n p.q beta svpDim p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
      (lweTargetBits : ℝ) ≤ bddLog2CostReal targetModel beta d svpDim :=
  certifyBDDLowerBoundTrulyUnbounded_sound
    (by decide +kernel) (by omega) source_pre_ok source_bdd_unbounded_cert"
    else
      s!"set_option maxHeartbeats 0 in
theorem source_bdd_unbounded_cert :
    PrimalHybrid.certifyBDDLowerBoundAllModelsTrulyUnbounded reduction.sourceLWE targetModel lweTargetBits {bddUnbD} 16 16 {prec} = true := by
  decide +kernel

theorem source_bdd_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    let mEmb := if {bddUnbD} then none else p.primalMaxDim {prec}
    ∀ beta svpDim d : ℕ, 2 ≤ beta → 2 ≤ svpDim →
      bddValidDim p.n mEmb beta svpDim d →
      bddSucceedsReal d p.n p.q beta svpDim p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
      (lweTargetBits : ℝ) ≤ bddLog2CostReal targetModel beta d svpDim :=
  certifyBDDLowerBoundAllModelsTrulyUnbounded_sound
    (by omega) source_pre_ok source_bdd_unbounded_cert"
  let d0 := Dual.certifyDualAllModelsTrulyUnbounded srcLWE model lweTargetBits (99 / 100) 16 prec
  let dh0 := Dual.certifyDualHybridAllModelsTrulyUnbounded srcLWE model lweTargetBits effSplitBits (99 / 100) 8 16 prec
  let shanScaleSrc : Rat := if quantumCert then 1 / 2 else 1
  let rawShanSrc : Rat := max rawSplit (pSrc.xs.jointShannonLowerBits pSrc.n prec)
  let hShanBase : Rat := if rawShanSrc ≤ 0 then 1 / 1000000 else rawShanSrc
  let hShanSrc : Rat := shanScaleSrc * hShanBase
  let mPenSrc : Rat := if quantumCert then 1 else 3 / 2
  let pExpSrc : Rat := 2076 / 10000
  let rhoMinSrc : Rat := if model.sieveRhoLower > 1 then model.sieveRhoLower else 1
  let dAll := !d0 &&
    Dual.certifyDualAllRhoAllModelsTrulyUnbounded srcLWE model lweTargetBits pExpSrc 1 (99 / 100) 16 prec
  let dhAll := !dh0 &&
    Dual.certifyDualHybridAllRhoAllModelsTrulyUnbounded srcLWE model lweTargetBits effSplitBits hShanSrc mPenSrc pExpSrc 1 (99 / 100) 8 16 prec
  let hasShanSrc : Bool :=
    !dh0 && 0 ≤ (pSrc.xs.varianceInterval pSrc.n prec).lo && hShanSrc ≤ shanScaleSrc * rawShanSrc
  let shanThmSrc :=
    if hasShanSrc then
      s!"set_option maxHeartbeats 0 in
theorem source_shannon_entropy_real_cert :
    (({ratLiteral hShanSrc} : ℚ) : ℝ) ≤
      (({ratLiteral shanScaleSrc} : ℚ) : ℝ) *
        (reduction.sourceLWE.normalize {prec}).xs.jointShannonLowerReal (reduction.sourceLWE.normalize {prec}).n := by
  have hmaxR :
      ((max ((reduction.sourceLWE.normalize {prec}).xs.jointMinEntropyBits (reduction.sourceLWE.normalize {prec}).n {prec})
            ((reduction.sourceLWE.normalize {prec}).xs.jointShannonLowerBits (reduction.sourceLWE.normalize {prec}).n {prec}) : ℚ) : ℝ) ≤
        (reduction.sourceLWE.normalize {prec}).xs.jointShannonLowerReal (reduction.sourceLWE.normalize {prec}).n := by
    rw [Rat.cast_max]
    exact max_le
      (le_trans
        (jointMinEntropyBits_le_jointMinEntropyReal (reduction.sourceLWE.normalize {prec}).xs (reduction.sourceLWE.normalize {prec}).n {prec} (by decide +kernel))
        (jointMinEntropyReal_le_jointShannonLowerReal (reduction.sourceLWE.normalize {prec}).xs (reduction.sourceLWE.normalize {prec}).n))
      (jointShannonLowerBits_le_jointShannonLowerReal (reduction.sourceLWE.normalize {prec}).xs (reduction.sourceLWE.normalize {prec}).n {prec} (by decide +kernel))
  have hq : ({ratLiteral hShanSrc} : ℚ) ≤
      ({ratLiteral shanScaleSrc} : ℚ) *
        max ((reduction.sourceLWE.normalize {prec}).xs.jointMinEntropyBits (reduction.sourceLWE.normalize {prec}).n {prec})
            ((reduction.sourceLWE.normalize {prec}).xs.jointShannonLowerBits (reduction.sourceLWE.normalize {prec}).n {prec}) := by
    decide +kernel
  have hqR : (({ratLiteral hShanSrc} : ℚ) : ℝ) ≤
      (({ratLiteral shanScaleSrc} : ℚ) : ℝ) *
        ((max ((reduction.sourceLWE.normalize {prec}).xs.jointMinEntropyBits (reduction.sourceLWE.normalize {prec}).n {prec})
              ((reduction.sourceLWE.normalize {prec}).xs.jointShannonLowerBits (reduction.sourceLWE.normalize {prec}).n {prec}) : ℚ) : ℝ) := by
    simpa only [Rat.cast_mul] using (show (({ratLiteral hShanSrc} : ℚ) : ℝ) ≤ _ by exact_mod_cast hq)
  exact le_trans hqR (mul_le_mul_of_nonneg_left hmaxR (by norm_num))

"
    else ""
  let srcShanExpr :=
    if hasShanSrc then s!"(({ratLiteral shanScaleSrc} : ℚ) : ℝ) * (p.xs.jointShannonLowerReal p.n)"
    else s!"(({ratLiteral hShanSrc} : ℚ) : ℝ)"
  let srcShanProof := if hasShanSrc then "source_shannon_entropy_real_cert" else "le_rfl"
  let dualExtraAx := if hasShanSrc then "#print axioms source_shannon_entropy_real_cert\n" else ""
  let dualClassicBody :=
    if d0 then
      s!"set_option maxHeartbeats 0 in
theorem source_dual_unbounded_cert :
    Dual.certifyDualAllModelsTrulyUnbounded reduction.sourceLWE targetModel lweTargetBits (99 / 100) 16 {prec} = true := by
  decide +kernel

theorem source_dual_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → 1 ≤ rho →
      (lweTargetBits : ℝ) ≤ dualLog2CostReal targetModel p.n mUsed beta ((99 / 100 : ℚ) : ℝ) rho sigmaS c :=
  certifyDualAllModelsTrulyUnbounded_sound
    (by omega) (by norm_num) (by norm_num)
    (by decide +kernel) source_dual_unbounded_cert"
    else if dAll then
      s!"set_option maxHeartbeats 0 in
theorem source_dual_unbounded_cert :
    Dual.certifyDualAllRhoAllModelsTrulyUnbounded reduction.sourceLWE targetModel lweTargetBits ({ratLiteral pExpSrc}) 1 (99 / 100) 16 {prec} = true := by
  decide +kernel

theorem source_dual_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → 1 ≤ rho →
      (lweTargetBits : ℝ) ≤ dualLog2CostAmortizedReal targetModel p.n mUsed beta
        (dualEffectivePoolExpReal (({ratLiteral pExpSrc} : ℚ) : ℝ) ((1 : ℚ) : ℝ) rho)
        ((99 / 100 : ℚ) : ℝ) rho sigmaS c :=
  fun _ _ _ hb2 hm1 hmMax hrho =>
    certifyDualAllRhoAllModelsTrulyUnbounded_sound
      (by omega) (by norm_num) (by norm_num)
      (by decide +kernel) source_dual_unbounded_cert hb2 hm1 hmMax hrho"
    else
      s!"set_option maxHeartbeats 0 in
theorem source_dual_unbounded_cert :
    Dual.certifyDualLowerBoundAmortizedTrulyUnbounded reduction.sourceLWE targetModel lweTargetBits ({ratLiteral pExpSrc}) (99 / 100) 16 {prec} ({ratLiteral rhoMinSrc}) = true := by
  decide +kernel

theorem source_dual_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → (({ratLiteral rhoMinSrc} : ℚ) : ℝ) ≤ rho →
      (lweTargetBits : ℝ) ≤ dualLog2CostAmortizedReal targetModel p.n mUsed beta
        (({ratLiteral pExpSrc} : ℚ) : ℝ) ((99 / 100 : ℚ) : ℝ) rho sigmaS c :=
  fun _ _ _ hb2 hm1 hmMax hrho =>
    certifyDualLowerBoundAmortizedAllModelsTrulyUnbounded_sound
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) source_dual_unbounded_cert hb2 hm1 hmMax hrho"
  let dualHybridBody :=
    if dh0 then
      s!"set_option maxHeartbeats 0 in
theorem source_dual_hybrid_unbounded_cert :
    Dual.certifyDualHybridAllModelsTrulyUnbounded reduction.sourceLWE targetModel lweTargetBits ({ratLiteral effSplitBits}) (99 / 100) 8 16 {prec} = true := by
  decide +kernel

theorem source_dual_hybrid_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → 1 ≤ rho →
      (lweTargetBits : ℝ) ≤ dualHybridLog2CostReal targetModel p.n kLat mUsed beta
        ({srcEffSplitExpr}) ((99 / 100 : ℚ) : ℝ) rho sigmaS c :=
  fun kLat beta mUsed rho hk hb2 hm1 hmMax hrho =>
    le_trans
      (certifyDualHybridAllModelsTrulyUnbounded_sound
        (by omega) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) source_dual_hybrid_unbounded_cert kLat beta mUsed rho hk hb2 hm1 hmMax hrho)
      (dualHybridLog2CostReal_mono_entropy {srcEffSplitProof})"
    else if dhAll then
      s!"set_option maxHeartbeats 0 in
theorem source_dual_hybrid_unbounded_cert :
    Dual.certifyDualHybridAllRhoAllModelsTrulyUnbounded reduction.sourceLWE targetModel lweTargetBits ({ratLiteral effSplitBits}) ({ratLiteral hShanSrc}) ({ratLiteral mPenSrc}) ({ratLiteral pExpSrc}) 1 (99 / 100) 8 16 {prec} = true := by
  decide +kernel

theorem source_dual_hybrid_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → 1 ≤ rho →
      (lweTargetBits : ℝ) ≤ dualHybridLog2CostAmortizedReal targetModel p.n kLat mUsed beta
        ({srcEffSplitExpr}) ({srcShanExpr}) (({ratLiteral mPenSrc} : ℚ) : ℝ)
        (dualEffectivePoolExpReal (({ratLiteral pExpSrc} : ℚ) : ℝ) ((1 : ℚ) : ℝ) rho)
        ((99 / 100 : ℚ) : ℝ) rho sigmaS c :=
  fun _ _ _ _ hk hb2 hm1 hmMax hrho =>
    le_trans
      (certifyDualHybridAllRhoAllModelsTrulyUnbounded_sound
        (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) source_dual_hybrid_unbounded_cert hk hb2 hm1 hmMax hrho)
      (dualHybridLog2CostAmortizedReal_mono_entropy {srcEffSplitProof} {srcShanProof})"
    else
      s!"set_option maxHeartbeats 0 in
theorem source_dual_hybrid_unbounded_cert :
    Dual.certifyDualHybridLowerBoundAmortizedTrulyUnbounded reduction.sourceLWE targetModel lweTargetBits ({ratLiteral effSplitBits}) ({ratLiteral hShanSrc}) ({ratLiteral mPenSrc}) ({ratLiteral pExpSrc}) (99 / 100) 8 16 {prec} ({ratLiteral rhoMinSrc}) = true := by
  decide +kernel

theorem source_dual_hybrid_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → (({ratLiteral rhoMinSrc} : ℚ) : ℝ) ≤ rho →
      (lweTargetBits : ℝ) ≤ dualHybridLog2CostAmortizedReal targetModel p.n kLat mUsed beta
        ({srcEffSplitExpr}) ({srcShanExpr}) (({ratLiteral mPenSrc} : ℚ) : ℝ) (({ratLiteral pExpSrc} : ℚ) : ℝ)
        ((99 / 100 : ℚ) : ℝ) rho sigmaS c :=
  fun _ _ _ _ hk hb2 hm1 hmMax hrho =>
    le_trans
      (certifyDualHybridLowerBoundAmortizedAllModelsTrulyUnbounded_sound
        (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) source_dual_hybrid_unbounded_cert hk hb2 hm1 hmMax hrho)
      (dualHybridLog2CostAmortizedReal_mono_entropy {srcEffSplitProof} {srcShanProof})"
  let dualBody := s!"{shanThmSrc}{dualClassicBody}\n\n{dualHybridBody}"
  let kf15Ok := CodedBKW.certifyKF15ProgBKWLowerBound srcLWE lweTargetBits splitBits quantumCert (99 / 100) prec
  let kf15Body :=
    if kf15Ok then
      s!"

set_option maxHeartbeats 0 in
theorem source_bkw_kf15_prog_cert :
    CodedBKW.certifyKF15ProgBKWLowerBound reduction.sourceLWE lweTargetBits ({ratLiteral splitBits}) {quantumCert} (99 / 100) {prec} = true := by
  decide +kernel

theorem source_bkw_kf15_prog_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    ∀ steps : List (ℕ × ℕ), (∀ bp ∈ steps, 1 ≤ bp.1 ∧ 2 ≤ bp.2) →
      (lweTargetBits : ℝ) ≤
        kf15ProgLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (p.xs.varianceReal p.n) ((99 / 100 : ℚ) : ℝ) ({srcSplitExpr}) {quantumCert} steps :=
  CodedBKW.certifyKF15ProgBKWLowerBound_sound
    {srcSplitProof} (by norm_num) (by norm_num) (by decide +kernel) source_bkw_kf15_prog_cert"
    else ""
  let kf15Ax := if kf15Ok then "#print axioms source_bkw_kf15_prog_real_bound\n" else ""
  let qVarBkwOk := quantumCert &&
    CodedBKW.certifyQuantumVariableWidthBKWLowerBound srcLWE lweTargetBits splitBits (99 / 100) prec
  let qVarBkwBody :=
    if qVarBkwOk then
      s!"

set_option maxHeartbeats 0 in
theorem source_bkw_quantum_var_width_cert :
    CodedBKW.certifyQuantumVariableWidthBKWLowerBound reduction.sourceLWE lweTargetBits ({ratLiteral splitBits}) (99 / 100) {prec} = true := by
  decide +kernel

theorem source_bkw_quantum_var_width_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    ∀ steps : List ℕ, (∀ b ∈ steps, 1 ≤ b) →
      (lweTargetBits : ℝ) ≤
        bkwQuantumVariableWidthLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          ((99 / 100 : ℚ) : ℝ) ({srcSplitExpr}) steps := by
  intro p steps hsteps
  refine le_trans (CodedBKW.certifyQuantumVariableWidthBKWLowerBound_sound
    (by norm_num) (by norm_num) (by decide +kernel) source_bkw_quantum_var_width_cert steps hsteps) ?_
  have hguess : (1 / 2 : ℝ) * (((p.n - steps.sum : ℕ) : ℝ) * (({ratLiteral splitBits} : ℚ) : ℝ)) ≤
      (1 / 2 : ℝ) * (((p.n - steps.sum : ℕ) : ℝ) * ({srcSplitExpr})) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left {srcSplitProof} (Nat.cast_nonneg _)) (by norm_num)
  unfold bkwQuantumVariableWidthLowerCostReal
  cases steps <;> exact log2AddReal_mono le_rfl hguess"
    else ""
  let qVarBkwAx := if qVarBkwOk then "#print axioms source_bkw_quantum_var_width_real_bound\n" else ""
  let gbOmega : Nat := if quantumCert then 1 else 2
  let gbAmpScale : Rat := if quantumCert then 1 / 2 else 1
  let gbBounded := (AroraGB.boundedEquationsAt pSrc pSrc.n prec).isSome
  let gbSteinerOk := gbBounded &&
    AroraGB.certifySteinerHybridGBFullLowerBound srcLWE lweTargetBits effSplitBits 1 (gbOmega : Rat) none prec
  let gbTailOk := !gbBounded &&
    AroraGB.isDiscreteGaussian pSrc.xe &&
    0 ≤ (pSrc.xe.varianceInterval (pSrc.m.getD pSrc.n) prec).lo &&
    AroraGB.certifyTailCutGaussianAlgebraicLowerBound srcLWE lweTargetBits effSplitBits 1 (gbOmega : Rat) gbAmpScale prec
  let gbFiniteTailOk := !gbBounded && !gbTailOk &&
    AroraGB.isDiscreteGaussian pSrc.xe &&
    0 ≤ (pSrc.xe.varianceInterval (pSrc.m.getD pSrc.n) prec).lo &&
    AroraGB.certifyFiniteSampleTailCutGBLowerBound srcLWE lweTargetBits effSplitBits 1 (gbOmega : Rat) gbAmpScale none prec
  let gbImp := if gbSteinerOk || gbTailOk || gbFiniteTailOk then "import FormalProof4FHE.LWE.Estimator.AroraGBTheory\n" else ""
  let (gbBody, gbAx) :=
    if gbSteinerOk then
      (s!"

set_option maxHeartbeats 0 in
theorem source_arora_gb_cert :
    AroraGB.certifySteinerHybridGBFullLowerBound reduction.sourceLWE lweTargetBits ({ratLiteral effSplitBits}) 1 {gbOmega} none {prec} = true := by
  decide +kernel

theorem source_arora_gb_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    let dLim := min (2 * p.n) 64
    let maxVarExp := AroraGB.secretMaxVarExp p.xs
    ∀ kGuess : ℕ, kGuess ≤ p.n →
      ∃ D, AroraGB.boundedEquationsAt p (p.n - kGuess) {prec} = some D ∧
        ∀ dreg : ℕ, AroraGB.isValidRegDegree (p.n - kGuess) D dLim dreg →
          (lweTargetBits : ℝ) ≤ (1 : ℝ) * (kGuess : ℝ) * ({srcEffSplitExpr}) +
            (({gbOmega} : ℚ) : ℝ) * (Real.log ((AroraGB.natMonomialCount maxVarExp (p.n - kGuess) dreg : ℕ) : ℝ) / Real.log 2) :=
  AroraGB.certifySteinerHybridGBFullLowerBound_sound {srcEffSplitProof} source_arora_gb_cert",
       "#print axioms source_arora_gb_real_bound\n")
    else if gbTailOk then
      (s!"

set_option maxHeartbeats 0 in
theorem source_arora_gb_tailcut_cert :
    AroraGB.certifyTailCutGaussianAlgebraicLowerBound reduction.sourceLWE lweTargetBits ({ratLiteral effSplitBits}) 1 {gbOmega} ({ratLiteral gbAmpScale}) {prec} = true := by
  decide +kernel

theorem source_arora_gb_tailcut_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    let maxExpOpt := AroraGB.secretMaxVarExp p.xs
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    AroraGB.isDiscreteGaussian p.xe = true ∧
      ∀ kGuess B dSolv : ℕ, kGuess ≤ p.n → 2 * B + 1 ≤ dSolv →
        (lweTargetBits : ℝ) ≤
          tailCutAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
            sigmaE ({srcEffSplitExpr}) (1 : ℝ) (({gbOmega} : ℚ) : ℝ) (({ratLiteral gbAmpScale} : ℚ) : ℝ) ∧
        (lweTargetBits : ℝ) ≤
          tailCutPMFAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
            sigmaE ({srcEffSplitExpr}) (1 : ℝ) (({gbOmega} : ℚ) : ℝ) (({ratLiteral gbAmpScale} : ℚ) : ℝ) :=
  AroraGB.certifyTailCutGaussianAlgebraicLowerBound_sound {srcEffSplitProof} (by decide +kernel) source_arora_gb_tailcut_cert",
       "#print axioms source_arora_gb_tailcut_real_bound\n")
    else if gbFiniteTailOk then
      (s!"

set_option maxHeartbeats 0 in
theorem source_arora_gb_finite_tailcut_cert :
    AroraGB.certifyFiniteSampleTailCutGBLowerBound reduction.sourceLWE lweTargetBits ({ratLiteral effSplitBits}) 1 {gbOmega} ({ratLiteral gbAmpScale}) none {prec} = true := by
  decide +kernel

theorem source_arora_gb_finite_tailcut_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    let dLim := min (2 * p.n) 64
    let maxExpOpt := AroraGB.secretMaxVarExp p.xs
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    AroraGB.isDiscreteGaussian p.xe = true ∧
      ∀ kGuess B dSolv : ℕ, kGuess ≤ p.n → 2 * B + 1 ≤ dSolv →
        AroraGB.isValidRegDegree (p.n - kGuess)
          (AroraGB.tailCutBoundedEquationsAt p B (p.n - kGuess) {prec}) dLim dSolv →
        (lweTargetBits : ℝ) ≤
          tailCutAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
            sigmaE ({srcEffSplitExpr}) (1 : ℝ) (({gbOmega} : ℚ) : ℝ) (({ratLiteral gbAmpScale} : ℚ) : ℝ) ∧
        (lweTargetBits : ℝ) ≤
          tailCutPMFAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
            sigmaE ({srcEffSplitExpr}) (1 : ℝ) (({gbOmega} : ℚ) : ℝ) (({ratLiteral gbAmpScale} : ℚ) : ℝ) :=
  AroraGB.certifyFiniteSampleTailCutGBLowerBound_sound {srcEffSplitProof} (by decide +kernel) source_arora_gb_finite_tailcut_cert",
       "#print axioms source_arora_gb_finite_tailcut_real_bound\n")
    else ("", "")
  let suppBounded := (Guess.exactSupportLog2 pSrc.xs pSrc.n prec).isSome
  let mitmOk := suppBounded && !quantumCert &&
    Guess.certifySupportLowerBound srcLWE lweTargetBits false prec &&
    Guess.certifyMITMAndRep0LowerBound srcLWE lweTargetBits prec
  let qMitmOk := suppBounded && quantumCert &&
    Guess.certifySupportLowerBound srcLWE lweTargetBits true prec &&
    Guess.certifyQuantumMITMAndRep0LowerBound srcLWE lweTargetBits prec
  let anyGuessSrcOk := !suppBounded &&
    Guess.certifyAnySecretGuessLowerBound srcLWE lweTargetBits splitBits quantumCert prec
  let guessImp := if mitmOk || qMitmOk || anyGuessSrcOk then "import FormalProof4FHE.LWE.Estimator.GuessTheory\n" else ""
  let (guessBody, guessAx) :=
    if qMitmOk then
      (s!"

set_option maxHeartbeats 0 in
theorem source_secret_quantum_mitm_rep0_cert :
    Guess.certifyQuantumMITMAndRep0LowerBound reduction.sourceLWE lweTargetBits {prec} = true := by
  decide +kernel

theorem source_secret_quantum_mitm_rep0_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    (lweTargetBits : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (exactSupportCardReal p.xs p.n) / Real.log 2) ∧
      (∀ posCnt negCnt : ℕ, p.xs = .sparseTernary posCnt negCnt →
        posCnt + negCnt ≤ p.n ∧
          ∀ eps : ℕ,
            2 * eps ≤ p.n - (posCnt + negCnt) →
            (posCnt - posCnt / 2) + eps + (negCnt - negCnt / 2) + eps ≤ p.n →
            (lweTargetBits : ℝ) ≤
              (1 / 2 : ℝ) *
                log2AddReal ((1 / 2 : ℝ) * may21Rep0Log2L1Real p.n posCnt negCnt eps)
                  (may21Rep0Log2L1Real p.n posCnt negCnt eps -
                    may21Rep0Log2RReal p.n posCnt negCnt eps)) :=
  Guess.certifyQuantumMITMAndRep0LowerBound_sound source_secret_quantum_mitm_rep0_cert

theorem source_secret_quantum_mitm_rep0_card_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    (lweTargetBits : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (exactSupportCardReal p.xs p.n) / Real.log 2) ∧
      (∀ (posCnt negCnt : ℕ), p.xs = .sparseTernary posCnt negCnt →
        posCnt + negCnt ≤ p.n ∧
          ∀ (s : Fin p.n → ℤ),
            (∀ i : Fin p.n, s i = 1 ∨ s i = -1 ∨ s i = 0) →
            (Finset.univ.filter (fun i => s i = 1)).card = posCnt →
            (Finset.univ.filter (fun i => s i = -1)).card = negCnt →
            ∀ eps : ℕ,
              2 * eps ≤ p.n - (posCnt + negCnt) →
              (posCnt - posCnt / 2) + eps + (negCnt - negCnt / 2) + eps ≤ p.n →
              let log2L1 := Real.log (((may21Rep0HalfSpace p.n
                ((posCnt - posCnt / 2) + eps) ((negCnt - negCnt / 2) + eps)).card : ℕ) : ℝ) /
                  Real.log 2
              let log2R := Real.log (((may21Rep0Fiber s (posCnt / 2) (negCnt / 2) eps).card : ℕ) : ℝ) /
                  Real.log 2
              (lweTargetBits : ℝ) ≤
                (1 / 2 : ℝ) * log2AddReal ((1 / 2 : ℝ) * log2L1) (log2L1 - log2R)) :=
  Guess.certifyQuantumMITMAndRep0LowerBound_card_sound source_secret_quantum_mitm_rep0_cert",
       "#print axioms source_secret_quantum_mitm_rep0_real_bound\n#print axioms source_secret_quantum_mitm_rep0_card_real_bound\n")
    else if mitmOk then
      (s!"

set_option maxHeartbeats 0 in
theorem source_secret_mitm_rep0_cert :
    Guess.certifyMITMAndRep0LowerBound reduction.sourceLWE lweTargetBits {prec} = true := by
  decide +kernel

theorem source_secret_mitm_rep0_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    (lweTargetBits : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (exactSupportCardReal p.xs p.n) / Real.log 2) ∧
      (∀ posCnt negCnt : ℕ, p.xs = .sparseTernary posCnt negCnt →
        posCnt + negCnt ≤ p.n ∧
          ∀ eps : ℕ,
            2 * eps ≤ p.n - (posCnt + negCnt) →
            (posCnt - posCnt / 2) + eps + (negCnt - negCnt / 2) + eps ≤ p.n →
            (lweTargetBits : ℝ) ≤
              log2AddReal ((1 / 2 : ℝ) * may21Rep0Log2L1Real p.n posCnt negCnt eps)
                (may21Rep0Log2L1Real p.n posCnt negCnt eps -
                  may21Rep0Log2RReal p.n posCnt negCnt eps)) :=
  Guess.certifyMITMAndRep0LowerBound_sound source_secret_mitm_rep0_cert

theorem source_secret_mitm_rep0_card_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    (lweTargetBits : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (exactSupportCardReal p.xs p.n) / Real.log 2) ∧
      (∀ (posCnt negCnt : ℕ), p.xs = .sparseTernary posCnt negCnt →
        posCnt + negCnt ≤ p.n ∧
          ∀ (s : Fin p.n → ℤ),
            (∀ i : Fin p.n, s i = 1 ∨ s i = -1 ∨ s i = 0) →
            (Finset.univ.filter (fun i => s i = 1)).card = posCnt →
            (Finset.univ.filter (fun i => s i = -1)).card = negCnt →
            ∀ eps : ℕ,
              2 * eps ≤ p.n - (posCnt + negCnt) →
              (posCnt - posCnt / 2) + eps + (negCnt - negCnt / 2) + eps ≤ p.n →
              let log2L1 := Real.log (((may21Rep0HalfSpace p.n
                ((posCnt - posCnt / 2) + eps) ((negCnt - negCnt / 2) + eps)).card : ℕ) : ℝ) /
                  Real.log 2
              let log2R := Real.log (((may21Rep0Fiber s (posCnt / 2) (negCnt / 2) eps).card : ℕ) : ℝ) /
                  Real.log 2
              (lweTargetBits : ℝ) ≤ log2AddReal ((1 / 2 : ℝ) * log2L1) (log2L1 - log2R)) :=
  Guess.certifyMITMAndRep0LowerBound_card_sound source_secret_mitm_rep0_cert",
       "#print axioms source_secret_mitm_rep0_real_bound\n#print axioms source_secret_mitm_rep0_card_real_bound\n")
    else if anyGuessSrcOk then
      (s!"

set_option maxHeartbeats 0 in
theorem source_secret_any_guess_cert :
    Guess.certifyAnySecretGuessLowerBound reduction.sourceLWE lweTargetBits ({ratLiteral splitBits}) {quantumCert} {prec} = true := by
  decide +kernel

theorem source_secret_any_guess_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    (lweTargetBits : ℝ) ≤ (if {quantumCert} then (1 / 2 : ℝ) else 1) * (p.n : ℝ) * ({srcSplitExpr}) :=
  Guess.certifyAnySecretGuessLowerBound_sound {srcSplitProof} source_secret_any_guess_cert",
       "#print axioms source_secret_any_guess_real_bound\n")
    else ("", "")
  let bkwSrcBlock :=
    if quantumCert then
      s!"set_option maxHeartbeats 0 in
theorem source_bkw_cert :
    CodedBKW.certifyQuantumLowerBound reduction.sourceLWE lweTargetBits ({ratLiteral splitBits}) (99 / 100) {prec} = true := by
  decide +kernel

theorem source_bkw_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    ∀ b t : ℕ, 1 ≤ b → 1 ≤ t →
      (lweTargetBits : ℝ) ≤
        bkwQuantumLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          ((99 / 100 : ℚ) : ℝ) ({srcSplitExpr}) b t :=
  fun b t hb1 ht1 =>
    le_trans
      (CodedBKW.certifyQuantumLowerBound_sound
        (by norm_num) (by norm_num) (by decide +kernel) source_bkw_cert b t hb1 ht1)
      (bkwQuantumLowerCostReal_mono_entropy {srcSplitProof})"
    else
      s!"set_option maxHeartbeats 0 in
theorem source_bkw_cert :
    CodedBKW.certifyLowerBound reduction.sourceLWE lweTargetBits ({ratLiteral splitBits}) (99 / 100) {prec} = true := by
  decide +kernel

theorem source_bkw_real_bound :
    let p := reduction.sourceLWE.normalize {prec}
    ∀ b t : ℕ, 1 ≤ b → 1 ≤ t →
      (lweTargetBits : ℝ) ≤
        bkwLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          ((99 / 100 : ℚ) : ℝ) ({srcSplitExpr}) b t :=
  fun b t hb1 ht1 =>
    le_trans
      (CodedBKW.certifyLowerBound_sound
        (by norm_num) (by norm_num) (by decide +kernel) source_bkw_cert b t hb1 ht1)
      (bkwLowerCostReal_mono_entropy {srcSplitProof})"
  let fullBody := s!"{effEntSubThm}theorem source_pre_ok :
    PrimalUSVP.precomputeGuard reduction.sourceLWE {prec} = true := by
  decide +kernel

{usvpBody}{bddBody}

{dualBody}

{bkwSrcBlock}{qVarBkwBody}{kf15Body}{gbBody}{guessBody}"
  let fullAx :=
    effEntAx ++
    usvpAx ++
    "#print axioms source_bdd_real_bound\n" ++
    dualExtraAx ++
    "#print axioms source_dual_real_bound\n#print axioms source_dual_hybrid_real_bound\n#print axioms source_bkw_real_bound\n" ++
    qVarBkwAx ++ kf15Ax ++ gbAx ++ guessAx
  (gbImp ++ guessImp, fullBody, fullAx)

def emitSourceTwoStepSection (srcLWE : LWEParams) (model : RedCostModel)
    (lweTargetBits : Rat) (twoStepOpt : Option (Nat × Nat × Nat × Bool))
    (tsPrec : Nat) : String :=
  match twoStepOpt with
  | none => ""
  | some (m, bStop, dSvp, useD4f) =>
    let effUseD4f := useD4f || TwoStep.modelUsesD4f model
    let allBeta1Opt :=
      match TwoStep.buildTwoStepAllBeta1Witness srcLWE lweTargetBits effUseD4f model tsPrec with
      | some (mCut, segs3, tailDs) =>
        if TwoStep.certifyTwoStepAllBeta1 srcLWE mCut segs3 tailDs lweTargetBits effUseD4f model tsPrec then
          some (mCut, segs3, tailDs)
        else none
      | none => none
    match allBeta1Opt with
    | some (mCut, segs3, tailDs) =>
      s!"
theorem source_ts_pre_ok :
    PrimalUSVP.precomputeGuard reduction.sourceLWE {tsPrec} = true := by
  decide +kernel

def sourceTsSegments3 : List (Nat × Nat × Nat) :=
  {twoStepSegments3Literal segs3}

set_option maxHeartbeats 0 in
theorem source_twostep_cert :
    TwoStep.certifyTwoStepAllBeta1 reduction.sourceLWE {mCut} sourceTsSegments3 {tailDs} lweTargetBits {effUseD4f} targetModel {tsPrec} = true := by
  decide +kernel

theorem source_twostep_real_bound :
    let p := reduction.sourceLWE.normalize {tsPrec}
    ∀ m : ℕ, 1 ≤ m → (∀ M, p.m = some M → m ≤ M) →
      let d := m + p.n + 1
      let sigmaER := p.xe.stddevReal (p.m.getD p.n)
      let xiR := p.xiReal
      let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
      let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
      ∀ beta1 : ℕ, 2 ≤ beta1 →
        ∀ k : ℕ, minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR ≤ (k : ℝ) →
          (lweTargetBits : ℝ) ≤
            log2AddReal (twoStepBkzCostReal targetModel {effUseD4f} d beta1) (twoStepSieveCostReal targetModel {effUseD4f} k) :=
  certifyTwoStepAllBeta1_uniform_noProg_sound (by omega) source_ts_pre_ok source_twostep_cert
"
    | none =>
    let unbOpt :=
      match TwoStep.buildTwoStepUnboundedWitness srcLWE lweTargetBits effUseD4f model tsPrec with
      | some (mCut, segs, tailB, tailDs) =>
        if TwoStep.certifyTwoStepTrulyUnbounded srcLWE mCut segs tailB tailDs lweTargetBits effUseD4f model tsPrec then
          some (mCut, segs, tailB, tailDs)
        else none
      | none => none
    match unbOpt with
    | some (mCut, segs, tailB, tailDs) =>
      s!"
theorem source_ts_pre_ok :
    PrimalUSVP.precomputeGuard reduction.sourceLWE {tsPrec} = true := by
  decide +kernel

def sourceTsSegments : List (Nat × Nat × Nat × Nat) :=
  {twoStepSegmentsLiteral segs}

set_option maxHeartbeats 0 in
theorem source_twostep_cert :
    TwoStep.certifyTwoStepTrulyUnbounded reduction.sourceLWE {mCut} sourceTsSegments {tailB} {tailDs} lweTargetBits {effUseD4f} targetModel {tsPrec} = true := by
  decide +kernel

theorem source_twostep_real_bound :
    let p := reduction.sourceLWE.normalize {tsPrec}
    ∀ m : ℕ, 1 ≤ m → (∀ M, p.m = some M → m ≤ M) →
      let d := m + p.n + 1
      let sigmaER := p.xe.stddevReal (p.m.getD p.n)
      let xiR := p.xiReal
      let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
      let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
      ∃ betaStop dSvp : ℕ,
        (lweTargetBits : ℝ) ≤ twoStepSieveCostReal targetModel {effUseD4f} dSvp ∧
        ∀ bp : ℕ, 2 ≤ bp →
          (bp ≤ betaStop →
            (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ∧
            ∀ k : ℕ, minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ≤ (k : ℝ) →
              (lweTargetBits : ℝ) ≤ twoStepSieveCostReal targetModel {effUseD4f} k) ∧
          (betaStop + 1 ≤ bp → bp ≤ dSvp →
            ∀ k : ℕ, minSieveDimReal d (logRhfTourReal d (logDeltaReal betaStop) bp) logVolPerDR logMR ≤ (k : ℝ) →
              (lweTargetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal targetModel {effUseD4f} d bp) (twoStepSieveCostReal targetModel {effUseD4f} k)) ∧
          (dSvp < bp → ∀ d' : ℕ, max (p.n + 1) bp ≤ d' →
            (lweTargetBits : ℝ) ≤ log2CostReal targetModel bp d') :=
  certifyTwoStepTrulyUnbounded_noProg_sound (by omega) source_ts_pre_ok source_twostep_cert
"
    | none =>
      if TwoStep.certifyTwoStepAllBpUnbounded srcLWE m bStop dSvp lweTargetBits effUseD4f model tsPrec then
        s!"
theorem source_ts_pre_ok :
    PrimalUSVP.precomputeGuard reduction.sourceLWE {tsPrec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem source_twostep_cert :
    TwoStep.certifyTwoStepAllBpUnbounded reduction.sourceLWE {m} {bStop} {dSvp} lweTargetBits {effUseD4f} targetModel {tsPrec} = true := by
  decide +kernel

theorem source_twostep_real_bound :
    let p := reduction.sourceLWE.normalize {tsPrec}
    let d := {m} + p.n + 1
    let sigmaER := p.xe.stddevReal (p.m.getD p.n)
    let xiR := p.xiReal
    let logVolPerDR := (({m} : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
    let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
    (lweTargetBits : ℝ) ≤ twoStepSieveCostReal targetModel {effUseD4f} {dSvp} ∧
    ∀ bp : ℕ, 2 ≤ bp →
      (bp ≤ {bStop} →
        ({dSvp} : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ∧
        ∀ k : ℕ, minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ≤ (k : ℝ) →
          (lweTargetBits : ℝ) ≤ twoStepSieveCostReal targetModel {effUseD4f} k) ∧
      ({bStop} + 1 ≤ bp → bp ≤ {dSvp} →
        ∀ k : ℕ, minSieveDimReal d (logRhfTourReal d (logDeltaReal {bStop}) bp) logVolPerDR logMR ≤ (k : ℝ) →
          (lweTargetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal targetModel {effUseD4f} d bp) (twoStepSieveCostReal targetModel {effUseD4f} k)) ∧
      ({dSvp} < bp → ∀ d' : ℕ, max (p.n + 1) bp ≤ d' →
        (lweTargetBits : ℝ) ≤ log2CostReal targetModel bp d') :=
  certifyTwoStepAllBpUnbounded_noProg_sound (by omega) source_ts_pre_ok source_twostep_cert
"
      else
        s!"
theorem source_ts_pre_ok :
    PrimalUSVP.precomputeGuard reduction.sourceLWE {tsPrec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem source_twostep_cert :
    TwoStep.certifyTwoStepLowerBound reduction.sourceLWE {m} {bStop} {dSvp} lweTargetBits {effUseD4f} targetModel {tsPrec} = true := by
  decide +kernel

theorem source_twostep_real_bound :
    let p := reduction.sourceLWE.normalize {tsPrec}
    let d := {m} + p.n + 1
    let sigmaER := p.xe.stddevReal (p.m.getD p.n)
    let xiR := p.xiReal
    let logVolPerDR := (({m} : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
    let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
    (lweTargetBits : ℝ) ≤ twoStepSieveCostReal targetModel {effUseD4f} {dSvp} ∧
    ({dSvp} : ℝ) ≤ minSieveDimReal d (logDeltaReal {bStop}) logVolPerDR logMR ∧
    ∀ bp k : ℕ, {bStop} + 1 ≤ bp → bp ≤ {dSvp} →
      minSieveDimReal d (logRhfTourReal d (logDeltaReal {bStop}) bp) logVolPerDR logMR ≤ (k : ℝ) →
      twoStepSieveCostReal targetModel {effUseD4f} {dSvp} ≤
        log2AddReal (twoStepBkzCostReal targetModel {effUseD4f} d bp) (twoStepSieveCostReal targetModel {effUseD4f} k) :=
  certifyTwoStepLowerBound_alg4_sound (by omega) source_ts_pre_ok source_twostep_cert
"

/-- Emit a standalone Lean 4 **Truly Unbounded** End-to-End LWR Security Certificate
(`∀ β ≥ 2`, all-31-model uSVP + BDD + Classic Dual + Dual Hybrid + Unbounded BKW + `KF15` +
`AroraGB` + `Guess` + optional Alg. 4 / All-`β₁` Two-Step LB), lifting ALL source-LWE attacks
to their real-valued `ℝ` soundness theorems alongside the `000062-lwr-from-lwe` security transfer
theorem (`decide +kernel`)! -/
def emitLWRUnboundedCertificate (lwr : LWR.LWRParams) (mode : LWR.ReductionMode)
    (model : RedCostModel) (lweTargetBits : Rat)
    (twoStepOpt : Option (Nat × Nat × Nat × Bool) := none)
    (prec : Nat := 16) (tsPrec : Nat := 24)
    (targetLwrBitsOpt : Option Rat := none)
    (quantumCert : Bool := false) : String :=
  let red := LWR.reduceLWR lwr mode prec
  let lwrBits := LWR.translateSecurityBits red (Interval.point lweTargetBits) prec
  let name := if lwr.tag.isEmpty then "CustomLWR" else lwr.tag
  let pSrc := red.sourceLWE.normalize prec
  let rawSplit : Rat := pSrc.xs.jointMinEntropyBits pSrc.n prec
  let splitBits : Rat := if rawSplit ≤ 0 then 1 / 1000000 else rawSplit
  let hasSrcMinEnt : Bool :=
    0 ≤ (pSrc.xs.varianceInterval pSrc.n prec).lo && splitBits ≤ rawSplit
  let srcEntBlock :=
    if hasSrcMinEnt then
      s!"
set_option maxHeartbeats 0 in
theorem source_min_entropy_real_cert :
    (({ratLiteral splitBits} : ℚ) : ℝ) ≤
      (reduction.sourceLWE.normalize {prec}).xs.jointMinEntropyReal (reduction.sourceLWE.normalize {prec}).n :=
  le_trans
    (by exact_mod_cast (by decide +kernel : ({ratLiteral splitBits} : ℚ) ≤
      (reduction.sourceLWE.normalize {prec}).xs.jointMinEntropyBits (reduction.sourceLWE.normalize {prec}).n {prec}))
    (jointMinEntropyBits_le_jointMinEntropyReal (reduction.sourceLWE.normalize {prec}).xs (reduction.sourceLWE.normalize {prec}).n {prec} (by decide +kernel))
"
    else ""
  let srcEntAxiom := if hasSrcMinEnt then "#print axioms source_min_entropy_real_cert\n" else ""
  let srcSplitExpr := if hasSrcMinEnt then "(p.xs.jointMinEntropyReal p.n)" else s!"(({ratLiteral splitBits} : ℚ) : ℝ)"
  let srcSplitProof := if hasSrcMinEnt then "source_min_entropy_real_cert" else "le_rfl"
  let (extraSrcImports, sourceAttacksBody, sourceAttacksAxiom) :=
    emitSourceLWEUnboundedBlocks red.sourceLWE model lweTargetBits splitBits rawSplit srcSplitExpr srcSplitProof twoStepOpt.isSome prec quantumCert
  let canEmitTarget : Bool := match targetLwrBitsOpt with
    | some tgt => red.certGuard && tgt ≤ lwrBits.lo
    | none => false
  let targetLwrDef := match targetLwrBitsOpt with
    | some tgt => if canEmitTarget then s!"\ndef targetLwrBits : Rat := {ratLiteral tgt}\n" else ""
    | none => ""
  let (concreteModeBlock, concreteModeAxiom) := emitLWRConcreteModeBlock lwr mode prec canEmitTarget
  let tsSection := emitSourceTwoStepSection red.sourceLWE model lweTargetBits twoStepOpt tsPrec
  let tsAxiom := if twoStepOpt.isSome then "#print axioms source_twostep_real_bound\n" else ""
  let isSqrt := red.epsExponent == (1 / 2 : Rat)
  let (targetThm, targetAxiom) := match targetLwrBitsOpt with
    | none => ("", "")
    | some _ =>
      if canEmitTarget then
        if isSqrt then
          (s!"

theorem lwr_target_security_bound
    \{ε_LWE ε_LWR δ₁ δ₂ : ℝ}
    (hε : 0 ≤ ε_LWE) (hδ₁ : 0 ≤ δ₁)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hStat : (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * Real.sqrt δ₁ + δ₂ ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)))
    (hRed : ε_LWR ≤ (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * Real.sqrt (ε_LWE + δ₁) + δ₂)
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-(targetLwrBits : ℝ)) :=
  lwr_achieved_bits_le_target
    (lwr_advantage_transfer hε hδ₁ hLwe hStat hRed hLeOne)
    (by decide +kernel)",
           "#print axioms lwr_target_security_bound\n")
        else
          (s!"

theorem lwr_target_security_bound
    \{ε_LWE ε_LWR : ℝ}
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hRed : ε_LWR ≤ (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * ε_LWE +
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)))
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-(targetLwrBits : ℝ)) :=
  lwr_achieved_bits_le_target
    (lwr_advantage_transfer hLwe hRed hLeOne)
    (by decide +kernel)",
           "#print axioms lwr_target_security_bound\n")
      else ("", "")
  let (transferThm, transferAxiom) :=
    if !red.certGuard then ("", "")
    else if isSqrt then
      (s!"theorem reduction_cert_guard : reduction.certGuard = true := by
  decide +kernel

theorem lwr_advantage_transfer
    \{ε_LWE ε_LWR δ₁ δ₂ : ℝ}
    (hε : 0 ≤ ε_LWE) (hδ₁ : 0 ≤ δ₁)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hStat : (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * Real.sqrt δ₁ + δ₂ ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)))
    (hRed : ε_LWR ≤ (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * Real.sqrt (ε_LWE + δ₁) + δ₂)
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ)) :=
  translateSecurityBits_closed_sqrt reduction lweTargetBits reduction_cert_guard
    (by decide +kernel) hε hδ₁ hLwe hStat hRed hLeOne{targetThm}",
       "#print axioms lwr_advantage_transfer\n")
    else
      (s!"theorem reduction_cert_guard : reduction.certGuard = true := by
  decide +kernel

theorem lwr_advantage_transfer
    \{ε_LWE ε_LWR : ℝ}
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hRed : ε_LWR ≤ (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * ε_LWE +
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)))
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo : ℝ)) :=
  translateSecurityBits_closed_linear reduction lweTargetBits reduction_cert_guard
    (by decide +kernel) hLwe hRed hLeOne{targetThm}",
       "#print axioms lwr_advantage_transfer\n")
  s!"/-
  Auto-generated FormalLWEestimator Truly Unbounded End-to-End LWR Security Certificate
  Target LWR : {name} (n={lwr.n}, q={lwr.q}, p={lwr.p}, o={lwr.offset})
  Reduction  : {red.theoremName}
  Model      : {model.name} (GSA, ALL β ≥ 2 & unbounded-d!)
  Source LWE : ≥ {Interval.formatRat lweTargetBits 2} bits → Certified LWR ≥ {Interval.formatRat lwrBits.lo 2} bits
-/

import FormalProof4FHE.LWE.Estimator.LWRTheory
import FormalProof4FHE.LWE.Estimator.PrimalUSVPTheory
import FormalProof4FHE.LWE.Estimator.PrimalHybridTheory
import FormalProof4FHE.LWE.Estimator.DualTheory
import FormalProof4FHE.LWE.Estimator.CodedBKWTheory
import FormalProof4FHE.LWE.Estimator.TwoStepTheory
{extraSrcImports}
open FormalProof4FHE.LWE.Estimator

namespace FormalLWRUnboundedCertificate

set_option maxRecDepth 200000

def targetLWR : LWR.LWRParams :=
  {lwrParamsLiteral lwr}

def reductionMode : LWR.ReductionMode :=
  {lwrModeLiteral mode}

def reduction : LWR.LWRReduction :=
  LWR.reduceLWR targetLWR reductionMode {prec}

def targetModel : RedCostModel := {modelLiteral model}

def lweTargetBits : Rat := {ratLiteral lweTargetBits}
{targetLwrDef}
theorem reduction_valid : reduction.valid = true := by
  decide +kernel

theorem lwr_bits_ge :
    ({ratLiteral lwrBits.lo} : Rat) ≤
      (LWR.translateSecurityBits reduction (Interval.point lweTargetBits) {prec}).lo := by
  decide +kernel
{srcEntBlock}
{sourceAttacksBody}{concreteModeBlock}{tsSection}
{transferThm}

#print axioms reduction_valid
{srcEntAxiom}{sourceAttacksAxiom}{concreteModeAxiom}{tsAxiom}{transferAxiom}{targetAxiom}
end FormalLWRUnboundedCertificate
"

/-- Emit a standalone Lean 4 kernel certificate for Xia et al. (`ePrint 2024/067`, Alg. 4,
Theorem 2) Conservative Two-Step Lower Bound via `TwoStep.certifyTwoStepLowerBound` and
`two_step_lb_cert_sound` (`decide +kernel`). -/
def emitTwoStepLBCertificate (params : LWEParams) (m betaStop dSvp : Nat)
    (targetBits : Rat) (useD4f : Bool := false)
    (model : RedCostModel := .ADPS16 .classical) (prec : Nat := 16) : String :=
  let name := if params.tag.isEmpty then "CustomLWE" else params.tag
  let (bbSection, bbAxiom) := emitBlockBinaryFreeHintSection params model targetBits false maxBetaGlobal 16 prec false
  s!"/-
  Auto-generated FormalLWEestimator Two-Step Lower-Bound Certificate (`ePrint 2024/067`, Alg. 4)
  Instance : {name} (n={params.n}, q={params.q})
  Witness  : m={m}, β_stop={betaStop}, d_svp={dSvp}, d4f={useD4f}
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.TwoStepTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalTwoStepLBCertificate

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

theorem pre_ok :
    PrimalUSVP.precomputeGuard targetParams {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem two_step_lb_cert :
    TwoStep.certifyTwoStepLowerBound targetParams {m} {betaStop} {dSvp} targetBits {useD4f} targetModel {prec} = true := by
  decide +kernel

theorem two_step_lb_real_bound :
    let p := targetParams.normalize {prec}
    let d := {m} + p.n + 1
    let sigmaER := p.xe.stddevReal (p.m.getD p.n)
    let xiR := p.xiReal
    let logVolPerDR := (({m} : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
    let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
    (targetBits : ℝ) ≤ twoStepSieveCostReal targetModel {useD4f} {dSvp} ∧
    ({dSvp} : ℝ) ≤ minSieveDimReal d (logDeltaReal {betaStop}) logVolPerDR logMR ∧
    ∀ bp k : ℕ, {betaStop} + 1 ≤ bp → bp ≤ {dSvp} →
      minSieveDimReal d (logRhfTourReal d (logDeltaReal {betaStop}) bp) logVolPerDR logMR ≤ (k : ℝ) →
      twoStepSieveCostReal targetModel {useD4f} {dSvp} ≤
        log2AddReal (twoStepBkzCostReal targetModel {useD4f} d bp) (twoStepSieveCostReal targetModel {useD4f} k) :=
  certifyTwoStepLowerBound_alg4_sound (by omega) pre_ok two_step_lb_cert
{bbSection}
#print axioms two_step_lb_real_bound
{bbAxiom}
end FormalTwoStepLBCertificate
"

/-- Emit a standalone Lean 4 kernel certificate for Pouly–Shen / Qu–Xu (`ePrint 2023/1508`,
`2025/859`) Provable Dual Attack via `DualProvable.certifyProvableDualLowerBound` and
`certifyProvableDualLowerBound_sound` (`decide +kernel`). -/
def emitProvableDualCertificate (params : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (maxBeta : Nat) (modSwitch : Bool := false)
    (smallSecretMod : Option Nat := none) (prec : Nat := 16) : String :=
  let name := if params.tag.isEmpty then "CustomLWE" else params.tag
  let ssmStr := match smallSecretMod with | none => "none" | some p => s!"some {p}"
  s!"/-
  Auto-generated FormalLWEestimator Provable Dual Certificate (`ePrint 2023/1508` / `2025/859`)
  Instance : {name} (n={params.n}, q={params.q})
  Model    : {model.name} (modSwitch={modSwitch}, smallSecretMod={ssmStr}, β ∈ [40, {maxBeta}])
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.DualProvableTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalProvableDualCertificate

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

set_option maxHeartbeats 0 in
theorem provable_dual_cert :
    DualProvable.certifyProvableDualLowerBound targetParams targetModel targetBits {maxBeta} {modSwitch} ({ssmStr}) {prec} = true := by
  decide +kernel

theorem provable_dual_real_bound :
    let p := targetParams.normalize {prec}
    let mMin := p.n + 1
    let mMax := match p.m with | none => 2 * p.n | some mLim => min mLim (2 * p.n)
    let guessMod : ℕ :=
      if !{modSwitch} then p.q
      else match ({ssmStr} : Option ℕ) with | some pMod => max 2 pMod | none => 2
    ∀ (m nGuess beta : ℕ) (s : ℝ),
      mMin ≤ m → m ≤ mMax →
      nGuess < p.n →
      40 ≤ beta → beta ≤ min {maxBeta} m →
      0 ≤ (p.xe.varianceInterval m {prec}).lo →
      1 ≤ p.q →
      0 < Real.exp ((((m - p.n : ℕ) : ℝ) / (m : ℝ)) * Real.log (p.q : ℝ)) -
          2 * Real.exp (1 / 2) * gaussianWidthSigmaEReal p m →
      provableDualSMinReal p m ≤ s →
      (targetBits : ℝ) ≤
        provableDualCostLowerReal p targetModel m nGuess beta s guessMod
          (mcmcOverheadExactThetaReal m (p.n - nGuess) p.q beta s) :=
  certifyProvableDualLowerBound_exactTheta_noProg_sound targetParams targetModel targetBits {maxBeta} {modSwitch} ({ssmStr}) {prec}
    (by omega) provable_dual_cert

#print axioms provable_dual_real_bound

end FormalProvableDualCertificate
"

/-- Emit a standalone Lean 4 kernel certificate for Li–Wang–Wang (`ePrint 2026/2166`, Theorem 8)
Provable MATZOV-Style FFT Dual Attack via `DualProvable.certifyProvableDualFFTLowerBound` and
`certifyProvableDualFFTLowerBound_sound` (`decide +kernel`). -/
def emitProvableDualFFTCertificate (params : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (maxBeta pMod kSize : Nat) (prec : Nat := 16) : String :=
  let name := if params.tag.isEmpty then "CustomLWE" else params.tag
  s!"/-
  Auto-generated FormalLWEestimator Provable FFT Dual Certificate (`ePrint 2026/2166`, Theorem 8)
  Instance : {name} (n={params.n}, q={params.q})
  Model    : {model.name} (p={pMod}, K={kSize}, β ∈ [40, {maxBeta}])
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.DualProvableTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalProvableDualFFTCertificate

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

set_option maxHeartbeats 0 in
theorem provable_dual_fft_cert :
    DualProvable.certifyProvableDualFFTLowerBound targetParams targetModel targetBits {maxBeta} {pMod} {kSize} {prec} = true := by
  decide +kernel

theorem provable_dual_fft_real_bound :
    let p := targetParams.normalize {prec}
    ∀ m nGuess nFft beta : ℕ, ∀ s : ℝ,
      p.n + 1 ≤ m →
      m ≤ 2 * p.n →
      nGuess + nFft < p.n →
      40 ≤ beta → beta ≤ min {maxBeta} m →
      0 < s →
      (targetBits : ℝ) ≤
        provableDualFFTExactThetaCostLowerReal targetModel p.n p.q m beta nGuess nFft {kSize} {pMod}
          (p.xe.stddevReal (p.m.getD p.n)) s :=
  fun _ _ _ _ _ hmMin hmMax hsplit hbetaLo hbetaHi hsPos =>
    certifyProvableDualFFTLowerBound_exactTheta_sound
      (by omega) hmMin hmMax hsplit hbetaLo hbetaHi (by decide +kernel)
      hsPos provable_dual_fft_cert

#print axioms provable_dual_fft_real_bound

end FormalProvableDualFFTCertificate
"

/-- Emit a standalone Lean 4 **TRULY UNBOUNDED** kernel certificate (`∀ β ≥ 2, ∀ m ≥ n + 1`) for
Li–Wang–Wang (`ePrint 2026/2166`, Theorem 8) Provable MATZOV-Style FFT Dual Attack via
`DualProvable.certifyProvableDualFFTLowerBoundTrulyUnbounded` and
`certifyProvableDualFFTLowerBoundTrulyUnbounded_sound` (`decide +kernel`). -/
def emitProvableDualFFTUnboundedCertificate (params : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (pMod kSize : Nat) (prec : Nat := 16) : String :=
  let name := if params.tag.isEmpty then "CustomLWE" else params.tag
  s!"/-
  Auto-generated FormalLWEestimator TRULY UNBOUNDED Provable FFT Dual Certificate (`ePrint 2026/2166`, Thm 8)
  Instance : {name} (n={params.n}, q={params.q}, m={params.m.map toString |>.getD "∞"})
  Model    : {model.name} (p={pMod}, K={kSize}, TRULY UNBOUNDED ∀ β ≥ 2, ∀ m ≥ n + 1!)
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.DualProvableTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalProvableDualFFTUnboundedCertificate

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

set_option maxHeartbeats 0 in
theorem provable_dual_fft_unbounded_cert :
    DualProvable.certifyProvableDualFFTLowerBoundTrulyUnbounded targetParams targetModel targetBits {pMod} {kSize} {prec} = true := by
  decide +kernel

theorem provable_dual_fft_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    ∀ m nGuess nFft beta : ℕ, ∀ s : ℝ,
      p.n + 1 ≤ m →
      (∀ mLim : ℕ, p.m = some mLim → m ≤ mLim + p.n) →
      nGuess + nFft < p.n →
      2 ≤ beta → beta ≤ m →
      0 < s →
      (targetBits : ℝ) ≤
        provableDualFFTExactThetaCostLowerReal targetModel p.n p.q m beta nGuess nFft {kSize} {pMod}
          (p.xe.stddevReal (p.m.getD p.n)) s :=
  fun _ _ _ _ _ hmMin hmCap hsplit hbetaLo hbetaM hsPos =>
    certifyProvableDualFFTLowerBoundTrulyUnbounded_exactTheta_sound
      (by omega) hmMin hmCap hsplit hbetaLo hbetaM (by decide +kernel)
      hsPos provable_dual_fft_unbounded_cert

#print axioms provable_dual_fft_unbounded_real_bound

end FormalProvableDualFFTUnboundedCertificate
"

/-- Emit a standalone **UNIVERSAL-`pMod` (`∀ pMod ≥ 2, ∀ nGuess + nFft ≤ n, ∀ β ≥ 2, ∀ m ≥ n + 1`)**
Lean 4 kernel certificate for Li–Wang–Wang (`ePrint 2026/2166`, Theorem 8) Provable MATZOV-Style
FFT Dual Attack backed directly by `jointMinEntropyReal` (preferring sample-unbounded all-31-model
`certifyProvableDualFFTUniversalAllM` with ZERO `m ≤ mLim + n` ceiling)! -/
def emitProvableDualFFTUniversalUnboundedCertificate (params : LWEParams) (model : RedCostModel)
    (targetBits hMinBits : Rat) (prec : Nat := 16) : String :=
  let name := if params.tag.isEmpty then "CustomLWE" else params.tag
  let pNorm := params.normalize prec
  let hasMinEnt : Bool :=
    0 ≤ (pNorm.xs.varianceInterval pNorm.n prec).lo &&
    hMinBits ≤ pNorm.xs.jointMinEntropyBits pNorm.n prec
  let entThm :=
    if hasMinEnt then
      s!"
set_option maxHeartbeats 0 in
theorem hMinBits_le_minEntropyReal :
    (hMinBits : ℝ) ≤ (targetParams.normalize {prec}).xs.jointMinEntropyReal (targetParams.normalize {prec}).n :=
  le_trans
    (by exact_mod_cast (by decide +kernel : hMinBits ≤
      (targetParams.normalize {prec}).xs.jointMinEntropyBits (targetParams.normalize {prec}).n {prec}))
    (jointMinEntropyBits_le_jointMinEntropyReal (targetParams.normalize {prec}).xs (targetParams.normalize {prec}).n {prec} (by decide +kernel))
"
    else ""
  let entAxiom := if hasMinEnt then "#print axioms hMinBits_le_minEntropyReal\n" else ""
  let entExpr := if hasMinEnt then "(p.xs.jointMinEntropyReal p.n)" else "(hMinBits : ℝ)"
  let entProof := if hasMinEnt then "hMinBits_le_minEntropyReal" else "le_rfl"
  let allMOk := DualProvable.certifyProvableDualFFTUniversalAllM params model targetBits hMinBits prec
  let certAndReal :=
    if allMOk then
      s!"set_option maxHeartbeats 0 in
theorem provable_dual_fft_universal_cert :
    DualProvable.certifyProvableDualFFTUniversalAllM targetParams targetModel targetBits hMinBits {prec} = true := by
  decide +kernel

theorem provable_dual_fft_universal_real_bound :
    let p := targetParams.normalize {prec}
    ∀ m nGuess nFft pMod beta : ℕ, ∀ s : ℝ,
      p.n + 1 ≤ m →
      nGuess + nFft ≤ p.n →
      2 ≤ pMod →
      2 ≤ beta → beta ≤ m →
      0 < s →
      (targetBits : ℝ) ≤
        provableDualFFTUniversalExactThetaCostLowerReal targetModel p.n p.q m beta nGuess nFft pMod {entExpr}
          (p.xe.stddevReal (p.m.getD p.n)) s :=
  fun _ _ _ _ _ _ hmMin hsplit hpMod hbetaLo hbetaM hsPos =>
    certifyProvableDualFFTUniversalAllM_exactTheta_sound
      {entProof} (by omega) hmMin hsplit hpMod hbetaLo hbetaM (by decide +kernel)
      hsPos provable_dual_fft_universal_cert"
    else
      s!"set_option maxHeartbeats 0 in
theorem provable_dual_fft_universal_cert :
    DualProvable.certifyProvableDualFFTUniversalUnbounded targetParams targetModel targetBits hMinBits {prec} = true := by
  decide +kernel

theorem provable_dual_fft_universal_real_bound :
    let p := targetParams.normalize {prec}
    ∀ m nGuess nFft pMod beta : ℕ, ∀ s : ℝ,
      p.n + 1 ≤ m →
      (∀ mLim : ℕ, p.m = some mLim → m ≤ mLim + p.n) →
      nGuess + nFft ≤ p.n →
      2 ≤ pMod →
      2 ≤ beta → beta ≤ m →
      0 < s →
      (targetBits : ℝ) ≤
        provableDualFFTUniversalExactThetaCostLowerReal targetModel p.n p.q m beta nGuess nFft pMod {entExpr}
          (p.xe.stddevReal (p.m.getD p.n)) s := by
  intro p m nGuess nFft pMod beta s hmMin hmCap hsplit hpMod hbetaLo hbetaM hsPos
  refine le_trans
    (certifyProvableDualFFTUniversalUnbounded_exactTheta_sound
      (by omega) hmMin hmCap hsplit hpMod hbetaLo hbetaM (by decide +kernel)
      hsPos provable_dual_fft_universal_cert) ?_
  unfold provableDualFFTUniversalExactThetaCostLowerReal
  exact max_le_max le_rfl (max_le_max
    (add_le_add (mul_le_mul_of_nonneg_left {entProof} (Nat.cast_nonneg _)) le_rfl) le_rfl)"
  s!"/-
  Auto-generated FormalLWEestimator UNIVERSAL-pMod TRULY UNBOUNDED Provable FFT Dual Certificate (`ePrint 2026/2166`, Thm 8)
  Instance : {name} (n={params.n}, q={params.q}, m={params.m.map toString |>.getD "∞"})
  Model    : {model.name} (∀ pMod ≥ 2, ∀ nGuess + nFft ≤ n, ∀ β ≥ 2, ∀ m ≥ n + 1{if allMOk then " [unbounded ∀ m, all 31 models]" else ""}, H_min ≥ {Interval.formatRat hMinBits 3}b!)
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.DualProvableTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalProvableDualFFTUniversalUnboundedCertificate

set_option maxRecDepth 200000

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

def hMinBits : Rat := {ratLiteral hMinBits}
{entThm}
{certAndReal}

{entAxiom}#print axioms provable_dual_fft_universal_real_bound

end FormalProvableDualFFTUniversalUnboundedCertificate
"

/-- Render a `PrimalUSVP.LWEHints` literal in Lean 4 syntax. -/
def hintsLiteral (h : PrimalUSVP.LWEHints) : String :=
  s!"\{ perfectHints := {h.perfectHints}, modularHints := {h.modularHints}, " ++
  s!"modularHintMod := {h.modularHintMod}, approxHints := {h.approxHints}, " ++
  s!"approxHintSigma := {ratLiteral h.approxHintSigma}, ineqHints := {h.ineqHints}, " ++
  s!"ineqThreshold := {ratLiteral h.ineqThreshold}, ineqCorrectProb := {ratLiteral h.ineqCorrectProb}, " ++
  s!"shortVecHints := {h.shortVecHints}, shortVecNormRatio := {ratLiteral h.shortVecNormRatio}, " ++
  s!"fusedEllipsoidShift := {ratLiteral h.fusedEllipsoidShift}, fusedEllipsoidVarRatio := {ratLiteral h.fusedEllipsoidVarRatio} }"

/-- Emit a standalone **TRULY UNBOUNDED (`∀ m ≥ 1, ∀ beta1 ≥ 2, ∀ bp ≥ 2`)** Lean 4 kernel certificate
for Xia et al. (`ePrint 2024/067`, Alg. 4) Conservative Two-Step Lower Bound via
`TwoStep.buildTwoStepAllBeta1Witness` + `TwoStep.certifyTwoStepAllBeta1` (with fallback to
`certifyTwoStepTrulyUnbounded` / `certifyTwoStepAllBpUnbounded`)! -/
def emitTwoStepUnboundedCertificate (params : LWEParams) (m betaStop dSvp : Nat)
    (targetBits : Rat) (useD4f : Bool := false)
    (model : RedCostModel := .ADPS16 .classical) (prec : Nat := 16) : String :=
  let name := if params.tag.isEmpty then "CustomLWE" else params.tag
  let effUseD4f := useD4f || TwoStep.modelUsesD4f model
  let (bbSection, bbAxiom) := emitBlockBinaryFreeHintSection params model targetBits true maxBetaGlobal 16 prec true
  let allBeta1Opt :=
    match TwoStep.buildTwoStepAllBeta1Witness params targetBits effUseD4f model prec with
    | some (mCut, segs3, tailDs) =>
      if TwoStep.certifyTwoStepAllBeta1 params mCut segs3 tailDs targetBits effUseD4f model prec then
        some (mCut, segs3, tailDs)
      else none
    | none => none
  match allBeta1Opt with
  | some (mCut, segs3, tailDs) =>
    s!"/-
  Auto-generated FormalLWEestimator ALL-beta1 SAMPLE-UNBOUNDED Two-Step Lower-Bound Certificate (`2024/067`)
  Instance : {name} (n={params.n}, q={params.q}, m={params.m.map toString |>.getD "∞"})
  Model    : {model.name} (ALL-beta1 ∀ m ≥ 1, ∀ beta1 ≥ 2 across {segs3.length} m-blocks + tail m ≥ {mCut}, d4f={effUseD4f}!)
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.TwoStepTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalTwoStepUnboundedCertificate

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

def twoStepSegments3 : List (Nat × Nat × Nat) :=
  {twoStepSegments3Literal segs3}

theorem pre_ok :
    PrimalUSVP.precomputeGuard targetParams {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem twostep_all_beta1_cert :
    TwoStep.certifyTwoStepAllBeta1 targetParams {mCut} twoStepSegments3 {tailDs} targetBits {effUseD4f} targetModel {prec} = true := by
  decide +kernel

theorem twostep_all_beta1_real_bound :
    let p := targetParams.normalize {prec}
    ∀ m : ℕ, 1 ≤ m → (∀ M, p.m = some M → m ≤ M) →
      let d := m + p.n + 1
      let sigmaER := p.xe.stddevReal (p.m.getD p.n)
      let xiR := p.xiReal
      let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
      let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
      ∀ beta1 : ℕ, 2 ≤ beta1 →
        ∀ k : ℕ, minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR ≤ (k : ℝ) →
          (targetBits : ℝ) ≤
            log2AddReal (twoStepBkzCostReal targetModel {effUseD4f} d beta1) (twoStepSieveCostReal targetModel {effUseD4f} k) :=
  certifyTwoStepAllBeta1_uniform_noProg_sound (by omega) pre_ok twostep_all_beta1_cert

#print axioms twostep_all_beta1_real_bound
{bbSection}{bbAxiom}
end FormalTwoStepUnboundedCertificate
"
  | none =>
  let unbOpt :=
    match TwoStep.buildTwoStepUnboundedWitness params targetBits effUseD4f model prec with
    | some (mCut, segs, tailB, tailDs) =>
      if TwoStep.certifyTwoStepTrulyUnbounded params mCut segs tailB tailDs targetBits effUseD4f model prec then
        some (mCut, segs, tailB, tailDs)
      else none
    | none => none
  match unbOpt with
  | some (mCut, segs, tailB, tailDs) =>
    s!"/-
  Auto-generated FormalLWEestimator SAMPLE-UNBOUNDED Two-Step Lower-Bound Certificate (`2024/067`)
  Instance : {name} (n={params.n}, q={params.q}, m={params.m.map toString |>.getD "∞"})
  Model    : {model.name} (SAMPLE-UNBOUNDED ∀ m ≥ 1 AND ∀ bp ≥ 2 across all {segs.length} m-blocks + tail m ≥ {mCut}!)
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.TwoStepTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalTwoStepUnboundedCertificate

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

def twoStepSegments : List (Nat × Nat × Nat × Nat) :=
  {twoStepSegmentsLiteral segs}

theorem pre_ok :
    PrimalUSVP.precomputeGuard targetParams {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem twostep_unbounded_m_cert :
    TwoStep.certifyTwoStepTrulyUnbounded targetParams {mCut} twoStepSegments {tailB} {tailDs} targetBits {effUseD4f} targetModel {prec} = true := by
  decide +kernel

theorem twostep_unbounded_m_real_bound :
    let p := targetParams.normalize {prec}
    ∀ m : ℕ, 1 ≤ m → (∀ M, p.m = some M → m ≤ M) →
      let d := m + p.n + 1
      let sigmaER := p.xe.stddevReal (p.m.getD p.n)
      let xiR := p.xiReal
      let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
      let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
      ∃ betaStop dSvp : ℕ,
        (targetBits : ℝ) ≤ twoStepSieveCostReal targetModel {effUseD4f} dSvp ∧
        ∀ bp : ℕ, 2 ≤ bp →
          (bp ≤ betaStop →
            (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ∧
            ∀ k : ℕ, minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ≤ (k : ℝ) →
              (targetBits : ℝ) ≤ twoStepSieveCostReal targetModel {effUseD4f} k) ∧
          (betaStop + 1 ≤ bp → bp ≤ dSvp →
            ∀ k : ℕ, minSieveDimReal d (logRhfTourReal d (logDeltaReal betaStop) bp) logVolPerDR logMR ≤ (k : ℝ) →
              (targetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal targetModel {effUseD4f} d bp) (twoStepSieveCostReal targetModel {effUseD4f} k)) ∧
          (dSvp < bp → ∀ d' : ℕ, max (p.n + 1) bp ≤ d' →
            (targetBits : ℝ) ≤ log2CostReal targetModel bp d') :=
  certifyTwoStepTrulyUnbounded_noProg_sound (by omega) pre_ok twostep_unbounded_m_cert

#print axioms twostep_unbounded_m_real_bound
{bbSection}{bbAxiom}
end FormalTwoStepUnboundedCertificate
"
  | none =>
    if TwoStep.certifyTwoStepAllBpUnbounded params m betaStop dSvp targetBits effUseD4f model prec then
      s!"/-
  Auto-generated FormalLWEestimator TRULY UNBOUNDED Two-Step Lower-Bound Certificate (`2024/067`)
  Instance : {name} (n={params.n}, q={params.q})
  Model    : {model.name} (UNIFIED ∀ bp ≥ 2 across [2, {betaStop}], [{betaStop + 1}, {dSvp}], and [{dSvp + 1}, ∞)!)
  Witness  : m={m}, β_stop={betaStop}, d_svp={dSvp}, d4f={effUseD4f}
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.TwoStepTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalTwoStepUnboundedCertificate

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

theorem pre_ok :
    PrimalUSVP.precomputeGuard targetParams {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem twostep_all_bp_cert :
    TwoStep.certifyTwoStepAllBpUnbounded targetParams {m} {betaStop} {dSvp} targetBits {effUseD4f} targetModel {prec} = true := by
  decide +kernel

theorem twostep_all_bp_real_bound :
    let p := targetParams.normalize {prec}
    let d := {m} + p.n + 1
    let sigmaER := p.xe.stddevReal (p.m.getD p.n)
    let xiR := p.xiReal
    let logVolPerDR := (({m} : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
    let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
    (targetBits : ℝ) ≤ twoStepSieveCostReal targetModel {effUseD4f} {dSvp} ∧
    ∀ bp : ℕ, 2 ≤ bp →
      (bp ≤ {betaStop} →
        ({dSvp} : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ∧
        ∀ k : ℕ, minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ≤ (k : ℝ) →
          (targetBits : ℝ) ≤ twoStepSieveCostReal targetModel {effUseD4f} k) ∧
      ({betaStop} + 1 ≤ bp → bp ≤ {dSvp} →
        ∀ k : ℕ, minSieveDimReal d (logRhfTourReal d (logDeltaReal {betaStop}) bp) logVolPerDR logMR ≤ (k : ℝ) →
          (targetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal targetModel {effUseD4f} d bp) (twoStepSieveCostReal targetModel {effUseD4f} k)) ∧
      ({dSvp} < bp → ∀ d' : ℕ, max (p.n + 1) bp ≤ d' →
        (targetBits : ℝ) ≤ log2CostReal targetModel bp d') :=
  certifyTwoStepAllBpUnbounded_noProg_sound (by omega) pre_ok twostep_all_bp_cert

#print axioms twostep_all_bp_real_bound
{bbSection}{bbAxiom}
end FormalTwoStepUnboundedCertificate
"
    else if TwoStep.certifyTwoStepLowerBoundUnbounded params m betaStop dSvp targetBits effUseD4f model prec then
      s!"/-
  Auto-generated FormalLWEestimator GLOBALLY UNBOUNDED Two-Step Lower-Bound Certificate (`2024/067`)
  Instance : {name} (n={params.n}, q={params.q})
  Model    : {model.name} (UNBOUNDED ∀ bp ≥ {betaStop + 1}!)
  Witness  : m={m}, β_stop={betaStop}, d_svp={dSvp}, d4f={effUseD4f}
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.TwoStepTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalTwoStepUnboundedCertificate

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

theorem pre_ok :
    PrimalUSVP.precomputeGuard targetParams {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem twostep_unbounded_cert :
    TwoStep.certifyTwoStepLowerBoundUnbounded targetParams {m} {betaStop} {dSvp} targetBits {effUseD4f} targetModel {prec} = true := by
  decide +kernel

theorem twostep_base_cert :
    TwoStep.certifyTwoStepLowerBound targetParams {m} {betaStop} {dSvp} targetBits {effUseD4f} targetModel {prec} = true := by
  decide +kernel

theorem twostep_alg4_real_bound :
    let p := targetParams.normalize {prec}
    let d := {m} + p.n + 1
    let sigmaER := p.xe.stddevReal (p.m.getD p.n)
    let xiR := p.xiReal
    let logVolPerDR := (({m} : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
    let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
    (targetBits : ℝ) ≤ twoStepSieveCostReal targetModel {effUseD4f} {dSvp} ∧
    ({dSvp} : ℝ) ≤ minSieveDimReal d (logDeltaReal {betaStop}) logVolPerDR logMR ∧
    ∀ bp k : ℕ, {betaStop} + 1 ≤ bp → bp ≤ {dSvp} →
      minSieveDimReal d (logRhfTourReal d (logDeltaReal {betaStop}) bp) logVolPerDR logMR ≤ (k : ℝ) →
      twoStepSieveCostReal targetModel {effUseD4f} {dSvp} ≤
        log2AddReal (twoStepBkzCostReal targetModel {effUseD4f} d bp) (twoStepSieveCostReal targetModel {effUseD4f} k) :=
  certifyTwoStepLowerBound_alg4_sound (by omega) pre_ok twostep_base_cert

theorem twostep_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    (targetBits : ℝ) ≤
      (TwoStep.coreSvpSlopeOf targetModel : ℝ) *
        (if {effUseD4f} then max 0 (({dSvp} : ℝ) - d4fReal {dSvp}) else ({dSvp} : ℝ)) ∧
    ∀ bp d : ℕ, {dSvp} < bp → max (p.n + 1) bp ≤ d →
      (targetBits : ℝ) ≤ log2CostReal targetModel bp d :=
  two_step_lb_cert_unbounded_noProg_sound (by omega) twostep_unbounded_cert

#print axioms twostep_alg4_real_bound
#print axioms twostep_unbounded_real_bound
{bbSection}{bbAxiom}
end FormalTwoStepUnboundedCertificate
"
    else
      s!"/-
  Auto-generated FormalLWEestimator Two-Step Lower-Bound Certificate (`2024/067`, Alg. 4)
  Instance : {name} (n={params.n}, q={params.q})
  Model    : {model.name} (Alg. 4 witness m={m}, β_stop={betaStop}, d_svp={dSvp}, d4f={effUseD4f})
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.TwoStepTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalTwoStepUnboundedCertificate

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

theorem pre_ok :
    PrimalUSVP.precomputeGuard targetParams {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem twostep_base_cert :
    TwoStep.certifyTwoStepLowerBound targetParams {m} {betaStop} {dSvp} targetBits {effUseD4f} targetModel {prec} = true := by
  decide +kernel

theorem twostep_alg4_real_bound :
    let p := targetParams.normalize {prec}
    let d := {m} + p.n + 1
    let sigmaER := p.xe.stddevReal (p.m.getD p.n)
    let xiR := p.xiReal
    let logVolPerDR := (({m} : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
    let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
    (targetBits : ℝ) ≤ twoStepSieveCostReal targetModel {effUseD4f} {dSvp} ∧
    ({dSvp} : ℝ) ≤ minSieveDimReal d (logDeltaReal {betaStop}) logVolPerDR logMR ∧
    ∀ bp k : ℕ, {betaStop} + 1 ≤ bp → bp ≤ {dSvp} →
      minSieveDimReal d (logRhfTourReal d (logDeltaReal {betaStop}) bp) logVolPerDR logMR ≤ (k : ℝ) →
      twoStepSieveCostReal targetModel {effUseD4f} {dSvp} ≤
        log2AddReal (twoStepBkzCostReal targetModel {effUseD4f} d bp) (twoStepSieveCostReal targetModel {effUseD4f} k) :=
  certifyTwoStepLowerBound_alg4_sound (by omega) pre_ok twostep_base_cert

#print axioms twostep_alg4_real_bound
{bbSection}{bbAxiom}
end FormalTwoStepUnboundedCertificate
"

/-- Emit a standalone **TRULY UNBOUNDED (`∀ β ≥ 2`)** Lean 4 kernel certificate for
hint-reduced LWE (`DDGR20` + short-vector + pure-`Rat` inequality hints) supporting ALL 31
`RedCostModel`s via semantic `PrimalUSVP.certifyHintsSemanticTrulyUnbounded` /
`PrimalUSVP.certifyHintsSemanticAllModelsTrulyUnbounded`! -/
def emitHintsUnboundedCertificate (params : LWEParams) (hints : PrimalUSVP.LWEHints)
    (model : RedCostModel) (targetBits : Rat) (blockStep : Nat := 16)
    (prec : Nat := 16) (unboundedD : Bool := true) : String :=
  let name := if params.tag.isEmpty then "CustomLWE" else params.tag
  let fastHints := hasLinearSlope model && model.progCGuard prec
  let semUnbD := fastHints && unboundedD && PrimalUSVP.certifyHintsSemanticTrulyUnbounded params hints model targetBits true blockStep prec
  let semBndD := fastHints && !semUnbD && PrimalUSVP.certifyHintsSemanticTrulyUnbounded params hints model targetBits false blockStep prec
  let allUnbD := !fastHints && unboundedD && PrimalUSVP.certifyHintsSemanticAllModelsTrulyUnbounded params hints model targetBits true blockStep prec
  let allBndD := !fastHints && !allUnbD && PrimalUSVP.certifyHintsSemanticAllModelsTrulyUnbounded params hints model targetBits false blockStep prec
  let legUnbD := fastHints && !semUnbD && !semBndD && unboundedD && PrimalUSVP.certifyHintsLowerBoundTrulyUnbounded params hints model targetBits true blockStep prec
  let isSemantic := semUnbD || semBndD || allUnbD || allBndD || !fastHints
  let useUnbD := semUnbD || allUnbD || (!fastHints && !allBndD) || legUnbD
  let baseRedH := PrimalUSVP.LWEHints.reduceDims params hints prec
  let pNormH := params.normalize prec
  let dSecH := baseRedH.n + pNormH.m.getD pNormH.n
  let ddgr20BridgeOk : Bool :=
    isSemantic && !hints.isEmpty &&
    (hints.modularHints == 0 || 2 ≤ hints.modularHintMod) &&
    (hints.approxHints == 0 || 0 < hints.approxHintSigma) &&
    (hints.shortVecHints == 0 || 0 < hints.shortVecNormRatio) &&
    PrimalUSVP.ineqHintCertGuard hints dSecH prec &&
    0 ≤ (PrimalUSVP.ineqHintLogDetBonusCert hints dSecH prec).lo
  let hmodMProof :=
    if hints.modularHints == 0 then "(by intro h; exact absurd rfl h)"
    else "(by intro _; decide +kernel)"
  let happSigProof :=
    if hints.approxHints == 0 then "(by intro h; exact absurd rfl h)"
    else "(by intro _; exact_mod_cast (by decide +kernel : (0 : ℚ) < targetHints.approxHintSigma))"
  let hsvRatProof :=
    if hints.shortVecHints == 0 then "(by intro h; exact absurd rfl h)"
    else "(by intro _; exact_mod_cast (by decide +kernel : (0 : ℚ) < targetHints.shortVecNormRatio))"
  let ddgr20PExpr :=
    if useUnbD then
      s!"PrimalUSVP.USVPRealParams.ofLWEParams \{ PrimalUSVP.LWEHints.reduceDims targetParams targetHints {prec} with m := none } {prec} hints_pre_ok"
    else
      s!"PrimalUSVP.USVPRealParams.ofLWEParams (PrimalUSVP.LWEHints.reduceDims targetParams targetHints {prec}) {prec} hints_pre_ok"
  let (ddgr20Block, ddgr20Axiom) :=
    if ddgr20BridgeOk then
      (s!"
set_option maxHeartbeats 0 in
theorem ddgr20_hints_total_logDet_bonus_cert
    \{dMod nApp nSv rSv beta d : ℕ}
    (Bmod : Matrix (Fin dMod) (Fin dMod) ℝ) (hBmodDet : Matrix.det Bmod ≠ 0)
    (modRows : Fin targetHints.modularHints → Fin dMod)
    (Vapp : Matrix (Fin nApp) (Fin targetHints.approxHints) ℝ)
    (hVappOrth : Vapp.transpose * Vapp = 1)
    \{normV : ℝ} (hnormVPos : targetHints.shortVecHints ≠ 0 → 0 < normV)
    (Bsv1 : Matrix (Fin targetHints.shortVecHints) (Fin nSv) ℝ)
    (Bsv2 : Matrix (Fin rSv) (Fin nSv) ℝ)
    (hBsvOrth : Bsv1 * Bsv2.transpose = 0)
    (hBsvGram1 : Bsv1 * Bsv1.transpose = (normV ^ 2) • (1 : Matrix (Fin targetHints.shortVecHints) (Fin targetHints.shortVecHints) ℝ))
    (hBsvDet2 : 0 < (Bsv2 * Bsv2.transpose).det)
    (hnormVSpec : targetHints.shortVecHints ≠ 0 →
      let P := {ddgr20PExpr}
      (normV = (targetHints.shortVecNormRatio : ℝ) ∧ (targetHints.shortVecNormRatio : ℝ) < 1) ∨
      (P.n ≠ 0 ∧ normV = (targetHints.shortVecNormRatio : ℝ) * Real.sqrt (P.n : ℝ) * P.tau)) :
    let P := {ddgr20PExpr}
    let dSec := (PrimalUSVP.LWEHints.reduceDims targetParams targetHints {prec}).n +
      (targetParams.normalize {prec}).m.getD (targetParams.normalize {prec}).n
    let Bmod' := PrimalUSVP.ddgr20ModularSublatticeBasis Bmod targetHints.modularHintMod targetHints.modularHints modRows
    let Δmod : ℝ := if targetHints.modularHints = 0 then 0 else Real.log |Bmod'.det| - Real.log |Bmod.det|
    let σh : ℝ := if targetHints.approxHints = 0 then 1 else (targetHints.approxHintSigma : ℝ)
    let Cov : Matrix (Fin nApp) (Fin nApp) ℝ := (P.sigmaE ^ 2) • (1 : Matrix (Fin nApp) (Fin nApp) ℝ)
    let MInv : Matrix (Fin targetHints.approxHints) (Fin targetHints.approxHints) ℝ :=
      (P.sigmaE ^ 2 + σh ^ 2)⁻¹ • (1 : Matrix (Fin targetHints.approxHints) (Fin targetHints.approxHints) ℝ)
    let Cov' : Matrix (Fin nApp) (Fin nApp) ℝ := Cov - Cov * Vapp * MInv * Vapp.transpose * Cov
    let Δapprox : ℝ := if targetHints.approxHints = 0 then 0 else (1 / 2 : ℝ) * (Real.log |Cov.det| - Real.log |Cov'.det|)
    let Bsv : Matrix (Fin targetHints.shortVecHints ⊕ Fin rSv) (Fin nSv) ℝ := fun i j => Sum.elim Bsv1 Bsv2 i j
    let gramShift : ℝ := (1 / 2 : ℝ) * Real.log (Bsv * Bsv.transpose).det -
      (1 / 2 : ℝ) * Real.log (Bsv2 * Bsv2.transpose).det
    let Δsv : ℝ :=
      if targetHints.shortVecHints = 0 then 0
      else if normV = (targetHints.shortVecNormRatio : ℝ) ∧ (targetHints.shortVecNormRatio : ℝ) < 1 then -gramShift
      else (targetHints.shortVecHints : ℝ) * Real.log P.xi - gramShift
    Δmod + Δapprox + Δsv ≤ PrimalUSVP.hintsTotalLogDetBonusReal P targetHints dSec ∧
      (0 < d → P.lhs beta ≤ P.rhs beta d + (Δmod + Δapprox + Δsv) / (d : ℝ) →
        P.succeedsWithHints (PrimalUSVP.hintsTotalLogDetBonusReal P targetHints dSec) beta d) :=
  PrimalUSVP.ddgr20_hints_total_logDet_bonus_sound
    (P := {ddgr20PExpr})
    (hints := targetHints)
    (dSec := (PrimalUSVP.LWEHints.reduceDims targetParams targetHints {prec}).n +
      (targetParams.normalize {prec}).m.getD (targetParams.normalize {prec}).n)
    (beta := beta) (d := d)
    (by decide +kernel) {hmodMProof} {happSigProof} {hsvRatProof}
    (le_trans
      (by exact_mod_cast (by decide +kernel :
        (0 : ℚ) ≤ (PrimalUSVP.ineqHintLogDetBonusCert targetHints
          ((PrimalUSVP.LWEHints.reduceDims targetParams targetHints {prec}).n +
            (targetParams.normalize {prec}).m.getD (targetParams.normalize {prec}).n) {prec}).lo))
      (PrimalUSVP.ineqHintLogDetBonusCert_contains targetHints
        ((PrimalUSVP.LWEHints.reduceDims targetParams targetHints {prec}).n +
          (targetParams.normalize {prec}).m.getD (targetParams.normalize {prec}).n) {prec}
        (by decide +kernel)).1)
    Bmod hBmodDet modRows Vapp hVappOrth hnormVPos Bsv1 Bsv2 hBsvOrth hBsvGram1 hBsvDet2 hnormVSpec
",
       "#print axioms ddgr20_hints_total_logDet_bonus_cert\n")
    else ("", "")
  let (legacySpecBlock, legacySpecAxiom) :=
    if !isSemantic then
      (s!"theorem hints_apply_spec :
    let p := targetParams.normalize {prec}
    let pH := PrimalUSVP.LWEHints.applyToParams targetParams targetHints {prec}
    (targetHints.isEmpty = true → pH = targetParams) ∧
    (targetHints.isEmpty = false →
      pH.q = p.q ∧ pH.xe = p.xe ∧
      pH.n = (if p.n > targetHints.perfectHints + targetHints.shortVecHints then
        p.n - (targetHints.perfectHints + targetHints.shortVecHints) else 1) ∧
      1 ≤ pH.n ∧ pH.n ≤ max 1 p.n ∧
      pH.m = p.m.map (fun mv => if mv > targetHints.shortVecHints then mv - targetHints.shortVecHints else 1)) :=
  PrimalUSVP.applyToParams_spec targetParams targetHints {prec}

",
       "#print axioms hints_apply_spec\n")
    else ("", "")
  let certBlock :=
    if semUnbD then
      s!"theorem hints_pre_ok :
    PrimalUSVP.precomputeGuard \{ PrimalUSVP.LWEHints.reduceDims targetParams targetHints {prec} with m := none } {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem hints_unbounded_cert :
    PrimalUSVP.certifyHintsSemanticTrulyUnbounded targetParams targetHints targetModel targetBits true {blockStep} {prec} = true := by
  decide +kernel

theorem hints_unbounded_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams
      \{ PrimalUSVP.LWEHints.reduceDims targetParams targetHints {prec} with m := none } {prec} hints_pre_ok
    let dSec := (PrimalUSVP.LWEHints.reduceDims targetParams targetHints {prec}).n +
      (targetParams.normalize {prec}).m.getD (targetParams.normalize {prec}).n
    let bonusR := PrimalUSVP.hintsTotalLogDetBonusReal P targetHints dSec
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      P.succeedsWithHints bonusR beta d → (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyHintsSemanticUnboundedD_noProg_sound
    (by decide +kernel) (by omega) hints_pre_ok hints_unbounded_cert"
    else if semBndD then
      s!"theorem hints_pre_ok :
    PrimalUSVP.precomputeGuard (PrimalUSVP.LWEHints.reduceDims targetParams targetHints {prec}) {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem hints_unbounded_cert :
    PrimalUSVP.certifyHintsSemanticTrulyUnbounded targetParams targetHints targetModel targetBits false {blockStep} {prec} = true := by
  decide +kernel

theorem hints_unbounded_real_bound :
    let baseRed := PrimalUSVP.LWEHints.reduceDims targetParams targetHints {prec}
    let pNorm := targetParams.normalize {prec}
    let dSec := baseRed.n + pNorm.m.getD pNorm.n
    let P := PrimalUSVP.USVPRealParams.ofLWEParams baseRed {prec} hints_pre_ok
    let bonusR := PrimalUSVP.hintsTotalLogDetBonusReal P targetHints dSec
    ∀ beta d : ℕ, 2 ≤ beta → PrimalUSVP.validDim P beta d →
      P.succeedsWithHints bonusR beta d → (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyHintsSemanticTrulyUnbounded_noProg_sound
    (by decide +kernel) (by omega) hints_pre_ok hints_unbounded_cert"
    else if allUnbD || (!fastHints && !allBndD) then
      s!"theorem hints_pre_ok :
    PrimalUSVP.precomputeGuard \{ PrimalUSVP.LWEHints.reduceDims targetParams targetHints {prec} with m := none } {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem hints_unbounded_cert :
    PrimalUSVP.certifyHintsSemanticAllModelsTrulyUnbounded targetParams targetHints targetModel targetBits true {blockStep} {prec} = true := by
  decide +kernel

theorem hints_unbounded_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams
      \{ PrimalUSVP.LWEHints.reduceDims targetParams targetHints {prec} with m := none } {prec} hints_pre_ok
    let dSec := (PrimalUSVP.LWEHints.reduceDims targetParams targetHints {prec}).n +
      (targetParams.normalize {prec}).m.getD (targetParams.normalize {prec}).n
    let bonusR := PrimalUSVP.hintsTotalLogDetBonusReal P targetHints dSec
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      P.succeedsWithHints bonusR beta d → (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyHintsSemanticAllModelsUnboundedD_sound
    (by omega) hints_pre_ok hints_unbounded_cert"
    else if allBndD then
      s!"theorem hints_pre_ok :
    PrimalUSVP.precomputeGuard (PrimalUSVP.LWEHints.reduceDims targetParams targetHints {prec}) {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem hints_unbounded_cert :
    PrimalUSVP.certifyHintsSemanticAllModelsTrulyUnbounded targetParams targetHints targetModel targetBits false {blockStep} {prec} = true := by
  decide +kernel

theorem hints_unbounded_real_bound :
    let baseRed := PrimalUSVP.LWEHints.reduceDims targetParams targetHints {prec}
    let pNorm := targetParams.normalize {prec}
    let dSec := baseRed.n + pNorm.m.getD pNorm.n
    let P := PrimalUSVP.USVPRealParams.ofLWEParams baseRed {prec} hints_pre_ok
    let bonusR := PrimalUSVP.hintsTotalLogDetBonusReal P targetHints dSec
    ∀ beta d : ℕ, 2 ≤ beta → PrimalUSVP.validDim P beta d →
      P.succeedsWithHints bonusR beta d → (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyHintsSemanticAllModelsTrulyUnbounded_sound
    (by omega) hints_pre_ok hints_unbounded_cert"
    else if legUnbD then
      s!"theorem hints_pre_ok :
    PrimalUSVP.precomputeGuard \{ PrimalUSVP.LWEHints.applyToParams targetParams targetHints {prec} with m := none } {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem hints_unbounded_cert :
    PrimalUSVP.certifyHintsLowerBoundTrulyUnbounded targetParams targetHints targetModel targetBits true {blockStep} {prec} = true := by
  decide +kernel

theorem hints_unbounded_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams
      \{ PrimalUSVP.LWEHints.applyToParams targetParams targetHints {prec} with m := none } {prec} hints_pre_ok
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyHintsLowerBoundUnboundedD_sound
    (by decide +kernel) (by omega) hints_pre_ok (RedCostModel.progCGuard_eq_true targetModel (by omega)) hints_unbounded_cert"
    else
      s!"theorem hints_pre_ok :
    PrimalUSVP.precomputeGuard (PrimalUSVP.LWEHints.applyToParams targetParams targetHints {prec}) {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem hints_unbounded_cert :
    PrimalUSVP.certifyHintsLowerBoundTrulyUnbounded targetParams targetHints targetModel targetBits false {blockStep} {prec} = true := by
  decide +kernel

theorem hints_unbounded_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams
      (PrimalUSVP.LWEHints.applyToParams targetParams targetHints {prec}) {prec} hints_pre_ok
    ∀ beta d : ℕ, 2 ≤ beta → PrimalUSVP.validDim P beta d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyHintsLowerBoundTrulyUnbounded_sound
    (by decide +kernel) (by omega) hints_pre_ok (RedCostModel.progCGuard_eq_true targetModel (by omega)) hints_unbounded_cert"
  s!"/-
  Auto-generated FormalLWEestimator TRULY UNBOUNDED LWE-with-Hints Security Certificate
  Instance : {name} (n={params.n}, q={params.q})
  Hints    : perf={hints.perfectHints}, mod={hints.modularHints}:{hints.modularHintMod}, approx={hints.approxHints}, ineq={hints.ineqHints}, sv={hints.shortVecHints}
  Model    : {model.name} (GSA, TRULY UNBOUNDED ∀ β ≥ 2{if useUnbD then ", ∀ d" else ""}!)
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.PrimalUSVPTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalHintsUnboundedCertificate

set_option maxRecDepth 200000

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetHints : PrimalUSVP.LWEHints :=
  {hintsLiteral hints}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

{legacySpecBlock}{certBlock}
{ddgr20Block}
{legacySpecAxiom}#print axioms hints_unbounded_real_bound
{ddgr20Axiom}
end FormalHintsUnboundedCertificate
"

/-- Emit a standalone bounded (`β ∈ [40, maxBeta]`, `m ∈ [n, 2n]`) Lean 4 kernel certificate for the
**General-Dual-Lattice Provable FFT Dual Attack (`Li–Wang–Wang 2026`, `ePrint 2026/2186` Thm 2)**
via `DualProvable.certifyProvableDualGenFFTLowerBound` and `certifyProvableDualGenFFTLowerBound_sound`! -/
def emitProvableDualGenFFTCertificate (params : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (maxBeta : Nat) (hMinBits : Rat) (prec : Nat := 16) : String :=
  let name := if params.tag.isEmpty then "CustomLWE" else params.tag
  let pNorm := params.normalize prec
  let gamma : Nat := if pNorm.q % 2 == 1 then 2 else 3
  let hasMinEnt : Bool :=
    0 ≤ (pNorm.xs.varianceInterval pNorm.n prec).lo &&
    hMinBits ≤ pNorm.xs.jointMinEntropyBits pNorm.n prec
  let entThm :=
    if hasMinEnt then
      s!"
set_option maxHeartbeats 0 in
theorem hMinBits_le_minEntropyReal :
    (hMinBits : ℝ) ≤ (targetParams.normalize {prec}).xs.jointMinEntropyReal (targetParams.normalize {prec}).n :=
  le_trans
    (by exact_mod_cast (by decide +kernel : hMinBits ≤
      (targetParams.normalize {prec}).xs.jointMinEntropyBits (targetParams.normalize {prec}).n {prec}))
    (jointMinEntropyBits_le_jointMinEntropyReal (targetParams.normalize {prec}).xs (targetParams.normalize {prec}).n {prec} (by decide +kernel))
"
    else ""
  let entAxiom := if hasMinEnt then "#print axioms hMinBits_le_minEntropyReal\n" else ""
  let entExpr := if hasMinEnt then "(p.xs.jointMinEntropyReal p.n)" else "(hMinBits : ℝ)"
  let entProof := if hasMinEnt then "hMinBits_le_minEntropyReal" else "le_rfl"
  s!"/-
  Auto-generated FormalLWEestimator General-Dual Provable FFT Certificate (`2026/2186`)
  Instance : {name} (n={params.n}, q={params.q}, m={params.m.map toString |>.getD "∞"})
  Model    : {model.name} (γ={gamma}, H_min ≥ {Interval.formatRat hMinBits 3}b, β ∈ [40, {maxBeta}])
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.DualProvableTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalProvableDualGenFFTCertificate

set_option maxRecDepth 200000

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

def hMinBits : Rat := {ratLiteral hMinBits}
{entThm}
set_option maxHeartbeats 0 in
theorem provable_dual_gen_fft_cert :
    DualProvable.certifyProvableDualGenFFTLowerBound targetParams targetModel targetBits {maxBeta} hMinBits {prec} = true := by
  decide +kernel

theorem provable_dual_gen_fft_real_bound :
    let p := targetParams.normalize {prec}
    let gamma : ℕ := if p.q % 2 == 1 then 2 else 3
    ∀ m n0 n1 beta : ℕ, ∀ s : ℝ,
      p.n ≤ m →
      m ≤ (match p.m with | none => 2 * p.n | some mLim => min mLim (2 * p.n)) →
      n0 + n1 < p.n →
      40 ≤ beta → beta ≤ min {maxBeta} (m + (p.n - (n0 + n1))) →
      0 < s →
      (targetBits : ℝ) ≤
        provableDualGenFFTExactThetaCostLowerReal targetModel m p.n p.q gamma beta n0 n1 {entExpr}
          (p.xe.stddevReal (p.m.getD p.n)) (p.xs.stddevReal p.n) s :=
  fun _ _ _ _ _ hmMin hmMax hsplit hbetaLo hbetaHi hsPos =>
    le_trans
      (certifyProvableDualGenFFTLowerBound_exactTheta_sound
        (by omega) hmMin hmMax hsplit hbetaLo hbetaHi (by decide +kernel) (by decide +kernel)
        hsPos provable_dual_gen_fft_cert)
      (provableDualGenFFTExactThetaCostLowerReal_mono_entropy {entProof})

{entAxiom}#print axioms provable_dual_gen_fft_real_bound

end FormalProvableDualGenFFTCertificate
"

/-- Emit a standalone **TRULY UNBOUNDED (`∀ β ≥ 2, ∀ m ≥ 1, ∀ n0 + n1 ≤ n`)** Lean 4 kernel
certificate for the **General-Dual-Lattice Provable FFT Dual Attack (`Li–Wang–Wang 2026`,
`ePrint 2026/2186` Thm 2)** preferring all-31-model `k`-subset min-entropy
`DualProvable.certifyProvableDualGenFFTSubsetComplete`! -/
def emitProvableDualGenFFTUnboundedCertificate (params : LWEParams) (model : RedCostModel)
    (targetBits : Rat) (hMinBits : Rat) (prec : Nat := 16) : String :=
  let name := if params.tag.isEmpty then "CustomLWE" else params.tag
  let pNorm := params.normalize prec
  let gamma : Nat := if pNorm.q % 2 == 1 then 2 else 3
  let subsetCompleteOk := DualProvable.certifyProvableDualGenFFTSubsetComplete params model targetBits prec
  let completeOk := !subsetCompleteOk &&
    DualProvable.certifyProvableDualGenFFTComplete params model targetBits hMinBits prec
  let hasMinEnt : Bool :=
    !subsetCompleteOk &&
    0 ≤ (pNorm.xs.varianceInterval pNorm.n prec).lo &&
    hMinBits ≤ pNorm.xs.jointMinEntropyBits pNorm.n prec
  let hMinDef := if subsetCompleteOk then "" else s!"\ndef hMinBits : Rat := {ratLiteral hMinBits}\n"
  let entThm :=
    if hasMinEnt then
      s!"
set_option maxHeartbeats 0 in
theorem hMinBits_le_minEntropyReal :
    (hMinBits : ℝ) ≤ (targetParams.normalize {prec}).xs.jointMinEntropyReal (targetParams.normalize {prec}).n :=
  le_trans
    (by exact_mod_cast (by decide +kernel : hMinBits ≤
      (targetParams.normalize {prec}).xs.jointMinEntropyBits (targetParams.normalize {prec}).n {prec}))
    (jointMinEntropyBits_le_jointMinEntropyReal (targetParams.normalize {prec}).xs (targetParams.normalize {prec}).n {prec} (by decide +kernel))
"
    else ""
  let entAxiom := if hasMinEnt then "#print axioms hMinBits_le_minEntropyReal\n" else ""
  let entExpr := if hasMinEnt then "(p.xs.jointMinEntropyReal p.n)" else "(hMinBits : ℝ)"
  let entProof := if hasMinEnt then "hMinBits_le_minEntropyReal" else "le_rfl"
  let certAndReal :=
    if subsetCompleteOk then
      s!"set_option maxHeartbeats 0 in
theorem provable_dual_gen_fft_unbounded_cert :
    DualProvable.certifyProvableDualGenFFTSubsetComplete targetParams targetModel targetBits {prec} = true := by
  decide +kernel

theorem provable_dual_gen_fft_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    let gamma : ℕ := if p.q % 2 == 1 then 2 else 3
    ∀ m n0 n1 beta : ℕ, ∀ s : ℝ,
      1 ≤ m →
      (∀ mLim : ℕ, p.m = some mLim → m ≤ mLim) →
      n0 + n1 ≤ p.n →
      2 ≤ beta → beta ≤ m + (p.n - (n0 + n1)) →
      0 < s →
      (targetBits : ℝ) ≤
        provableDualGenFFTSubsetExactThetaCostLowerReal targetModel p.xs m p.n p.q gamma beta n0 n1
          (p.xe.stddevReal (p.m.getD p.n)) (p.xs.stddevReal p.n) s :=
  fun _ _ _ _ _ hmMin hmCap hsplit hbetaLo hbetaM hsPos =>
    certifyProvableDualGenFFTSubsetComplete_exactTheta_sound
      (by omega) hmMin hmCap hsplit hbetaLo hbetaM (by decide +kernel) (by decide +kernel)
      hsPos provable_dual_gen_fft_unbounded_cert"
    else if completeOk then
      s!"set_option maxHeartbeats 0 in
theorem provable_dual_gen_fft_unbounded_cert :
    DualProvable.certifyProvableDualGenFFTComplete targetParams targetModel targetBits hMinBits {prec} = true := by
  decide +kernel

theorem provable_dual_gen_fft_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    let gamma : ℕ := if p.q % 2 == 1 then 2 else 3
    ∀ m n0 n1 beta : ℕ, ∀ s : ℝ,
      1 ≤ m →
      (∀ mLim : ℕ, p.m = some mLim → m ≤ mLim) →
      n0 + n1 ≤ p.n →
      2 ≤ beta → beta ≤ m + (p.n - (n0 + n1)) →
      0 < s →
      (targetBits : ℝ) ≤
        provableDualGenFFTExactThetaCostLowerReal targetModel m p.n p.q gamma beta n0 n1 {entExpr}
          (p.xe.stddevReal (p.m.getD p.n)) (p.xs.stddevReal p.n) s := by
  intro p gamma m n0 n1 beta s hmMin hmCap hsplit hbetaLo hbetaM hsPos
  refine le_trans
    (certifyProvableDualGenFFTComplete_exactTheta_sound
      (by omega) hmMin hmCap hsplit hbetaLo hbetaM (by decide +kernel) (by decide +kernel)
      hsPos provable_dual_gen_fft_unbounded_cert) ?_
  unfold provableDualGenFFTExactThetaCostLowerReal
  exact max_le_max le_rfl (max_le_max
    (add_le_add (mul_le_mul_of_nonneg_left {entProof} (Nat.cast_nonneg _)) le_rfl) le_rfl)"
    else
      s!"set_option maxHeartbeats 0 in
theorem provable_dual_gen_fft_unbounded_cert :
    DualProvable.certifyProvableDualGenFFTLowerBoundTrulyUnbounded targetParams targetModel targetBits hMinBits {prec} = true := by
  decide +kernel

theorem provable_dual_gen_fft_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    let gamma : ℕ := if p.q % 2 == 1 then 2 else 3
    ∀ m n0 n1 beta : ℕ, ∀ s : ℝ,
      p.n ≤ m →
      (∀ mLim : ℕ, p.m = some mLim → m ≤ mLim) →
      n0 + n1 < p.n →
      2 ≤ beta → beta ≤ m + (p.n - (n0 + n1)) →
      0 < s →
      (targetBits : ℝ) ≤
        provableDualGenFFTExactThetaCostLowerReal targetModel m p.n p.q gamma beta n0 n1 {entExpr}
          (p.xe.stddevReal (p.m.getD p.n)) (p.xs.stddevReal p.n) s :=
  fun _ _ _ _ _ hmMin hmCap hsplit hbetaLo hbetaM hsPos =>
    le_trans
      (certifyProvableDualGenFFTLowerBoundTrulyUnbounded_exactTheta_sound
        (by omega) hmMin hmCap hsplit hbetaLo hbetaM (by decide +kernel) (by decide +kernel)
        hsPos provable_dual_gen_fft_unbounded_cert)
      (provableDualGenFFTExactThetaCostLowerReal_mono_entropy {entProof})"
  s!"/-
  Auto-generated FormalLWEestimator TRULY UNBOUNDED General-Dual Provable FFT Certificate (`2026/2186`)
  Instance : {name} (n={params.n}, q={params.q}, m={params.m.map toString |>.getD "∞"})
  Model    : {model.name} (γ={gamma}, H_min ≥ {Interval.formatRat hMinBits 3}b, TRULY UNBOUNDED ∀ β ≥ 2, ∀ m ≥ {if subsetCompleteOk || completeOk then "1, ∀ n0+n1 ≤ n" else "n"}!)
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.DualProvableTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalProvableDualGenFFTUnboundedCertificate

set_option maxRecDepth 200000

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}
{hMinDef}{entThm}
{certAndReal}

{entAxiom}#print axioms provable_dual_gen_fft_unbounded_real_bound

end FormalProvableDualGenFFTUnboundedCertificate
"

/-- Emit a standalone **GLOBALLY UNBOUNDED Rényi-Tightened End-to-End LWR Security Certificate**
(`BLRSSS15 2015/483` + `Prest 2017/480` conditional-event good-subspace tailcut +
`000062-lwr-from-lwe`, `∀ β ≥ 2` across all 31 models on uSVP, BDD, Classic Dual, Dual Hybrid,
BKW + `KF15` + `AroraGB` + `Guess`, verified directly via `decide +kernel`)! -/
def emitLWRRenyiUnboundedCertificate (lwr : LWR.LWRParams) (mode : LWR.ReductionMode)
    (model : RedCostModel) (lweTargetBits : Rat) (orderA : Rat := 256)
    (prec : Nat := 16) (twoStepOpt : Option (Nat × Nat × Nat × Bool) := none)
    (tsPrec : Nat := 24) (quantumCert : Bool := false) : String :=
  let red := LWR.reduceLWR lwr mode prec
  let lwrBits := LWR.translateSecurityBitsRenyi red (Interval.point lweTargetBits) orderA prec
  let name := if lwr.tag.isEmpty then "CustomLWR" else lwr.tag
  let pSrc := red.sourceLWE.normalize prec
  let rawSplit : Rat := pSrc.xs.jointMinEntropyBits pSrc.n prec
  let splitBits : Rat := if rawSplit ≤ 0 then 1 / 1000000 else rawSplit
  let hasSrcMinEnt : Bool :=
    0 ≤ (pSrc.xs.varianceInterval pSrc.n prec).lo && splitBits ≤ rawSplit
  let srcEntBlock :=
    if hasSrcMinEnt then
      s!"
set_option maxHeartbeats 0 in
theorem source_min_entropy_real_cert :
    (({ratLiteral splitBits} : ℚ) : ℝ) ≤
      (reduction.sourceLWE.normalize {prec}).xs.jointMinEntropyReal (reduction.sourceLWE.normalize {prec}).n :=
  le_trans
    (by exact_mod_cast (by decide +kernel : ({ratLiteral splitBits} : ℚ) ≤
      (reduction.sourceLWE.normalize {prec}).xs.jointMinEntropyBits (reduction.sourceLWE.normalize {prec}).n {prec}))
    (jointMinEntropyBits_le_jointMinEntropyReal (reduction.sourceLWE.normalize {prec}).xs (reduction.sourceLWE.normalize {prec}).n {prec} (by decide +kernel))
"
    else ""
  let srcEntAxiom := if hasSrcMinEnt then "#print axioms source_min_entropy_real_cert\n" else ""
  let srcSplitExpr := if hasSrcMinEnt then "(p.xs.jointMinEntropyReal p.n)" else s!"(({ratLiteral splitBits} : ℚ) : ℝ)"
  let srcSplitProof := if hasSrcMinEnt then "source_min_entropy_real_cert" else "le_rfl"
  let (extraSrcImports, sourceAttacksBody, sourceAttacksAxiom) :=
    emitSourceLWEUnboundedBlocks red.sourceLWE model lweTargetBits splitBits rawSplit srcSplitExpr srcSplitProof twoStepOpt.isSome prec quantumCert
  let (concreteModeBlock, concreteModeAxiom) := emitLWRConcreteModeBlock lwr mode prec
  let tsImport := if twoStepOpt.isSome then "import FormalProof4FHE.LWE.Estimator.TwoStepTheory\n" else ""
  let tsSection := emitSourceTwoStepSection red.sourceLWE model lweTargetBits twoStepOpt tsPrec
  let tsAxiom := if twoStepOpt.isSome then "#print axioms source_twostep_real_bound\n" else ""
  let (renyiConcreteBlock, renyiConcreteAxiom) := match mode with
    | .oneUnknown =>
      if 2 ≤ lwr.p && lwr.p ≤ lwr.q && lwr.q % lwr.p == 0 && 2 ≤ lwr.n && lwr.hasUniformSecret then
        if lwr.addedNoise.isNone then
          (s!"
section RenyiConcretePMF

open scoped Matrix

local instance : NeZero ((targetLWR.q / targetLWR.p) * targetLWR.p) := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩
noncomputable local instance : DecidablePred (IsUnit : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p) → Prop) :=
  Classical.decPred _

set_option maxHeartbeats 0 in
theorem lwr_renyi_concrete_pmf_transfer
    \{m : ℕ} \{ε_LWE : ℝ} (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset ((Fin ((targetLWR.n - 1) + 1) → ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) ×
      Matrix (Fin m) (Fin ((targetLWR.n - 1) + 1)) (ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)))) :
    let n := targetLWR.n - 1
    let k := targetLWR.q / targetLWR.p
    let q := k * targetLWR.p
    let Ω := (Fin (n + 1) → ZMod q) × Matrix (Fin m) (Fin (n + 1)) (ZMod q)
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin n, IsUnit (x.1 (Fin.castSucc j)))
    let P_LWR : Ω → ℝ := fun _ =>
      1 / ((Fintype.card (Fin (n + 1) → ZMod q) : ℝ) *
        (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ))
    let simMap :
        (Fin n → ZMod q) × Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → Fin k) ×
          (Fin m → ZMod targetLWR.p) × (Fin n → ZMod q) → Ω :=
      fun t =>
        (mlwrRowRepairSecret t.1 t.2.2.2.2,
         mlwrRowRepairMatrix t.2.1
           ((fun i => (k : ZMod q) * ((t.2.2.2.1 i).val : ZMod q)) -
             (t.2.1 *ᵥ t.1 + fun i => ((lwrRoundingErrorZ targetLWR.p targetLWR.offset (t.2.2.1 i) : ℤ) : ZMod q)))
           t.2.2.2.2)
    let Q_sim : Ω → ℝ := fun x =>
      ((Finset.univ.filter (fun t => simMap t = x)).card : ℝ) /
        ((Fintype.card (Fin n → ZMod q) : ℝ) *
         (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ) *
         (Fintype.card (Fin m → Fin k) : ℝ) *
         (Fintype.card (Fin m → ZMod targetLWR.p) : ℝ) *
         (Fintype.card (Fin n → ZMod q) : ℝ))
    (∑ x ∈ E ∩ G, Q_sim x ≤
      (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * ε_LWE ^ (reduction.epsExponent : ℝ)) →
    ((∑ x ∈ E ∩ G, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) ∧
    ((∑ x ∈ E, P_LWR x) ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)) +
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) :=
  reduceLWR_oneUnknown_renyi_pmf_transfer_closed (lwr := targetLWR) (m := m) (prec := {prec})
    (lweTargetBits := lweTargetBits) (orderA := renyiOrderA)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hε hLwe E

end RenyiConcretePMF
",
           "#print axioms lwr_renyi_concrete_pmf_transfer\n")
        else
          (s!"
section RenyiConcretePMF

open scoped Matrix

local instance : NeZero ((targetLWR.q / targetLWR.p) * targetLWR.p) := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩
noncomputable local instance : DecidablePred (IsUnit : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p) → Prop) :=
  Classical.decPred _

set_option maxHeartbeats 0 in
theorem lwr_noise_renyi_concrete_pmf_transfer
    \{m : ℕ}
    (ψ : (Fin m → ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) → ℝ)
    (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : Fin m → ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p), ψ e' = 1)
    \{ε_LWE : ℝ} (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset (((Fin ((targetLWR.n - 1) + 1) → ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) ×
      Matrix (Fin m) (Fin ((targetLWR.n - 1) + 1)) (ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p))) ×
      (Fin m → ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)))) :
    let n := targetLWR.n - 1
    let k := targetLWR.q / targetLWR.p
    let q := k * targetLWR.p
    let Ω := ((Fin (n + 1) → ZMod q) × Matrix (Fin m) (Fin (n + 1)) (ZMod q)) × (Fin m → ZMod q)
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin n, IsUnit (x.1.1 (Fin.castSucc j)))
    let P_RLWE : Ω → ℝ := fun x =>
      ψ x.2 / ((Fintype.card (Fin (n + 1) → ZMod q) : ℝ) *
        (Fintype.card (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : ℝ))
    let simMap :
        (Fin n → ZMod q) × Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → Fin k) ×
          (Fin m → ZMod targetLWR.p) × (Fin n → ZMod q) × (Fin m → ZMod q) → Ω :=
      fun t =>
        ((mlwrRowRepairSecret t.1 t.2.2.2.2.1,
          mlwrRowRepairMatrix t.2.1
            ((fun i => (k : ZMod q) * ((t.2.2.2.1 i).val : ZMod q)) -
              (t.2.1 *ᵥ t.1 +
                ((fun i => ((lwrRoundingErrorZ targetLWR.p targetLWR.offset (t.2.2.1 i) : ℤ) : ZMod q)) +
                  t.2.2.2.2.2)))
            t.2.2.2.2.1),
         t.2.2.2.2.2)
    let Q_sim : Ω → ℝ := fun x =>
      (∑ t ∈ Finset.univ.filter (fun t => simMap t = x), ψ t.2.2.2.2.2) /
        ((Fintype.card (Fin n → ZMod q) : ℝ) *
         (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℝ) *
         (Fintype.card (Fin m → Fin k) : ℝ) *
         (Fintype.card (Fin m → ZMod targetLWR.p) : ℝ) *
         (Fintype.card (Fin n → ZMod q) : ℝ))
    (∑ x ∈ E ∩ G, Q_sim x ≤
      (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * ε_LWE ^ (reduction.epsExponent : ℝ)) →
    ((∑ x ∈ E ∩ G, P_RLWE x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) ∧
    ((∑ x ∈ E, P_RLWE x) ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)) +
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) :=
  reduceLWR_oneUnknown_noise_renyi_pmf_transfer_closed (lwr := targetLWR) (m := m) (prec := {prec})
    (lweTargetBits := lweTargetBits) (orderA := renyiOrderA)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ψ hψ0 hψ1 hε hLwe E

end RenyiConcretePMF
",
           "#print axioms lwr_noise_renyi_concrete_pmf_transfer\n")
      else ("", "")
    | .moduleOneUnknown =>
      if 2 ≤ lwr.p && lwr.p ≤ lwr.q && lwr.q % lwr.p == 0 && 1 < lwr.ringDegree &&
         2 ≤ lwr.moduleRank && lwr.moduleRank * lwr.ringDegree == lwr.n &&
         lwr.addedNoise.isNone && lwr.hasUniformSecret then
        let e := lwr.q.log2
        let r := lwr.ringDegree.log2
        let isTwoPow := 1 ≤ e && 1 ≤ r && lwr.q == 2 ^ e && lwr.ringDegree == 2 ^ r
        let isSingleNttPrime := !isTwoPow && 2 ≤ lwr.q &&
          LWR.smallestPrimeFactor lwr.q == lwr.q && (lwr.q - 1) % (2 * lwr.ringDegree) == 0
        let rnsPrimesOpt := if isTwoPow then none else LWR.oddPrimeFactors lwr.q
        let isRnsNtt := match rnsPrimesOpt with
          | some primes => primes.all (fun p => (p - 1) % (2 * lwr.ringDegree) == 0)
          | none => false
        if isTwoPow then
          (s!"
section RenyiConcretePMF

open scoped Matrix

local instance : NeZero targetLWR.q := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩
noncomputable local instance : DecidablePred (IsUnit : LWRNegacyclicRing targetLWR.q targetLWR.ringDegree → Prop) :=
  Classical.decPred _

set_option maxHeartbeats 0 in
theorem mlwr_two_pow_renyi_concrete_pmf_transfer
    \{m : ℕ} \{ε_LWE : ℝ} (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset ((Fin ((targetLWR.moduleRank - 1) + 1) → LWRNegacyclicRing targetLWR.q targetLWR.ringDegree) ×
      Matrix (Fin m) (Fin ((targetLWR.moduleRank - 1) + 1)) (LWRNegacyclicRing targetLWR.q targetLWR.ringDegree))) :
    let R_q := LWRNegacyclicRing targetLWR.q targetLWR.ringDegree
    let R_p := Fin targetLWR.ringDegree → ZMod targetLWR.p
    let mult := targetLWR.q / targetLWR.p
    let ErrIdx := Fin targetLWR.ringDegree → Fin mult
    let k := targetLWR.moduleRank - 1
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod targetLWR.q) * ((w j).val : ZMod targetLWR.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ targetLWR.p targetLWR.offset (idx j) : ℤ) : ZMod targetLWR.q)⟩
    let Ω := (Fin (k + 1) → R_q) × Matrix (Fin m) (Fin (k + 1)) R_q
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin k, IsUnit (x.1 (Fin.castSucc j)))
    let P_LWR : Ω → ℝ := fun _ =>
      1 / ((Fintype.card (Fin (k + 1) → R_q) : ℝ) *
        (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ))
    let simMap :
        (Fin k → R_q) × Matrix (Fin m) (Fin k) R_q × (Fin m → ErrIdx) ×
          (Fin m → R_p) × (Fin k → R_q) → Ω :=
      fun t =>
        (mlwrRowRepairSecret t.1 t.2.2.2.2,
         mlwrRowRepairMatrix t.2.1
           ((fun i => scaleW (t.2.2.2.1 i)) - (t.2.1 *ᵥ t.1 + fun i => errMap (t.2.2.1 i)))
           t.2.2.2.2)
    let Q_sim : Ω → ℝ := fun x =>
      ((Finset.univ.filter (fun t => simMap t = x)).card : ℝ) /
        ((Fintype.card (Fin k → R_q) : ℝ) *
         (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ) *
         (Fintype.card (Fin m → ErrIdx) : ℝ) *
         (Fintype.card (Fin m → R_p) : ℝ) *
         (Fintype.card (Fin k → R_q) : ℝ))
    (∑ x ∈ E ∩ G, Q_sim x ≤
      (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * ε_LWE ^ (reduction.epsExponent : ℝ)) →
    ((∑ x ∈ E ∩ G, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) ∧
    ((∑ x ∈ E, P_LWR x) ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)) +
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) :=
  reduceLWR_moduleOneUnknown_two_pow_renyi_pmf_transfer_closed (lwr := targetLWR)
    (e := {e}) (r := {r}) (m := m) (prec := {prec})
    (lweTargetBits := lweTargetBits) (orderA := renyiOrderA)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hε hLwe E

end RenyiConcretePMF
",
           "#print axioms mlwr_two_pow_renyi_concrete_pmf_transfer\n")
        else if isSingleNttPrime then
          (s!"
section RenyiConcretePMF

open scoped Matrix

local instance : NeZero targetLWR.q := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩
noncomputable local instance : DecidablePred (IsUnit : LWRNegacyclicRing targetLWR.q targetLWR.ringDegree → Prop) :=
  Classical.decPred _

set_option maxHeartbeats 0 in
theorem mlwr_ntt_prime_renyi_concrete_pmf_transfer
    \{m : ℕ} \{ε_LWE : ℝ} (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset ((Fin ((targetLWR.moduleRank - 1) + 1) → LWRNegacyclicRing targetLWR.q targetLWR.ringDegree) ×
      Matrix (Fin m) (Fin ((targetLWR.moduleRank - 1) + 1)) (LWRNegacyclicRing targetLWR.q targetLWR.ringDegree))) :
    let R_q := LWRNegacyclicRing targetLWR.q targetLWR.ringDegree
    let R_p := Fin targetLWR.ringDegree → ZMod targetLWR.p
    let mult := targetLWR.q / targetLWR.p
    let ErrIdx := Fin targetLWR.ringDegree → Fin mult
    let k := targetLWR.moduleRank - 1
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod targetLWR.q) * ((w j).val : ZMod targetLWR.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ targetLWR.p targetLWR.offset (idx j) : ℤ) : ZMod targetLWR.q)⟩
    let Ω := (Fin (k + 1) → R_q) × Matrix (Fin m) (Fin (k + 1)) R_q
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin k, IsUnit (x.1 (Fin.castSucc j)))
    let P_LWR : Ω → ℝ := fun _ =>
      1 / ((Fintype.card (Fin (k + 1) → R_q) : ℝ) *
        (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ))
    let simMap :
        (Fin k → R_q) × Matrix (Fin m) (Fin k) R_q × (Fin m → ErrIdx) ×
          (Fin m → R_p) × (Fin k → R_q) → Ω :=
      fun t =>
        (mlwrRowRepairSecret t.1 t.2.2.2.2,
         mlwrRowRepairMatrix t.2.1
           ((fun i => scaleW (t.2.2.2.1 i)) - (t.2.1 *ᵥ t.1 + fun i => errMap (t.2.2.1 i)))
           t.2.2.2.2)
    let Q_sim : Ω → ℝ := fun x =>
      ((Finset.univ.filter (fun t => simMap t = x)).card : ℝ) /
        ((Fintype.card (Fin k → R_q) : ℝ) *
         (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ) *
         (Fintype.card (Fin m → ErrIdx) : ℝ) *
         (Fintype.card (Fin m → R_p) : ℝ) *
         (Fintype.card (Fin k → R_q) : ℝ))
    (∑ x ∈ E ∩ G, Q_sim x ≤
      (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * ε_LWE ^ (reduction.epsExponent : ℝ)) →
    ((∑ x ∈ E ∩ G, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) ∧
    ((∑ x ∈ E, P_LWR x) ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)) +
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) :=
  reduceLWR_moduleOneUnknown_ntt_prime_renyi_pmf_transfer_closed (lwr := targetLWR)
    (m := m) (prec := {prec}) (lweTargetBits := lweTargetBits) (orderA := renyiOrderA)
    (by
      have h := (smallestPrimeFactor_prime (by decide +kernel : 2 ≤ targetLWR.q)).1
      rwa [(by decide +kernel : LWR.smallestPrimeFactor targetLWR.q = targetLWR.q)] at h)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hε hLwe E

end RenyiConcretePMF
",
           "#print axioms mlwr_ntt_prime_renyi_concrete_pmf_transfer\n")
        else if isRnsNtt then
          let primesStr := match rnsPrimesOpt with
            | some primes => "[" ++ String.intercalate ", " (primes.map toString) ++ "]"
            | none => "[]"
          (s!"
section RenyiConcretePMF

open scoped Matrix

local instance : NeZero targetLWR.q := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩
noncomputable local instance : DecidablePred (IsUnit : LWRNegacyclicRing targetLWR.q targetLWR.ringDegree → Prop) :=
  Classical.decPred _

set_option maxHeartbeats 0 in
theorem mlwr_rns_renyi_concrete_pmf_transfer
    \{m : ℕ} \{ε_LWE : ℝ} (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset ((Fin ((targetLWR.moduleRank - 1) + 1) → LWRNegacyclicRing targetLWR.q targetLWR.ringDegree) ×
      Matrix (Fin m) (Fin ((targetLWR.moduleRank - 1) + 1)) (LWRNegacyclicRing targetLWR.q targetLWR.ringDegree))) :
    let R_q := LWRNegacyclicRing targetLWR.q targetLWR.ringDegree
    let R_p := Fin targetLWR.ringDegree → ZMod targetLWR.p
    let mult := targetLWR.q / targetLWR.p
    let ErrIdx := Fin targetLWR.ringDegree → Fin mult
    let k := targetLWR.moduleRank - 1
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod targetLWR.q) * ((w j).val : ZMod targetLWR.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ targetLWR.p targetLWR.offset (idx j) : ℤ) : ZMod targetLWR.q)⟩
    let Ω := (Fin (k + 1) → R_q) × Matrix (Fin m) (Fin (k + 1)) R_q
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin k, IsUnit (x.1 (Fin.castSucc j)))
    let P_LWR : Ω → ℝ := fun _ =>
      1 / ((Fintype.card (Fin (k + 1) → R_q) : ℝ) *
        (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ))
    let simMap :
        (Fin k → R_q) × Matrix (Fin m) (Fin k) R_q × (Fin m → ErrIdx) ×
          (Fin m → R_p) × (Fin k → R_q) → Ω :=
      fun t =>
        (mlwrRowRepairSecret t.1 t.2.2.2.2,
         mlwrRowRepairMatrix t.2.1
           ((fun i => scaleW (t.2.2.2.1 i)) - (t.2.1 *ᵥ t.1 + fun i => errMap (t.2.2.1 i)))
           t.2.2.2.2)
    let Q_sim : Ω → ℝ := fun x =>
      ((Finset.univ.filter (fun t => simMap t = x)).card : ℝ) /
        ((Fintype.card (Fin k → R_q) : ℝ) *
         (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ) *
         (Fintype.card (Fin m → ErrIdx) : ℝ) *
         (Fintype.card (Fin m → R_p) : ℝ) *
         (Fintype.card (Fin k → R_q) : ℝ))
    (∑ x ∈ E ∩ G, Q_sim x ≤
      (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * ε_LWE ^ (reduction.epsExponent : ℝ)) →
    ((∑ x ∈ E ∩ G, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) ∧
    ((∑ x ∈ E, P_LWR x) ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)) +
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) :=
  reduceLWR_moduleOneUnknown_rns_renyi_pmf_transfer_closed (lwr := targetLWR) (primes := {primesStr})
    (m := m) (prec := {prec}) (lweTargetBits := lweTargetBits) (orderA := renyiOrderA)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hε hLwe E

end RenyiConcretePMF
",
           "#print axioms mlwr_rns_renyi_concrete_pmf_transfer\n")
        else
          (s!"
section RenyiConcretePMF

open scoped Matrix

local instance : NeZero targetLWR.q := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩
noncomputable local instance : DecidablePred (IsUnit : LWRNegacyclicRing targetLWR.q targetLWR.ringDegree → Prop) :=
  Classical.decPred _

set_option maxHeartbeats 0 in
theorem mlwr_negacyclic_renyi_concrete_pmf_transfer
    \{m : ℕ}
    (hRingNonUnit :
      (Fintype.card \{r : LWRNegacyclicRing targetLWR.q targetLWR.ringDegree // ¬ IsUnit r} : ℝ) /
        (Fintype.card (LWRNegacyclicRing targetLWR.q targetLWR.ringDegree) : ℝ) ≤
        (LWR.ringNonUnitFraction targetLWR.q targetLWR.ringDegree : ℝ))
    \{ε_LWE : ℝ} (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset ((Fin ((targetLWR.moduleRank - 1) + 1) → LWRNegacyclicRing targetLWR.q targetLWR.ringDegree) ×
      Matrix (Fin m) (Fin ((targetLWR.moduleRank - 1) + 1)) (LWRNegacyclicRing targetLWR.q targetLWR.ringDegree))) :
    let R_q := LWRNegacyclicRing targetLWR.q targetLWR.ringDegree
    let R_p := Fin targetLWR.ringDegree → ZMod targetLWR.p
    let mult := targetLWR.q / targetLWR.p
    let ErrIdx := Fin targetLWR.ringDegree → Fin mult
    let k := targetLWR.moduleRank - 1
    let scaleW (w : R_p) : R_q := ⟨fun j => (mult : ZMod targetLWR.q) * ((w j).val : ZMod targetLWR.q)⟩
    let errMap (idx : ErrIdx) : R_q := ⟨fun j => ((lwrRoundingErrorZ targetLWR.p targetLWR.offset (idx j) : ℤ) : ZMod targetLWR.q)⟩
    let Ω := (Fin (k + 1) → R_q) × Matrix (Fin m) (Fin (k + 1)) R_q
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin k, IsUnit (x.1 (Fin.castSucc j)))
    let P_LWR : Ω → ℝ := fun _ =>
      1 / ((Fintype.card (Fin (k + 1) → R_q) : ℝ) *
        (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ))
    let simMap :
        (Fin k → R_q) × Matrix (Fin m) (Fin k) R_q × (Fin m → ErrIdx) ×
          (Fin m → R_p) × (Fin k → R_q) → Ω :=
      fun t =>
        (mlwrRowRepairSecret t.1 t.2.2.2.2,
         mlwrRowRepairMatrix t.2.1
           ((fun i => scaleW (t.2.2.2.1 i)) - (t.2.1 *ᵥ t.1 + fun i => errMap (t.2.2.1 i)))
           t.2.2.2.2)
    let Q_sim : Ω → ℝ := fun x =>
      ((Finset.univ.filter (fun t => simMap t = x)).card : ℝ) /
        ((Fintype.card (Fin k → R_q) : ℝ) *
         (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ) *
         (Fintype.card (Fin m → ErrIdx) : ℝ) *
         (Fintype.card (Fin m → R_p) : ℝ) *
         (Fintype.card (Fin k → R_q) : ℝ))
    (∑ x ∈ E ∩ G, Q_sim x ≤
      (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * ε_LWE ^ (reduction.epsExponent : ℝ)) →
    ((∑ x ∈ E ∩ G, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) ∧
    ((∑ x ∈ E, P_LWR x) ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)) +
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) :=
  reduceLWR_moduleOneUnknown_negacyclic_renyi_pmf_transfer_closed (lwr := targetLWR) (m := m) (prec := {prec})
    (lweTargetBits := lweTargetBits) (orderA := renyiOrderA)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hRingNonUnit hε hLwe E

set_option maxHeartbeats 0 in
theorem mlwr_renyi_concrete_pmf_transfer
    \{R_q R_p ErrIdx : Type*} [CommRing R_q] [Fintype R_q] [DecidableEq R_q]
    [DecidablePred (IsUnit : R_q → Prop)]
    [Fintype R_p] [DecidableEq R_p] [Fintype ErrIdx] [DecidableEq ErrIdx]
    [Nonempty R_q] [Nonempty R_p] [Nonempty ErrIdx]
    \{m : ℕ}
    (roundFn : R_q → R_p) (scaleW : R_p → R_q) (errMap : ErrIdx → R_q)
    (hTilingBij : Function.Bijective (fun wi : R_p × ErrIdx => scaleW wi.1 - errMap wi.2))
    (hTilingRound : ∀ w idx, roundFn (scaleW w - errMap idx) = w)
    (hRingNonUnit :
      (Fintype.card \{r : R_q // ¬ IsUnit r} : ℝ) / (Fintype.card R_q : ℝ) ≤
        (LWR.ringNonUnitFraction targetLWR.q targetLWR.ringDegree : ℝ))
    \{ε_LWE : ℝ} (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset ((Fin ((targetLWR.moduleRank - 1) + 1) → R_q) ×
      Matrix (Fin m) (Fin ((targetLWR.moduleRank - 1) + 1)) R_q)) :
    let k := targetLWR.moduleRank - 1
    let Ω := (Fin (k + 1) → R_q) × Matrix (Fin m) (Fin (k + 1)) R_q
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin k, IsUnit (x.1 (Fin.castSucc j)))
    let P_LWR : Ω → ℝ := fun _ =>
      1 / ((Fintype.card (Fin (k + 1) → R_q) : ℝ) *
        (Fintype.card (Matrix (Fin m) (Fin (k + 1)) R_q) : ℝ))
    let simMap :
        (Fin k → R_q) × Matrix (Fin m) (Fin k) R_q × (Fin m → ErrIdx) ×
          (Fin m → R_p) × (Fin k → R_q) → Ω :=
      fun t =>
        (mlwrRowRepairSecret t.1 t.2.2.2.2,
         mlwrRowRepairMatrix t.2.1
           ((fun i => scaleW (t.2.2.2.1 i)) - (t.2.1 *ᵥ t.1 + fun i => errMap (t.2.2.1 i)))
           t.2.2.2.2)
    let Q_sim : Ω → ℝ := fun x =>
      ((Finset.univ.filter (fun t => simMap t = x)).card : ℝ) /
        ((Fintype.card (Fin k → R_q) : ℝ) *
         (Fintype.card (Matrix (Fin m) (Fin k) R_q) : ℝ) *
         (Fintype.card (Fin m → ErrIdx) : ℝ) *
         (Fintype.card (Fin m → R_p) : ℝ) *
         (Fintype.card (Fin k → R_q) : ℝ))
    (∑ x ∈ E ∩ G, Q_sim x ≤
      (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * ε_LWE ^ (reduction.epsExponent : ℝ)) →
    ((∑ x ∈ E ∩ G, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) ∧
    ((∑ x ∈ E, P_LWR x) ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)) +
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) :=
  reduceLWR_moduleOneUnknown_renyi_pmf_transfer_closed (lwr := targetLWR) (m := m) (prec := {prec})
    (lweTargetBits := lweTargetBits) (orderA := renyiOrderA)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) roundFn scaleW errMap hTilingBij hTilingRound hRingNonUnit hε hLwe E

end RenyiConcretePMF
",
           "#print axioms mlwr_negacyclic_renyi_concrete_pmf_transfer\n#print axioms mlwr_renyi_concrete_pmf_transfer\n")
      else ("", "")
    | .shortSecret g =>
      let nuXi := LWR.shortSecretNonUnitUpper lwr.q lwr.n (lwr.q / lwr.p) lwr.xs
      if 2 ≤ lwr.p && lwr.p ≤ lwr.q && lwr.q % lwr.p == 0 && 2 ≤ lwr.q / lwr.p &&
         LWR.isPrimePower lwr.q && 2 ≤ lwr.n && 1 ≤ g && lwr.shortSecretMatchesError prec then
        if lwr.xs.isNone then
          (s!"
section RenyiConcretePMF

open scoped Matrix

local instance : NeZero ((targetLWR.q / targetLWR.p) * targetLWR.p) := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩
noncomputable local instance : DecidablePred (IsUnit : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p) → Prop) :=
  Classical.decPred _

set_option maxHeartbeats 0 in
theorem lwr_short_secret_renyi_concrete_pmf_transfer
    \{m : ℕ}
    (ψ : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p) → ℝ)
    (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p), ψ e' = 1)
    \{ε_LWE : ℝ} (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset ((Fin ((targetLWR.n - 1) + 1) → ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) ×
      Matrix (Fin m) (Fin ((targetLWR.n - 1) + 1)) (ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) ×
      (Fin m → ZMod targetLWR.p))) :
    let n := targetLWR.n - 1
    let k := targetLWR.q / targetLWR.p
    let q := k * targetLWR.p
    let Ω := (Fin (n + 1) → ZMod q) × Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin m → ZMod targetLWR.p)
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin n, IsUnit (x.1 (Fin.castSucc j)))
    let P_LWR : Ω → ℝ := lwrShortSecretRealPMF targetLWR.offset ψ
    let Q_sim : Ω → ℝ := lwrShortSecretSimPMF (by decide +kernel : 1 ≤ {g}) targetLWR.offset ψ
    (∑ x ∈ E ∩ G, Q_sim x ≤ ε_LWE) →
    ((∑ x ∈ E ∩ G, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) ∧
    ((∑ x ∈ E, P_LWR x) ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)) +
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) :=
  reduceLWR_shortSecret_renyi_pmf_transfer_closed (lwr := targetLWR) (m := m) (g := {g}) (prec := {prec})
    (lweTargetBits := lweTargetBits) (orderA := renyiOrderA)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ψ hψ0 hψ1 hε hLwe E

end RenyiConcretePMF
",
           "#print axioms lwr_short_secret_renyi_concrete_pmf_transfer\n")
        else if 0 < nuXi && nuXi < 1 then
          (s!"
section RenyiConcretePMF

open scoped Matrix

local instance : NeZero ((targetLWR.q / targetLWR.p) * targetLWR.p) := ⟨by decide +kernel⟩
local instance : NeZero targetLWR.p := ⟨by decide +kernel⟩
noncomputable local instance : DecidablePred (IsUnit : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p) → Prop) :=
  Classical.decPred _

set_option maxHeartbeats 0 in
theorem lwr_short_secret_general_renyi_concrete_pmf_transfer
    \{m : ℕ}
    (ψ : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p) → ℝ)
    (hψ0 : ∀ e', 0 ≤ ψ e') (hψ1 : ∑ e' : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p), ψ e' = 1)
    (hnuPhi :
      (∑ x : ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p),
        lwrConvolvedErrorPMF targetLWR.offset ψ x * if ¬ IsUnit x then (1 : ℝ) else 0) ≤
      (LWR.shortSecretNonUnitUpper targetLWR.q targetLWR.n (targetLWR.q / targetLWR.p) targetLWR.xs : ℝ))
    \{ε_LWE : ℝ} (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (E : Finset ((Fin ((targetLWR.n - 1) + 1) → ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) ×
      Matrix (Fin m) (Fin ((targetLWR.n - 1) + 1)) (ZMod ((targetLWR.q / targetLWR.p) * targetLWR.p)) ×
      (Fin m → ZMod targetLWR.p))) :
    let n := targetLWR.n - 1
    let k := targetLWR.q / targetLWR.p
    let q := k * targetLWR.p
    let Ω := (Fin (n + 1) → ZMod q) × Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin m → ZMod targetLWR.p)
    let G : Finset Ω := Finset.univ.filter (fun x => ∃ j : Fin n, IsUnit (x.1 (Fin.castSucc j)))
    let P_LWR : Ω → ℝ := lwrShortSecretRealPMF targetLWR.offset ψ
    let Q_sim : Ω → ℝ := lwrShortSecretSimPMF (by decide +kernel : 1 ≤ {g}) targetLWR.offset ψ
    (∑ x ∈ E ∩ G, Q_sim x ≤ ε_LWE) →
    ((∑ x ∈ E ∩ G, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) ∧
    ((∑ x ∈ E, P_LWR x) ≤
      (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)) +
        (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) :=
  reduceLWR_shortSecret_general_renyi_pmf_transfer_closed (lwr := targetLWR) (m := m) (g := {g}) (prec := {prec})
    (lweTargetBits := lweTargetBits) (orderA := renyiOrderA)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ψ hψ0 hψ1 hnuPhi hε hLwe E

end RenyiConcretePMF
",
           "#print axioms lwr_short_secret_general_renyi_concrete_pmf_transfer\n")
        else ("", "")
      else ("", "")
    | _ => ("", "")
  let (nonVacuityBlock, nonVacuityAxiom) := match mode with
    | .oneUnknown =>
      if 2 ≤ lwr.q && 2 ≤ lwr.n then
        (s!"
section RenyiNonVacuity

local instance : NeZero targetLWR.q := ⟨by decide +kernel⟩
local instance : Fact (1 < targetLWR.q) := ⟨by decide +kernel⟩
noncomputable local instance : DecidablePred (IsUnit : ZMod targetLWR.q → Prop) :=
  Classical.decPred _

theorem row_repair_good_subspace_nonvacuous :
    let n := targetLWR.n - 1
    let R_q := ZMod targetLWR.q
    let qCard : ℕ := Fintype.card R_q
    let S : Finset (Fin (n + 1) → R_q) := Finset.univ
    let G : Finset (Fin (n + 1) → R_q) :=
      Finset.univ.filter (fun s' : Fin (n + 1) → R_q => ∃ i : Fin n, IsUnit (s' (Fin.castSucc i)))
    let P_LWR (_s' : Fin (n + 1) → R_q) : ℝ := 1 / ((qCard ^ (n + 1) : ℕ) : ℝ)
    let Q_unif (s' : Fin (n + 1) → R_q) : ℝ :=
      (Finset.card (Finset.univ.filter
        (fun sz : (Fin n → R_q) × (Fin n → R_q) => mlwrRowRepairSecret sz.1 sz.2 = s')) : ℝ) /
      ((qCard ^ (2 * n) : ℕ) : ℝ)
    let GoodS := \{s : Fin n → R_q // ∃ i : Fin n, IsUnit (s i)}
    let Q_cond (s' : Fin (n + 1) → R_q) : ℝ :=
      (Finset.card (Finset.univ.filter
        (fun sz : GoodS × (Fin n → R_q) => mlwrRowRepairSecret sz.1.1 sz.2 = s')) : ℝ) /
      ((Fintype.card GoodS * qCard ^ n : ℕ) : ℝ)
    (∀ s' ∈ G,
      0 < Q_unif s' ∧
      Q_unif s' = 1 / ((qCard ^ (n + 1) : ℕ) : ℝ) ∧
      Q_unif s' = P_LWR s' ∧
      0 < Q_cond s' ∧
      P_LWR s' ≤ Q_cond s') ∧
    (∀ δ : ℝ, 0 ≤ δ → ∀ s' ∈ G,
      P_LWR s' ≤ (1 + δ) * Q_unif s' ∧
      P_LWR s' ≤ (1 + δ) * Q_cond s') ∧
    (∑ s' ∈ G, P_LWR s' ≤ 1) ∧
    (∑ s' ∈ S \\ G, P_LWR s' =
      ((Fintype.card \{x : R_q // ¬ IsUnit x} : ℝ) / (qCard : ℝ)) ^ n) :=
  rowRepair_goodSubspace_renyi_ratio_le_one (R_q := ZMod targetLWR.q)
    (n := targetLWR.n - 1) (by decide +kernel)

end RenyiNonVacuity
",
         "#print axioms row_repair_good_subspace_nonvacuous\n")
      else ("", "")
    | .moduleOneUnknown =>
      if 2 ≤ lwr.moduleRank then
        (s!"
theorem row_repair_good_subspace_nonvacuous
    \{R_q : Type} [CommRing R_q] [Nontrivial R_q] [Fintype R_q] [DecidableEq R_q]
    [DecidablePred (IsUnit : R_q → Prop)] :
    let n := targetLWR.moduleRank - 1
    let qCard : ℕ := Fintype.card R_q
    let S : Finset (Fin (n + 1) → R_q) := Finset.univ
    let G : Finset (Fin (n + 1) → R_q) :=
      Finset.univ.filter (fun s' : Fin (n + 1) → R_q => ∃ i : Fin n, IsUnit (s' (Fin.castSucc i)))
    let P_LWR (_s' : Fin (n + 1) → R_q) : ℝ := 1 / ((qCard ^ (n + 1) : ℕ) : ℝ)
    let Q_unif (s' : Fin (n + 1) → R_q) : ℝ :=
      (Finset.card (Finset.univ.filter
        (fun sz : (Fin n → R_q) × (Fin n → R_q) => mlwrRowRepairSecret sz.1 sz.2 = s')) : ℝ) /
      ((qCard ^ (2 * n) : ℕ) : ℝ)
    let GoodS := \{s : Fin n → R_q // ∃ i : Fin n, IsUnit (s i)}
    let Q_cond (s' : Fin (n + 1) → R_q) : ℝ :=
      (Finset.card (Finset.univ.filter
        (fun sz : GoodS × (Fin n → R_q) => mlwrRowRepairSecret sz.1.1 sz.2 = s')) : ℝ) /
      ((Fintype.card GoodS * qCard ^ n : ℕ) : ℝ)
    (∀ s' ∈ G,
      0 < Q_unif s' ∧
      Q_unif s' = 1 / ((qCard ^ (n + 1) : ℕ) : ℝ) ∧
      Q_unif s' = P_LWR s' ∧
      0 < Q_cond s' ∧
      P_LWR s' ≤ Q_cond s') ∧
    (∀ δ : ℝ, 0 ≤ δ → ∀ s' ∈ G,
      P_LWR s' ≤ (1 + δ) * Q_unif s' ∧
      P_LWR s' ≤ (1 + δ) * Q_cond s') ∧
    (∑ s' ∈ G, P_LWR s' ≤ 1) ∧
    (∑ s' ∈ S \\ G, P_LWR s' =
      ((Fintype.card \{x : R_q // ¬ IsUnit x} : ℝ) / (qCard : ℝ)) ^ n) :=
  rowRepair_goodSubspace_renyi_ratio_le_one (R_q := R_q)
    (n := targetLWR.moduleRank - 1) (by decide +kernel)
",
         "#print axioms row_repair_good_subspace_nonvacuous\n")
      else ("", "")
    | _ => ("", "")
  let (renyiGuardBlock, renyiGuardAxiom) :=
    if !red.certGuard then ("", "")
    else
      (s!"theorem reduction_cert_guard : reduction.certGuard = true := by
  decide +kernel

theorem lwr_renyi_advantage_transfer
    \{ε_LWE ε_LWR : ℝ}
    (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hRenyiRed : ε_LWR ≤
      ((1 + (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ))) *
        ((2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * ε_LWE ^ (reduction.epsExponent : ℝ))) ^
        (((renyiOrderA : ℝ) - 1) / (renyiOrderA : ℝ)))
    (hLeOne : ε_LWR ≤ 1) :
    ε_LWR ≤ (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ)) :=
  translateSecurityBitsRenyi_closed_sound reduction lweTargetBits renyiOrderA {prec}
    reduction_cert_guard (by decide +kernel) hε hLwe hRenyiRed hLeOne

theorem lwr_renyi_distribution_transfer
    \{α : Type*} [DecidableEq α] \{S G E : Finset α}
    \{P_LWR Q_LWE : α → ℝ} \{ε_LWE : ℝ}
    (hGS : G ⊆ S)
    (hP : ∀ x ∈ S, 0 ≤ P_LWR x)
    (hQG : ∀ x ∈ G, 0 < Q_LWE x)
    (hTailcutG : ∀ x ∈ G, P_LWR x ≤ (1 + (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ))) * Q_LWE x)
    (hSumPG : ∑ x ∈ G, P_LWR x ≤ 1)
    (hε : 0 ≤ ε_LWE)
    (hLwe : ε_LWE ≤ (2 : ℝ) ^ (-(lweTargetBits : ℝ)))
    (hGameG : ∑ x ∈ E ∩ G, Q_LWE x ≤
      (2 : ℝ) ^ (reduction.multLossLog2.hi : ℝ) * ε_LWE ^ (reduction.epsExponent : ℝ)) :
    ((∑ x ∈ E ∩ G, P_LWR x) ≤
      (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) ∧
    (E ⊆ S → (∑ x ∈ S \\ G, P_LWR x) ≤ (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)) →
      (∑ x ∈ E, P_LWR x) ≤
        (2 : ℝ) ^ (-(reduction.statFloorLo : ℝ)) +
          (2 : ℝ) ^ (-((LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo : ℝ))) :=
  translateSecurityBitsRenyi_conditional_tailcut_closed reduction lweTargetBits renyiOrderA {prec}
    reduction_cert_guard (by decide +kernel) hGS hP hQG hTailcutG hSumPG hε hLwe hGameG",
       "#print axioms lwr_renyi_advantage_transfer\n#print axioms lwr_renyi_distribution_transfer\n")
  s!"/-
  Auto-generated FormalLWEestimator TRULY UNBOUNDED Rényi-Tightened LWR Certificate
  Target LWR : {name} (n={lwr.n}, q={lwr.q}, p={lwr.p}, o={lwr.offset})
  Reduction  : {red.theoremName}
  Rényi Order: a={Interval.formatRat orderA 1} (`BLRSSS15 2015/483` + `Prest 2017/480` conditional good-subspace tailcut)
  Model      : {model.name} (GSA, ALL β ≥ 2 & unbounded-d!)
  Source LWE : ≥ {Interval.formatRat lweTargetBits 2} bits → Rényi-Certified LWR ≥ {Interval.formatRat lwrBits.lo 2} bits
-/

import FormalProof4FHE.LWE.Estimator.LWRTheory
import FormalProof4FHE.LWE.Estimator.PrimalUSVPTheory
import FormalProof4FHE.LWE.Estimator.PrimalHybridTheory
import FormalProof4FHE.LWE.Estimator.DualTheory
import FormalProof4FHE.LWE.Estimator.CodedBKWTheory
{tsImport}{extraSrcImports}
open FormalProof4FHE.LWE.Estimator

namespace FormalLWRRenyiUnboundedCertificate

set_option maxRecDepth 200000

def targetLWR : LWR.LWRParams :=
  {lwrParamsLiteral lwr}

def reductionMode : LWR.ReductionMode :=
  {lwrModeLiteral mode}

def reduction : LWR.LWRReduction :=
  LWR.reduceLWR targetLWR reductionMode {prec}

def targetModel : RedCostModel := {modelLiteral model}

def lweTargetBits : Rat := {ratLiteral lweTargetBits}

def renyiOrderA : Rat := {ratLiteral orderA}

theorem reduction_valid : reduction.valid = true := by
  decide +kernel

theorem lwr_renyi_bits_ge :
    ({ratLiteral lwrBits.lo} : Rat) ≤
      (LWR.translateSecurityBitsRenyi reduction (Interval.point lweTargetBits) renyiOrderA {prec}).lo := by
  decide +kernel
{srcEntBlock}
{sourceAttacksBody}{concreteModeBlock}{tsSection}
{renyiGuardBlock}
{nonVacuityBlock}{renyiConcreteBlock}
#print axioms reduction_valid
{srcEntAxiom}{sourceAttacksAxiom}{concreteModeAxiom}{tsAxiom}{renyiGuardAxiom}{nonVacuityAxiom}{renyiConcreteAxiom}
end FormalLWRRenyiUnboundedCertificate
"

/-- Emit a standalone **GSA-Free Provable-Profile Unbounded Primal Certificate**
(`∀ β ≥ 2`, `Li–Nguyen 2020/1237` Mordell RHF + `GDD26 2026/2690` Provable SVP, zero Gaussian
Heuristic!) supporting ALL 31 `RedCostModel`s directly in Lean's kernel via `decide +kernel`,
including the genuine GSA-free universal `IsBKZMordellProfile` + `rhsGSAFreeMordell` theorem! -/
def emitProvableProfileUnboundedCertificate (params : LWEParams)
    (model : RedCostModel := .GDD26) (targetBits : Rat) (blockStep : Nat := 16)
    (prec : Nat := 16) (unboundedD : Bool := true) : String :=
  let name := if params.tag.isEmpty then "CustomLWE" else params.tag
  let fastProv := hasLinearSlope model && model.progCGuard prec
  let allModelsUnbD := unboundedD &&
    PrimalUSVP.certifyProvableProfileAllModelsUnbounded params model targetBits true blockStep prec
  let allModelsOk := !allModelsUnbD &&
    PrimalUSVP.certifyProvableProfileAllModelsUnbounded params model targetBits false blockStep prec
  let useUnbD :=
    allModelsUnbD ||
      (unboundedD && fastProv &&
        PrimalUSVP.certifyProvableProfileUnbounded params model targetBits true blockStep prec)
  let (certBlock, gsaFreeAxiom) :=
    if allModelsUnbD then
      (s!"theorem pre_unbounded_d_ok :
    PrimalUSVP.precomputeGuard \{ targetParams with m := none } {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem provable_primal_unbounded_cert :
    PrimalUSVP.certifyProvableProfileAllModelsUnbounded targetParams targetModel targetBits true {blockStep} {prec} = true := by
  decide +kernel

theorem provable_primal_unbounded_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams \{ targetParams with m := none } {prec} pre_unbounded_d_ok
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      P.succeedsLiNguyen beta d → (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyProvableProfileAllModelsUnboundedD_sound
    pre_unbounded_d_ok provable_primal_unbounded_cert

theorem provable_primal_gsa_free_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams \{ targetParams with m := none } {prec} pre_unbounded_d_ok
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      ((∀ ℓ : Fin d → ℝ, PrimalUSVP.IsBKZMordellProfile d beta (P.logVol d) ℓ →
          ∃ i : Fin d, d - beta ≤ i.val ∧ P.lhs beta ≤ ℓ i) →
        (targetBits : ℝ) ≤ log2CostReal targetModel beta d) ∧
      (P.lhs beta ≤ P.rhsGSAFreeMordell beta d →
        (targetBits : ℝ) ≤ log2CostReal targetModel beta d) :=
  PrimalUSVP.certifyProvableProfileAllModelsUnboundedD_gsaFree_sound
    pre_unbounded_d_ok provable_primal_unbounded_cert",
       "#print axioms provable_primal_gsa_free_real_bound\n")
    else if fastProv && useUnbD then
      (s!"theorem pre_unbounded_d_ok :
    PrimalUSVP.precomputeGuard \{ targetParams with m := none } {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem provable_primal_unbounded_cert :
    PrimalUSVP.certifyProvableProfileUnbounded targetParams targetModel targetBits true {blockStep} {prec} = true := by
  decide +kernel

theorem provable_primal_unbounded_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams \{ targetParams with m := none } {prec} pre_unbounded_d_ok
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      P.succeedsLiNguyen beta d → (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyProvableProfileUnboundedD_noProg_sound
    (by omega) pre_unbounded_d_ok provable_primal_unbounded_cert

theorem provable_primal_gsa_free_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams \{ targetParams with m := none } {prec} pre_unbounded_d_ok
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      ((∀ ℓ : Fin d → ℝ, PrimalUSVP.IsBKZMordellProfile d beta (P.logVol d) ℓ →
          ∃ i : Fin d, d - beta ≤ i.val ∧ P.lhs beta ≤ ℓ i) →
        (targetBits : ℝ) ≤ log2CostReal targetModel beta d) ∧
      (P.lhs beta ≤ P.rhsGSAFreeMordell beta d →
        (targetBits : ℝ) ≤ log2CostReal targetModel beta d) :=
  PrimalUSVP.certifyProvableProfileUnboundedD_gsaFree_noProg_sound
    (by omega) pre_unbounded_d_ok provable_primal_unbounded_cert",
       "#print axioms provable_primal_gsa_free_real_bound\n")
    else if allModelsOk then
      (s!"theorem pre_ok :
    PrimalUSVP.precomputeGuard targetParams {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem provable_primal_unbounded_cert :
    PrimalUSVP.certifyProvableProfileAllModelsUnbounded targetParams targetModel targetBits false {blockStep} {prec} = true := by
  decide +kernel

theorem provable_primal_unbounded_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams targetParams {prec} pre_ok
    ∀ beta d : ℕ, 2 ≤ beta → PrimalUSVP.validDim P beta d →
      P.succeedsLiNguyen beta d → (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyProvableProfileAllModelsUnbounded_sound
    pre_ok provable_primal_unbounded_cert

theorem provable_primal_gsa_free_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams targetParams {prec} pre_ok
    ∀ beta d : ℕ, 2 ≤ beta → PrimalUSVP.validDim P beta d →
      ((∀ ℓ : Fin d → ℝ, PrimalUSVP.IsBKZMordellProfile d beta (P.logVol d) ℓ →
          ∃ i : Fin d, d - beta ≤ i.val ∧ P.lhs beta ≤ ℓ i) →
        (targetBits : ℝ) ≤ log2CostReal targetModel beta d) ∧
      (P.lhs beta ≤ P.rhsGSAFreeMordell beta d →
        (targetBits : ℝ) ≤ log2CostReal targetModel beta d) :=
  PrimalUSVP.certifyProvableProfileAllModelsUnbounded_gsaFree_sound
    pre_ok provable_primal_unbounded_cert",
       "#print axioms provable_primal_gsa_free_real_bound\n")
    else
      (s!"theorem pre_ok :
    PrimalUSVP.precomputeGuard targetParams {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem provable_primal_unbounded_cert :
    PrimalUSVP.certifyProvableProfileUnbounded targetParams targetModel targetBits false {blockStep} {prec} = true := by
  decide +kernel

theorem provable_primal_unbounded_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams targetParams {prec} pre_ok
    ∀ beta d : ℕ, 2 ≤ beta → PrimalUSVP.validDim P beta d →
      P.succeedsLiNguyen beta d → (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  PrimalUSVP.certifyProvableProfileUnbounded_noProg_sound
    (by omega) pre_ok provable_primal_unbounded_cert

theorem provable_primal_gsa_free_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams targetParams {prec} pre_ok
    ∀ beta d : ℕ, 2 ≤ beta → PrimalUSVP.validDim P beta d →
      ((∀ ℓ : Fin d → ℝ, PrimalUSVP.IsBKZMordellProfile d beta (P.logVol d) ℓ →
          ∃ i : Fin d, d - beta ≤ i.val ∧ P.lhs beta ≤ ℓ i) →
        (targetBits : ℝ) ≤ log2CostReal targetModel beta d) ∧
      (P.lhs beta ≤ P.rhsGSAFreeMordell beta d →
        (targetBits : ℝ) ≤ log2CostReal targetModel beta d) :=
  PrimalUSVP.certifyProvableProfileUnbounded_gsaFree_noProg_sound
    (by omega) pre_ok provable_primal_unbounded_cert",
       "#print axioms provable_primal_gsa_free_real_bound\n")
  let (bbSection, bbAxiom) := emitBlockBinaryFreeHintSection params model targetBits true maxBetaGlobal blockStep prec useUnbD
  s!"/-
  Auto-generated FormalLWEestimator GSA-Free Provable-Profile Unbounded Primal Certificate
  Instance : {name} (n={params.n}, q={params.q}, m={params.m.map toString |>.getD "∞"})
  Profile  : Li–Nguyen 2020/1237 Mordell/KL RHF (ZERO Gaussian Heuristic, UNBOUNDED ∀ β ≥ 2{if useUnbD then ", ∀ d" else ""}!)
  Model    : {model.name}
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.PrimalUSVPTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalProvablePrimalUnboundedCertificate

set_option maxRecDepth 200000

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

{certBlock}
{bbSection}
#print axioms provable_primal_unbounded_real_bound
{gsaFreeAxiom}{bbAxiom}
end FormalProvablePrimalUnboundedCertificate
"

/-- Emit a standalone **GLOBALLY UNBOUNDED (`∀ ζ ≤ n, ∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ d`, All 31 Models)**
Lean 4 kernel certificate for Primal Hybrid (plain, MITM/Grover `1/2`, `N`-fold ring-rotational
`ePrint 2026/366` + `2026/279`, AND optional Probabilistic Babai `p_NP < 1`) via
`PrimalHybrid.certifyPrimalHybridCompleteUnbounded`! -/
def emitPrimalHybridUnboundedCertificate (params : LWEParams) (model : RedCostModel)
    (targetBits hSplitBits : Rat) (guessScale : Rat := 1 / 2)
    (useRingRot : Bool := true) (zStep : Nat := 16)
    (svpStep : Nat := 16) (blockStep : Nat := 16) (prec : Nat := 16)
    (quantumCert : Bool := false) : String :=
  let name := if params.tag.isEmpty then "CustomLWE" else params.tag
  let pNorm := params.normalize prec
  let hasMinEnt : Bool :=
    0 ≤ (pNorm.xs.varianceInterval pNorm.n prec).lo &&
    hSplitBits ≤ pNorm.xs.jointMinEntropyBits pNorm.n prec
  let entThm :=
    if hasMinEnt then
      s!"
set_option maxHeartbeats 0 in
theorem hSplitBits_le_minEntropyReal :
    (({ratLiteral hSplitBits} : ℚ) : ℝ) ≤
      (targetParams.normalize {prec}).xs.jointMinEntropyReal (targetParams.normalize {prec}).n :=
  le_trans
    (by exact_mod_cast (by decide +kernel : ({ratLiteral hSplitBits} : ℚ) ≤
      (targetParams.normalize {prec}).xs.jointMinEntropyBits (targetParams.normalize {prec}).n {prec}))
    (jointMinEntropyBits_le_jointMinEntropyReal (targetParams.normalize {prec}).xs (targetParams.normalize {prec}).n {prec} (by decide +kernel))
"
    else ""
  let entAxiom := if hasMinEnt then "#print axioms hSplitBits_le_minEntropyReal\n" else ""
  let entExpr := if hasMinEnt then "(p.xs.jointMinEntropyReal p.n)" else s!"(({ratLiteral hSplitBits} : ℚ) : ℝ)"
  let entProof := if hasMinEnt then "hSplitBits_le_minEntropyReal" else "le_rfl"
  let ampScale : Rat := if quantumCert || model.isQuantum then 1 / 2 else 1
  let probBabaiOk :=
    PrimalHybrid.certifyProbBabaiHybridUnbounded params model targetBits hSplitBits guessScale ampScale useRingRot zStep blockStep prec
  let probBabaiSub :=
    if probBabaiOk then
      s!"

set_option maxHeartbeats 0 in
theorem prob_babai_hybrid_unbounded_cert :
    PrimalHybrid.certifyProbBabaiHybridUnbounded targetParams targetModel targetBits ({ratLiteral hSplitBits}) ({ratLiteral guessScale}) ({ratLiteral ampScale}) {useRingRot} {zStep} {blockStep} {prec} = true := by
  decide +kernel

theorem prob_babai_hybrid_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    ∀ svpZeta beta d : ℕ,
      svpZeta < p.n → 2 ≤ beta →
      max (p.n - svpZeta + 1) beta ≤ d →
      (targetBits : ℝ) ≤ probBabaiHybridLog2CostReal targetModel beta d svpZeta p.n p.q p.ringDegree
        p.xiReal (p.xe.stddevReal (p.m.getD p.n)) ({entExpr}) (({ratLiteral guessScale} : ℚ) : ℝ) (({ratLiteral ampScale} : ℚ) : ℝ) {useRingRot} :=
  certifyProbBabaiHybridUnbounded_sound
    {entProof} (by omega) pre_ok prob_babai_hybrid_unbounded_cert"
    else ""
  let probBabaiAx := if probBabaiOk then "#print axioms prob_babai_hybrid_unbounded_real_bound\n" else ""
  let (bbSection, bbAxiom) := emitBlockBinaryFreeHintSection params model targetBits true maxBetaGlobal blockStep prec true
  s!"/-
  Auto-generated FormalLWEestimator GLOBALLY UNBOUNDED Primal Hybrid Security Certificate
  Instance : {name} (n={params.n}, q={params.q}, ringDegree={params.ringDegree})
  Model    : {model.name} (UNBOUNDED ∀ ζ ≤ n, ∀ β ≥ 2, ∀ svpDim ≥ 2, ∀ d, All 31 Models!)
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.PrimalHybridTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalPrimalHybridUnboundedCertificate

set_option maxRecDepth 200000

def targetParams : LWEParams :=
  {paramsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

theorem pre_ok :
    PrimalUSVP.precomputeGuard targetParams {prec} = true := by
  decide +kernel
{entThm}
set_option maxHeartbeats 0 in
theorem primal_hybrid_unbounded_cert :
    PrimalHybrid.certifyPrimalHybridCompleteUnbounded targetParams targetModel targetBits ({ratLiteral hSplitBits}) ({ratLiteral guessScale}) {useRingRot} {zStep} {svpStep} {blockStep} {prec} ({ratLiteral ampScale}) = true := by
  decide +kernel

theorem primal_hybrid_unbounded_real_bound :
    let p := targetParams.normalize {prec}
    (targetBits : ℝ) ≤ primalHybridPureGuessLog2CostReal p.n p.ringDegree
      ({entExpr}) (({ratLiteral guessScale} : ℚ) : ℝ) {useRingRot} (rotScaleReal (({ratLiteral ampScale} : ℚ) : ℝ)) ∧
    ∀ zeta beta svpDim d : ℕ,
      zeta < p.n → 2 ≤ beta → 2 ≤ svpDim →
      max (p.n - zeta + 1) (max beta (svpDim - 1)) ≤ d →
      bddSucceedsReal d (p.n - zeta) p.q beta svpDim p.xiReal (p.xe.stddevReal (p.m.getD p.n)) →
      (targetBits : ℝ) ≤ primalHybridLog2CostReal targetModel beta d svpDim zeta p.ringDegree
        ({entExpr}) (({ratLiteral guessScale} : ℚ) : ℝ) {useRingRot} (({ratLiteral ampScale} : ℚ) : ℝ) :=
  certifyPrimalHybridCompleteUnbounded_sound
    {entProof} (by omega) pre_ok primal_hybrid_unbounded_cert{probBabaiSub}
{bbSection}
{entAxiom}#print axioms primal_hybrid_unbounded_real_bound
{probBabaiAx}{bbAxiom}
end FormalPrimalHybridUnboundedCertificate
"

def ntruTypeLiteral : NTRU.NTRUType → String
  | .matrix => ".matrix"
  | .circulant => ".circulant"
  | .fixed => ".fixed"

def ntruParamsLiteral (p : NTRU.NTRUParams) : String :=
  "{" ++ s!" n := {p.n}, q := {p.q}, xs := {distLiteral p.xs}, xe := {distLiteral p.xe}, m := {p.m}, ntruType := {ntruTypeLiteral p.ntruType}, tag := \"{p.tag}\" " ++ "}"

def sisNormLiteral : SIS.SISNorm → String
  | .l2 => ".l2"
  | .linf => ".linf"

def sisParamsLiteral (p : SIS.SISParams) : String :=
  let mStr := match p.m with
    | none => "none"
    | some mv => s!"some {mv}"
  "{" ++ s!" n := {p.n}, q := {p.q}, lengthBound := {ratLiteral p.lengthBound}, m := {mStr}, norm := {sisNormLiteral p.norm}, tag := \"{p.tag}\" " ++ "}"

/-- Emit a standalone **GLOBALLY UNBOUNDED (`∀ β ≥ 2`, All 31 Models)** Lean 4 kernel certificate
for homogeneous **NTRU** covering:
- GSA uSVP (`NTRU.certifyUSVPUnbounded_sound`) OR GH-free & GSA-free Blichfeldt–Stirling / Mordell
  provable-profile uSVP (`NTRU.certifyUSVPProvableProfileUnbounded_sound` +
  `NTRU.certifyUSVPProvableProfileUnbounded_gsaFree_sound`),
- Optional homogeneous NTRU BDD (`NTRU.certifyBDDUnbounded_sound`, when `includeBDD` holds),
- Optional Dense Sublattice Discovery across BOTH `.matrix` AND `.circulant`/`.fixed`
  (`NTRU.certifyDSDUnbounded_sound`, when `includeDSD` holds),
- Optional homogeneous NTRU Primal Hybrid (`NTRU.certifyHybridUnbounded_sound`, when `includeHybrid`
  holds, supporting plain classical `guessScale = 1`, classical Odlyzko/MITM hybrid
  `mitmHybrid = true` → `guessScale = 1/2, ampScale = 1`, and quantum Grover `guessScale = ampScale = 1/2`),
- Optional homogeneous NTRU Babai Nearest-Plane (`η = 1`) Hybrid (`NTRU.certifyBabaiHybridUnbounded_sound`,
  when `includeBabai` holds, wired directly to `jointMinEntropyReal`), and
- Optional Secret-Support & Classical/Quantum May21 Rep-0 MITM (`NTRU.certifyMITMAndSupportUnbounded_sound`,
  when `includeMITM` holds). -/
def emitNTRUUnboundedCertificate (params : NTRU.NTRUParams) (model : RedCostModel)
    (targetBits : Rat) (provable : Bool := false) (includeBDD : Bool := true)
    (includeDSD : Bool := true) (blockStep : Nat := 16) (prec : Nat := 16)
    (includeHybrid : Bool := false) (includeMITM : Bool := false)
    (quantumCert : Bool := false)
    (mitmHybrid : Bool := false) (includeBabai : Bool := false) : String :=
  let name := if params.tag.isEmpty then "CustomNTRU" else params.tag
  let qEff : Bool := quantumCert || model.isQuantum
  let usvpBlock :=
    if provable then
      s!"set_option maxHeartbeats 0 in
theorem ntru_usvp_provable_cert :
    NTRU.certifyUSVPProvableProfileUnbounded targetNTRU targetModel targetBits {blockStep} {prec} = true := by
  decide +kernel

theorem ntru_usvp_provable_real_bound :
    let P := NTRU.NTRURealParams.ofNTRUParams targetNTRU {prec} ntru_pre_ok
    ∀ beta d : ℕ, 2 ≤ beta → max P.n beta ≤ d → d ≤ 2 * P.n →
      P.succeedsLiNguyen beta d → (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  NTRU.certifyUSVPProvableProfileUnbounded_sound ntru_pre_ok ntru_usvp_provable_cert

theorem ntru_usvp_gsa_free_real_bound :
    let P := NTRU.NTRURealParams.ofNTRUParams targetNTRU {prec} ntru_pre_ok
    ∀ beta d : ℕ, 2 ≤ beta → max P.n beta ≤ d → d ≤ 2 * P.n →
      ((∀ ℓ : Fin d → ℝ, PrimalUSVP.IsBKZMordellProfile d beta (P.logVol d) ℓ →
          ∃ i : Fin d, d - beta ≤ i.val ∧ P.lhs beta ≤ ℓ i) →
        (targetBits : ℝ) ≤ log2CostReal targetModel beta d) ∧
      (P.lhs beta ≤ P.rhsGSAFreeMordell beta d →
        (targetBits : ℝ) ≤ log2CostReal targetModel beta d) :=
  NTRU.certifyUSVPProvableProfileUnbounded_gsaFree_sound ntru_pre_ok ntru_usvp_provable_cert"
    else
      s!"set_option maxHeartbeats 0 in
theorem ntru_usvp_unbounded_cert :
    NTRU.certifyUSVPUnbounded targetNTRU targetModel targetBits {blockStep} {prec} = true := by
  decide +kernel

theorem ntru_usvp_real_bound :
    let P := NTRU.NTRURealParams.ofNTRUParams targetNTRU {prec} ntru_pre_ok
    ∀ beta d : ℕ, 2 ≤ beta → max P.n beta ≤ d → d ≤ 2 * P.n →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  NTRU.certifyUSVPUnbounded_sound (by omega) ntru_pre_ok ntru_usvp_unbounded_cert"
  let usvpAxioms :=
    if provable then
      "#print axioms ntru_usvp_provable_real_bound\n#print axioms ntru_usvp_gsa_free_real_bound\n"
    else
      "#print axioms ntru_usvp_real_bound\n"
  let hasBDD : Bool :=
    includeBDD && NTRU.certifyBDDUnbounded params model targetBits blockStep blockStep prec
  let bddBlock :=
    if hasBDD then
      s!"

set_option maxHeartbeats 0 in
theorem ntru_bdd_unbounded_cert :
    NTRU.certifyBDDUnbounded targetNTRU targetModel targetBits {blockStep} {blockStep} {prec} = true := by
  decide +kernel

theorem ntru_bdd_real_bound :
    let P := NTRU.NTRURealParams.ofNTRUParams targetNTRU {prec} ntru_pre_ok
    ∀ beta eta d : ℕ, 2 ≤ beta → 2 ≤ eta → max P.n (max beta eta) ≤ d → d ≤ 2 * P.n →
      NTRU.ntruBddSucceedsReal d P.n P.q beta eta P.xi P.sigmaE →
      (targetBits : ℝ) ≤ log2AddReal (log2CostReal targetModel beta d) (log2CostReal targetModel eta eta) :=
  NTRU.certifyBDDUnbounded_sound (by omega) ntru_pre_ok ntru_bdd_unbounded_cert"
    else ""
  let bddAxiom := if hasBDD then "#print axioms ntru_bdd_real_bound\n" else ""
  let hasDSD : Bool :=
    includeDSD && NTRU.certifyDSDUnbounded params model targetBits blockStep prec
  let dsdBlock :=
    if hasDSD then
      s!"

set_option maxHeartbeats 0 in
theorem ntru_dsd_unbounded_cert :
    NTRU.certifyDSDUnbounded targetNTRU targetModel targetBits {blockStep} {prec} = true := by
  decide +kernel

theorem ntru_dsd_real_bound :
    let P := NTRU.NTRURealParams.ofNTRUParams targetNTRU {prec} ntru_pre_ok
    ∀ beta : ℕ, 2 ≤ beta → beta ≤ 2 * P.n →
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ P.n ∧
        NTRU.ntruDsdSucceedsReal P.n P.q beta k P.xi P.sigmaS Real.eulerMascheroniConstant targetNTRU.ntruType) →
      (targetBits : ℝ) ≤ log2CostReal targetModel beta (2 * P.n) :=
  NTRU.certifyDSDUnbounded_sound (by omega) ntru_pre_ok ntru_dsd_unbounded_cert"
    else ""
  let dsdAxiom := if hasDSD then "#print axioms ntru_dsd_real_bound\n" else ""
  let pNorm := params.normalize prec
  let rawH : Rat := pNorm.xs.jointMinEntropyBits pNorm.n prec
  let hSplitBits : Rat := rawH
  let guessScale : Rat := if qEff || mitmHybrid then 1 / 2 else 1
  let ampScale : Rat := if qEff then 1 / 2 else 1
  let useRingRot : Bool := params.ntruType != .matrix
  let okHyb16 : Bool :=
    includeHybrid && rawH > 0 &&
    NTRU.certifyHybridUnbounded params model targetBits hSplitBits guessScale useRingRot 16 blockStep blockStep prec ampScale
  let okHyb8 : Bool :=
    includeHybrid && rawH > 0 && !okHyb16 &&
    NTRU.certifyHybridUnbounded params model targetBits hSplitBits guessScale useRingRot 8 blockStep blockStep prec ampScale
  let hasHybrid : Bool := okHyb16 || okHyb8
  let zStepUsed : Nat := if okHyb16 then 16 else 8
  let okBabai16 : Bool :=
    includeBabai && rawH > 0 &&
    NTRU.certifyBabaiHybridUnbounded params model targetBits hSplitBits guessScale useRingRot 16 blockStep prec ampScale
  let okBabai8 : Bool :=
    includeBabai && rawH > 0 && !okBabai16 &&
    NTRU.certifyBabaiHybridUnbounded params model targetBits hSplitBits guessScale useRingRot 8 blockStep prec ampScale
  let hasBabai : Bool := okBabai16 || okBabai8
  let babaiZStepUsed : Nat := if okBabai16 then 16 else 8
  let hasMinEnt : Bool :=
    (hasHybrid || hasBabai) &&
    0 ≤ (pNorm.xs.varianceInterval pNorm.n prec).lo &&
    hSplitBits ≤ pNorm.xs.jointMinEntropyBits pNorm.n prec
  let hybEntBlock :=
    if hasMinEnt then
      s!"

set_option maxHeartbeats 0 in
theorem ntru_hSplitBits_le_minEntropyReal :
    (({ratLiteral hSplitBits} : ℚ) : ℝ) ≤
      (targetNTRU.normalize {prec}).xs.jointMinEntropyReal (targetNTRU.normalize {prec}).n :=
  le_trans
    (by exact_mod_cast (by decide +kernel : ({ratLiteral hSplitBits} : ℚ) ≤
      (targetNTRU.normalize {prec}).xs.jointMinEntropyBits (targetNTRU.normalize {prec}).n {prec}))
    (jointMinEntropyBits_le_jointMinEntropyReal (targetNTRU.normalize {prec}).xs (targetNTRU.normalize {prec}).n {prec} (by decide +kernel))"
    else ""
  let hybEntExpr :=
    if hasMinEnt then
      s!"((targetNTRU.normalize {prec}).xs.jointMinEntropyReal (targetNTRU.normalize {prec}).n)"
    else s!"(({ratLiteral hSplitBits} : ℚ) : ℝ)"
  let hybEntProof := if hasMinEnt then "ntru_hSplitBits_le_minEntropyReal" else "le_rfl"
  let hybridBlock :=
    if hasHybrid then
      s!"

set_option maxHeartbeats 0 in
theorem ntru_hybrid_unbounded_cert :
    NTRU.certifyHybridUnbounded targetNTRU targetModel targetBits ({ratLiteral hSplitBits}) ({ratLiteral guessScale}) {useRingRot} {zStepUsed} {blockStep} {blockStep} {prec} ({ratLiteral ampScale}) = true := by
  decide +kernel

theorem ntru_hybrid_real_bound :
    let P := NTRU.NTRURealParams.ofNTRUParams targetNTRU {prec} ntru_pre_ok
    let rotDim := if targetNTRU.ntruType == .matrix then 1 else P.n
    (targetBits : ℝ) ≤ NTRU.ntruHybridPureGuessLog2CostReal P.n rotDim
      ({hybEntExpr}) (({ratLiteral guessScale} : ℚ) : ℝ) {useRingRot} (rotScaleReal (({ratLiteral ampScale} : ℚ) : ℝ)) ∧
    ∀ zeta beta eta d : ℕ,
      zeta < P.n → 2 ≤ beta → 2 ≤ eta →
      max (P.n - zeta) (max beta eta) ≤ d → d ≤ 2 * P.n - zeta →
      NTRU.ntruBddSucceedsReal d (P.n - zeta) P.q beta eta P.xi P.sigmaE →
      (targetBits : ℝ) ≤ NTRU.ntruHybridLog2CostReal targetModel beta d eta zeta rotDim
        ({hybEntExpr}) (({ratLiteral guessScale} : ℚ) : ℝ) {useRingRot} (({ratLiteral ampScale} : ℚ) : ℝ) :=
  NTRU.certifyHybridUnbounded_sound {hybEntProof} (by omega) ntru_pre_ok ntru_hybrid_unbounded_cert"
    else ""
  let babaiBlock :=
    if hasBabai then
      s!"

set_option maxHeartbeats 0 in
theorem ntru_babai_hybrid_unbounded_cert :
    NTRU.certifyBabaiHybridUnbounded targetNTRU targetModel targetBits ({ratLiteral hSplitBits}) ({ratLiteral guessScale}) {useRingRot} {babaiZStepUsed} {blockStep} {prec} ({ratLiteral ampScale}) = true := by
  decide +kernel

theorem ntru_babai_hybrid_real_bound :
    let P := NTRU.NTRURealParams.ofNTRUParams targetNTRU {prec} ntru_pre_ok
    let rotDim := if targetNTRU.ntruType == .matrix then 1 else P.n
    (targetBits : ℝ) ≤ NTRU.ntruHybridPureGuessLog2CostReal P.n rotDim
      ({hybEntExpr}) (({ratLiteral guessScale} : ℚ) : ℝ) {useRingRot} (rotScaleReal (({ratLiteral ampScale} : ℚ) : ℝ)) ∧
    ∀ zeta beta d : ℕ,
      zeta < P.n → 2 ≤ beta →
      max (P.n - zeta) beta ≤ d → d ≤ 2 * P.n - zeta →
      (targetBits : ℝ) ≤ NTRU.ntruBabaiHybridLog2CostReal targetModel beta d zeta P.n rotDim P.q
        P.xi P.sigmaE ({hybEntExpr}) (({ratLiteral guessScale} : ℚ) : ℝ) (({ratLiteral ampScale} : ℚ) : ℝ) {useRingRot} :=
  NTRU.certifyBabaiHybridUnbounded_sound {hybEntProof} (by omega) ntru_pre_ok ntru_babai_hybrid_unbounded_cert"
    else ""
  let hybridAxiom :=
    (if hasMinEnt then "#print axioms ntru_hSplitBits_le_minEntropyReal\n" else "") ++
    (if hasHybrid then "#print axioms ntru_hybrid_real_bound\n" else "") ++
    (if hasBabai then "#print axioms ntru_babai_hybrid_real_bound\n" else "")
  let hasMITM : Bool :=
    includeMITM && NTRU.certifyMITMAndSupportUnbounded params targetBits qEff prec
  let mitmBlock :=
    if hasMITM then
      s!"

set_option maxHeartbeats 0 in
theorem ntru_mitm_support_cert :
    NTRU.certifyMITMAndSupportUnbounded targetNTRU targetBits {qEff} {prec} = true := by
  decide +kernel

theorem ntru_mitm_support_real_bound :
    let p := ((targetNTRU.normalize {prec}).toLWEParams).normalize {prec}
    let rotPenalty := NTRU.ntruRotPenaltyReal targetNTRU.ntruType p.n {qEff}
    (targetBits : ℝ) ≤ Real.log (exactSupportCardReal p.xs p.n) / Real.log 2 - rotPenalty ∧
    (targetBits : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (exactSupportCardReal p.xs p.n) / Real.log 2) - rotPenalty ∧
    (∀ posCnt negCnt : ℕ, p.xs = .sparseTernary posCnt negCnt →
      posCnt + negCnt ≤ p.n ∧
        ∀ eps : ℕ,
          2 * eps ≤ p.n - (posCnt + negCnt) →
          (posCnt - posCnt / 2) + eps + (negCnt - negCnt / 2) + eps ≤ p.n →
          (targetBits : ℝ) ≤
            (if {qEff} then (1 / 2 : ℝ) else 1) *
              log2AddReal ((1 / 2 : ℝ) * may21Rep0Log2L1Real p.n posCnt negCnt eps)
                (may21Rep0Log2L1Real p.n posCnt negCnt eps -
                  may21Rep0Log2RReal p.n posCnt negCnt eps) - rotPenalty) :=
  NTRU.certifyMITMAndSupportUnbounded_sound ntru_mitm_support_cert"
    else ""
  let mitmAxiom := if hasMITM then "#print axioms ntru_mitm_support_real_bound\n" else ""
  let modeDesc :=
    if provable then "GH-Free & GSA-Free Blichfeldt–Stirling / Mordell Provable Profile"
    else if qEff then "Homogeneous GSA Quantum"
    else "Homogeneous GSA"
  let attackList :=
    (if provable then "Provable uSVP (GSA-free)" else "uSVP") ++
    (if hasBDD then " + BDD" else "") ++
    (if hasDSD then s!" + DSD ({params.ntruType.name})" else "") ++
    (if hasHybrid then
      (if qEff then " + Quantum Hybrid" else if mitmHybrid then " + MITM Hybrid" else " + Hybrid")
     else "") ++
    (if hasBabai then
      (if qEff then " + Quantum Babai (η=1)" else if mitmHybrid then " + MITM Babai (η=1)" else " + Babai (η=1)")
     else "") ++
    (if hasMITM then (if qEff then " + Quantum MITM/Support" else " + MITM/Support") else "")
  s!"/-
  Auto-generated FormalLWEestimator GLOBALLY UNBOUNDED NTRU Security Certificate (All 31/31 Models)
  Instance : {name} (n={params.n}, q={params.q}, type={params.ntruType.name})
  Model    : {model.name} ({modeDesc}, UNBOUNDED ∀ β ≥ 2)
  Attacks  : {attackList}
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.NTRUTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalNTRUUnboundedCertificate

set_option maxRecDepth 200000

def targetNTRU : NTRU.NTRUParams :=
  {ntruParamsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

theorem ntru_pre_ok :
    NTRU.precomputeGuard targetNTRU {prec} = true := by
  decide +kernel

{usvpBlock}{bddBlock}{dsdBlock}{hybEntBlock}{hybridBlock}{babaiBlock}{mitmBlock}

{usvpAxioms}{bddAxiom}{dsdAxiom}{hybridAxiom}{mitmAxiom}
end FormalNTRUUnboundedCertificate
"

/-- Emit a standalone **GLOBALLY UNBOUNDED (`∀ β ≥ 2`, All 31 Models)** Lean 4 kernel certificate
for **SIS** covering:
- Euclidean (`ℓ₂`) standard (`params.lengthBound ≤ params.q`):
  - `provable = true`: Blichfeldt–Stirling / Mordell GH-free & GSA-free
    (`SIS.certifyEuclideanProvableUnbounded_sound`),
  - `provable = false, unboundedM = true`: sample-unbounded `∀ d ≥ max(n+1, β)`
    (`SIS.certifyEuclideanUnboundedM_sound`),
  - `provable = false, unboundedM = false`: finite-`m` `d ∈ [max(n+1, β), effectiveM]`
    (`SIS.certifyEuclideanUnbounded_sound`);
- Large-Norm Euclidean (`ℓ₂`, `params.lengthBound > params.q`): exact finite-cube Chernoff over
  `Fin nQ → ZMod q` (`SIS.certifyLargeNormUnbounded_sound`);
- Infinity (`ℓ_∞`):
  - `provable = true`: GH-free & GSA-free Blichfeldt–Stirling / Mordell (`SIS.certifyInfinityProvableUnbounded_sound`),
  - `useLGSA = true`: Dilithium `q`-ary L-shape plateau (`SIS.certifyInfinityLGSAUnbounded_sound`),
  - default: GSA (`SIS.certifyInfinityUnbounded_sound`),
  - plus optional Wagner-`SIS_∞` (`SIS.certifyWagnerSISUnbounded_sound`, classical or quantum) and
    optional Ramakrishna Split-Sieve (`SIS.certifySplitSieveUnbounded_sound`, `ePrint 2026/3399`). -/
def emitSISUnboundedCertificate (params : SIS.SISParams) (model : RedCostModel)
    (targetBits : Rat) (provable : Bool := false) (unboundedM : Bool := false)
    (targetProb : Rat := 99 / 100) (blockStep : Nat := 16) (prec : Nat := 16)
    (useLGSA : Bool := false) (includeWagner : Bool := false)
    (includeSplitSieve : Bool := false) (quantumCert : Bool := false)
    (splitUseD4f : Bool := true) : String :=
  let name := if params.tag.isEmpty then "CustomSIS" else params.tag
  let normStr := match params.norm with | .l2 => "ℓ₂" | .linf => "ℓ_∞"
  let qEff : Bool := quantumCert || model.isQuantum
  let (regimeDesc, body, axiomPrint) :=
    match params.norm with
    | .l2 =>
      if params.lengthBound > (params.q : Rat) then
        ("Large-Norm Euclidean SIS (CRYPTO 2023 exact finite-cube Chernoff over Fin nQ → ZMod q)",
         s!"local instance : NeZero targetSIS.q := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
theorem sis_large_norm_unbounded_cert :
    SIS.certifyLargeNormUnbounded targetSIS targetModel targetBits ({ratLiteral targetProb}) {blockStep} {prec} = true := by
  decide +kernel

theorem sis_large_norm_real_bound :
    ∀ beta nQ : ℕ, 2 ≤ beta → beta ≤ targetSIS.effectiveM →
      SIS.sisLargeNormMinNQReal targetSIS.n targetSIS.q beta ≤ nQ →
      (targetBits : ℝ) ≤
        SIS.log2LargeNormCostReal targetModel targetSIS.q targetSIS.effectiveM
          (targetSIS.lengthBound : ℝ) (({ratLiteral targetProb} : ℚ) : ℝ) beta nQ :=
  SIS.certifyLargeNormUnbounded_sound sis_large_norm_unbounded_cert

theorem sis_large_norm_zgsa_real_bound :
    ∀ beta : ℕ, 2 ≤ beta → beta ≤ targetSIS.effectiveM →
      (targetBits : ℝ) ≤
        SIS.log2LargeNormCostReal targetModel targetSIS.q targetSIS.effectiveM
          (targetSIS.lengthBound : ℝ) (({ratLiteral targetProb} : ℚ) : ℝ) beta
          (SIS.zgsaNQReal targetSIS.n targetSIS.q beta) :=
  SIS.certifyLargeNormUnbounded_zgsa_sound sis_large_norm_unbounded_cert",
         "#print axioms sis_large_norm_real_bound\n#print axioms sis_large_norm_zgsa_real_bound\n")
      else if provable then
        (s!"Provable GH-Free & GSA-Free Blichfeldt–Stirling / Mordell Euclidean SIS ({if unboundedM then "∀ d" else "d ≤ m"})",
         s!"set_option maxHeartbeats 0 in
theorem sis_euclid_provable_cert :
    SIS.certifyEuclideanProvableUnbounded targetSIS targetModel targetBits {unboundedM} {blockStep} {prec} = true := by
  decide +kernel

theorem sis_euclid_provable_real_bound :
    ∀ beta d : ℕ, (hb2 : 2 ≤ beta) → (hdBase : max (targetSIS.n + 1) beta ≤ d) →
      ({unboundedM} = false → d ≤ targetSIS.effectiveM) →
      (SIS.sisEuclideanSucceedsLiNguyenReal targetSIS.n targetSIS.q (targetSIS.lengthBound : ℝ) beta d →
        (targetBits : ℝ) ≤ log2CostReal targetModel beta d) ∧
      ((∀ ℓ : Fin d → ℝ,
          PrimalUSVP.IsBKZMordellProfile d beta ((targetSIS.n : ℝ) * Real.log (targetSIS.q : ℝ)) ℓ →
          ℓ ⟨0, by have := le_max_right (targetSIS.n + 1) beta; omega⟩ ≤ Real.log (targetSIS.lengthBound : ℝ)) →
        (targetBits : ℝ) ≤ log2CostReal targetModel beta d) :=
  SIS.certifyEuclideanProvableUnbounded_sound sis_euclid_provable_cert",
         "#print axioms sis_euclid_provable_real_bound\n")
      else if unboundedM then
        ("Sample-Unbounded Euclidean SIS (∀ β ≥ 2, ∀ d ≥ max(n+1, β))",
         s!"set_option maxHeartbeats 0 in
theorem sis_euclid_unbounded_cert :
    SIS.certifyEuclideanUnbounded targetSIS targetModel targetBits true {blockStep} {prec} = true := by
  decide +kernel

theorem sis_euclid_real_bound :
    ∀ beta d : ℕ, 2 ≤ beta → max (targetSIS.n + 1) beta ≤ d →
      SIS.sisEuclideanSucceedsReal targetSIS.n targetSIS.q (targetSIS.lengthBound : ℝ) beta d →
      (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  SIS.certifyEuclideanUnboundedM_sound sis_euclid_unbounded_cert",
         "#print axioms sis_euclid_real_bound\n")
      else
        ("Euclidean SIS (∀ β ≥ 2, ∀ d ∈ [max(n+1, β), m])",
         s!"set_option maxHeartbeats 0 in
theorem sis_euclid_unbounded_cert :
    SIS.certifyEuclideanUnbounded targetSIS targetModel targetBits false {blockStep} {prec} = true := by
  decide +kernel

theorem sis_euclid_real_bound :
    ∀ beta d : ℕ, 2 ≤ beta → max (targetSIS.n + 1) beta ≤ d → d ≤ targetSIS.effectiveM →
      SIS.sisEuclideanSucceedsReal targetSIS.n targetSIS.q (targetSIS.lengthBound : ℝ) beta d →
      (targetBits : ℝ) ≤ log2CostReal targetModel beta d :=
  SIS.certifyEuclideanUnbounded_sound sis_euclid_unbounded_cert",
         "#print axioms sis_euclid_real_bound\n")
    | .linf =>
      let (baseDesc, baseBody, baseAx) :=
        if provable then
          ("Blichfeldt–Stirling / Mordell BKZ Profile + Gaussian-Coordinate ℓ_∞ SIS (∀ β ≥ 2, ∀ ζ < m - n)",
           s!"set_option maxHeartbeats 0 in
theorem sis_inf_provable_cert :
    SIS.certifyInfinityProvableUnbounded targetSIS targetModel targetBits ({ratLiteral targetProb}) {blockStep} {prec} = true := by
  decide +kernel

theorem sis_inf_provable_real_bound :
    ∀ beta zeta : ℕ, (hb2 : 2 ≤ beta) → zeta < targetSIS.effectiveM - targetSIS.n →
      (hdBase : max (targetSIS.n + 1) beta ≤ targetSIS.effectiveM - zeta) →
      (targetBits : ℝ) ≤
        SIS.log2InfProvableCostReal targetModel targetSIS.n targetSIS.q (targetSIS.lengthBound : ℝ)
          (({ratLiteral targetProb} : ℚ) : ℝ) beta (targetSIS.effectiveM - zeta) ∧
      (∀ C : ℝ,
        (∀ ℓ : Fin (targetSIS.effectiveM - zeta) → ℝ,
          PrimalUSVP.IsBKZMordellProfile (targetSIS.effectiveM - zeta) beta
            ((targetSIS.n : ℝ) * Real.log (targetSIS.q : ℝ)) ℓ →
          SIS.log2InfProfileCostReal targetModel (targetSIS.lengthBound : ℝ) (({ratLiteral targetProb} : ℚ) : ℝ) beta
            (targetSIS.effectiveM - zeta)
            (ℓ ⟨0, by have := le_max_right (targetSIS.n + 1) beta; omega⟩) ≤ C) →
        (targetBits : ℝ) ≤ C) :=
  SIS.certifyInfinityProvableUnbounded_sound sis_inf_provable_cert",
           "#print axioms sis_inf_provable_real_bound\n")
        else if useLGSA then
          ("Infinity (ℓ_∞) SIS under LGSA (∀ β ≥ 2, ∀ ζ < m - n, Dilithium q-ary plateau)",
           s!"set_option maxHeartbeats 0 in
theorem sis_inf_lgsa_unbounded_cert :
    SIS.certifyInfinityLGSAUnbounded targetSIS targetModel targetBits ({ratLiteral targetProb}) {blockStep} {prec} = true := by
  decide +kernel

theorem sis_inf_lgsa_real_bound :
    ∀ beta zeta : ℕ, 2 ≤ beta → zeta < targetSIS.effectiveM - targetSIS.n →
      max (targetSIS.n + 1) beta ≤ targetSIS.effectiveM - zeta →
      (targetBits : ℝ) ≤
        SIS.log2InfLGSACostReal targetModel targetSIS.n targetSIS.q (targetSIS.lengthBound : ℝ)
          (({ratLiteral targetProb} : ℚ) : ℝ) beta (targetSIS.effectiveM - zeta) :=
  SIS.certifyInfinityLGSAUnbounded_sound sis_inf_lgsa_unbounded_cert",
           "#print axioms sis_inf_lgsa_real_bound\n")
        else
          ("Infinity (ℓ_∞) SIS (∀ β ≥ 2, ∀ ζ < m - n under GSA)",
           s!"set_option maxHeartbeats 0 in
theorem sis_inf_unbounded_cert :
    SIS.certifyInfinityUnbounded targetSIS targetModel targetBits ({ratLiteral targetProb}) {blockStep} {prec} = true := by
  decide +kernel

theorem sis_inf_real_bound :
    ∀ beta zeta : ℕ, 2 ≤ beta → zeta < targetSIS.effectiveM - targetSIS.n →
      max (targetSIS.n + 1) beta ≤ targetSIS.effectiveM - zeta →
      (targetBits : ℝ) ≤
        SIS.log2InfCostReal targetModel targetSIS.n targetSIS.q (targetSIS.lengthBound : ℝ)
          (({ratLiteral targetProb} : ℚ) : ℝ) beta (targetSIS.effectiveM - zeta) :=
  SIS.certifyInfinityUnbounded_sound sis_inf_unbounded_cert",
           "#print axioms sis_inf_real_bound\n")
      let wagnerBody :=
        if includeWagner then
          s!"

set_option maxHeartbeats 0 in
theorem sis_wagner_unbounded_cert :
    SIS.certifyWagnerSISUnbounded targetSIS targetBits {qEff} {prec} = true := by
  decide +kernel

theorem sis_wagner_real_bound :
    ∀ r : ℕ, 1 ≤ r →
      (targetBits : ℝ) ≤
        SIS.wagnerSISLog2CostReal targetSIS.n targetSIS.q (targetSIS.lengthBound : ℝ) r {qEff} :=
  SIS.certifyWagnerSISUnbounded_sound sis_wagner_unbounded_cert"
        else ""
      let wagnerAx := if includeWagner then "#print axioms sis_wagner_real_bound\n" else ""
      let splitBody :=
        if includeSplitSieve then
          s!"

set_option maxHeartbeats 0 in
theorem sis_split_sieve_unbounded_cert :
    SIS.certifySplitSieveUnbounded targetSIS targetModel targetBits {splitUseD4f} {blockStep} {prec} {qEff} = true := by
  decide +kernel

theorem sis_split_sieve_real_bound :
    ∀ beta k1 t : ℕ, 2 ≤ beta →
      SIS.zshapeKqReal targetSIS.n targetSIS.q beta targetSIS.effectiveM ≤ k1 →
      k1 < targetSIS.n →
      1 ≤ t → t ≤ 4 →
      (targetBits : ℝ) ≤
        SIS.splitSieveLog2CostReal targetModel targetSIS.n targetSIS.q targetSIS.effectiveM
          (targetSIS.lengthBound : ℝ) {splitUseD4f} beta k1 t {qEff} :=
  SIS.certifySplitSieveUnbounded_sound sis_split_sieve_unbounded_cert"
        else ""
      let splitAx := if includeSplitSieve then "#print axioms sis_split_sieve_real_bound\n" else ""
      let fullDesc :=
        baseDesc ++
        (if includeWagner then (if qEff then " + Quantum Wagner-SIS_∞" else " + Wagner-SIS_∞") else "") ++
        (if includeSplitSieve then
          (if qEff then s!" + Quantum Split-Sieve (d4f={splitUseD4f})" else s!" + Split-Sieve (d4f={splitUseD4f})")
         else "")
      (fullDesc, baseBody ++ wagnerBody ++ splitBody, baseAx ++ wagnerAx ++ splitAx)
  s!"/-
  Auto-generated FormalLWEestimator GLOBALLY UNBOUNDED SIS Security Certificate (All 31/31 Models)
  Instance : {name} (n={params.n}, q={params.q}, m={params.effectiveM}, bound={Interval.formatRat params.lengthBound 2}, norm={normStr})
  Model    : {model.name} ({regimeDesc})
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.SISTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalSISUnboundedCertificate

set_option maxRecDepth 200000

def targetSIS : SIS.SISParams :=
  {sisParamsLiteral params}

def targetModel : RedCostModel := {modelLiteral model}

def targetBits : Rat := {ratLiteral targetBits}

{body}

{axiomPrint}
end FormalSISUnboundedCertificate
"

/-! ### LPN, Hybrid LWE+LPN & CheapSampler Standalone Kernel Certificates (Wave 30) -/

def lpnModulusLiteral : LPN.LPNModulus → String
  | .f2 => ".f2"
  | .primeField p => s!".primeField {p}"
  | .pow2Ring bits => s!".pow2Ring {bits}"
  | .generalMod q => s!".generalMod {q}"

def lpnNoiseLiteral : LPN.LPNNoiseModel → String
  | .bernoulli tau => s!".bernoulli {ratLiteral tau}"
  | .exactWeight t => s!".exactWeight {t}"
  | .regularWeight t => s!".regularWeight {t}"

def lpnFormLiteral : LPN.LPNForm → String
  | .primal => ".primal"
  | .dual => ".dual"

def lpnParamsLiteral (p : LPN.LPNParams) : String :=
  "{" ++ s!" n := {p.n}, m := {p.m}, modulus := {lpnModulusLiteral p.modulus}, noise := {lpnNoiseLiteral p.noise}, form := {lpnFormLiteral p.form}, tag := \"{p.tag}\" " ++ "}"

/-- Emit a standalone **GLOBALLY UNBOUNDED** Lean 4 kernel certificate for **LPN & Syndrome
Decoding** (`decide +kernel`), combining up to 5 kernel-verified unbounded lower-bound certifiers
from `FormalProof4FHE.LWE.Estimator.LPNTheory`:
- Information-theoretic / Gilbert–Varshamov entropy floor (`certifyInfoTheoreticLowerBound_sound`),
- Unbounded Prange / Regular-Prange across `∀ N'` (`certifyPrangeUnbounded_sound`),
- Unbounded Generalized ISD across `∀ p, ∀ ℓ` (`certifyISDUnbounded_sound`),
- Unbounded LPN-BKW across `∀ a ≥ 1, ∀ b ≥ 1` with `n ≤ (a + 1) * b` (`certifyLPNBKWUnbounded_sound`),
- Unbounded Statistical Decoding 2.0 across `∀ u ≤ n, ∀ w ≥ 1` (`certifySD2Unbounded_sound`).
Automatically adapts `sd2Prec` (`max prec 40` when `params.m ≥ 100000`) for tiny noise rates. -/
def emitLPNUnboundedCertificate (params : LPN.LPNParams) (targetBits : Rat)
    (quantum : Bool := false)
    (includeInfo : Bool := true) (includePrange : Bool := true)
    (includeISD : Bool := true) (includeBKW : Bool := true)
    (includeSD2 : Bool := true) (prec : Nat := 16)
    (includeCoveringBKW : Bool := false) (includeISDRepSafe : Bool := false)
    (ellMax : Nat := 64)
    (tailBitsOpt : Option Rat := none)
    (weightFloorOpt : Option Nat := none) : String :=
  let name := if params.tag.isEmpty then "CustomLPN" else params.tag
  let sd2Prec : Nat := max prec (if params.m ≥ 100000 then 40 else prec)
  let okInfo := includeInfo && LPN.certifyInfoTheoreticLowerBound params targetBits quantum prec
  let okPrange := includePrange && LPN.certifyPrangeUnbounded params targetBits quantum prec
  let okISD := includeISD && LPN.certifyISDUnbounded params targetBits quantum prec
  let okRepSafe := includeISDRepSafe && LPN.certifyISDRepSafeUnbounded params targetBits ellMax quantum prec
  let okBKW := includeBKW && LPN.certifyLPNBKWUnbounded params targetBits quantum prec
  let okCovBKW := includeCoveringBKW && LPN.certifyLPNCoveringBKWUnbounded params targetBits quantum prec
  let okSD2 := includeSD2 && LPN.certifySD2Unbounded params targetBits quantum sd2Prec
  let rwConfig : Option (Nat × Rat) :=
    match tailBitsOpt with
    | none => none
    | some tailBits =>
      let t0Opt := match weightFloorOpt with
        | some t0 => some t0
        | none => LPN.findCertifiedWeightFloorForParams params tailBits prec
      match t0Opt with
      | some t0 =>
        if LPN.certifyRandomWeightLPN params t0 targetBits tailBits quantum includeISD includeISDRepSafe ellMax prec then
          some (t0, tailBits)
        else none
      | none => none
  let infoBlock :=
    if okInfo then
      s!"
set_option maxHeartbeats 0 in
theorem lpn_info_cert :
    LPN.certifyInfoTheoreticLowerBound targetLPN targetBits {quantum} {prec} = true := by
  decide +kernel

theorem lpn_info_real_bound :
    (targetBits : ℝ) ≤ LPN.infoTheoreticEntropyReal targetLPN {quantum} :=
  LPN.certifyInfoTheoreticLowerBound_sound lpn_info_cert
"
    else ""
  let prangeBlock :=
    if okPrange then
      s!"
set_option maxHeartbeats 0 in
theorem lpn_prange_unbounded_cert :
    LPN.certifyPrangeUnbounded targetLPN targetBits {quantum} {prec} = true := by
  decide +kernel

theorem lpn_prange_real_bound :
    let pEff := targetLPN.effectiveCertParams
    let kEff := pEff.regularElimDim
    ∀ N' : ℕ,
      (if pEff.m = 0 then kEff < N'
       else if pEff.isRegular then kEff < N' ∧ N' ≤ pEff.m
       else kEff + pEff.expectedWeight ≤ N' ∧ N' ≤ pEff.m) →
      (targetBits : ℝ) ≤ LPN.prangeLog2CostReal targetLPN N' {quantum} :=
  LPN.certifyPrangeUnbounded_sound lpn_prange_unbounded_cert
"
    else ""
  let isdBlock :=
    if okISD then
      s!"
set_option maxHeartbeats 0 in
theorem lpn_isd_unbounded_cert :
    LPN.certifyISDUnbounded targetLPN targetBits {quantum} {prec} = true := by
  decide +kernel

theorem lpn_isd_real_bound :
    let pEff := targetLPN.effectiveCertParams
    let kEff := pEff.regularElimDim
    ∀ pw ell : ℕ,
      (if pEff.m = 0 then pw ≤ kEff
       else pw ≤ pEff.expectedWeight ∧ pw ≤ kEff + ell ∧
         ell + (pEff.expectedWeight - pw) ≤ pEff.m - kEff) →
      (targetBits : ℝ) ≤ LPN.isdLog2CostReal targetLPN pw ell {quantum} :=
  LPN.certifyISDUnbounded_sound lpn_isd_unbounded_cert
"
    else ""
  let repSafeBlock :=
    if okRepSafe then
      s!"
set_option maxHeartbeats 0 in
theorem lpn_isd_repsafe_unbounded_cert :
    LPN.certifyISDRepSafeUnbounded targetLPN targetBits {ellMax} {quantum} {prec} = true := by
  decide +kernel

theorem lpn_isd_repsafe_real_bound :
    let pEff := targetLPN.effectiveCertParams
    let kEff := pEff.regularElimDim
    ∀ pw ell : ℕ,
      (if pEff.m = 0 then pw ≤ kEff
       else pw ≤ pEff.expectedWeight ∧ pw ≤ kEff + ell ∧
         ell ≤ {ellMax} ∧ ell + (pEff.expectedWeight - pw) ≤ pEff.m - kEff) →
      (targetBits : ℝ) ≤ LPN.isdRepSafeLog2CostReal targetLPN pw ell {quantum} :=
  LPN.certifyISDRepSafeUnbounded_sound lpn_isd_repsafe_unbounded_cert
"
    else ""
  let bkwBlock :=
    if okBKW then
      s!"
set_option maxHeartbeats 0 in
theorem lpn_bkw_unbounded_cert :
    LPN.certifyLPNBKWUnbounded targetLPN targetBits {quantum} {prec} = true := by
  decide +kernel

theorem lpn_bkw_real_bound :
    ∀ a b : ℕ, 1 ≤ b → targetLPN.effectiveCertParams.regularElimDim ≤ (a + 1) * b →
      (targetBits : ℝ) ≤ LPN.bkwLog2CostReal targetLPN a b {quantum} :=
  LPN.certifyLPNBKWUnbounded_sound lpn_bkw_unbounded_cert
"
    else ""
  let covBkwBlock :=
    if okCovBKW then
      s!"
set_option maxHeartbeats 0 in
theorem lpn_covering_bkw_unbounded_cert :
    LPN.certifyLPNCoveringBKWUnbounded targetLPN targetBits {quantum} {prec} = true := by
  decide +kernel

theorem lpn_covering_bkw_real_bound :
    ∀ (a b : ℕ) (ρ : ℝ), 0 ≤ ρ →
      (targetBits : ℝ) ≤ LPN.bkwCoveringLog2CostReal targetLPN a b ρ {quantum} :=
  LPN.certifyLPNCoveringBKWUnbounded_sound lpn_covering_bkw_unbounded_cert
"
    else ""
  let sd2Block :=
    if okSD2 then
      s!"
set_option maxHeartbeats 0 in
theorem lpn_sd2_unbounded_cert :
    LPN.certifySD2Unbounded targetLPN targetBits {quantum} {sd2Prec} = true := by
  decide +kernel

theorem lpn_sd2_real_bound :
    ∀ u w : ℕ, u ≤ targetLPN.effectiveCertParams.regularElimDim → 1 ≤ w →
      (targetLPN.effectiveCertParams.m = 0 ∨ w ≤ targetLPN.effectiveCertParams.m - u) →
      (targetBits : ℝ) ≤ LPN.sd2Log2CostReal targetLPN u w {quantum} :=
  LPN.certifySD2Unbounded_sound lpn_sd2_unbounded_cert
"
    else ""
  let rwBlock :=
    match rwConfig with
    | some (t0, tailBits) =>
      s!"
set_option maxHeartbeats 0 in
theorem lpn_random_weight_cert :
    LPN.certifyRandomWeightLPN targetLPN {t0} targetBits ({ratLiteral tailBits}) {quantum} {includeISD} {includeISDRepSafe} {ellMax} {prec} = true := by
  decide +kernel

theorem lpn_random_weight_real_bound :
    ∃ (bigN : ℕ) (tau : ℚ),
      LPN.randomWeightBinomParams targetLPN = some (bigN, tau) ∧
      LPN.binomLowerTailProbReal bigN (tau : ℝ) {t0} ≤ (2 : ℝ) ^ (-(({ratLiteral tailBits} : ℚ) : ℝ)) ∧
      let pCond : LPN.LPNParams := \{ targetLPN.effectiveCertParams with noise := .exactWeight {t0} }
      let pEff := pCond.effectiveCertParams
      let kEff := pEff.regularElimDim
      (∀ N' : ℕ,
        (if pEff.m = 0 then kEff < N'
         else if pEff.isRegular then kEff < N' ∧ N' ≤ pEff.m
         else kEff + pEff.expectedWeight ≤ N' ∧ N' ≤ pEff.m) →
        (targetBits : ℝ) ≤ LPN.prangeLog2CostReal pCond N' {quantum}) ∧
      ({includeISD} = true →
        ∀ pw ell : ℕ,
          (if pEff.m = 0 then pw ≤ kEff
           else pw ≤ pEff.expectedWeight ∧ pw ≤ kEff + ell ∧
             ell + (pEff.expectedWeight - pw) ≤ pEff.m - kEff) →
          (targetBits : ℝ) ≤ LPN.isdLog2CostReal pCond pw ell {quantum}) ∧
      ({includeISDRepSafe} = true →
        ∀ pw ell : ℕ,
          (if pEff.m = 0 then pw ≤ kEff
           else pw ≤ pEff.expectedWeight ∧ pw ≤ kEff + ell ∧
             ell ≤ {ellMax} ∧ ell + (pEff.expectedWeight - pw) ≤ pEff.m - kEff) →
          (targetBits : ℝ) ≤ LPN.isdRepSafeLog2CostReal pCond pw ell {quantum}) :=
  LPN.certifyRandomWeightLPN_sound lpn_random_weight_cert
"
    | none => ""
  let axiomsStr :=
    (if okInfo then "#print axioms lpn_info_real_bound\n" else "") ++
    (if okPrange then "#print axioms lpn_prange_real_bound\n" else "") ++
    (if okISD then "#print axioms lpn_isd_real_bound\n" else "") ++
    (if okRepSafe then "#print axioms lpn_isd_repsafe_real_bound\n" else "") ++
    (if okBKW then "#print axioms lpn_bkw_real_bound\n" else "") ++
    (if okCovBKW then "#print axioms lpn_covering_bkw_real_bound\n" else "") ++
    (if okSD2 then "#print axioms lpn_sd2_real_bound\n" else "") ++
    (if rwConfig.isSome then "#print axioms lpn_random_weight_real_bound\n" else "")
  let attackTags : List String :=
    (if okInfo then ["Info-Theoretic"] else []) ++
    (if okPrange then ["Prange (∀ N')"] else []) ++
    (if okISD then ["Generalized ISD (∀ p, ℓ)"] else []) ++
    (if okRepSafe then [s!"Rep-Safe ISD (∀ p, ℓ ≤ {ellMax})"] else []) ++
    (if okBKW then ["LPN-BKW (∀ a ≥ 0, b ≥ 1)"] else []) ++
    (if okCovBKW then ["Covering-Code BKW (∀ a, b, ρ ≥ 0)"] else []) ++
    (if okSD2 then ["SD 2.0 (∀ u, w)"] else []) ++
    (match rwConfig with
     | some (t0, tb) => [s!"Random-Weight Tail (t₀={t0}, ≤2^-{Interval.formatRat tb 1})"]
     | none => [])
  let attacksDesc := if attackTags.isEmpty then "none" else String.intercalate " + " attackTags
  let mDesc := if params.m == 0 then "∞" else toString params.m
  s!"/-
  Auto-generated FormalLWEestimator GLOBALLY UNBOUNDED LPN / Syndrome Decoding Security Certificate
  Instance : {name} (n={params.n}, m={mDesc}, mod={params.modulus.name}, noise={params.noise.name}, form={params.form.name})
  Mode     : {if quantum then "Quantum (Grover/QAE)" else "Classical"}
  Attacks  : {attacksDesc}
  Target   : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.LPNTheory

open FormalProof4FHE.LWE.Estimator

namespace FormalLPNUnboundedCertificate

set_option maxRecDepth 200000

def targetLPN : LPN.LPNParams :=
  {lpnParamsLiteral params}

def targetBits : Rat := {ratLiteral targetBits}
{infoBlock}{prangeBlock}{isdBlock}{repSafeBlock}{bkwBlock}{covBkwBlock}{sd2Block}{rwBlock}
{axiomsStr}
end FormalLPNUnboundedCertificate
"

/-- Emit a standalone **Dual-Assumption Hybrid LWE+LPN (`000063` Thm 6.1 & `LWYY24` Thm 5)**
Lean 4 kernel certificate proving BOTH:
1. The concrete finite-PMF dual-assumption hybrid reduction over `ZMod (w * 2^kBits)`
   (`hybrid_lwe_lpn_from_lwe_pmf` with exact bound `ε_LWE` AND `hybrid_lwe_lpn_from_lpn_pmf`
   with bound `kBits · ε_LPN`), AND
2. The `decide +kernel`-verified concrete security lower bound
   `targetBits ≤ max(lweBits, lpnBits - log₂ kBits)` (`certifyHybridLWELPNSecurity_sound`),
plus optional kernel-verified source LWE (`PrimalUSVPTheory`) and source LPN (`LPNTheory`)
unbounded lower bounds when `includeSourceLWE` / `includeSourceLPN` are enabled! -/
def emitHybridLWELPNCertificate (lweParams : LWEParams) (lpnParams : LPN.LPNParams)
    (lweModel : RedCostModel) (lweBits lpnBits targetBits : Rat) (kBits : Nat)
    (quantum : Bool := false) (prec : Nat := 16)
    (includeSourceLWE : Bool := false) (includeSourceLPN : Bool := false)
    (hedged : Bool := true) : String :=
  let isHedged := hedged && LPNReductions.certifyHybridLWELPNHedged lweBits lpnBits targetBits kBits prec
  let fromLWEOnly := !isHedged && LPNReductions.certifyHybridFromLWE lweBits targetBits
  let fromLPNOnly := !isHedged && !fromLWEOnly && LPNReductions.certifyHybridFromLPN lpnBits targetBits kBits prec
  let hasSrcLWE := includeSourceLWE && lweBits > 0 &&
    (PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded lweParams lweModel lweBits true 16 prec ||
     PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded lweParams lweModel lweBits false 16 prec)
  let srcLWEUnbD := hasSrcLWE &&
    PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded lweParams lweModel lweBits true 16 prec
  let hasSrcLPNInfo := includeSourceLPN && lpnBits > 0 &&
    LPN.certifyInfoTheoreticLowerBound lpnParams lpnBits quantum prec
  let hasSrcLPNPrange := includeSourceLPN && lpnBits > 0 &&
    LPN.certifyPrangeUnbounded lpnParams lpnBits quantum prec
  let hasSrcLPNBKW := includeSourceLPN && lpnBits > 0 &&
    LPN.certifyLPNBKWUnbounded lpnParams lpnBits quantum prec
  let hasSrcLPN := hasSrcLPNInfo || hasSrcLPNPrange || hasSrcLPNBKW
  let extraImports :=
    (if hasSrcLWE then "import FormalProof4FHE.LWE.Estimator.PrimalUSVPTheory\n" else "") ++
    (if hasSrcLPN then "import FormalProof4FHE.LWE.Estimator.LPNTheory\n" else "")
  let srcLWEBlock :=
    if hasSrcLWE then
      if srcLWEUnbD then
        s!"
def sourceLWE : LWEParams :=
  {paramsLiteral lweParams}

def sourceLWEModel : RedCostModel := {modelLiteral lweModel}

theorem source_lwe_pre_ok :
    PrimalUSVP.precomputeGuard \{ sourceLWE with m := none } {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem source_lwe_usvp_cert :
    PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded sourceLWE sourceLWEModel lweBits true 16 {prec} = true := by
  decide +kernel

theorem source_lwe_usvp_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams \{ sourceLWE with m := none } {prec} source_lwe_pre_ok
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d → P.succeeds beta d →
      (lweBits : ℝ) ≤ log2CostReal sourceLWEModel beta d :=
  PrimalUSVP.certifyLowerBoundAllModelsUnboundedD_sound
    (by omega) source_lwe_pre_ok source_lwe_usvp_cert
"
      else
        s!"
def sourceLWE : LWEParams :=
  {paramsLiteral lweParams}

def sourceLWEModel : RedCostModel := {modelLiteral lweModel}

theorem source_lwe_pre_ok :
    PrimalUSVP.precomputeGuard sourceLWE {prec} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem source_lwe_usvp_cert :
    PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded sourceLWE sourceLWEModel lweBits false 16 {prec} = true := by
  decide +kernel

theorem source_lwe_usvp_real_bound :
    let P := PrimalUSVP.USVPRealParams.ofLWEParams sourceLWE {prec} source_lwe_pre_ok
    ∀ beta d : ℕ, 2 ≤ beta → PrimalUSVP.validDim P beta d → P.succeeds beta d →
      (lweBits : ℝ) ≤ log2CostReal sourceLWEModel beta d :=
  PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded_sound
    (by omega) source_lwe_pre_ok source_lwe_usvp_cert
"
    else ""
  let srcLPNBlock :=
    if hasSrcLPN then
      let hdr := s!"
def sourceLPN : LPN.LPNParams :=
  {lpnParamsLiteral lpnParams}
"
      let bInfo := if hasSrcLPNInfo then
        s!"
theorem source_lpn_info_cert :
    LPN.certifyInfoTheoreticLowerBound sourceLPN lpnBits {quantum} {prec} = true := by
  decide +kernel

theorem source_lpn_info_real_bound :
    (lpnBits : ℝ) ≤ LPN.infoTheoreticEntropyReal sourceLPN {quantum} :=
  LPN.certifyInfoTheoreticLowerBound_sound source_lpn_info_cert
"
      else ""
      let bPrange := if hasSrcLPNPrange then
        s!"
theorem source_lpn_prange_cert :
    LPN.certifyPrangeUnbounded sourceLPN lpnBits {quantum} {prec} = true := by
  decide +kernel

theorem source_lpn_prange_real_bound :
    let pEff := sourceLPN.effectiveCertParams
    let kEff := pEff.regularElimDim
    ∀ N' : ℕ,
      (if pEff.m = 0 then kEff < N'
       else if pEff.isRegular then kEff < N' ∧ N' ≤ pEff.m
       else kEff + pEff.expectedWeight ≤ N' ∧ N' ≤ pEff.m) →
      (lpnBits : ℝ) ≤ LPN.prangeLog2CostReal sourceLPN N' {quantum} :=
  LPN.certifyPrangeUnbounded_sound source_lpn_prange_cert
"
      else ""
      let bBKW := if hasSrcLPNBKW then
        s!"
theorem source_lpn_bkw_cert :
    LPN.certifyLPNBKWUnbounded sourceLPN lpnBits {quantum} {prec} = true := by
  decide +kernel

theorem source_lpn_bkw_real_bound :
    ∀ a b : ℕ, 1 ≤ b → sourceLPN.effectiveCertParams.regularElimDim ≤ (a + 1) * b →
      (lpnBits : ℝ) ≤ LPN.bkwLog2CostReal sourceLPN a b {quantum} :=
  LPN.certifyLPNBKWUnbounded_sound source_lpn_bkw_cert
"
      else ""
      hdr ++ bInfo ++ bPrange ++ bBKW
    else ""
  let (modeHdr, mainBody, mainAxioms) :=
    if isHedged then
      (s!"TRUE Disjunctive Hedged Security (hLWE ∨ hLPN, target ≤ min(lweBits, lpnBits - log₂ kBits))",
       s!"theorem hybrid_lwe_lpn_hedged_cert :
    certifyHybridLWELPNHedged lweBits lpnBits targetBits kBits {prec} = true := by
  decide +kernel

/-- Concrete real-valued **TRUE DISJUNCTIVE** hedged security bound (`hLWE ∨ hLPN`). -/
theorem hybrid_lwe_lpn_hedged_real_bound
    \{ε_LWE ε_LPN advHyb : ℝ}
    (hDisj : (advHyb ≤ ε_LWE ∧ ε_LWE ≤ (2 : ℝ) ^ (-(lweBits : ℝ))) ∨
             (advHyb ≤ (kBits : ℝ) * ε_LPN ∧ ε_LPN ≤ (2 : ℝ) ^ (-(lpnBits : ℝ)))) :
    advHyb ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
  certifyHybridLWELPNHedged_sound hybrid_lwe_lpn_hedged_cert hDisj

/-- End-to-end finite-PMF **TRUE DISJUNCTIVE** hedged Hybrid LWE+LPN security theorem over
`ZMod (w * 2^kBits)`: holds if EITHER LWE OR binary LPN meets its certified security bound! -/
theorem hybrid_lwe_lpn_hedged_pmf_security
    \{w n m : ℕ} [NeZero w] [NeZero (w * 2 ^ kBits)]
    (hw : 0 < w) (a : ℤ)
    (χ₂ : PMF (Fin m → ZMod 2))
    (D : Matrix (Fin m) (Fin n) (ZMod (w * 2 ^ kBits)) × (Fin m → ZMod (w * 2 ^ kBits)) → Bool)
    (hDisj :
      plainAdvRand (ZMod (w * 2 ^ kBits)) n m
        (prodVecPMF m (uniformIntervalPMF w (w * 2 ^ kBits) a))
        (hybridFromLWERed (sparseLayerErrPMF w kBits χ₂ kBits) D) ≤ (2 : ℝ) ^ (-(lweBits : ℝ)) ∨
      ∀ j : Fin kBits,
        plainAdvRand (ZMod 2) n m χ₂ (hybridFromLPNStepRed w kBits a χ₂ j D) ≤
          (2 : ℝ) ^ (-(lpnBits : ℝ))) :
    plainAdv (ZMod (w * 2 ^ kBits)) n m
      (addPMF (prodVecPMF m (uniformIntervalPMF w (w * 2 ^ kBits) a))
        (sparseLayerErrPMF w kBits χ₂ kBits)) D ≤
      (2 : ℝ) ^ (-(targetBits : ℝ)) :=
  LPNReductionsTheory.hybrid_lwe_lpn_hedged_pmf_security hw a χ₂ D hybrid_lwe_lpn_hedged_cert hDisj",
       "#print axioms hybrid_lwe_lpn_hedged_real_bound\n#print axioms hybrid_lwe_lpn_hedged_pmf_security\n")
    else if fromLWEOnly then
      ("Single-Branch LWE Security (0b loss from LWE; no LPN hypothesis required)",
       s!"theorem hybrid_lwe_lpn_from_lwe_cert :
    certifyHybridFromLWE lweBits targetBits = true := by
  decide +kernel

theorem hybrid_lwe_lpn_real_bound
    \{ε_LWE advHybrid : ℝ}
    (hLWE : ε_LWE ≤ (2 : ℝ) ^ (-(lweBits : ℝ)))
    (hRedLWE : advHybrid ≤ ε_LWE) :
    advHybrid ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
  certifyHybridFromLWE_sound hybrid_lwe_lpn_from_lwe_cert hLWE hRedLWE

theorem hybrid_lwe_lpn_pmf_security
    \{w n m : ℕ} [NeZero w] [NeZero (w * 2 ^ kBits)]
    (a : ℤ)
    (χ₂ : PMF (Fin m → ZMod 2))
    (D : Matrix (Fin m) (Fin n) (ZMod (w * 2 ^ kBits)) × (Fin m → ZMod (w * 2 ^ kBits)) → Bool)
    (hAdvLWE : plainAdvRand (ZMod (w * 2 ^ kBits)) n m
      (prodVecPMF m (uniformIntervalPMF w (w * 2 ^ kBits) a))
      (hybridFromLWERed (sparseLayerErrPMF w kBits χ₂ kBits) D) ≤ (2 : ℝ) ^ (-(lweBits : ℝ))) :
    plainAdv (ZMod (w * 2 ^ kBits)) n m
      (addPMF (prodVecPMF m (uniformIntervalPMF w (w * 2 ^ kBits) a))
        (sparseLayerErrPMF w kBits χ₂ kBits)) D ≤
      (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  have hRedLWE :
      plainAdv (ZMod (w * 2 ^ kBits)) n m
        (addPMF (prodVecPMF m (uniformIntervalPMF w (w * 2 ^ kBits) a))
          (sparseLayerErrPMF w kBits χ₂ kBits)) D ≤ (2 : ℝ) ^ (-(lweBits : ℝ)) := by
    rw [hybrid_lwe_lpn_from_lwe_pmf]
    exact hAdvLWE
  exact certifyHybridFromLWE_sound hybrid_lwe_lpn_from_lwe_cert le_rfl hRedLWE",
       "#print axioms hybrid_lwe_lpn_real_bound\n#print axioms hybrid_lwe_lpn_pmf_security\n")
    else if fromLPNOnly then
      ("Single-Branch LPN Security (-log₂ kBits loss from binary LPN; no LWE hypothesis required)",
       s!"theorem hybrid_lwe_lpn_from_lpn_cert :
    certifyHybridFromLPN lpnBits targetBits kBits {prec} = true := by
  decide +kernel

theorem hybrid_lwe_lpn_real_bound
    \{ε_LPN advHybrid : ℝ}
    (hLPN : ε_LPN ≤ (2 : ℝ) ^ (-(lpnBits : ℝ)))
    (hRedLPN : advHybrid ≤ (kBits : ℝ) * ε_LPN) :
    advHybrid ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
  certifyHybridFromLPN_sound hybrid_lwe_lpn_from_lpn_cert hLPN hRedLPN

theorem hybrid_lwe_lpn_pmf_security
    \{w n m : ℕ} [NeZero w] [NeZero (w * 2 ^ kBits)]
    (hw : 0 < w) (a : ℤ)
    (χ₂ : PMF (Fin m → ZMod 2))
    (D : Matrix (Fin m) (Fin n) (ZMod (w * 2 ^ kBits)) × (Fin m → ZMod (w * 2 ^ kBits)) → Bool)
    (hAdvLPN : ∀ j : Fin kBits, plainAdvRand (ZMod 2) n m χ₂
      (hybridFromLPNStepRed w kBits a χ₂ j D) ≤ (2 : ℝ) ^ (-(lpnBits : ℝ))) :
    plainAdv (ZMod (w * 2 ^ kBits)) n m
      (addPMF (prodVecPMF m (uniformIntervalPMF w (w * 2 ^ kBits) a))
        (sparseLayerErrPMF w kBits χ₂ kBits)) D ≤
      (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  have hkPos : 0 < kBits := by decide +kernel
  have hRedLPN :
      plainAdv (ZMod (w * 2 ^ kBits)) n m
        (addPMF (prodVecPMF m (uniformIntervalPMF w (w * 2 ^ kBits) a))
          (sparseLayerErrPMF w kBits χ₂ kBits)) D ≤ (kBits : ℝ) * (2 : ℝ) ^ (-(lpnBits : ℝ)) := by
    calc plainAdv (ZMod (w * 2 ^ kBits)) n m
          (addPMF (prodVecPMF m (uniformIntervalPMF w (w * 2 ^ kBits) a))
            (sparseLayerErrPMF w kBits χ₂ kBits)) D
        ≤ ∑ j : Fin kBits, plainAdvRand (ZMod 2) n m χ₂
            (hybridFromLPNStepRed w kBits a χ₂ j D) :=
          hybrid_lwe_lpn_from_lpn_pmf hw hkPos a χ₂ D
      _ ≤ ∑ _j : Fin kBits, (2 : ℝ) ^ (-(lpnBits : ℝ)) := Finset.sum_le_sum (fun j _ => hAdvLPN j)
      _ = (kBits : ℝ) * (2 : ℝ) ^ (-(lpnBits : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
  exact certifyHybridFromLPN_sound hybrid_lwe_lpn_from_lpn_cert le_rfl hRedLPN",
       "#print axioms hybrid_lwe_lpn_real_bound\n#print axioms hybrid_lwe_lpn_pmf_security\n")
    else
      ("Dual-Assumption Max Bound (target ≤ max(lweBits, lpnBits - log₂ kBits))",
       s!"theorem hybrid_lwe_lpn_cert :
    certifyHybridLWELPNSecurity lweBits lpnBits targetBits kBits {prec} = true := by
  decide +kernel

theorem hybrid_lwe_lpn_real_bound
    \{ε_LWE ε_LPN advHybrid : ℝ}
    (hLWE : ε_LWE ≤ (2 : ℝ) ^ (-(lweBits : ℝ)))
    (hLPN : ε_LPN ≤ (2 : ℝ) ^ (-(lpnBits : ℝ)))
    (hRedLWE : advHybrid ≤ ε_LWE)
    (hRedLPN : advHybrid ≤ (kBits : ℝ) * ε_LPN) :
    advHybrid ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
  certifyHybridLWELPNSecurity_sound hybrid_lwe_lpn_cert hLWE hLPN hRedLWE hRedLPN",
       "#print axioms hybrid_lwe_lpn_real_bound\n")
  let extraAxioms :=
    (if hasSrcLWE then "#print axioms source_lwe_usvp_real_bound\n" else "") ++
    (if hasSrcLPNInfo then "#print axioms source_lpn_info_real_bound\n" else "") ++
    (if hasSrcLPNPrange then "#print axioms source_lpn_prange_real_bound\n" else "") ++
    (if hasSrcLPNBKW then "#print axioms source_lpn_bkw_real_bound\n" else "")
  s!"/-
  Auto-generated FormalLWEestimator Dual-Assumption Hybrid LWE+LPN Security Certificate
  Reduction: 000063 Theorem 6.1 (SmallPlusSparse) & LWYY24 Theorem 5 (F_2 → Z_(2^k) lift)
  Mode     : {modeHdr}
  Parameters: lweBits={Interval.formatRat lweBits 2}, lpnBits={Interval.formatRat lpnBits 2}, kBits={kBits}
  Target    : ≥ {Interval.formatRat targetBits 2} bits
-/

import FormalProof4FHE.LWE.Estimator.LPNReductionsTheory
{extraImports}
open FormalProof4FHE.LWE.Estimator
open FormalProof4FHE.LWE.Estimator.LPNReductions
open FormalProof4FHE.LWE.Estimator.LPNReductionsTheory

namespace FormalHybridLWELPNCertificate

set_option maxRecDepth 200000

def lweBits : Rat := {ratLiteral lweBits}
def lpnBits : Rat := {ratLiteral lpnBits}
def targetBits : Rat := {ratLiteral targetBits}
def kBits : Nat := {kBits}

{mainBody}
{srcLWEBlock}{srcLPNBlock}
{mainAxioms}{extraAxioms}
end FormalHybridLWELPNCertificate
"

/-- Emit a standalone **CLOSED Probabilistic Error Cancellation `CheapSampler` (`000063` Thm 6.5 +
Lemma 6.2)** Lean 4 kernel certificate combining `decide +kernel` with the **ZERO-`extendZeroPMF`**
closed finite-PMF theorem `certifyCheapSamplerSecurity_closed_pmf`, proving security of
`Plain_R(nSrc + J, m, prodVecPMF m ψ')` directly from `Plain_R(nSrc, m, prodVecPMF m ψ)` and
`nonUnitFrac R ≤ nu`! -/
def emitCheapSamplerCertificate (srcBits targetBits : Rat) (nSrc m J : Nat)
    (nu L beta theta : Rat) (prec : Nat := 16) (extraNote : String := "") : String :=
  let noteLine := if extraNote.isEmpty then "" else s!"\n  Note      : {extraNote}"
  s!"/-
  Auto-generated FormalLWEestimator CLOSED CheapSampler Probabilistic Error Cancellation Certificate
  Reduction : 000063 Theorem 6.5 + Lemma 6.2 (Closed single-call signed-shift cancellation + Chernoff)
  Parameters: nSrc={nSrc} (nTgt={nSrc + J}), m={m}, J={J}, ν={Interval.formatRat nu 6}, L={Interval.formatRat L 8}, β={Interval.formatRat beta 8}, θ={Interval.formatRat theta 4}
  Security  : srcBits={Interval.formatRat srcBits 2} → targetBits ≥ {Interval.formatRat targetBits 2}{noteLine}
-/

import FormalProof4FHE.LWE.Estimator.LPNReductionsTheory

open FormalProof4FHE.LWE.Estimator
open FormalProof4FHE.LWE.Estimator.LPNReductions
open FormalProof4FHE.LWE.Estimator.LPNReductionsTheory

namespace FormalCheapSamplerCertificate

set_option maxRecDepth 200000

def srcBits : Rat := {ratLiteral srcBits}
def targetBits : Rat := {ratLiteral targetBits}
def nuVal : Rat := {ratLiteral nu}
def lVal : Rat := {ratLiteral L}
def betaVal : Rat := {ratLiteral beta}
def thetaVal : Rat := {ratLiteral theta}

set_option maxHeartbeats 0 in
theorem cheap_sampler_cert :
    certifyCheapSamplerSecurity srcBits targetBits {nSrc} {m} {J} nuVal lVal betaVal thetaVal {prec} = true := by
  decide +kernel

/-- Concrete real-valued `000063` Theorem 6.5 security bound. -/
theorem cheap_sampler_real_bound
    \{ε advTarget : ℝ}
    (hε : ε ≤ (2 : ℝ) ^ (-(srcBits : ℝ)))
    (hRed : advTarget ≤
      (lVal : ℝ) ^ {m} * (ε + 2 * ({J} : ℝ) * (nuVal : ℝ) ^ {nSrc}) +
      ((lVal : ℝ) + (betaVal : ℝ) * ((thetaVal : ℝ) - 1)) ^ {m} / (thetaVal : ℝ) ^ ({J} + 1)) :
    advTarget ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
  certifyCheapSamplerSecurity_sound cheap_sampler_cert hε hRed

/-- **CLOSED** end-to-end finite-PMF `CheapSampler` (`000063` Thm 6.5 + Lemma 6.2) security theorem
over any finite commutative ring `R` with `nonUnitFrac R ≤ nuVal`: reduces
`Plain_R(nSrc + J, m, prodVecPMF m ψ')` directly to `Plain_R(nSrc, m, prodVecPMF m ψ)` with
ZERO `extendZeroPMF` hypothesis! -/
theorem cheap_sampler_closed_pmf_security
    (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (ψ ψ' : PMF R) (μ : R → ℝ)
    (hnu : nonUnitFrac R ≤ (nuVal : ℝ))
    (hβ : ∑ x : R, |(ψ' x).toReal - ∑ t : R, μ t * (ψ (x - t)).toReal| ≤ (betaVal : ℝ))
    (hL : (∑ t : R, |μ t|) + (betaVal : ℝ) ≤ (lVal : ℝ))
    (D : Matrix (Fin {m}) (Fin ({nSrc} + {J})) R × (Fin {m} → R) → Bool)
    (hSrc : plainAdvRand R {nSrc} {m} (prodVecPMF {m} ψ)
        (errorFreeIterRed {J} (cheapSamplerRed ψ ψ' μ D)) ≤ (2 : ℝ) ^ (-(srcBits : ℝ))) :
    plainAdv R ({nSrc} + {J}) {m} (prodVecPMF {m} ψ') D ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
  certifyCheapSamplerSecurity_closed_pmf R ψ ψ' μ cheap_sampler_cert hnu hβ hL D hSrc

#print axioms cheap_sampler_real_bound
#print axioms cheap_sampler_closed_pmf_security

end FormalCheapSamplerCertificate
"

/-- Emit a standalone **CLOSED Truncated Discrete Gaussian Tail-Cut (`000063` Thm 6.5 + Lemma 6.2 +
formal Poisson-summation tail bound)** Lean 4 kernel certificate invoking
`certifyTruncatedGaussianTailCut` + `certifyTruncatedGaussianTailCut_gaussian_sound`, automatically
discharging `hβ`, `hL`, `discreteGaussianTailUpper_sound`, AND Lemma 6.2
`error_free_samples_general_pmf` (ZERO unproved `hβ`/`hL`/`hSrcAdv` hypotheses)! -/
def emitTruncatedGaussianTailCutCertificate (srcBits targetBits : Rat) (nSrc m J : Nat)
    (nu sigma : Rat) (B : Nat) (prec : Nat := 16) : String :=
  let delta := LPNReductions.discreteGaussianTailUpper sigma B prec
  s!"/-
  Auto-generated FormalLWEestimator CLOSED Truncated Discrete Gaussian Tail-Cut Certificate
  Reduction : 000063 Theorem 6.5 + Lemma 6.2 + Formal Poisson-Summation Gaussian Tail Bound
  Parameters: nSrc={nSrc} (nTgt={nSrc + J}), m={m}, J={J}, ν={Interval.formatRat nu 6}, σ={Interval.formatRat sigma 4}, ±B=±{B}, certified tail δ ≤ {Interval.formatRat delta 10}
  Security  : srcBits={Interval.formatRat srcBits 2} → targetBits ≥ {Interval.formatRat targetBits 2}
-/

import FormalProof4FHE.LWE.Estimator.LPNReductionsTheory

open FormalProof4FHE.LWE.Estimator
open FormalProof4FHE.LWE.Estimator.LPNReductions
open FormalProof4FHE.LWE.Estimator.LPNReductionsTheory

namespace FormalTruncatedGaussianTailCutCertificate

set_option maxRecDepth 200000

def srcBits : Rat := {ratLiteral srcBits}
def targetBits : Rat := {ratLiteral targetBits}
def nuVal : Rat := {ratLiteral nu}
def sigmaVal : Rat := {ratLiteral sigma}

set_option maxHeartbeats 0 in
theorem truncated_gaussian_tailcut_cert :
    certifyTruncatedGaussianTailCut srcBits targetBits {nSrc} {m} {J} nuVal sigmaVal {B} {prec} = true := by
  decide +kernel

theorem sigma_pos : (0 : ℚ) < sigmaVal := by
  decide +kernel

/-- **CLOSED** end-to-end finite-PMF Truncated Discrete Gaussian Tail-Cut security theorem
(`000063` Thm 6.5 + Lemma 6.2 + `discreteGaussianTailUpper_sound` +
`truncated_distribution_signed_decomp`): automatically discharges `hβ`, `hL`, tail-mass upper
bound, and error-free sample generation with ZERO unproved auxiliary hypotheses! -/
theorem truncated_gaussian_tailcut_pmf_security
    (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (ψ : PMF R) (S : Finset R)
    (hnu : nonUnitFrac R ≤ (nuVal : ℝ))
    (hδ_gauss : truncatedTailMass ψ S ≤ discreteGaussianTailProbReal (sigmaVal : ℝ) {B})
    (D : Matrix (Fin {m}) (Fin ({nSrc} + {J})) R × (Fin {m} → R) → Bool)
    (hSrc :
      let δ := truncatedTailMass ψ S
      let δLt1 : δ < 1 := by
        have hcert := truncated_gaussian_tailcut_cert
        unfold certifyTruncatedGaussianTailCut at hcert
        have hlt : discreteGaussianTailUpper sigmaVal {B} {prec} < 1 := by
          by_contra hge
          simp [not_lt.mp hge] at hcert
        exact lt_of_le_of_lt (le_trans hδ_gauss (discreteGaussianTailUpper_sound sigma_pos {B} {prec}))
          (by exact_mod_cast hlt)
      plainAdvRand R {nSrc} {m} (prodVecPMF {m} ψ)
        (errorFreeIterRed {J}
          (cheapSamplerRed ψ (truncatedPMF ψ S δLt1) (Pi.single 0 (1 / (1 - δ))) D)) ≤
        (2 : ℝ) ^ (-(srcBits : ℝ))) :
    let δLt1 : truncatedTailMass ψ S < 1 := by
      have hcert := truncated_gaussian_tailcut_cert
      unfold certifyTruncatedGaussianTailCut at hcert
      have hlt : discreteGaussianTailUpper sigmaVal {B} {prec} < 1 := by
        by_contra hge
        simp [not_lt.mp hge] at hcert
      exact lt_of_le_of_lt (le_trans hδ_gauss (discreteGaussianTailUpper_sound sigma_pos {B} {prec}))
        (by exact_mod_cast hlt)
    plainAdv R ({nSrc} + {J}) {m} (prodVecPMF {m} (truncatedPMF ψ S δLt1)) D ≤
      (2 : ℝ) ^ (-(targetBits : ℝ)) :=
  certifyTruncatedGaussianTailCut_gaussian_sound R sigma_pos ψ S
    truncated_gaussian_tailcut_cert hnu hδ_gauss D hSrc

#print axioms truncated_gaussian_tailcut_pmf_security

end FormalTruncatedGaussianTailCutCertificate
"

/-! ### Wave 32 Standalone Closed PMF Reduction Certificates (`000063` Thms 4.4 / 5.2 / 6.4 & `LWYY24` Thm 2) -/

/-- Emit a standalone **CLOSED `OtherLaw` Rényi-2 Decision Transfer (`000063` Thm 6.4 + Lemma 6.2(a))**
Lean 4 kernel certificate combining `decide +kernel` with `LPNReductionsTheory.other_law_renyi2_cert_pmf`
over any finite `CommRing R` with `nonUnitFrac R ≤ 1 / rho` (ZERO `extendZeroPMF` hypothesis). -/
def emitOtherLawCertificate (srcBits log2KL targetBits : Rat) (nSrc rho : Nat)
    (prec : Nat := 16) : String :=
  s!"/-
  Auto-generated FormalLWEestimator CLOSED OtherLaw Rényi-2 Decision Transfer Certificate
  Reduction : 000063 Theorem 6.4 + Lemma 6.2(a) (Two-call rank-one-update Rényi-2 transfer)
  Parameters: nSrc={nSrc} (nTgt={nSrc + 2}), rho={rho}, log2(K·L) ≤ {Interval.formatRat log2KL 4}
  Security  : srcBits={Interval.formatRat srcBits 2} → targetBits ≥ {Interval.formatRat targetBits 2}
-/

import FormalProof4FHE.LWE.Estimator.LPNReductionsTheory

open FormalProof4FHE.LWE.Estimator
open FormalProof4FHE.LWE.Estimator.LPNReductions
open FormalProof4FHE.LWE.Estimator.LPNReductionsTheory

namespace FormalOtherLawCertificate

set_option maxRecDepth 200000

def srcBits : Rat := {ratLiteral srcBits}
def log2KL : Rat := {ratLiteral log2KL}
def targetBits : Rat := {ratLiteral targetBits}
def nSrc : Nat := {nSrc}
def rhoVal : Nat := {rho}

set_option maxHeartbeats 0 in
theorem other_law_cert :
    certifyOtherLawSecurity srcBits log2KL targetBits nSrc rhoVal {prec} = true := by
  decide +kernel

/-- **CLOSED** end-to-end finite-PMF `OtherLaw` (`000063` Thm 6.4 + Lemma 6.2(a)) security theorem
over any finite commutative ring `R` with `nonUnitFrac R ≤ 1 / rhoVal`! -/
theorem other_law_pmf_security
    (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    \{m : ℕ}
    (hnu : nonUnitFrac R ≤ 1 / (rhoVal : ℝ))
    (σ : PMF (Fin (nSrc + 2) → R)) (χ χ' : PMF (Fin m → R))
    (habs : ∀ e : Fin m → R, χ' e ≠ 0 → χ e ≠ 0)
    (D : Matrix (Fin m) (Fin (nSrc + 2)) R × (Fin m → R) → Bool)
    (hKL : renyi2 χ' χ * renyi2 σ (unifPMF (Fin (nSrc + 2) → R)) ≤ (2 : ℝ) ^ (log2KL : ℝ))
    (hSrc : plainAdvRand R nSrc m χ (errorFreeIterRed 2 (twoCallRankOneRed D)) ≤
      (2 : ℝ) ^ (-(srcBits : ℝ))) :
    noisyAdvRand (unifPMF (Matrix (Fin m) (Fin (nSrc + 2)) R)) σ χ' (fun x => PMF.pure (D x)) ≤
      (2 : ℝ) ^ (-(targetBits : ℝ)) :=
  other_law_renyi2_cert_pmf R hnu σ χ χ' habs D other_law_cert hKL hSrc

#print axioms other_law_pmf_security

end FormalOtherLawCertificate
"

/-- Emit a standalone **CLOSED Leaky Error Equations (`000063` Thm 5.2 `NoiseHints`)** Lean 4
kernel certificate combining `decide +kernel` with `LPNReductionsTheory.error_leak_field_cert_pmf`
over any finite `[Field F]` with `Fintype.card F = q` (including the `q^{k - n}` rank-deficiency term). -/
def emitLeakyErrorCertificate (srcBits targetBits : Rat) (n q kErrorLeaks : Nat)
    (prec : Nat := 16) : String :=
  s!"/-
  Auto-generated FormalLWEestimator CLOSED Leaky Error Equations Certificate
  Reduction : 000063 Theorem 5.2 (NoiseHints: k linear leaks on error over finite field F_q)
  Parameters: n={n}, q={q}, kErrorLeaks={kErrorLeaks}
  Security  : srcBits={Interval.formatRat srcBits 2} → targetBits ≥ {Interval.formatRat targetBits 2}
-/

import FormalProof4FHE.LWE.Estimator.LPNReductionsTheory

open FormalProof4FHE.LWE.Estimator
open FormalProof4FHE.LWE.Estimator.LPNReductions
open FormalProof4FHE.LWE.Estimator.LPNReductionsTheory

namespace FormalLeakyErrorCertificate

set_option maxRecDepth 200000

def srcBits : Rat := {ratLiteral srcBits}
def targetBits : Rat := {ratLiteral targetBits}
def nVal : Nat := {n}
def qVal : Nat := {q}
def kLeaks : Nat := {kErrorLeaks}

set_option maxHeartbeats 0 in
theorem leaky_error_cert :
    certifyLeakySecurityFull srcBits targetBits nVal qVal kLeaks {prec} = true := by
  decide +kernel

/-- **CLOSED** end-to-end finite-PMF `000063` Theorem 5.2 (`NoiseHints`) security theorem
over any finite field `F` with `Fintype.card F = qVal`! -/
theorem leaky_error_pmf_security
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = qVal)
    \{m : ℕ}
    (Z : Matrix (Fin kLeaks) (Fin m) F) (hZ : Function.Surjective (Matrix.mulVec Z))
    (χ : PMF (Fin m → F))
    (D : Matrix (Fin m) (Fin nVal) F × (Fin m → F) × (Fin kLeaks → F) → Bool)
    (hSrc : ∀ σ : (Fin kLeaks → F) → Bool,
      plainAdvRand F nVal m χ (errorLeakRandRed Z σ D) ≤ (2 : ℝ) ^ (-(srcBits : ℝ))) :
    leakyErrorAdv F nVal m kLeaks Z χ D ≤ (2 : ℝ) ^ (-(targetBits : ℝ)) :=
  error_leak_field_cert_pmf F Z hZ χ D (by rw [hq]; exact leaky_error_cert) hSrc

#print axioms leaky_error_pmf_security

end FormalLeakyErrorCertificate
"

/-- Emit a standalone **CLOSED Primal ↔ Dual over Local Ring `ZMod (p ^ e)` (`000063` Thm 4.4)**
Lean 4 kernel certificate combining `decide +kernel` with
`LPNReductionsTheory.primal_dual_random_local_ring_cert_pmf` (exact Hensel/Nakayama surjectivity
lifting over `ZMod (p ^ e)` with residue field size `p`). -/
def emitPrimalDualCertificate (srcBits targetBits : Rat) (n r p e : Nat)
    (prec : Nat := 16) : String :=
  s!"/-
  Auto-generated FormalLWEestimator CLOSED Primal ↔ Dual Local-Ring Certificate
  Reduction : 000063 Theorem 4.4 (SyndromeForm over ZMod ({p} ^ {e}), residue field F_{p})
  Parameters: n={n}, r={r} (m={n + r}), p={p}, e={e}
  Security  : srcBits={Interval.formatRat srcBits 2} → targetBits ≥ {Interval.formatRat targetBits 2}
-/

import FormalProof4FHE.LWE.Estimator.LPNReductionsTheory

open FormalProof4FHE.LWE.Estimator
open FormalProof4FHE.LWE.Estimator.LPNReductions
open FormalProof4FHE.LWE.Estimator.LPNReductionsTheory

namespace FormalPrimalDualCertificate

set_option maxRecDepth 200000

def srcBits : Rat := {ratLiteral srcBits}
def targetBits : Rat := {ratLiteral targetBits}
def nVal : Nat := {n}
def rVal : Nat := {r}
def pVal : Nat := {p}
def eVal : Nat := {e}

theorem p_prime : Nat.Prime pVal := by
  decide

theorem e_ge_one : 1 ≤ eVal := by
  decide +kernel

local instance : NeZero (pVal ^ eVal) :=
  ⟨Nat.ne_of_gt (Nat.pow_pos p_prime.pos)⟩

set_option maxHeartbeats 0 in
theorem primal_dual_cert :
    certifyPrimalToDualSecurity srcBits targetBits nVal rVal pVal {prec} = true := by
  decide +kernel

/-- **CLOSED** end-to-end finite-PMF `000063` Theorem 4.4 (`SyndromeForm`) security theorem
over the prime-power local ring `ZMod (pVal ^ eVal)`! -/
theorem primal_dual_local_ring_pmf_security
    (χ : PMF (Fin (nVal + rVal) → ZMod (pVal ^ eVal)))
    (D : Matrix (Fin rVal) (Fin (nVal + rVal)) (ZMod (pVal ^ eVal)) × (Fin rVal → ZMod (pVal ^ eVal)) → Bool)
    (hSrc : plainAdvRand (ZMod (pVal ^ eVal)) nVal (nVal + rVal) χ
        (primalToDualLocalRingRed p_prime e_ge_one D) ≤ (2 : ℝ) ^ (-(srcBits : ℝ))) :
    syndromeAdv (unifPMF (Matrix (Fin rVal) (Fin (nVal + rVal)) (ZMod (pVal ^ eVal)))) χ D ≤
      (2 : ℝ) ^ (-(targetBits : ℝ)) :=
  primal_dual_random_local_ring_cert_pmf p_prime e_ge_one χ D primal_dual_cert hSrc

#print axioms primal_dual_local_ring_pmf_security

end FormalPrimalDualCertificate
"

/-- Emit a standalone **CLOSED Exact-to-Regular LPN (`LWYY24` Thm 2)** Lean 4 kernel certificate
combining `decide +kernel` with `LPNReductionsTheory.exact_to_regular_lpn_zmod2_cert_pmf`
(when `zmod2 = true`) or `LPNReductionsTheory.exact_to_regular_lpn_cert_pmf` (over any finite `[Field F]`). -/
def emitExactToRegularLPNCertificate (srcBits targetBits : Rat) (n t B alpha : Nat)
    (zmod2 : Bool := true) : String :=
  let fieldDesc := if zmod2 then "ZMod 2 (F_2)" else "any finite field F"
  let pmfTheorem :=
    if zmod2 then
      s!"/-- **CLOSED** end-to-end finite-PMF `LWYY24` Theorem 2 security theorem over `ZMod 2`:
reduces Regular-LPN`(n + α·t, (α·t)·(B+1), α·t)` directly from Exact-LPN`(n, (α·t)·B, t)`! -/
theorem exact_to_regular_pmf_security
    (S : Matrix (Fin ((alphaVal * tVal) * (blockLen + 1))) (Fin (nVal + alphaVal * tVal)) (ZMod 2) ×
         (Fin ((alphaVal * tVal) * (blockLen + 1)) → ZMod 2) → PMF (Fin (nVal + alphaVal * tVal) → ZMod 2))
    (hSrc : searchAdv (ZMod 2) nVal ((alphaVal * tVal) * blockLen)
        (exactWeightPMF (ZMod 2) ((alphaVal * tVal) * blockLen) tVal (by decide +kernel))
        (exactToRegularSearchRed (ZMod 2) nVal tVal blockLen alphaVal S) ≤
        (2 : ℝ) ^ (-(srcBits : ℝ))) :
    searchAdv (ZMod 2) (nVal + alphaVal * tVal) ((alphaVal * tVal) * (blockLen + 1))
      (regularWeightPMF (ZMod 2) (alphaVal * tVal) (blockLen + 1) (by omega)) S ≤
      (2 : ℝ) ^ (-(targetBits : ℝ)) :=
  exact_to_regular_lpn_zmod2_cert_pmf block_len_ge_one S exact_to_regular_cert hSrc"
    else
      s!"/-- **CLOSED** end-to-end finite-PMF `LWYY24` Theorem 2 security theorem over any finite field `F`:
reduces Regular-LPN`(n + α·t, (α·t)·(B+1), α·t)` directly from binary-exact-weight LPN`(n, (α·t)·B, t)`! -/
theorem exact_to_regular_pmf_security
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (S : Matrix (Fin ((alphaVal * tVal) * (blockLen + 1))) (Fin (nVal + alphaVal * tVal)) F ×
         (Fin ((alphaVal * tVal) * (blockLen + 1)) → F) → PMF (Fin (nVal + alphaVal * tVal) → F))
    (hSrc : searchAdv F nVal ((alphaVal * tVal) * blockLen)
        (binaryExactWeightPMF F ((alphaVal * tVal) * blockLen) tVal (by decide +kernel))
        (exactToRegularSearchRed F nVal tVal blockLen alphaVal S) ≤
        (2 : ℝ) ^ (-(srcBits : ℝ))) :
    searchAdv F (nVal + alphaVal * tVal) ((alphaVal * tVal) * (blockLen + 1))
      (regularWeightPMF F (alphaVal * tVal) (blockLen + 1) (by omega)) S ≤
      (2 : ℝ) ^ (-(targetBits : ℝ)) :=
  exact_to_regular_lpn_cert_pmf F block_len_ge_one S exact_to_regular_cert hSrc"
  s!"/-
  Auto-generated FormalLWEestimator CLOSED Exact-to-Regular LPN Security Certificate
  Reduction : LWYY24 Theorem 2 (Exact-LPN → Regular-LPN over {fieldDesc})
  Parameters: n={n} → n'={n + alpha * t}, t={t} → t'={alpha * t}, blockLen={B} → B+1={B + 1}, alpha={alpha}
  Security  : srcBits={Interval.formatRat srcBits 2} → targetBits ≥ {Interval.formatRat targetBits 2} (loss t/α = {Interval.formatRat ((t : Rat) / (alpha : Rat)) 2}b)
-/

import FormalProof4FHE.LWE.Estimator.LPNReductionsTheory

open FormalProof4FHE.LWE.Estimator
open FormalProof4FHE.LWE.Estimator.LPNReductions
open FormalProof4FHE.LWE.Estimator.LPNReductionsTheory

namespace FormalExactToRegularLPNCertificate

set_option maxRecDepth 200000

def srcBits : Rat := {ratLiteral srcBits}
def targetBits : Rat := {ratLiteral targetBits}
def nVal : Nat := {n}
def tVal : Nat := {t}
def blockLen : Nat := {B}
def alphaVal : Nat := {alpha}

theorem block_len_ge_one : 1 ≤ blockLen := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem exact_to_regular_cert :
    certifyExactToRegularLPNSecurity srcBits targetBits tVal alphaVal = true := by
  decide +kernel

{pmfTheorem}

#print axioms exact_to_regular_pmf_security

end FormalExactToRegularLPNCertificate
"

end FormalProof4FHE.LWE.Estimator.Certificate
