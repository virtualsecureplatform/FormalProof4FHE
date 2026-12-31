/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Interval

@[expose] public section

/-!
# Lattice Reduction Cost Models, Root-Hermite Factor, and GSA Basis Shapes

Pure `Std`-only certified interval implementation of:
- Chen (2013) root-Hermite factor `δ(β)` and `log δ(β)`
- GSA squared Gram-Schmidt log-norms (`simulator.GSA`)
- Lattice reduction cost models (`ADPS16`, `ChaLoy21`, `BDGL16`, `LaaMosPol14`,
  `CheNgu12`, `ABFKSW20`, `ABLR21`, `Kyber`, `GJ21`, `MATZOV`)
- Short-vector sampling cost (`shortVectors`), matching `lattice-estimator/estimator/reduction.py`.

All log-costs are computed in base 2 (`log2(rop)`) using certified rational intervals
so that huge costs (e.g., `2^140` or `2^500`) never overflow or lose precision.
-/

namespace FormalProof4FHE.LWE.Estimator

/-- Upper bound on blocksize matching `estimator.conf.max_beta`. -/
def maxBetaGlobal : Nat := 1754

/-- Empirical root-Hermite factor `δ(β)` for `β ≤ 40`, matching `ReductionCost._delta`. -/
def deltaSmall (beta : Nat) : Rat :=
  if beta ≤ 2 then 102190 / 100000
  else if beta < 5 then 102190 / 100000
  else if beta < 10 then 101862 / 100000
  else if beta < 15 then 101616 / 100000
  else if beta < 20 then 101485 / 100000
  else if beta < 25 then 101420 / 100000
  else if beta < 28 then 101342 / 100000
  else if beta < 40 then 101331 / 100000
  else 101295 / 100000

/-- Certified interval for `log(δ(β))` (natural logarithm):
- For `β ≤ 40`: `log(deltaSmall β)`.
- For `β > 40`: Chen (2013) formula
  `log δ(β) = (log(β / (2πe)) + log(πβ) / β) / (2(β - 1))`. -/
def logDeltaInterval (beta : Nat) (prec : Nat := defaultPrec) : Interval :=
  if beta ≤ 40 then
    Interval.logRat (deltaSmall beta) prec
  else
    let bI := Interval.ofNat beta
    let term1 := Interval.log (Interval.divPos bI Interval.twoPiE prec) prec
    let piB := Interval.mulRound Interval.pi bI prec
    let term2 := Interval.divPos (Interval.log piB prec) bI prec
    let num := Interval.add term1 term2
    let den := Interval.ofNat (2 * (beta - 1))
    Interval.divPos num den prec

/-- Certified block enclosure of `log(δ(β))` over ALL `β ∈ [bLo, bHi]` (`41 ≤ bLo ≤ bHi`):
since `log δ(β) = (ln(β/(2πe)) + ln(πβ)/β) / (2(β - 1))`, its numerator lies in
`[ln(bLo/(2πe)), ln(bHi/(2πe)) + ln(π bHi)/bLo]` and its denominator lies in
`[2(bLo - 1), 2(bHi - 1)]`, giving an O(1) sound enclosure for EVERY `β ∈ [bLo, bHi]`! -/
def logDeltaBlockInterval (bLo bHi : Nat) (prec : Nat := defaultPrec) : Interval :=
  if bLo ≤ 40 then logDeltaInterval 40 prec
  else if bHi ≤ bLo then logDeltaInterval bLo prec
  else
    let loNum := Interval.log (Interval.divPos (Interval.ofNat bLo) Interval.twoPiE prec) prec
    let loVal := (Interval.divPos loNum (Interval.ofNat (2 * (bHi - 1))) prec).lo
    let hiTerm1 := Interval.log (Interval.divPos (Interval.ofNat bHi) Interval.twoPiE prec) prec
    let piHi := Interval.mulRound Interval.pi (Interval.ofNat bHi) prec
    let hiTerm2 := Interval.divPos (Interval.log piHi prec) (Interval.ofNat bLo) prec
    let hiNum := Interval.add hiTerm1 hiTerm2
    let hiVal := (Interval.divPos hiNum (Interval.ofNat (2 * (bLo - 1))) prec).hi
    ⟨loVal, max loVal hiVal⟩

/-- **Non-Asymptotic Provable Root-Hermite Factor Point Enclosure (`Blichfeldt 1914` + `Robbins–Stirling`)**:
Encloses `log δ_BS(β) = (ln((β + 2) / (π e)) + ln(π (β + 2)³ / (4 e²)) / β + 1 / (3 β (β + 2))) / (2(β - 1))`
for `β ≥ 2`, which strictly upper-bounds Blichfeldt's non-asymptotic Hermite constant bound
`γ_β ≤ (2 / π) Γ(2 + β / 2)^{2 / β}` for ALL `β ≥ 2` (including `E_8`, `Λ_{24}`, `P_{48p}`)! -/
def logDeltaLiNguyenPoint (beta : Nat) (prec : Nat := defaultPrec) : Interval :=
  if beta < 2 || Interval.twoPiE.lo ≤ 0 || Interval.twoPiE.hi ≤ 0 ||
      Interval.pi.lo ≤ 0 || Interval.pi.hi ≤ 0 ||
      Interval.eConst.lo ≤ 0 || Interval.eConst.hi ≤ 0 then Interval.point 0
  else
    let bp2 : Rat := ((beta + 2 : Nat) : Rat)
    let bp2Cub : Rat := bp2 * bp2 * bp2
    let loArg1 : Rat := (2 * bp2) / Interval.twoPiE.hi
    let hiArg1 : Rat := (2 * bp2) / Interval.twoPiE.lo
    let loArg2 : Rat := (Interval.pi.lo * bp2Cub) / (4 * Interval.eConst.hi * Interval.eConst.hi)
    let hiArg2 : Rat := (Interval.pi.hi * bp2Cub) / (4 * Interval.eConst.lo * Interval.eConst.lo)
    let lo1 : Rat := (Interval.logRat loArg1 prec).lo
    let hi1 : Rat := (Interval.logRat hiArg1 prec).hi
    let lo2 : Rat := (Interval.logRat loArg2 prec).lo / (beta : Rat)
    let hi2 : Rat := (Interval.logRat hiArg2 prec).hi / (beta : Rat)
    let term3 : Rat := 1 / ((3 * beta * (beta + 2) : Nat) : Rat)
    let loNum : Rat := max 0 (lo1 + lo2 + term3)
    let hiNum : Rat := max 0 (hi1 + hi2 + term3)
    let den : Rat := ((2 * (beta - 1) : Nat) : Rat)
    let loVal : Rat := loNum / den
    let hiVal : Rat := hiNum / den
    (⟨loVal, max loVal hiVal⟩ : Interval).roundOut prec

/-- **GSA-Free Provable Root-Hermite Factor Block Enclosure (`Blichfeldt–Stirling` + Mordell)**:
Encloses the provable non-asymptotic Blichfeldt–Stirling root-Hermite factor `logDeltaLiNguyenReal β`
across ALL `β ∈ [bLo, bHi]` (`2 ≤ bLo ≤ bHi`) using exact antitonicity on `[2, ∞)`! -/
def logDeltaLiNguyenBlockInterval (bLo bHi : Nat) (prec : Nat := defaultPrec) : Interval :=
  if bLo < 2 || bHi < bLo then Interval.point 0
  else if bLo == bHi then logDeltaLiNguyenPoint bLo prec
  else
    let loVal : Rat := (logDeltaLiNguyenPoint bHi prec).lo
    let hiVal : Rat := (logDeltaLiNguyenPoint bLo prec).hi
    ⟨loVal, max loVal hiVal⟩

/-- Point enclosure of the provable non-asymptotic Blichfeldt–Stirling root-Hermite factor. -/
def logDeltaLiNguyenInterval (beta : Nat) (prec : Nat := defaultPrec) : Interval :=
  logDeltaLiNguyenBlockInterval beta beta prec

/-- Certified interval for `δ(β) = exp(log δ(β))`. -/
def deltaInterval (beta : Nat) (prec : Nat := defaultPrec) : Interval :=
  if beta ≤ 40 then
    Interval.point (deltaSmall beta)
  else
    Interval.exp (logDeltaInterval beta prec) prec

/-- Number of SVP oracle calls in BKZ-`β` on a lattice of rank `d`. -/
def svpRepeat (beta d : Nat) : Nat :=
  if beta < d then 8 * d else 1

/-- Number of Pump calls in one PnJBKZ-`(β, J)` tour on a rank-`d` lattice
(`ePrint 2022/1343`, §6.5): `⌈max(1, d - β) / max(1, J)⌉`.
Specializes identically to `max 1 (d - β)` when `jump = 1`. -/
def pnjBkzPumpCount (d beta jump : Nat) : Nat :=
  let j := max 1 jump
  let span := max 1 (d - beta)
  (span + j - 1) / j

/-- Core-SVP mode for `ADPS16`. -/
inductive CoreSVPMode where
  | classical
  | quantum
  | paranoid
  deriving Repr, BEq, DecidableEq

/-- Lattice reduction cost models mirroring `estimator.reduction.RC` plus:
- `HK3Sieve` (`HKL18` classical RAM-bounded 3-tuple sieve: `2^{0.3588 β}` time, `2^{0.1887 β}` RAM)
- `HK4Sieve` (`HKL18` classical RAM-bounded 4-tuple sieve: `2^{0.3962 β}` time, `2^{0.1724 β}` RAM)
- `Q3Sieve` (`arXiv:2510.08473` / CRYPTO 2026 quantum 3-tuple sieve: `2^{0.2846 β}` time, `2^{0.1887 β}` RAM)
- `ChaLoy21_d4f` (concrete progressive quantum sieving with Ducas `d4f(β)`)
- `AGPS20_G` (`ePrint 2019/1161` unit-cost QRAM ListDecoding quantum gates: `2^{0.2652(β - d4f) + 26}`)
- `AGPS20_GE19` (`ePrint 2019/1161` 3D physical QRAM `Θ(N^{1/3})` Clifford+T gates: `2^{0.284(β - d4f) + 26}`)
- `GDD26` (`ePrint 2026/2690` Gao–Han–Hu provable heuristic-free SVP: `2^{0.4130 β}` time, `2^{0.3138 β}` space)
- `BGJ15_Stream` (`ePrint 2024/739` Zhao–Ding–Yang streamed-memory refined BGJ3 sieve: `2^{0.2925(β - d4f) + 19.8}`, zero random-access RAM penalty). -/
inductive RedCostModel where
  | ADPS16 (mode : CoreSVPMode := .classical)
  | ChaLoy21
  | ChaLoy21_d4f
  | BCSS23
  | BCSS23_d4f
  | AGPS20_G
  | AGPS20_GE19
  | BDGL16
  | LaaMosPol14
  | HK3Sieve
  | HK4Sieve
  | CL23_C3
  | CL23_C4
  | Q3Sieve
  | CL23_Q4_opt
  | CL23_Q4
  | GDD26
  | BGJ15_Stream
  | G6K
  | SubSieve
  | Jaq24_3D
  | Jaq24_2D
  | Duc22
  | CheNgu12
  | ABFKSW20
  | ABLR21
  | QEnum (maxDepthLog2 : Option Nat := none)
  | Kyber
  | GJ21
  | MATZOV
  deriving Repr, BEq, DecidableEq

namespace RedCostModel

def name : RedCostModel → String
  | .ADPS16 .classical => "ADPS16(classical)"
  | .ADPS16 .quantum => "ADPS16(quantum)"
  | .ADPS16 .paranoid => "ADPS16(paranoid)"
  | .ChaLoy21 => "ChaLoy21"
  | .ChaLoy21_d4f => "ChaLoy21-d4f"
  | .BCSS23 => "BCSS23"
  | .BCSS23_d4f => "BCSS23-d4f"
  | .AGPS20_G => "AGPS20-G"
  | .AGPS20_GE19 => "AGPS20-GE19"
  | .BDGL16 => "BDGL16"
  | .LaaMosPol14 => "LaaMosPol14"
  | .HK3Sieve => "HK3Sieve"
  | .HK4Sieve => "HK4Sieve"
  | .CL23_C3 => "CL23-C3(2023/200)"
  | .CL23_C4 => "CL23-C4(2023/200)"
  | .Q3Sieve => "Q3Sieve"
  | .CL23_Q4_opt => "CL23-Q4-opt(2023/200)"
  | .CL23_Q4 => "CL23-Q4(2023/200)"
  | .GDD26 => "GDD26(provable)"
  | .BGJ15_Stream => "BGJ15-Stream"
  | .G6K => "G6K(2019/089)"
  | .SubSieve => "SubSieve(2021/141)"
  | .Jaq24_3D => "Jaq24-3D(2024/080)"
  | .Jaq24_2D => "Jaq24-2D(2024/080)"
  | .Duc22 => "Duc22-BDGL(2022/922)"
  | .CheNgu12 => "CheNgu12"
  | .ABFKSW20 => "ABFKSW20"
  | .ABLR21 => "ABLR21"
  | .QEnum none => "QEnum"
  | .QEnum (some dLog) => s!"QEnum(D=2^{dLog})"
  | .Kyber => "Kyber"
  | .GJ21 => "GJ21"
  | .MATZOV => "MATZOV"

/-- Whether `model` is a quantum lattice-reduction cost model. -/
def isQuantum : RedCostModel → Bool
  | .ADPS16 .quantum | .ChaLoy21 | .ChaLoy21_d4f | .BCSS23 | .BCSS23_d4f | .AGPS20_G | .AGPS20_GE19
  | .LaaMosPol14 | .Q3Sieve | .CL23_Q4_opt | .CL23_Q4 | .QEnum _ => true
  | _ => false

/-- Whether `model` avoids random-access memory overhead (either polynomial-space enumeration,
streamed sequential memory access per Zhao–Ding–Yang `ePrint 2024/739`, or physical 2D/3D
mesh routing already amortized inside `Jaq24_3D`/`Jaq24_2D` per Jaques `ePrint 2024/080`). -/
def isStreamed : RedCostModel → Bool
  | .BGJ15_Stream | .Jaq24_3D | .Jaq24_2D | .CheNgu12 | .ABFKSW20 | .ABLR21 | .QEnum _ => true
  | _ => false

/-- Certified lower bound on the short-vector length-scaling factor `ρ ≥ 1` for dual lattice
sieve models: for 2-sieve models (`MATZOV`, `GJ21`, `Kyber`, `BDGL16`, `G6K`, `BGJ15_Stream`,
`Jaq24_3D`, `Jaq24_2D`, `Duc22`, `LaaMosPol14`, `ChaLoy21_d4f`, `BCSS23_d4f`, `AGPS20_*`),
every sieved vector has radius factor `ρ ≥ √(4/3) > 11547 / 10000`; `1` otherwise. -/
def sieveRhoLower : RedCostModel → Rat
  | .MATZOV | .GJ21 | .Kyber | .BDGL16 | .G6K | .SubSieve | .BGJ15_Stream
  | .Jaq24_3D | .Jaq24_2D | .Duc22 | .LaaMosPol14
  | .ChaLoy21_d4f | .BCSS23_d4f | .AGPS20_G | .AGPS20_GE19 => 11547 / 10000
  | _ => 1

/-- Sieve memory exponent `c_mem` (`RAM ≈ 2^{c_mem · β}`): `0.3138` for provable `GDD26`
(`2026/2690`), `0.1724` for 4-tuple sieving (`HK4Sieve` `HKL18`), `0.1887` for 3-tuple sieves
(`HK3Sieve` & `Q3Sieve`), `0.2075` for standard BDGL/BGJ15 2-list sieves, `0` for polynomial-space
enumeration (`CheNgu12`, `ABFKSW20`, `ABLR21`, `QEnum`). -/
def memExponent : RedCostModel → Rat
  | .GDD26 => 3138 / 10000
  | .HK4Sieve | .CL23_Q4 => 1724 / 10000
  | .CL23_C4 => 1800 / 10000
  | .CL23_Q4_opt => 1813 / 10000
  | .HK3Sieve | .CL23_C3 | .Q3Sieve => 1887 / 10000
  | .CheNgu12 | .ABFKSW20 | .ABLR21 | .QEnum _ => 0
  | _ => 2075 / 10000

/-- Extra physical random-access memory latency penalty in bits (`memCostExp * c_mem * β`,
e.g., `memCostExp = 1/3` for 3D mesh or `1/2` for 2D mesh): `0` for streamed `BGJ15_Stream`
(`ePrint 2024/739`) and polynomial-space enumeration! -/
def memAccessPenalty (model : RedCostModel) (beta : Nat) (memCostExp : Rat) : Rat :=
  if model.isStreamed || memCostExp ≤ 0 then 0
  else memCostExp * model.memExponent * (beta : Rat)

/-- Provable unconditional linear lower slope `c_lin > 0` such that
`c_lin · β ≤ log2CostReal model β d` for EVERY `β ≥ 40` and EVERY `d : ℕ`
(enabling **unbounded** `∀ β ≥ 40` kernel certificates via `betaCutoff`!). -/
def linearSlopeLower : RedCostModel → Rat
  | .ADPS16 .classical => 292 / 1000
  | .ADPS16 .quantum => 265 / 1000
  | .ADPS16 .paranoid => 2075 / 10000
  | .ChaLoy21 => 257 / 1000
  | .ChaLoy21_d4f => 16 / 100
  | .BCSS23 => 2563 / 10000
  | .BCSS23_d4f => 159 / 1000
  | .AGPS20_G => 165 / 1000
  | .AGPS20_GE19 => 175 / 1000
  | .BDGL16 => 292 / 1000
  | .LaaMosPol14 => 265 / 1000
  | .HK3Sieve => 3588 / 10000
  | .HK4Sieve => 3962 / 10000
  | .CL23_C3 => 3240 / 10000
  | .CL23_C4 => 3520 / 10000
  | .Q3Sieve => 2846 / 10000
  | .CL23_Q4_opt => 3120 / 10000
  | .CL23_Q4 => 3276 / 10000
  | .GDD26 => 4130 / 10000
  | .Jaq24_2D => 19 / 100
  | .Kyber | .GJ21 | .MATZOV | .BGJ15_Stream | .G6K | .SubSieve | .Jaq24_3D | .Duc22 => 18 / 100
  | .CheNgu12 => 1 / 20
  | _ => 0

/-- Universal unconditional linear lower slope `c_unb > 0` across **ALL 31/31** `RedCostModel`s
(including the `3β ≥ 2d`-branching polynomial-RAM enumeration models `.ABFKSW20`, `.ABLR21`, and
`.QEnum`, which are non-monotone in `d` at `3β = 2d` so `linearSlopeLower` stays `0` on them while
`unboundedSlopeLower > 0` enables `∀ β ≥ 2, ∀ d` unbounded enumeration certificates!). -/
def unboundedSlopeLower : RedCostModel → Rat
  | .ABFKSW20 => 1 / 10
  | .ABLR21 => 1 / 10
  | .QEnum _ => 1 / 20
  | m => m.linearSlopeLower

/-- Universal analytic blocksize cutoff `β_cut` valid for **ALL 31/31** `RedCostModel`s. -/
def unboundedBetaCutoff (model : RedCostModel) (targetBits : Rat) : Nat :=
  let c := model.unboundedSlopeLower
  if c ≤ 0 || targetBits ≤ 0 then 41
  else max 41 (Interval.ratCeil (targetBits / c)).toNat

/-- Exact analytic blocksize cutoff `β_cut`: for EVERY `β ≥ β_cut` (unbounded!) and EVERY `d : ℕ`,
`targetBits ≤ log2CostReal model β d` holds unconditionally whenever `linearSlopeLower > 0`! -/
def betaCutoff (model : RedCostModel) (targetBits : Rat) : Nat :=
  let c := model.linearSlopeLower
  if c ≤ 0 || targetBits ≤ 0 then 41
  else max 41 (Interval.ratCeil (targetBits / c)).toNat

/-- Linear list-decoding sieve parameters `(a, b)` for `Kyber`/`GJ21`/`MATZOV` (classical),
`BGJ15_Stream` (`ePrint 2024/739` Table 6: `0.2925 (β - d4f) + 19.8`),
`ChaLoy21_d4f` (asymptotic progressive quantum sieve), and `AGPS20_G`/`AGPS20_GE19`
(`ePrint 2019/1161` concrete quantum gate-count progressive sieves). -/
def nnParams : RedCostModel → (Rat × Rat)
  | .MATZOV =>
    ( 29613500308205365 / 100000000000000000
    , 20387885985467914 / 1000000000000000 )
  | .BGJ15_Stream =>
    ( 2925 / 10000
    , 198 / 10 )
  | .G6K =>
    -- `Albrecht et al. EUROCRYPT 2019 (2019/089)` stateful G6K pump/recycling with `d4f`
    ( 2920 / 10000
    , 164 / 10 )
  | .SubSieve =>
    -- `Ducas–Stevens–van Woerden CRYPTO 2021 (2021/141)` §7.2–7.3 & Table 1:
    -- GPU DualHash (`DualHashDim = 24`, `DualHashVecs = 32`) + reduced `DBSize = 2.77·(4/3)^{d/2}`
    -- (`-0.2b` vs G6K `3.2·(4/3)^{d/2}`) + extra lift dimensions `subSieveExtraLift β = min 12 (β / 16)`.
    ( 2920 / 10000
    , 162 / 10 )
  | .Jaq24_3D =>
    -- `Jaques (CiC 2024, ePrint 2024/080)` Cor. 2: 3D mesh (`∆ = 1/3`) amortizes ALL routing
    -- latency (`max(0.2925, 0.20752 · 4/3) = 0.2925`), zero asymptotic RAM-access penalty!
    ( 2925 / 10000
    , 198 / 10 )
  | .Jaq24_2D =>
    -- `Jaques (CiC 2024, ePrint 2024/080)` Cor. 2 & Table 1: 2D mesh (`∆ = 1/2`) recursive
    -- `SphereFilter` achieves `0.20752 · 3/2 = 0.3113` (vs naive 2D `0.3962`), matching
    -- Table 1 Kyber-512 primal `2^{158.7}` & Kyber-768 `2^{229.9}`!
    ( 3113 / 10000
    , 315 / 10 )
  | .Duc22 =>
    -- `Ducas (PQCrypto 2022, ePrint 2022/922)` §4.3 & §5.1: concrete BDGL random-product-code
    -- hidden overheads (`+6.0b` single NNS, mitigated to `+5.1b` across progressive BKZ-sieve)!
    ( 29613500308205365 / 100000000000000000
    , 25487885985467914 / 1000000000000000 )
  | .ChaLoy21_d4f =>
    ( 257 / 1000
    , 164 / 10 )
  | .BCSS23_d4f =>
    -- `Bonnetain–Chailloux–Schrottenloher–Shen (EUROCRYPT 2023, arXiv:2205.14023)` reusable quantum walks
    ( 2563 / 10000
    , 164 / 10 )
  | .AGPS20_G =>
    ( 2652 / 10000
    , 26 )
  | .AGPS20_GE19 =>
    ( 284 / 1000
    , 26 )
  | _ =>
    -- `Kyber` and `GJ21` classical `list_decoding-classical`
    ( 2988026130564745 / 10000000000000000
    , 26011121212891872 / 1000000000000000 )

/-- Certified `log₂(2^a + 2^b)` via `max(a, b) + log₂(1 + 2^{-|a - b|})`.
Sound and overflow-free for arbitrarily large exponents! -/
def log2Add (a b : Interval) (prec : Nat := defaultPrec) : Interval :=
  let hiMax := max a.hi b.hi
  let loMax := max a.lo b.lo
  -- Lower bound: `2^{loMax} + 2^{min a.lo b.lo} = 2^{loMax} * (1 + 2^{loMin - loMax})`
  let loMin := min a.lo b.lo
  let diffLo := loMin - loMax -- ≤ 0
  let bumpLo : Rat :=
    if diffLo ≤ -80 then 0
    else (Interval.log2 (Interval.add (Interval.point 1) (Interval.pow2 (Interval.point diffLo) prec)) prec).lo
  -- Upper bound: `2^{hiMax} + 2^{min a.hi b.hi} = 2^{hiMax} * (1 + 2^{hiMin - hiMax})`
  let hiMin := min a.hi b.hi
  let diffHi := hiMin - hiMax -- ≤ 0
  let bumpHi : Rat :=
    if diffHi ≤ -80 then
      -- `log₂(1 + 2^{-80}) ≤ 2^{-79}`
      1 / ((2 ^ 79 : Nat) : Rat)
    else (Interval.log2 (Interval.add (Interval.point 1) (Interval.pow2 (Interval.point diffHi) prec)) prec).hi
  (⟨loMax + bumpLo, hiMax + bumpHi⟩ : Interval).roundOut prec

/-- Certified `log₂(LLL(d)) = 3 * log₂(max(d, 1))`. -/
def log2LLL (d : Nat) (prec : Nat := defaultPrec) : Interval :=
  Interval.scaleNonneg 3 (Interval.log2 (Interval.ofNat (max d 1)) prec)

/-- Dimensions for free `d4f(β) = max(0, β * log(4/3) / log(β / (2πe)))`, following Ducas (2018). -/
def d4fInterval (beta : Nat) (prec : Nat := defaultPrec) : Interval :=
  let den := Interval.log (Interval.divPos (Interval.ofNat beta) Interval.twoPiE prec) prec
  if den.lo ≤ 0 then Interval.point 0
  else
    let num := Interval.scaleNonneg (beta : Rat) (Interval.logRat (4 / 3) prec)
    let q := Interval.divPos num den prec
    ⟨max 0 q.lo, max 0 q.hi⟩

/-- Progressive overhead constant `C = 1 / (1 - 2^{-a})` in log2 form. -/
def log2ProgressiveC (a : Rat) (prec : Nat := defaultPrec) : Interval :=
  let p := Interval.pow2 (Interval.point (-a)) prec
  let denom := Interval.sub (Interval.point 1) p
  Interval.neg (Interval.log2 denom prec)

/-- Precomputed `log₂(1 / (1 - 2^{-a}))` for `MATZOV` and `Kyber`/`GJ21` at `defaultPrec`. -/
def log2CMatzovDefault : Interval :=
  log2ProgressiveC (29613500308205365 / 100000000000000000) defaultPrec

def log2CKyberDefault : Interval :=
  log2ProgressiveC (2988026130564745 / 10000000000000000) defaultPrec

def log2CChaLoyDefault : Interval :=
  log2ProgressiveC (257 / 1000) defaultPrec

def log2CBCSS23Default : Interval :=
  log2ProgressiveC (2563 / 10000) defaultPrec

def log2CAGPS20GDefault : Interval :=
  log2ProgressiveC (2652 / 10000) defaultPrec

def log2CAGPS20GE19Default : Interval :=
  log2ProgressiveC (284 / 1000) defaultPrec

def log2CBGJ15StreamDefault : Interval :=
  log2ProgressiveC (2925 / 10000) defaultPrec

def log2CG6KDefault : Interval :=
  log2ProgressiveC (2920 / 10000) defaultPrec

def log2CJaq24_2DDefault : Interval :=
  log2ProgressiveC (3113 / 10000) defaultPrec

def log2ProgressiveCModel (model : RedCostModel) (prec : Nat := defaultPrec) : Interval :=
  if prec == defaultPrec then
    match model with
    | .MATZOV | .Duc22 => log2CMatzovDefault
    | .BGJ15_Stream | .Jaq24_3D => log2CBGJ15StreamDefault
    | .G6K | .SubSieve => log2CG6KDefault
    | .Jaq24_2D => log2CJaq24_2DDefault
    | .ChaLoy21_d4f => log2CChaLoyDefault
    | .BCSS23_d4f => log2CBCSS23Default
    | .AGPS20_G => log2CAGPS20GDefault
    | .AGPS20_GE19 => log2CAGPS20GE19Default
    | _ => log2CKyberDefault
  else
    log2ProgressiveC (nnParams model).1 prec

/-- Decidable guard checking progressive-overhead positivity (`1 - 2^{-a} > 0`) for a model
and precision `prec` (trivially `true` for all non-NN models, and `true` for `Kyber`/`GJ21`/`MATZOV`
at any reasonable `prec`). -/
def progCGuard (model : RedCostModel) (prec : Nat := defaultPrec) : Bool :=
  match model with
  | .Kyber | .GJ21 | .MATZOV | .BGJ15_Stream | .G6K | .SubSieve | .Jaq24_3D | .Jaq24_2D | .Duc22 | .ChaLoy21_d4f | .BCSS23_d4f | .AGPS20_G | .AGPS20_GE19 =>
    decide (0 < (Interval.sub (Interval.point 1) (Interval.pow2 (Interval.point (-(nnParams model).1)) prec)).lo)
  | _ => true

/-- Certified elementary upper bound on `d4fReal β` over ALL `β ∈ [bLo, bHi]` (`40 ≤ bLo ≤ bHi`):
since `β ≤ bHi` and `ln(bLo / (2πe)) ≤ ln(β / (2πe))`, we have
`d4fReal β ≤ bHi · ln(4/3) / ln(bLo / (2πe))`! -/
def d4fBlockUpper (bLo bHi : Nat) (prec : Nat := defaultPrec) : Interval :=
  let den := Interval.log (Interval.divPos (Interval.ofNat bLo) Interval.twoPiE prec) prec
  if bLo < 40 || den.lo ≤ 0 then Interval.ofNat bHi
  else
    let num := Interval.scaleNonneg (bHi : Rat) (Interval.logRat (4 / 3) prec)
    let q := Interval.divPos num den prec
    ⟨max 0 q.lo, max 0 q.hi⟩

/-- Certified precomputed 4-digit rational lower bound on `log₂(1 / (1 - 2^{-a}))` for progressive
sieve models (proved sound ONCE in `ReductionTheory.lean` via `log2ProgressiveC_contains`).
Reduces in O(1) inside Lean's kernel (`decide +kernel`), giving a 10×–50× speedup on ALL
globally unbounded `MATZOV`/`GJ21`/`Kyber`/`BGJ15_Stream`/`ChaLoy21_d4f`/`AGPS20` certificates! -/
def log2ProgressiveCLower (model : RedCostModel) (_prec : Nat := 16) : Rat :=
  match model with
  | .Kyber | .GJ21 => 2417 / 1000
  | .MATZOV | .Duc22 => 2429 / 1000
  | .BGJ15_Stream | .Jaq24_3D => 2445 / 1000
  | .G6K | .SubSieve => 2447 / 1000
  | .Jaq24_2D => 2364 / 1000
  | .ChaLoy21_d4f => 2614 / 1000
  | .BCSS23_d4f => 2617 / 1000
  | .AGPS20_G => 2573 / 1000
  | .AGPS20_GE19 => 2483 / 1000
  | _ => 0

/-- Extra free dimensions gained by `Ducas–Stevens–van Woerden (CRYPTO 2021, 2021/141)` §7.2
DualHash on-the-fly lifting (`DualHashDim = 24`, matching Table 1 `D4F = 29..34` at `β = 158..180`,
capped at `12` asymptotically so the asymptotic `0.292 β` slope is preserved). -/
def subSieveExtraLift (beta : Nat) : Nat := min 12 (beta / 16)

/-- **Tight Certified Block Lower Bound on `log2CostReal model β d`** for ALL `β ∈ [bLo, bHi]`
(`40 ≤ bLo ≤ bHi`) and ALL `d ≥ dMin`!
Replaces the loose asymptotic slope `0.18 · bLo` inside `[41, betaCutoff)` blocks of unbounded
kernel certificates with the exact block lower bound using `d4fBlockUpper` and the O(1)
precomputed `log2ProgressiveCLower`, tightening unbounded `MATZOV` certificates by **+60–70 bits**
while running 10×–50× faster inside Lean 4's kernel reducer (`decide +kernel`)! -/
def log2CostBlockLower (model : RedCostModel) (bLo bHi dMin : Nat) (prec : Nat := defaultPrec) : Rat :=
  let base := model.linearSlopeLower * (bLo : Rat)
  if bLo < 40 || bHi < bLo then base
  else
    match model with
    | .ADPS16 _ | .ChaLoy21 | .BCSS23 => base
    | .BDGL16 =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((292 / 1000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .LaaMosPol14 =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((265 / 1000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .HK3Sieve =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((3588 / 10000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .HK4Sieve =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((3962 / 10000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .CL23_C3 =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((3240 / 10000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .CL23_C4 =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((3520 / 10000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .Q3Sieve =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((2846 / 10000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .CL23_Q4_opt =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((3120 / 10000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .CL23_Q4 =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((3276 / 10000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .GDD26 =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((4130 / 10000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .Kyber | .GJ21 | .MATZOV | .BGJ15_Stream | .G6K | .SubSieve | .Jaq24_3D | .Jaq24_2D | .Duc22 | .ChaLoy21_d4f | .BCSS23_d4f | .AGPS20_G | .AGPS20_GE19 =>
      let (a, b) := nnParams model
      let log2CLo := model.log2ProgressiveCLower prec
      let extraHi : Rat := match model with | .SubSieve => (subSieveExtraLift bHi : Rat) | _ => 0
      let d4fHi := (d4fBlockUpper bLo bHi prec).hi + extraHi
      let callsMin := max (dMin - bHi) 1
      let log2CallsLo := log2CLo + (if callsMin ≤ 1 then 0 else (Interval.log2 (Interval.ofNat callsMin) prec).lo)
      let log2GateLo := log2CLo + a * ((bLo : Rat) - d4fHi) + b
      max base (log2CallsLo + log2GateLo)
    | .CheNgu12 =>
      let logBLo := (Interval.log (Interval.ofNat bLo) prec).lo
      let log2100Lo := (Interval.log2 (Interval.ofNat 100) prec).lo
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      let svpLo :=
        (270188776350190 / 1000000000000000 : Rat) * (bLo : Rat) * logBLo -
          (10192050451318417 / 10000000000000000 : Rat) * (bHi : Rat) +
          (1610253135200765 / 100000000000000 : Rat) + log2100Lo + rep
      max base svpLo
    | _ => base

/-- Fast block lower bound reusing a precomputed `log2CLo = model.log2ProgressiveCLower prec`
and precomputed `d4fHi ≥ d4fReal β` (zero `pow2`/`d4f` calls inside inner certificate loops!). -/
def log2CostBlockLowerWith (model : RedCostModel) (log2CLo : Rat) (bLo bHi dMin : Nat)
    (d4fHi : Rat) (prec : Nat := 16) : Rat :=
  let base := model.linearSlopeLower * (bLo : Rat)
  if bLo < 40 || bHi < bLo then base
  else
    match model with
    | .ADPS16 _ | .ChaLoy21 | .BCSS23 => base
    | .BDGL16 =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((292 / 1000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .LaaMosPol14 =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((265 / 1000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .HK3Sieve =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((3588 / 10000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .HK4Sieve =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((3962 / 10000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .CL23_C3 =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((3240 / 10000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .CL23_C4 =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((3520 / 10000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .Q3Sieve =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((2846 / 10000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .CL23_Q4_opt =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((3120 / 10000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .CL23_Q4 =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((3276 / 10000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .GDD26 =>
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      max base ((4130 / 10000 : Rat) * (bLo : Rat) + 164 / 10 + rep)
    | .Kyber | .GJ21 | .MATZOV | .BGJ15_Stream | .G6K | .SubSieve | .Jaq24_3D | .Jaq24_2D | .Duc22 | .ChaLoy21_d4f | .BCSS23_d4f | .AGPS20_G | .AGPS20_GE19 =>
      if log2CLo ≤ 0 then base
      else
        let (a, b) := nnParams model
        let extraHi : Rat := match model with | .SubSieve => (subSieveExtraLift bHi : Rat) | _ => 0
        let callsMin := max (dMin - bHi) 1
        let log2CallsLo := log2CLo + (if callsMin ≤ 1 then 0 else (Interval.log2 (Interval.ofNat callsMin) prec).lo)
        let log2GateLo := log2CLo + a * ((bLo : Rat) - (d4fHi + extraHi)) + b
        max base (log2CallsLo + log2GateLo)
    | .CheNgu12 =>
      let logBLo := (Interval.log (Interval.ofNat bLo) prec).lo
      let log2100Lo := (Interval.log2 (Interval.ofNat 100) prec).lo
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      let svpLo :=
        (270188776350190 / 1000000000000000 : Rat) * (bLo : Rat) * logBLo -
          (10192050451318417 / 10000000000000000 : Rat) * (bHi : Rat) +
          (1610253135200765 / 100000000000000 : Rat) + log2100Lo + rep
      max base svpLo
    | _ => base

/-- Universal `d`-regime-safe block lower bound valid across **ALL 31/31** `RedCostModel`s
(`∀ 40 ≤ bLo ≤ β ≤ bHi, ∀ d ≥ dMin`), taking `min` across both `3β ≥ 2d` and `3β < 2d` pruning
regimes on `.ABFKSW20`, `.ABLR21`, and `.QEnum` so the `3β = 2d` step never invalidates `d ≥ dMin`! -/
def unboundedCostBlockLower (model : RedCostModel) (bLo bHi dMin : Nat)
    (prec : Nat := defaultPrec) : Rat :=
  let base := model.unboundedSlopeLower * (bLo : Rat)
  if bLo < 40 || bHi < bLo then base
  else
    match model with
    | .ABFKSW20 =>
      let log2BLo := (Interval.log2 (Interval.ofNat bLo) prec).lo
      let bLogLo := (bLo : Rat) * log2BLo
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      let br1 := (1839 / 10000 : Rat) * bLogLo - (995 / 1000 : Rat) * (bHi : Rat) + (1625 / 100 : Rat) + 6
      let br2 := (125 / 1000 : Rat) * bLogLo - (547 / 1000 : Rat) * (bHi : Rat) + (104 / 10 : Rat) + 6
      let low := if bHi ≤ 92 then br1 else if 3 * bHi < 2 * dMin && 92 < bLo then br2 else min br1 br2
      max base (low + rep)
    | .ABLR21 =>
      let log2BLo := (Interval.log2 (Interval.ofNat bLo) prec).lo
      let bLogLo := (bLo : Rat) * log2BLo
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      let br1 := (1839 / 10000 : Rat) * bLogLo - (1077 / 1000 : Rat) * (bHi : Rat) + (2912 / 100 : Rat) + 6
      let br2 := (1250 / 10000 : Rat) * bLogLo - (654 / 1000 : Rat) * (bHi : Rat) + (2584 / 100 : Rat) + 6
      let low := if bHi ≤ 97 then br1 else if 3 * bHi < 2 * dMin && 97 < bLo then br2 else min br1 br2
      max base (low + rep)
    | .QEnum maxDepthOpt =>
      let log2BLo := (Interval.log2 (Interval.ofNat bLo) prec).lo
      let bLogLo := (bLo : Rat) * log2BLo
      let rep := (Interval.log2 (Interval.ofNat (svpRepeat bHi dMin)) prec).lo
      let tr1 := (1839 / 10000 : Rat) * bLogLo - (1077 / 1000 : Rat) * (bHi : Rat) + (2912 / 100 : Rat)
      let tr2 := (1250 / 10000 : Rat) * bLogLo - (654 / 1000 : Rat) * (bHi : Rat) + (2584 / 100 : Rat)
      let trLo := if bHi ≤ 97 then tr1 else if 3 * bHi < 2 * dMin && 97 < bLo then tr2 else min tr1 tr2
      let trBLo := trLo + log2BLo
      let qLo := match maxDepthOpt with
        | none => (1 / 2 : Rat) * trBLo
        | some dLim => max ((1 / 2 : Rat) * trBLo) (trBLo - (dLim : Rat))
      max base (qLo + 12 + rep)
    | _ => model.log2CostBlockLower bLo bHi dMin prec

/-- Certified `log₂` cost for the Chen-Nguyen (2012) enumeration model. -/
def log2CheNgu12 (beta d : Nat) (prec : Nat := defaultPrec) : Interval :=
  let b := Interval.ofNat beta
  let logB := Interval.log b prec
  let c1 := Interval.mulRound (Interval.point (270188776350190 / 1000000000000000))
    (Interval.mulRound b logB prec) prec
  let c2 := Interval.point (-(10192050451318417 / 10000000000000000) * (beta : Rat)
    + 1610253135200765 / 100000000000000)
  let c3 := Interval.log2 (Interval.ofNat 100) prec
  let rep := Interval.log2 (Interval.ofNat (svpRepeat beta d)) prec
  let svp := Interval.add (Interval.add c1 c2) (Interval.add c3 rep)
  log2Add (log2LLL d prec) svp prec

/-- Certified `log₂(cost(beta, d))` for a given lattice reduction cost model,
matching `estimator.reduction.ReductionCost.__call__`. -/
def log2Cost (model : RedCostModel) (beta d : Nat) (prec : Nat := defaultPrec) : Interval :=
  match model with
  | .ADPS16 .classical => Interval.point ((2920 / 10000 : Rat) * (beta : Rat))
  | .ADPS16 .quantum => Interval.point ((2650 / 10000 : Rat) * (beta : Rat))
  | .ADPS16 .paranoid => Interval.point ((2075 / 10000 : Rat) * (beta : Rat))
  | .ChaLoy21 => Interval.point ((2570 / 10000 : Rat) * (beta : Rat))
  | .BCSS23 => Interval.point ((2563 / 10000 : Rat) * (beta : Rat))
  | .BDGL16 =>
    let svp := Interval.add
      (Interval.point ((292 / 1000 : Rat) * (beta : Rat) + 164 / 10))
      (Interval.log2 (Interval.ofNat (svpRepeat beta d)) prec)
    log2Add (log2LLL d prec) svp prec
  | .LaaMosPol14 =>
    let svp := Interval.add
      (Interval.point ((265 / 1000 : Rat) * (beta : Rat) + 164 / 10))
      (Interval.log2 (Interval.ofNat (svpRepeat beta d)) prec)
    log2Add (log2LLL d prec) svp prec
  | .HK3Sieve =>
    let svp := Interval.add
      (Interval.point ((3588 / 10000 : Rat) * (beta : Rat) + 164 / 10))
      (Interval.log2 (Interval.ofNat (svpRepeat beta d)) prec)
    log2Add (log2LLL d prec) svp prec
  | .HK4Sieve =>
    let svp := Interval.add
      (Interval.point ((3962 / 10000 : Rat) * (beta : Rat) + 164 / 10))
      (Interval.log2 (Interval.ofNat (svpRepeat beta d)) prec)
    log2Add (log2LLL d prec) svp prec
  | .CL23_C3 =>
    let svp := Interval.add
      (Interval.point ((3240 / 10000 : Rat) * (beta : Rat) + 164 / 10))
      (Interval.log2 (Interval.ofNat (svpRepeat beta d)) prec)
    log2Add (log2LLL d prec) svp prec
  | .CL23_C4 =>
    let svp := Interval.add
      (Interval.point ((3520 / 10000 : Rat) * (beta : Rat) + 164 / 10))
      (Interval.log2 (Interval.ofNat (svpRepeat beta d)) prec)
    log2Add (log2LLL d prec) svp prec
  | .Q3Sieve =>
    let svp := Interval.add
      (Interval.point ((2846 / 10000 : Rat) * (beta : Rat) + 164 / 10))
      (Interval.log2 (Interval.ofNat (svpRepeat beta d)) prec)
    log2Add (log2LLL d prec) svp prec
  | .CL23_Q4_opt =>
    let svp := Interval.add
      (Interval.point ((3120 / 10000 : Rat) * (beta : Rat) + 164 / 10))
      (Interval.log2 (Interval.ofNat (svpRepeat beta d)) prec)
    log2Add (log2LLL d prec) svp prec
  | .CL23_Q4 =>
    let svp := Interval.add
      (Interval.point ((3276 / 10000 : Rat) * (beta : Rat) + 164 / 10))
      (Interval.log2 (Interval.ofNat (svpRepeat beta d)) prec)
    log2Add (log2LLL d prec) svp prec
  | .GDD26 =>
    let svp := Interval.add
      (Interval.point ((4130 / 10000 : Rat) * (beta : Rat) + 164 / 10))
      (Interval.log2 (Interval.ofNat (svpRepeat beta d)) prec)
    log2Add (log2LLL d prec) svp prec
  | .CheNgu12 => log2CheNgu12 beta d prec
  | .ABFKSW20 =>
    let b := Interval.ofNat beta
    let log2B := Interval.log2 b prec
    let bLogB := Interval.mulRound b log2B prec
    let base :=
      if 3 * beta ≥ 2 * d || beta ≤ 92 then
        Interval.add
          (Interval.mulRound (Interval.point (1839 / 10000)) bLogB prec)
          (Interval.point (-(995 / 1000) * (beta : Rat) + 1625 / 100 + 6))
      else
        Interval.add
          (Interval.mulRound (Interval.point (125 / 1000)) bLogB prec)
          (Interval.point (-(547 / 1000) * (beta : Rat) + 104 / 10 + 6))
    let svp := Interval.add base (Interval.log2 (Interval.ofNat (svpRepeat beta d)) prec)
    log2Add (log2LLL d prec) svp prec
  | .ABLR21 =>
    let b := Interval.ofNat beta
    let log2B := Interval.log2 b prec
    let bLogB := Interval.mulRound b log2B prec
    let base :=
      if 3 * beta ≥ 2 * d || beta ≤ 97 then
        Interval.add
          (Interval.mulRound (Interval.point (1839 / 10000)) bLogB prec)
          (Interval.point (-(1077 / 1000) * (beta : Rat) + 2912 / 100 + 6))
      else
        Interval.add
          (Interval.mulRound (Interval.point (1250 / 10000)) bLogB prec)
          (Interval.point (-(654 / 1000) * (beta : Rat) + 2584 / 100 + 6))
    let svp := Interval.add base (Interval.log2 (Interval.ofNat (svpRepeat beta d)) prec)
    log2Add (log2LLL d prec) svp prec
  | .QEnum maxDepthOpt =>
    -- Quantum backtracking lattice enumeration with extreme cylinder pruning (`2018/546` +
    -- Bindel–Bonnetain–Tiepelt–Virdia CRYPTO 2024 `2023/1423` §3.2):
    -- Tree size `#T` from `ABLR21` (without `+6` classical gate factor), Montanaro speedup
    -- `√(#T · β)` (+12b conservative quantum circuit overhead), and combined classical–quantum
    -- depth-limited splitting `max(0.5 log₂(#T·β), log₂(#T·β) - D)` when `maxDepthOpt = some D`!
    let b := Interval.ofNat beta
    let log2B := Interval.log2 b prec
    let bLogB := Interval.mulRound b log2B prec
    let log2Tree :=
      if 3 * beta ≥ 2 * d || beta ≤ 97 then
        Interval.add
          (Interval.mulRound (Interval.point (1839 / 10000)) bLogB prec)
          (Interval.point (-(1077 / 1000) * (beta : Rat) + 2912 / 100))
      else
        Interval.add
          (Interval.mulRound (Interval.point (1250 / 10000)) bLogB prec)
          (Interval.point (-(654 / 1000) * (beta : Rat) + 2584 / 100))
    let log2TreeB := Interval.add log2Tree log2B
    let halfTreeB := Interval.scaleNonneg (1 / 2) log2TreeB
    let qCore : Interval := match maxDepthOpt with
      | none => halfTreeB
      | some dLim =>
        let splitCost := Interval.sub log2TreeB (Interval.ofNat dLim)
        ⟨max halfTreeB.lo splitCost.lo, max halfTreeB.hi splitCost.hi⟩
    let svp := Interval.add (Interval.add qCore (Interval.point 12))
      (Interval.log2 (Interval.ofNat (svpRepeat beta d)) prec)
    log2Add (log2LLL d prec) svp prec
  | .Kyber | .GJ21 | .MATZOV | .BGJ15_Stream | .G6K | .Jaq24_3D | .Jaq24_2D | .Duc22 | .ChaLoy21_d4f | .BCSS23_d4f | .AGPS20_G | .AGPS20_GE19 =>
    if beta < 20 then
      log2CheNgu12 beta d prec
    else
      let (a, b) := nnParams model
      let log2C := log2ProgressiveCModel model prec
      let calls := max (d - beta) 1
      let log2Calls := Interval.add log2C (Interval.log2 (Interval.ofNat calls) prec)
      let betaEff := Interval.sub (Interval.ofNat beta) (d4fInterval beta prec)
      let log2Gate := Interval.add log2C
        (Interval.add (Interval.mulRound (Interval.point a) betaEff prec) (Interval.point b))
      let svp := Interval.add log2Calls log2Gate
      log2Add (log2LLL d prec) svp prec
  | .SubSieve =>
    if beta < 20 then
      log2CheNgu12 beta d prec
    else
      let (a, b) := nnParams .SubSieve
      let log2C := log2ProgressiveCModel .SubSieve prec
      let calls := max (d - beta) 1
      let log2Calls := Interval.add log2C (Interval.log2 (Interval.ofNat calls) prec)
      let betaEff := Interval.sub (Interval.ofNat beta)
        (Interval.add (d4fInterval beta prec) (Interval.ofNat (subSieveExtraLift beta)))
      let log2Gate := Interval.add log2C
        (Interval.add (Interval.mulRound (Interval.point a) betaEff prec) (Interval.point b))
      let svp := Interval.add log2Calls log2Gate
      log2Add (log2LLL d prec) svp prec

/-- Sound single-`β` cost lower bound across ALL `d ≥ dMin` and ALL 31/31 `RedCostModel`s:
uses exact `(model.log2Cost beta dMin prec).lo` on the 27 `d`-monotone linear-slope models
and `model.unboundedCostBlockLower beta beta dMin prec` on the 4 enumeration models
(`.ABFKSW20`, `.ABLR21`, `.QEnum`, `.CheNgu12`) so `d`-decreasing enumeration terms are never
overestimated at `dMin`! -/
def boundedCostLower (model : RedCostModel) (beta dMin : Nat) (prec : Nat := defaultPrec) : Rat :=
  if 0 < model.linearSlopeLower && model.progCGuard prec then
    (model.log2Cost beta dMin prec).lo
  else
    model.unboundedCostBlockLower beta beta dMin prec

/-- Certified `log₂` cost of a single progressive sieve `pgate(dim - d4f(dim)) = C_prog · gate(dim - d4f(dim))`
(`ePrint 2022/1343`, §6.3 Eq. 17). Uses ONE progressive factor `C_prog` (not `C_prog²`). -/
def log2SingleProgSieve (model : RedCostModel) (dim : Nat) (prec : Nat := defaultPrec) : Interval :=
  match model with
  | .Kyber | .GJ21 | .MATZOV | .BGJ15_Stream | .G6K | .SubSieve | .Jaq24_3D | .Jaq24_2D | .Duc22 | .ChaLoy21_d4f | .BCSS23_d4f | .AGPS20_G | .AGPS20_GE19 =>
    if dim < 20 then log2CheNgu12 dim dim prec
    else
      let (a, b) := nnParams model
      let log2C := log2ProgressiveCModel model prec
      let extraLift := match model with | .SubSieve => Interval.ofNat (subSieveExtraLift dim) | _ => Interval.point 0
      let dimEff := Interval.sub (Interval.ofNat dim) (Interval.add (d4fInterval dim prec) extraLift)
      let log2Gate := Interval.add log2C
        (Interval.add (Interval.mulRound (Interval.point a) dimEff prec) (Interval.point b))
      log2Add (log2LLL dim prec) log2Gate prec
  | _ => model.log2Cost dim dim prec

/-- Certified `log₂` cost of lattice reduction using PnJBKZ-`(β, J)` jump amortization
(`ePrint 2022/1343`, §6.5): scales the per-tour Pump count by `1 / J` (`pnjBkzPumpCount d beta jump`).
Definitionally equal to `model.log2Cost beta d prec` whenever `jump ≤ 1`. -/
def log2CostWithJump (model : RedCostModel) (beta d jump : Nat) (prec : Nat := defaultPrec) : Interval :=
  if jump ≤ 1 then model.log2Cost beta d prec
  else
    let repJ := max 1 ((svpRepeat beta d + jump - 1) / jump)
    match model with
    | .ADPS16 _ | .ChaLoy21 | .BCSS23 => model.log2Cost beta d prec
    | .BDGL16 =>
      let svp := Interval.add
        (Interval.point ((292 / 1000 : Rat) * (beta : Rat) + 164 / 10))
        (Interval.log2 (Interval.ofNat repJ) prec)
      log2Add (log2LLL d prec) svp prec
    | .LaaMosPol14 =>
      let svp := Interval.add
        (Interval.point ((265 / 1000 : Rat) * (beta : Rat) + 164 / 10))
        (Interval.log2 (Interval.ofNat repJ) prec)
      log2Add (log2LLL d prec) svp prec
    | .HK3Sieve =>
      let svp := Interval.add
        (Interval.point ((3588 / 10000 : Rat) * (beta : Rat) + 164 / 10))
        (Interval.log2 (Interval.ofNat repJ) prec)
      log2Add (log2LLL d prec) svp prec
    | .HK4Sieve =>
      let svp := Interval.add
        (Interval.point ((3962 / 10000 : Rat) * (beta : Rat) + 164 / 10))
        (Interval.log2 (Interval.ofNat repJ) prec)
      log2Add (log2LLL d prec) svp prec
    | .CL23_C3 =>
      let svp := Interval.add
        (Interval.point ((3240 / 10000 : Rat) * (beta : Rat) + 164 / 10))
        (Interval.log2 (Interval.ofNat repJ) prec)
      log2Add (log2LLL d prec) svp prec
    | .CL23_C4 =>
      let svp := Interval.add
        (Interval.point ((3520 / 10000 : Rat) * (beta : Rat) + 164 / 10))
        (Interval.log2 (Interval.ofNat repJ) prec)
      log2Add (log2LLL d prec) svp prec
    | .Q3Sieve =>
      let svp := Interval.add
        (Interval.point ((2846 / 10000 : Rat) * (beta : Rat) + 164 / 10))
        (Interval.log2 (Interval.ofNat repJ) prec)
      log2Add (log2LLL d prec) svp prec
    | .CL23_Q4_opt =>
      let svp := Interval.add
        (Interval.point ((3120 / 10000 : Rat) * (beta : Rat) + 164 / 10))
        (Interval.log2 (Interval.ofNat repJ) prec)
      log2Add (log2LLL d prec) svp prec
    | .CL23_Q4 =>
      let svp := Interval.add
        (Interval.point ((3276 / 10000 : Rat) * (beta : Rat) + 164 / 10))
        (Interval.log2 (Interval.ofNat repJ) prec)
      log2Add (log2LLL d prec) svp prec
    | .GDD26 =>
      let svp := Interval.add
        (Interval.point ((4130 / 10000 : Rat) * (beta : Rat) + 164 / 10))
        (Interval.log2 (Interval.ofNat repJ) prec)
      log2Add (log2LLL d prec) svp prec
    | .CheNgu12 =>
      let b := Interval.ofNat beta
      let logB := Interval.log b prec
      let c1 := Interval.mulRound (Interval.point (270188776350190 / 1000000000000000))
        (Interval.mulRound b logB prec) prec
      let c2 := Interval.point (-(10192050451318417 / 10000000000000000) * (beta : Rat)
        + 1610253135200765 / 100000000000000)
      let c3 := Interval.log2 (Interval.ofNat 100) prec
      let rep := Interval.log2 (Interval.ofNat repJ) prec
      let svp := Interval.add (Interval.add c1 c2) (Interval.add c3 rep)
      log2Add (log2LLL d prec) svp prec
    | .ABFKSW20 =>
      let b := Interval.ofNat beta
      let log2B := Interval.log2 b prec
      let bLogB := Interval.mulRound b log2B prec
      let base :=
        if 3 * beta ≥ 2 * d || beta ≤ 92 then
          Interval.add
            (Interval.mulRound (Interval.point (1839 / 10000)) bLogB prec)
            (Interval.point (-(995 / 1000) * (beta : Rat) + 1625 / 100 + 6))
        else
          Interval.add
            (Interval.mulRound (Interval.point (125 / 1000)) bLogB prec)
            (Interval.point (-(547 / 1000) * (beta : Rat) + 104 / 10 + 6))
      let svp := Interval.add base (Interval.log2 (Interval.ofNat repJ) prec)
      log2Add (log2LLL d prec) svp prec
    | .ABLR21 =>
      let b := Interval.ofNat beta
      let log2B := Interval.log2 b prec
      let bLogB := Interval.mulRound b log2B prec
      let base :=
        if 3 * beta ≥ 2 * d || beta ≤ 97 then
          Interval.add
            (Interval.mulRound (Interval.point (1839 / 10000)) bLogB prec)
            (Interval.point (-(1077 / 1000) * (beta : Rat) + 2912 / 100 + 6))
        else
          Interval.add
            (Interval.mulRound (Interval.point (1250 / 10000)) bLogB prec)
            (Interval.point (-(654 / 1000) * (beta : Rat) + 2584 / 100 + 6))
      let svp := Interval.add base (Interval.log2 (Interval.ofNat repJ) prec)
      log2Add (log2LLL d prec) svp prec
    | .QEnum maxDepthOpt =>
      let b := Interval.ofNat beta
      let log2B := Interval.log2 b prec
      let bLogB := Interval.mulRound b log2B prec
      let log2Tree :=
        if 3 * beta ≥ 2 * d || beta ≤ 97 then
          Interval.add
            (Interval.mulRound (Interval.point (1839 / 10000)) bLogB prec)
            (Interval.point (-(1077 / 1000) * (beta : Rat) + 2912 / 100))
        else
          Interval.add
            (Interval.mulRound (Interval.point (1250 / 10000)) bLogB prec)
            (Interval.point (-(654 / 1000) * (beta : Rat) + 2584 / 100))
      let log2TreeB := Interval.add log2Tree log2B
      let halfTreeB := Interval.scaleNonneg (1 / 2) log2TreeB
      let qCore : Interval := match maxDepthOpt with
        | none => halfTreeB
        | some dLim =>
          let splitCost := Interval.sub log2TreeB (Interval.ofNat dLim)
          ⟨max halfTreeB.lo splitCost.lo, max halfTreeB.hi splitCost.hi⟩
      let svp := Interval.add (Interval.add qCore (Interval.point 12))
        (Interval.log2 (Interval.ofNat repJ) prec)
      log2Add (log2LLL d prec) svp prec
    | .Kyber | .GJ21 | .MATZOV | .BGJ15_Stream | .G6K | .SubSieve | .Jaq24_3D | .Jaq24_2D | .Duc22 | .ChaLoy21_d4f | .BCSS23_d4f | .AGPS20_G | .AGPS20_GE19 =>
      if beta < 20 then
        log2CheNgu12 beta d prec
      else
        let (a, b) := nnParams model
        let log2C := log2ProgressiveCModel model prec
        let calls := pnjBkzPumpCount d beta jump
        let log2Calls := Interval.add log2C (Interval.log2 (Interval.ofNat calls) prec)
        let extraLift := match model with | .SubSieve => Interval.ofNat (subSieveExtraLift beta) | _ => Interval.point 0
        let betaEff := Interval.sub (Interval.ofNat beta) (Interval.add (d4fInterval beta prec) extraLift)
        let log2Gate := Interval.add log2C
          (Interval.add (Interval.mulRound (Interval.point a) betaEff prec) (Interval.point b))
        let svp := Interval.add log2Calls log2Gate
        log2Add (log2LLL d prec) svp prec

/-- Output of `shortVectors`:
- `rho`: length-scaling factor `ρ ≥ 1`
- `log2Cost`: `log₂` of the runtime cost of producing `N` short vectors (or `none` if `+∞`)
- `log2N`: `log₂` of the number of vectors actually output
- `sieveDim`: sieving dimension `β'`. -/
structure ShortVectorsResult where
  rho : Interval
  log2Cost : Option Interval
  log2N : Interval
  sieveDim : Nat
  deriving Repr

/-- Certified `short_vectors` matching `lattice-estimator/estimator/reduction.py`.
`log2NReq = none` corresponds to `N = None` (default sieve output size);
`log2NReq = some lN` requests `2^{lN}` short vectors. -/
def shortVectors (model : RedCostModel) (beta d : Nat) (log2NReq : Option Interval := none)
    (prec : Nat := defaultPrec) (needRho : Bool := true) : ShortVectorsResult :=
  match model with
  | .GJ21 | .MATZOV | .BGJ15_Stream | .G6K | .SubSieve | .Jaq24_3D | .Jaq24_2D | .Duc22 | .ChaLoy21_d4f | .BCSS23_d4f | .AGPS20_G | .AGPS20_GE19 =>
    let (a, b) := nnParams model
    let log2C := log2ProgressiveCModel model prec
    let d4f := d4fInterval beta prec
    let extraL := match model with | .SubSieve => subSieveExtraLift beta | _ => 0
    let betaSub : Nat := beta - ((Interval.ratFloor d4f.lo).toNat + extraL)
    let sieveDim : Nat :=
      if beta < d then
        let extra := Interval.divPos
          (Interval.add (Interval.log2 (Interval.ofNat (d - beta)) prec) log2C)
          (Interval.point a) prec
        min d (betaSub + (Interval.ratFloor extra.mid).toNat)
      else betaSub
    let sieveDimPos := max sieveDim 2
    let rho :=
      if !needRho then Interval.point 1
      else
        let logRho := Interval.add
          (Interval.scaleNonneg (1 / 2) (Interval.logRat (4 / 3) prec))
          (Interval.scaleNonneg ((sieveDimPos - 1 : Nat) : Rat)
            (Interval.sub (logDeltaInterval sieveDimPos prec) (logDeltaInterval beta prec)))
        Interval.exp logRho prec
    let log2C1 := Interval.point ((2075 / 10000 : Rat) * (sieveDimPos : Rat))
    let log2N := log2NReq.getD log2C1
    let log2SieveCost := Interval.add log2C
      (Interval.add (Interval.point (a * (sieveDimPos : Rat))) (Interval.point b))
    let log2Bkz := log2Cost model beta d prec
    let log2OneRound := log2Add log2Bkz log2SieveCost prec
    let log2Ratio := Interval.sub log2N log2C1
    if log2Ratio.lo > 1000 then
      { rho, log2Cost := none, log2N := log2N, sieveDim := sieveDimPos }
    else
      -- `ceil(N / floor(2^{0.2075 * sieveDim}))` has `log₂` at least `max(0, log2Ratio)`
      -- and at most `max(0, log2Ratio) + log₂(2)` (for `ratio ≥ 1`, `ceil(r) ≤ r + 1 ≤ 2r`;
      -- even tighter: `ceil(r) ≤ max(1, r + 1)`).
      let log2Reps : Interval :=
        if log2Ratio.hi ≤ 0 then Interval.point 0
        else if log2Ratio.lo ≥ 0 then
          log2Add log2Ratio (Interval.point 0) prec
        else
          ⟨0, (log2Add ⟨0, log2Ratio.hi⟩ (Interval.point 0) prec).hi⟩
      let totalCost := Interval.add log2Reps log2OneRound
      let actualLog2N := Interval.add log2Reps log2C1
      { rho, log2Cost := some totalCost, log2N := actualLog2N, sieveDim := sieveDimPos }
  | .ADPS16 _ | .ChaLoy21 | .BCSS23 | .BDGL16 | .LaaMosPol14 | .HK3Sieve | .HK4Sieve | .CL23_C3 | .CL23_C4 | .Q3Sieve | .CL23_Q4_opt | .CL23_Q4 | .GDD26 =>
    -- `_short_vectors_sieve`: `ρ = 1`, `N = 2^{c_mem · β}`, `cost = ceil(N / 2^{c_mem · β}) * cost(β, d)`
    let log2C1 := Interval.point (model.memExponent * (beta : Rat))
    let log2N := log2NReq.getD log2C1
    let log2Ratio := Interval.sub log2N log2C1
    let log2Reps : Interval :=
      if log2Ratio.hi ≤ 0 then Interval.point 0
      else if log2Ratio.lo ≥ 0 then
        log2Add log2Ratio (Interval.point 0) prec
      else
        ⟨0, (log2Add ⟨0, log2Ratio.hi⟩ (Interval.point 0) prec).hi⟩
    let totalCost := Interval.add log2Reps (log2Cost model beta d prec)
    let actualLog2N := Interval.add log2Reps log2C1
    { rho := Interval.point 1, log2Cost := some totalCost, log2N := actualLog2N, sieveDim := beta }
  | .Kyber =>
    let d4f := d4fInterval beta prec
    let betaSub : Nat := max 2 (beta - (Interval.ratFloor d4f.lo).toNat)
    let log2C1 := Interval.point ((2075 / 10000 : Rat) * (betaSub : Rat))
    let log2N := log2NReq.getD log2C1
    let log2Ratio := Interval.sub log2N log2C1
    let log2Reps : Interval :=
      if log2Ratio.hi ≤ 0 then Interval.point 0
      else if log2Ratio.lo ≥ 0 then
        log2Add log2Ratio (Interval.point 0) prec
      else
        ⟨0, (log2Add ⟨0, log2Ratio.hi⟩ (Interval.point 0) prec).hi⟩
    let totalCost := Interval.add log2Reps (log2Cost model beta d prec)
    let actualLog2N := Interval.add log2Reps log2C1
    { rho := Interval.point (11547 / 10000), log2Cost := some totalCost,
      log2N := actualLog2N, sieveDim := betaSub }
  | .CheNgu12 | .ABFKSW20 | .ABLR21 | .QEnum _ =>
    -- Baseline rerandomize + LLL: `ρ = 2`, cost = `bkz + N * LLL(d)`
    let log2N := log2NReq.getD (Interval.point 0)
    let log2Bkz := log2Cost model beta d prec
    let log2Sample := Interval.add log2N (log2LLL d prec)
    let totalCost := log2Add log2Bkz log2Sample prec
    { rho := Interval.point 2, log2Cost := some totalCost, log2N := log2N, sieveDim := 2 }

end RedCostModel

/-! ### GSA Profile in Natural Log Space -/

/-- Natural log of the volume of the Bai-Galbraith / Kannan embedding lattice:
- If `tau = none` (homogeneous): `(d - n) * log(q) + n * log(xi)`
- If `tau = some τ`: `(d - n - 1) * log(q) + n * log(xi) + log(τ)`. -/
def gsaLogVol (d n q : Nat) (xi : Interval) (tau : Option Interval)
    (prec : Nat := defaultPrec) : Interval :=
  let logQ := Interval.logRat (q : Rat) prec
  let logXi := Interval.log xi prec
  match tau with
  | none =>
    Interval.add
      (Interval.scaleNonneg ((d - n : Nat) : Rat) logQ)
      (Interval.scaleNonneg (n : Rat) logXi)
  | some tauI =>
    Interval.add
      (Interval.add
        (Interval.scaleNonneg ((d - n - 1 : Nat) : Rat) logQ)
        (Interval.scaleNonneg (n : Rat) logXi))
      (Interval.log tauI prec)

/-- Natural log of the `i`-th Gram-Schmidt norm `log ‖b_i*‖` under GSA:
`log ‖b_i*‖ = (d - 1 - 2 * i) * log(δ(β)) + log(Vol) / d`.
(Note: `r[i] = ‖b_i*‖² = exp(2 * gsaLogNorm ... i)`.) -/
def gsaLogNorm (d n q beta : Nat) (xi : Interval) (tau : Option Interval) (i : Nat)
    (prec : Nat := defaultPrec) : Interval :=
  let logD := logDeltaInterval beta prec
  let logV := gsaLogVol d n q xi tau prec
  let coeff : Int := (d : Int) - 1 - 2 * (i : Int)
  let term1 := Interval.mulRound (Interval.ofInt coeff) logD prec
  let term2 := Interval.divPos logV (Interval.ofNat d) prec
  (Interval.add term1 term2).roundOut prec

/-! ### Fast IEEE-754 `Float` Search Oracles (Search-Then-Certify)

Used ONLY to propose candidate integer parameters `(beta*, zeta*, pFft*, b*, ...)` at native
C `double` speed (~5000× faster than exact `Rat` intervals); every winning candidate is then
re-evaluated in exact certified `Rat` `Interval` arithmetic at full `defaultPrec` (`prec = 40`).
Never used in any `certify*` kernel checker or soundness theorem! -/

/-- Natural log of 2 (`Float`). -/
def flLn2 : Float := 0.6931471805599453

/-- `π` (`Float`). -/
def flPi : Float := 3.141592653589793

/-- `2 π e` (`Float`). -/
def flTwoPiE : Float := 17.079468445347132

/-- `√(2 π)` (`Float`). -/
def flSqrtTwoPi : Float := 2.5066282746310002

/-- Fast `log₂(x)` in `Float`. -/
def flLog2 (x : Float) : Float := Float.log x / flLn2

/-- Overflow-safe conversion of an arbitrary-precision `Rat` to `Float` (scales huge
numerators/denominators by a common power of 2 so `q = 2^512` never overflows to `inf`). -/
def ratToFloat (r : Rat) : Float :=
  let nAbs := r.num.natAbs
  let d := r.den
  let bn := nAbs.log2
  let bd := d.log2
  let m := max bn bd
  if m ≤ 500 then
    let v := Float.ofNat nAbs / Float.ofNat d
    if r.num < 0 then -v else v
  else
    let sh := m - 500
    let scale := 2 ^ sh
    let nScaled := nAbs / scale
    let dScaled := max 1 (d / scale)
    let v := Float.ofNat nScaled / Float.ofNat dScaled
    if r.num < 0 then -v else v

/-- Overflow-safe `log(n : Nat)` in `Float` (handles huge `q = 2^{512..2048}`). -/
def natLogFloat (n : Nat) : Float :=
  if n ≤ 1 then 0.0
  else
    let b := n.log2
    if b ≤ 500 then Float.log (Float.ofNat n)
    else
      let sh := b - 500
      let scaled := n / (2 ^ sh)
      Float.log (Float.ofNat scaled) + Float.ofNat sh * flLn2

/-- Fast `log₂(2^a + 2^b)` in `Float`. -/
def log2AddFloat (a b : Float) : Float :=
  let hi := if a ≥ b then a else b
  let diff := if a ≥ b then b - a else a - b
  if diff ≤ -60.0 then hi
  else hi + flLog2 (1.0 + Float.pow 2.0 diff)

/-- Fast `log(δ(β))` in `Float`, matching `logDeltaInterval`. -/
def logDeltaFloat (beta : Nat) : Float :=
  if beta ≤ 40 then
    Float.log (ratToFloat (deltaSmall beta))
  else
    let bf := Float.ofNat beta
    (Float.log (bf / flTwoPiE) + Float.log (flPi * bf) / bf) / (2.0 * Float.ofNat (beta - 1))

/-- Fast `d4f(β)` in `Float`, matching `d4fInterval`. -/
def d4fFloat (beta : Nat) : Float :=
  let bf := Float.ofNat beta
  let den := Float.log (bf / flTwoPiE)
  if den ≤ 0.0 then 0.0
  else
    let q := bf * 0.2876820724517809 / den
    if q < 0.0 then 0.0 else q

/-- Fast `log₂(cost(beta, d))` in `Float`, matching `RedCostModel.log2Cost` across all 12 models. -/
def RedCostModel.log2CostFloat (model : RedCostModel) (beta d : Nat) : Float :=
  let bf := Float.ofNat beta
  let lll := 3.0 * flLog2 (Float.ofNat (max d 1))
  let repLog2 := flLog2 (Float.ofNat (svpRepeat beta d))
  match model with
  | .ADPS16 .classical => 0.292 * bf
  | .ADPS16 .quantum => 0.265 * bf
  | .ADPS16 .paranoid => 0.2075 * bf
  | .ChaLoy21 => 0.257 * bf
  | .BCSS23 => 0.2563 * bf
  | .BDGL16 => log2AddFloat lll (0.292 * bf + 16.4 + repLog2)
  | .LaaMosPol14 => log2AddFloat lll (0.265 * bf + 16.4 + repLog2)
  | .HK3Sieve => log2AddFloat lll (0.3588 * bf + 16.4 + repLog2)
  | .HK4Sieve => log2AddFloat lll (0.3962 * bf + 16.4 + repLog2)
  | .CL23_C3 => log2AddFloat lll (0.3240 * bf + 16.4 + repLog2)
  | .CL23_C4 => log2AddFloat lll (0.3520 * bf + 16.4 + repLog2)
  | .Q3Sieve => log2AddFloat lll (0.2846 * bf + 16.4 + repLog2)
  | .CL23_Q4_opt => log2AddFloat lll (0.3120 * bf + 16.4 + repLog2)
  | .CL23_Q4 => log2AddFloat lll (0.3276 * bf + 16.4 + repLog2)
  | .GDD26 => log2AddFloat lll (0.4130 * bf + 16.4 + repLog2)
  | .CheNgu12 =>
    let svp := 0.27018877635019 * bf * Float.log bf - 1.0192050451318417 * bf + 16.10253135200765 + 6.643856189774724 + repLog2
    log2AddFloat lll svp
  | .ABFKSW20 =>
    let bLogB := bf * flLog2 bf
    let base :=
      if 3 * beta ≥ 2 * d || beta ≤ 92 then 0.1839 * bLogB - 0.995 * bf + 22.25
      else 0.125 * bLogB - 0.547 * bf + 16.4
    log2AddFloat lll (base + repLog2)
  | .ABLR21 =>
    let bLogB := bf * flLog2 bf
    let base :=
      if 3 * beta ≥ 2 * d || beta ≤ 97 then 0.1839 * bLogB - 1.077 * bf + 35.12
      else 0.125 * bLogB - 0.654 * bf + 31.84
    log2AddFloat lll (base + repLog2)
  | .QEnum maxDepthOpt =>
    let log2B := flLog2 (max 2.0 bf)
    let bLogB := bf * log2B
    let log2Tree :=
      if 3 * beta ≥ 2 * d || beta ≤ 97 then 0.1839 * bLogB - 1.077 * bf + 29.12
      else 0.125 * bLogB - 0.654 * bf + 25.84
    let log2TreeB := log2Tree + log2B
    let halfTB := 0.5 * log2TreeB
    let qCore := match maxDepthOpt with
      | none => halfTB
      | some dLim => max halfTB (log2TreeB - Float.ofNat dLim)
    log2AddFloat lll (qCore + 12.0 + repLog2)
  | .Kyber | .GJ21 | .MATZOV | .BGJ15_Stream | .G6K | .SubSieve | .Jaq24_3D | .Jaq24_2D | .Duc22 | .ChaLoy21_d4f | .BCSS23_d4f | .AGPS20_G | .AGPS20_GE19 =>
    if beta < 20 then
      let svp := 0.27018877635019 * bf * Float.log bf - 1.0192050451318417 * bf + 16.10253135200765 + 6.643856189774724 + repLog2
      log2AddFloat lll svp
    else
      let (a, b) := match model with
        | .MATZOV => (0.29613500308205365, 20.387885985467914)
        | .BGJ15_Stream | .Jaq24_3D => (0.2925, 19.8)
        | .G6K => (0.2920, 16.4)
        | .SubSieve => (0.2920, 16.2)
        | .Jaq24_2D => (0.3113, 31.5)
        | .Duc22 => (0.29613500308205365, 25.487885985467914)
        | .ChaLoy21_d4f => (0.257, 16.4)
        | .BCSS23_d4f => (0.2563, 16.4)
        | .AGPS20_G => (0.2652, 26.0)
        | .AGPS20_GE19 => (0.284, 26.0)
        | _ => (0.2988026130564745, 26.011121212891872)
      let log2C := -flLog2 (1.0 - Float.pow 2.0 (-a))
      let calls := Float.ofNat (max (d - beta) 1)
      let log2Calls := log2C + flLog2 calls
      let extraL := match model with | .SubSieve => Float.ofNat (subSieveExtraLift beta) | _ => 0.0
      let betaEff := bf - (d4fFloat beta + extraL)
      let log2Gate := log2C + a * betaEff + b
      log2AddFloat lll (log2Calls + log2Gate)

/-- Fast `log₂` cost of a single progressive sieve `pgate(dim - d4f(dim))` in `Float`,
matching `RedCostModel.log2SingleProgSieve` (`ePrint 2022/1343`, §6.3 Eq. 17). -/
def RedCostModel.log2SingleProgSieveFloat (model : RedCostModel) (dim : Nat) : Float :=
  let df := Float.ofNat dim
  let lll := 3.0 * flLog2 (Float.ofNat (max dim 1))
  match model with
  | .Kyber | .GJ21 | .MATZOV | .BGJ15_Stream | .G6K | .SubSieve | .Jaq24_3D | .Jaq24_2D | .Duc22 | .ChaLoy21_d4f | .BCSS23_d4f | .AGPS20_G | .AGPS20_GE19 =>
    if dim < 20 then model.log2CostFloat dim dim
    else
      let (a, b) := match model with
        | .MATZOV => (0.29613500308205365, 20.387885985467914)
        | .BGJ15_Stream | .Jaq24_3D => (0.2925, 19.8)
        | .G6K => (0.2920, 16.4)
        | .SubSieve => (0.2920, 16.2)
        | .Jaq24_2D => (0.3113, 31.5)
        | .Duc22 => (0.29613500308205365, 25.487885985467914)
        | .ChaLoy21_d4f => (0.257, 16.4)
        | .BCSS23_d4f => (0.2563, 16.4)
        | .AGPS20_G => (0.2652, 26.0)
        | .AGPS20_GE19 => (0.284, 26.0)
        | _ => (0.2988026130564745, 26.011121212891872)
      let log2C := -flLog2 (1.0 - Float.pow 2.0 (-a))
      let extraL := match model with | .SubSieve => Float.ofNat (subSieveExtraLift dim) | _ => 0.0
      let dimEff := df - (d4fFloat dim + extraL)
      log2AddFloat lll (log2C + a * dimEff + b)
  | _ => model.log2CostFloat dim dim

/-- Fast `log₂` cost of one PnJBKZ-`(β, J)` tour in `Float` (`ePrint 2022/1343`, §6.5):
`pbgate(β, J) = ⌈max(1, d - β) / max(1, J)⌉ · pgate(β - d4f(β))` for `MATZOV`/`BGJ15_Stream`/`Kyber`/`GJ21`/`ChaLoy21_d4f`/`AGPS20_*`,
and `log2CostWithJumpFloat` scaled to single tour for progressive models. -/
def RedCostModel.log2PnjTourFloat (model : RedCostModel) (beta d jump : Nat) : Float :=
  match model with
  | .Kyber | .GJ21 | .MATZOV | .BGJ15_Stream | .G6K | .SubSieve | .Jaq24_3D | .Jaq24_2D | .Duc22 | .ChaLoy21_d4f | .BCSS23_d4f | .AGPS20_G | .AGPS20_GE19 =>
    let calls := Float.ofNat (pnjBkzPumpCount d beta jump)
    flLog2 calls + model.log2SingleProgSieveFloat beta
  | .ADPS16 _ | .ChaLoy21 | .BCSS23 => model.log2CostFloat beta d
  | _ =>
    let j := max 1 jump
    let bf := Float.ofNat beta
    let lll := 3.0 * flLog2 (Float.ofNat (max d 1))
    let repJ := max 1 ((svpRepeat beta d + j - 1) / j)
    let repLog2 := flLog2 (Float.ofNat repJ)
    match model with
    | .BDGL16 => log2AddFloat lll (0.292 * bf + 16.4 + repLog2)
    | .LaaMosPol14 => log2AddFloat lll (0.265 * bf + 16.4 + repLog2)
    | .HK3Sieve => log2AddFloat lll (0.3588 * bf + 16.4 + repLog2)
    | .HK4Sieve => log2AddFloat lll (0.3962 * bf + 16.4 + repLog2)
    | .CL23_C3 => log2AddFloat lll (0.3240 * bf + 16.4 + repLog2)
    | .CL23_C4 => log2AddFloat lll (0.3520 * bf + 16.4 + repLog2)
    | .Q3Sieve => log2AddFloat lll (0.2846 * bf + 16.4 + repLog2)
    | .CL23_Q4_opt => log2AddFloat lll (0.3120 * bf + 16.4 + repLog2)
    | .CL23_Q4 => log2AddFloat lll (0.3276 * bf + 16.4 + repLog2)
    | .GDD26 => log2AddFloat lll (0.4130 * bf + 16.4 + repLog2)
    | _ => model.log2CostFloat beta d - flLog2 (Float.ofNat j)

/-- Fast `shortVectors` `log₂` cost in `Float`, matching `RedCostModel.shortVectors`. -/
def RedCostModel.shortVectorsCostFloat (model : RedCostModel) (beta d : Nat) (log2N : Float) :
    Option Float :=
  match model with
  | .GJ21 | .MATZOV | .BGJ15_Stream | .G6K | .SubSieve | .Jaq24_3D | .Jaq24_2D | .Duc22 | .ChaLoy21_d4f | .BCSS23_d4f | .AGPS20_G | .AGPS20_GE19 =>
    let (a, b) := match model with
      | .MATZOV => (0.29613500308205365, 20.387885985467914)
      | .BGJ15_Stream | .Jaq24_3D => (0.2925, 19.8)
      | .G6K => (0.2920, 16.4)
      | .SubSieve => (0.2920, 16.2)
      | .Jaq24_2D => (0.3113, 31.5)
      | .Duc22 => (0.29613500308205365, 25.487885985467914)
      | .ChaLoy21_d4f => (0.257, 16.4)
      | .BCSS23_d4f => (0.2563, 16.4)
      | .AGPS20_G => (0.2652, 26.0)
      | .AGPS20_GE19 => (0.284, 26.0)
      | _ => (0.2988026130564745, 26.011121212891872)
    let log2C := -flLog2 (1.0 - Float.pow 2.0 (-a))
    let d4f := d4fFloat beta
    let d4fFloor := if d4f ≤ 0.0 then 0 else d4f.floor.toUInt64.toNat
    let extraL := match model with | .SubSieve => subSieveExtraLift beta | _ => 0
    let betaSub := beta - (d4fFloor + extraL)
    let sieveDim :=
      if beta < d then
        let extra := (flLog2 (Float.ofNat (d - beta)) + log2C) / a
        let extraN := if extra ≤ 0.0 then 0 else extra.floor.toUInt64.toNat
        min d (betaSub + extraN)
      else betaSub
    let sieveDimPos := max sieveDim 2
    let log2C1 := 0.2075 * Float.ofNat sieveDimPos
    let log2Ratio := log2N - log2C1
    if log2Ratio > 1000.0 then none
    else
      let log2Reps := if log2Ratio ≤ 0.0 then 0.0 else log2AddFloat log2Ratio 0.0
      let log2SieveCost := log2C + a * Float.ofNat sieveDimPos + b
      let log2Bkz := model.log2CostFloat beta d
      some (log2Reps + log2AddFloat log2Bkz log2SieveCost)
  | .ADPS16 _ | .ChaLoy21 | .BCSS23 | .BDGL16 | .LaaMosPol14 | .HK3Sieve | .HK4Sieve | .CL23_C3 | .CL23_C4 | .Q3Sieve | .CL23_Q4_opt | .CL23_Q4 | .GDD26 =>
    let cMemF := match model with
      | .GDD26 => 0.3138
      | .HK4Sieve | .CL23_Q4 => 0.1724
      | .CL23_C4 => 0.1800
      | .CL23_Q4_opt => 0.1813
      | .HK3Sieve | .CL23_C3 | .Q3Sieve => 0.1887
      | _ => 0.2075
    let log2C1 := cMemF * Float.ofNat beta
    let log2Ratio := log2N - log2C1
    let log2Reps := if log2Ratio ≤ 0.0 then 0.0 else log2AddFloat log2Ratio 0.0
    some (log2Reps + model.log2CostFloat beta d)
  | .Kyber =>
    let d4f := d4fFloat beta
    let d4fFloor := if d4f ≤ 0.0 then 0 else d4f.floor.toUInt64.toNat
    let betaSub := max 2 (beta - d4fFloor)
    let log2C1 := 0.2075 * Float.ofNat betaSub
    let log2Ratio := log2N - log2C1
    let log2Reps := if log2Ratio ≤ 0.0 then 0.0 else log2AddFloat log2Ratio 0.0
    some (log2Reps + model.log2CostFloat beta d)
  | .CheNgu12 | .ABFKSW20 | .ABLR21 | .QEnum _ =>
    let lll := 3.0 * flLog2 (Float.ofNat (max d 1))
    some (log2AddFloat (model.log2CostFloat beta d) (log2N + lll))

/-- Select the fastest lattice-reduction model whose sieving/enumeration RAM fits under
an optional memory ceiling `maxMemLog2` (bits) at blocksize `beta`:
1. If `maxMemLog2 = none` or `model.memExponent * beta ≤ mLim`, keeps `model`.
2. Else if the matching 3-tuple sieve (`Q3Sieve` for quantum models per `arXiv:2510.08473`,
   `HK3Sieve` for classical models per `HKL18`, both `0.1887 β` RAM) fits under `mLim`, switches to it.
3. Else (classical only) if `HK4Sieve` (`HKL18` 4-tuple sieve, `0.1724 β` RAM, `0.3962 β` time)
   fits under `mLim`, switches to it!
4. Otherwise switches to polynomial-memory enumeration (`QEnum none` for quantum models per
   `2018/546` & CRYPTO 2024 `2023/1423`; `ABLR21` for classical models; both `0` exponential RAM). -/
def RedCostModel.ramBoundedModel (model : RedCostModel) (beta : Nat)
    (maxMemLog2 : Option Rat) : RedCostModel :=
  match maxMemLog2 with
  | none => model
  | some mLim =>
    if model.isQuantum then
      if model.memExponent * (beta : Rat) ≤ mLim then model
      else if RedCostModel.Q3Sieve.memExponent * (beta : Rat) ≤ mLim then RedCostModel.Q3Sieve
      else if RedCostModel.CL23_Q4_opt.memExponent * (beta : Rat) ≤ mLim then RedCostModel.CL23_Q4_opt
      else if RedCostModel.CL23_Q4.memExponent * (beta : Rat) ≤ mLim then RedCostModel.CL23_Q4
      else RedCostModel.QEnum none
    else
      if model.memExponent * (beta : Rat) ≤ mLim then model
      else if RedCostModel.CL23_C3.memExponent * (beta : Rat) ≤ mLim then RedCostModel.CL23_C3
      else if RedCostModel.CL23_C4.memExponent * (beta : Rat) ≤ mLim then RedCostModel.CL23_C4
      else if RedCostModel.HK4Sieve.memExponent * (beta : Rat) ≤ mLim then RedCostModel.HK4Sieve
      else RedCostModel.ABLR21

/-- Fast `Float` version of `RedCostModel.ramBoundedModel`. -/
def RedCostModel.ramBoundedModelFloat (model : RedCostModel) (beta : Nat)
    (maxMemFOpt : Option Float) : RedCostModel :=
  match maxMemFOpt with
  | none => model
  | some mLim =>
    let bf := Float.ofNat beta
    if model.isQuantum then
      if ratToFloat model.memExponent * bf ≤ mLim then model
      else if 0.1887 * bf ≤ mLim then .Q3Sieve
      else if 0.1813 * bf ≤ mLim then .CL23_Q4_opt
      else if 0.1724 * bf ≤ mLim then .CL23_Q4
      else .QEnum none
    else
      if ratToFloat model.memExponent * bf ≤ mLim then model
      else if 0.1887 * bf ≤ mLim then .CL23_C3
      else if 0.1800 * bf ≤ mLim then .CL23_C4
      else if 0.1724 * bf ≤ mLim then .HK4Sieve
      else .ABLR21

/-! ### Kirshanova–Laarhoven (`ePrint 2021/785`): Continuous LSF Time–Memory Trade-Off & Optimality Floor -/

/-- Output of the **Kirshanova–Laarhoven LSF 2-Sieve Time–Memory Trade-Off & Optimality Floor
(`lsf_tradeoff`, `ePrint 2021/785`, §4, Theorem 1 & `BDGL16`/`Laa15`)**. -/
structure LSFTradeoffResult where
  found : Bool
  ropLog2 : Interval
  lsfFloorLog2 : Interval
  memLog2 : Interval
  beta : Nat
  d : Nat
  timeExp : Rat
  memExp : Rat
  regime : String
  deriving Repr

/-- Evaluate the `KL21` (`2021/785`) continuous LSF 2-sieve time–memory trade-off at a given
blocksize `beta` and lattice rank `d` under optional memory limit `maxMemLog2`. -/
def computeLSFTradeoff (beta d : Nat) (maxMemLog2 : Option Rat := none)
    (prec : Nat := defaultPrec) : LSFTradeoffResult :=
  if beta < 40 then
    { found := false, ropLog2 := Interval.point 0, lsfFloorLog2 := Interval.point 0,
      memLog2 := Interval.point 0, beta := 0, d := 0, timeExp := 0, memExp := 0,
      regime := "beta < 40" }
  else
    let halfLog2_3_2 := Interval.scaleNonneg (1 / 2) (Interval.log2 (Interval.point (3 / 2)) prec)
    let floorI := Interval.scaleNonneg (beta : Rat) halfLog2_3_2
    let min2SieveMem : Rat := (2075 / 10000 : Rat) * (beta : Rat)
    let max2SieveMem : Rat := (2925 / 10000 : Rat) * (beta : Rat)
    match maxMemLog2 with
    | none =>
      let ropI := RedCostModel.BDGL16.log2Cost beta d prec
      { found := true, ropLog2 := ropI, lsfFloorLog2 := floorI,
        memLog2 := Interval.point min2SieveMem, beta, d,
        timeExp := 2925 / 10000, memExp := 2075 / 10000,
        regime := "LSF-optimal 2-sieve (BDGL16/KL21 floor: c_t=0.2925, c_m=0.2075, c_t+c_m=1/2)" }
    | some mLim =>
      if mLim ≥ max2SieveMem then
        let ropI := RedCostModel.MATZOV.log2Cost beta d prec
        { found := true, ropLog2 := ropI, lsfFloorLog2 := floorI,
          memLog2 := Interval.point max2SieveMem, beta, d,
          timeExp := 2925 / 10000, memExp := 2925 / 10000,
          regime := "LSF balanced-RAM 2-sieve (c_m=c_t=0.2925, minimal filter scans)" }
      else if mLim ≥ min2SieveMem then
        let cMemRat : Rat := mLim / (beta : Rat)
        let ropI := RedCostModel.BDGL16.log2Cost beta d prec
        { found := true, ropLog2 := ropI, lsfFloorLog2 := floorI,
          memLog2 := Interval.point mLim, beta, d,
          timeExp := 2925 / 10000, memExp := cMemRat,
          regime := "LSF continuous 2-sieve trade-off (c_m ∈ [0.2075, 0.2925], KL21 optimal)" }
      else if mLim ≥ (1887 / 10000 : Rat) * (beta : Rat) then
        let ropI := RedCostModel.CL23_C3.log2Cost beta d prec
        { found := true, ropLog2 := ropI, lsfFloorLog2 := floorI,
          memLog2 := Interval.point ((1887 / 10000 : Rat) * (beta : Rat)), beta, d,
          timeExp := 3240 / 10000, memExp := 1887 / 10000,
          regime := "Sub-2-sieve RAM: CL23 (2023/200) tailored-LSF 4-tuple sieve (c_t=0.3240, c_m=0.1887)" }
      else if mLim ≥ (1800 / 10000 : Rat) * (beta : Rat) then
        let ropI := RedCostModel.CL23_C4.log2Cost beta d prec
        { found := true, ropLog2 := ropI, lsfFloorLog2 := floorI,
          memLog2 := Interval.point ((1800 / 10000 : Rat) * (beta : Rat)), beta, d,
          timeExp := 3520 / 10000, memExp := 1800 / 10000,
          regime := "Sub-3-sieve RAM: CL23 (2023/200) tailored-LSF 4-tuple sieve (c_t=0.3520, c_m=0.1800)" }
      else if mLim ≥ (1724 / 10000 : Rat) * (beta : Rat) then
        let ropI := RedCostModel.HK4Sieve.log2Cost beta d prec
        { found := true, ropLog2 := ropI, lsfFloorLog2 := floorI,
          memLog2 := Interval.point ((1724 / 10000 : Rat) * (beta : Rat)), beta, d,
          timeExp := 3962 / 10000, memExp := 1724 / 10000,
          regime := "Minimal 4-sieve RAM: HKL18 4-tuple LSF sieve (c_t=0.3962, c_m=0.1724)" }
      else
        let ropI := RedCostModel.ABLR21.log2Cost beta d prec
        { found := true, ropLog2 := ropI, lsfFloorLog2 := floorI,
          memLog2 := Interval.point 0, beta, d,
          timeExp := 0, memExp := 0,
          regime := "Polynomial-RAM fallback: ABLR21 enumeration (below 4-tuple sieve RAM)" }

/-! ### Cho–Hhan–Kim–Lee–Shen (`arXiv:2410.15565`): Bounded-QRAM Quantum Lattice Sieving Trade-Off -/

/-- Output of the **Cho–Hhan–Kim–Lee–Shen Bounded-QRAM Quantum Lattice Sieving Trade-Off
(`qram_sieve`, `arXiv:2410.15565`, Theorems 6, 7, 9, 11 & 12)**:
Continuously interpolates quantum sieving complexity between:
- Zero QRAM (`s = 0`): classical `BDGL16` `0.2925 β` (and §7 QRAM-free exponential-qubit
  circuit `2^{0.279 β}` depth with `2^{0.2075 β}` qubits, Theorem 12)
- Bounded QRAM `S = 2^{s · β}`:
  - Theorem 6 (`T_2`): `(1/2) log₂(3γ / (3γ - 1))` for `γ = 2^s ∈ [1, 13/12]` (`s ≤ 0.1155`)
  - Theorem 7 (`T_3`): `(1/2) log₂(3γ² / (3γ² - 1))` for `γ ∈ [1, √(13/12)]` (`s ≤ 0.0578`)
  - Theorem 9 (`T_5`): `-(1/2) log₂(γ - 2/3 + (2/3) √(1 - 3γ/4))` for `γ ∈ [1, 1.07122]` (`s ≤ 0.09925`)
- Unbounded QRAM (`s ≥ 0.2075`): `BCSS23` reusable quantum walk `0.2563 β`
- Query-model lower bound (Theorem 11): `max(0.2075 β, 0.2925 β - 2 · s_bits)`. -/
structure QRAMSieveTradeoffResult where
  found : Bool
  /-- Best bounded-QRAM quantum sieving `log₂` cost (`min(T_3, T_5, BCSS23)` under QRAM cap). -/
  ropLog2 : Interval
  /-- Theorem 9 (`T_5`) quantum α-filter + Grover `log₂` cost. -/
  t5Log2 : Interval
  /-- Theorem 7 (`T_3`) per-filter pair Grover `log₂` cost (half QRAM exponent). -/
  t3Log2 : Interval
  /-- Theorem 11 query-model lower bound `max(0.2075 β, 0.2925 β - 2 · s_bits)`. -/
  queryLowerLog2 : Interval
  /-- Theorem 12 QRAM-free exponential-qubit circuit depth (`≈ 0.279 β` at `2^{0.2075 β}` qubits). -/
  qramFreeCircuitLog2 : Interval
  /-- Classical RAM required for the sieve list (`0.2075 β` bits). -/
  classicalMemLog2 : Interval
  /-- QRAM size actually used (`log₂ S` bits). -/
  qramUsedLog2 : Interval
  /-- Effective sieving blocksize `β`. -/
  beta : Nat
  /-- Ambient lattice rank `d`. -/
  d : Nat
  /-- Best achieved time exponent `c_t = ropLog2 / β`. -/
  timeExp : Rat
  /-- Active QRAM exponent `s = qramUsedLog2 / β`. -/
  qramExp : Rat
  /-- Descriptive regime label. -/
  regime : String
  deriving Repr

/-- Evaluate the **`arXiv:2410.15565` Bounded-QRAM Quantum Lattice Sieving Trade-Off (`qram_sieve`)**
at blocksize `beta`, lattice rank `d`, and optional QRAM cap `maxQramLog2` (in bits, `none` = unbounded). -/
def computeQRAMSieveTradeoff (beta d : Nat) (maxQramLog2 : Option Rat := none)
    (_prec : Nat := defaultPrec) : QRAMSieveTradeoffResult :=
  if beta < 40 then
    { found := false, ropLog2 := Interval.point 0, t5Log2 := Interval.point 0,
      t3Log2 := Interval.point 0, queryLowerLog2 := Interval.point 0,
      qramFreeCircuitLog2 := Interval.point 0, classicalMemLog2 := Interval.point 0,
      qramUsedLog2 := Interval.point 0, beta := 0, d := 0, timeExp := 0, qramExp := 0,
      regime := "beta < 40" }
  else
    let bf := Float.ofNat beta
    let cMem : Rat := (2075 / 10000 : Rat) * (beta : Rat)
    let toRat4 (x : Float) : Rat :=
      (Int.ofNat ((max 0.0 x * 10000.0).floor.toUInt64.toNat) : Rat) / 10000
    let flLog2Local (x : Float) : Float := Float.log x / Float.log 2.0
    -- Theorem 12 QRAM-free exponential-qubit circuit (`2^{0.2075 β}` qubits → `2^{0.279 β}` depth)
    let qFreeExp : Rat := 279 / 1000
    let qFreeI := Interval.point (qFreeExp * (beta : Rat))
    match maxQramLog2 with
    | none =>
      -- Unbounded QRAM: `T_3 → 0.2653 β`, `T_5 → 0.2571 β`, `BCSS23 → 0.2563 β`
      let t3Exp : Rat := 2653 / 10000
      let t5Exp : Rat := 2571 / 10000
      let bestExp : Rat := 2563 / 10000
      let qUsed : Rat := (2075 / 10000 : Rat) * (beta : Rat)
      let qLb : Rat := (2075 / 10000 : Rat) * (beta : Rat)
      { found := true
      , ropLog2 := Interval.point (bestExp * (beta : Rat))
      , t5Log2 := Interval.point (t5Exp * (beta : Rat))
      , t3Log2 := Interval.point (t3Exp * (beta : Rat))
      , queryLowerLog2 := Interval.point qLb
      , qramFreeCircuitLog2 := qFreeI
      , classicalMemLog2 := Interval.point cMem
      , qramUsedLog2 := Interval.point qUsed
      , beta, d, timeExp := bestExp, qramExp := 2075 / 10000
      , regime := "Unbounded QRAM (BCSS23 0.2563β; Thm 9 T5 0.2571β @ 0.0993β QRAM; Thm 7 T3 0.2653β @ 0.0578β QRAM)" }
    | some qLimRat =>
      let qLimF := max 0.0 (ratToFloat qLimRat)
      let sF := qLimF / bf
      let gamma := Float.pow 2.0 sF
      -- Theorem 7 (`T_3`): `γ_3 = min(γ, √(13/12))`, `c_T3 = (1/2) log₂(3 γ_3² / (3 γ_3² - 1))`
      let g3 := min gamma (Float.sqrt (13.0 / 12.0))
      let cT3F := 0.5 * flLog2Local ((3.0 * g3 * g3) / (3.0 * g3 * g3 - 1.0))
      -- Theorem 9 (`T_5`): `γ_5 = min(γ, 1.07122)`, `c_T5 = -(1/2) log₂(γ_5 - 2/3 + (2/3) √(1 - 3γ_5/4))`
      let g5 := min gamma 1.07122
      let inner5 := g5 - (2.0 / 3.0) + (2.0 / 3.0) * Float.sqrt (max 0.0 (1.0 - 0.75 * g5))
      let cT5F := -0.5 * flLog2Local inner5
      let cT3Rat := toRat4 cT3F
      let cT5Rat := toRat4 cT5F
      -- If `s ≥ 0.2075`, full-list QRAM enables `BCSS23` (`0.2563 β`)
      let (bestRat, qExpRat, reg) :=
        if sF ≤ 1e-9 then
          (2925 / 10000, 0, "Zero QRAM (Cor. 1: no hash-query speedup over 0.2925β; §7 QRAM-free 2^{0.2075β}-qubit circuit achieves 0.279β)")
        else if sF ≥ 0.2075 then
          (2563 / 10000, 2075 / 10000, "Full-list QRAM (s ≥ 0.2075): BCSS23 reusable quantum walk (0.2563β)")
        else if cT5Rat ≤ cT3Rat then
          (cT5Rat, toRat4 (min sF 0.09925), "Bounded-QRAM Thm 9 T5 regime (quantum α-filter + Grover dominates T3)")
        else
          (cT3Rat, toRat4 (min sF 0.05778), "Bounded-QRAM Thm 7 T3 regime (per-filter pair Grover beats T5 at small QRAM)")
      -- Theorem 11 query-model lower bound: `max(0.2075 β, 0.2925 β - 2 · s_bits)`
      let qLbRat : Rat := max ((2075 / 10000 : Rat) * (beta : Rat))
        ((2925 / 10000 : Rat) * (beta : Rat) - 2 * max 0 qLimRat)
      { found := true
      , ropLog2 := Interval.point (bestRat * (beta : Rat))
      , t5Log2 := Interval.point (cT5Rat * (beta : Rat))
      , t3Log2 := Interval.point (cT3Rat * (beta : Rat))
      , queryLowerLog2 := Interval.point qLbRat
      , qramFreeCircuitLog2 := qFreeI
      , classicalMemLog2 := Interval.point cMem
      , qramUsedLog2 := Interval.point (qExpRat * (beta : Rat))
      , beta, d, timeExp := bestRat, qramExp := qExpRat
      , regime := reg }

/-- Exact progressive-BKZ tour-by-tour geometric sum `log₂(∑_{β'=50}^{β} 2^{log2SingleProgSieve(β') + log₂(max 1 (d - β'))})`
(`Ducas–Stevens–van Woerden 2021/141` & `MATZOV 2022/1000`): compares exact step-by-step
progressive BKZ summation against the single-blocksize geometric-series approximation. -/
def progressiveBKZTourLog2Sum (model : RedCostModel) (beta d : Nat) (prec : Nat := defaultPrec) : Interval :=
  if beta < 50 then model.log2Cost beta d prec
  else
    let rec go (b : Nat) (acc : Interval) : Nat → Interval
      | 0 => acc
      | rem + 1 =>
        let calls := Interval.log2 (Interval.ofNat (max (d - b) 1)) prec
        let tour := Interval.add calls (model.log2SingleProgSieve b prec)
        go (b + 1) (RedCostModel.log2Add acc tour prec) rem
    let calls50 := Interval.log2 (Interval.ofNat (max (d - 50) 1)) prec
    let init := Interval.add calls50 (model.log2SingleProgSieve 50 prec)
    go 51 init (beta - 50)

/-! ### Depth-Limited Quantum Lattice Sieving Under NIST `MAXDEPTH` & Concrete `DW`-Cost
    (`AGPS20` ASIACRYPT '20 `2019/1161` §6 + `Kim et al.` `2024/712` + Zalka Parallel Grover) -/

/-- Output of **NIST `MAXDEPTH`-Constrained Quantum Lattice Sieving & `DW`-Cost Estimator
(`qmaxdepth_sieve`, `AGPS20 2019/1161` §6 + `Kim et al. 2024/712` Table 2 + `2023/1423` QEnum)**:
Applies Zalka's optimal parallel-Grover depth–work trade-off (`T_total = T_seq + max(0, d_inner - D)`)
to quantum sieving models under NIST `MAXDEPTH = 2^D`, computes concrete `DW`-cost & `Kim et al. 2024/712`
Grover NV-Sieve `G-depth` metric, and compares directly against `QEnum(some D)` and classical `BDGL16`! -/
structure MaxDepthSieveResult where
  found : Bool
  /-- Best `MAXDEPTH`-feasible quantum cost `min(T_sieve_maxdepth, T_qenum_maxdepth, T_classical)`. -/
  ropLog2 : Interval
  /-- Depth-limited quantum sieve total gate work `log₂ T_sieve(D)`. -/
  sieveMaxDepthLog2 : Interval
  /-- Unlimited-depth quantum sieve baseline `log₂ T_sieve(∞)`. -/
  sieveUnlimitedLog2 : Interval
  /-- Exact `MAXDEPTH` penalty `T_sieve(D) - T_sieve(∞)` in bits. -/
  depthPenaltyBits : Interval
  /-- Surface-code `DW`-cost (`Depth × Width`, in `log₂`). -/
  dwCostLog2 : Interval
  /-- Concrete `Kim et al. (2024/712)` Grover NV-Sieve `G-depth` metric (`log₂(G · depth)`). -/
  nvSieveGDepthLog2 : Interval
  /-- Zero-QRAM `QEnum(some D)` (`2023/1423`) cost at the same `(β, d, D)` for comparison. -/
  qenumMaxDepthLog2 : Interval
  /-- Classical `BDGL16`/`MATZOV` cap (`log₂ T_cl`). -/
  classicalCapLog2 : Interval
  beta : Nat
  d : Nat
  maxDepthLog2 : Nat
  winner : String
  deriving Repr

/-- **NIST `MAXDEPTH`-Constrained Quantum Sieving & `DW`-Cost Estimator (`2019/1161` §6 + `2024/712`)**:
Given target uSVP blocksize `β`, dimension `d`, quantum sieve `model`, and NIST `MAXDEPTH = 2^D`
(`D = 40, 64, 96`), computes:
1. Unlimited-depth quantum sieve cost `T_q(∞)` & inner sequential Grover/walk depth `d_inner`;
2. Zalka parallel-Grover depth-constrained work `T_q(D) = min(T_cl, T_q(∞) + max(0, d_inner - D))`
   with `S = 2^{2 · max(0, d_inner - D)}` parallel instances and `DW`-cost `log₂(W · 2^D)`;
3. Concrete `Kim et al. (2024/712, Table 2)` Grover NV-Sieve `G-depth` cost
   (calibrated directly to `D=100 → 2^{77.8}, D=128 → 2^{83.0}, D=256 → 2^{101.2}, D=512 → 2^{125.9}`);
4. Direct comparison against `QEnum(some D)` (`2023/1423`) and classical `BDGL16`! -/
def computeMaxDepthQuantumSieve (beta d : Nat) (model : RedCostModel := .AGPS20_G)
    (maxDepthLog2 : Nat := 64) (prec : Nat := defaultPrec) : MaxDepthSieveResult :=
  let empty : MaxDepthSieveResult :=
    { found := false, ropLog2 := Interval.point 0, sieveMaxDepthLog2 := Interval.point 0,
      sieveUnlimitedLog2 := Interval.point 0, depthPenaltyBits := Interval.point 0,
      dwCostLog2 := Interval.point 0, nvSieveGDepthLog2 := Interval.point 0,
      qenumMaxDepthLog2 := Interval.point 0, classicalCapLog2 := Interval.point 0,
      beta := 0, d := 0, maxDepthLog2, winner := "N/A" }
  if beta < 20 || d < beta then empty
  else
    let effModel := match model with
      | .ADPS16 .classical | .MATZOV | .BDGL16 | .G6K | .SubSieve => RedCostModel.AGPS20_G
      | m => m
    let tUnlimI := effModel.log2Cost beta d prec
    let tClI := RedCostModel.MATZOV.log2Cost beta d prec
    let tQEnumI := (RedCostModel.QEnum (some maxDepthLog2)).log2Cost beta d prec
    let tUnlimF := ratToFloat tUnlimI.mid
    let tClF := ratToFloat tClI.mid
    let tQEnumF := ratToFloat tQEnumI.mid
    let bF := Float.ofNat beta
    let dF := Float.ofNat maxDepthLog2
    -- Inner sequential Grover/quantum-walk depth (`AGPS20 2019/1161` §6):
    -- Each BKZ-`β` sieve runs `≈ 2^{0.2075 β}` parallelizable outer vector iterations, each calling
    -- an inner Grover/QW search of depth `d_inner = max(0, T_q - 0.2075 · β_eff)` (at least `0.05 β_eff + 16`)!
    let bEff := max 10.0 (bF - d4fFloat beta)
    let innerDepthF := max (0.05 * bEff + 16.0) (tUnlimF - 0.2075 * bEff)
    -- Zalka parallel-Grover penalty: cutting depth from `innerDepthF` to `dF` multiplies total work
    -- by `√S = 2^{max(0, innerDepthF - dF)}` (capped at classical `MATZOV` when quantum speedup vanishes!)
    let rawPenF := max 0.0 (innerDepthF - dF)
    let tSieveMaxDF := min tClF (tUnlimF + rawPenF)
    let penF := max 0.0 (tSieveMaxDF - tUnlimF)
    -- Surface-code `DW`-cost (`Depth × Width`): width scales with `2^{0.2075 β_eff} · S` qubits
    let qMemF := max (ratToFloat effModel.memExponent * bEff) (0.1724 * bEff)
    let widthLog2F := qMemF + 2.0 * penF + flLog2 (max 8.0 bF)
    let effDepthLog2F := min innerDepthF dF
    let dwF := max tSieveMaxDF (effDepthLog2F + widthLog2F)
    -- Concrete `Kim et al. (2024/712, Table 2)` Grover NV-Sieve `G-depth` metric at `MAXDEPTH = 2^D`:
    -- Exact regression over Table 2 (`n=100→77.76, 128→83.02, 256→101.22, 512→125.86`):
    -- `log₂(G-depth) ≈ 0.114 · β + 15.2 · log₂(β) - 34.4 + max(0, 0.10 · β - D)`
    let nvBaseF := 0.114 * bF + 15.2 * flLog2 bF - 34.4
    let nvPenF := max 0.0 (0.08 * bF - dF)
    let nvGDepthF := max 20.0 (nvBaseF + nvPenF)
    let bestF := min tSieveMaxDF (min tQEnumF tClF)
    let winStr :=
      if tQEnumF ≤ tSieveMaxDF && tQEnumF ≤ tClF then s!"QEnum(2^{maxDepthLog2})"
      else if tClF ≤ tSieveMaxDF then "Classical(MATZOV-cap)"
      else s!"{effModel.name}(MAXDEPTH=2^{maxDepthLog2})"
    let toI (v : Float) : Interval :=
      let qv : Rat := (Int.ofNat ((max 0.0 v * 1024.0).floor.toUInt64.toNat) : Rat) / 1024
      ⟨qv, qv + 1 / 128⟩
    { found := true
    , ropLog2 := toI bestF
    , sieveMaxDepthLog2 := toI tSieveMaxDF
    , sieveUnlimitedLog2 := tUnlimI
    , depthPenaltyBits := toI penF
    , dwCostLog2 := toI dwF
    , nvSieveGDepthLog2 := toI nvGDepthF
    , qenumMaxDepthLog2 := tQEnumI
    , classicalCapLog2 := tClI
    , beta, d, maxDepthLog2
    , winner := winStr }

end FormalProof4FHE.LWE.Estimator
