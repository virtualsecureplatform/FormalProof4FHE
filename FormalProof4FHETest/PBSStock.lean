import FormalProof4FHE.TFHE.PBSPairs
import FormalProof4FHE.TFHE.PBSPostLowOrder
import FormalProof4FHE.TFHE.PBSSelfNandCycle
import FormalProof4FHE.TFHE.PBSFringeWideCheck
import FormalProof4FHE.TFHE.PBSBlockCDF
import FormalProof4FHE.TFHE.PBSReuseCircuit
import FormalProof4FHE.TFHE.PBSBooleanDAG
import FormalProof4FHE.TFHE.PBSDagEstimate

open FormalProof4FHE.TFHE.PBSCheck
open Tail.Projected

namespace FormalProof4FHETest.PBSStock

example : Tail.Projected.check stock 49200 = true := by decide +kernel
example : Tail.Projected.check stock 100000 = false := by decide +kernel
example : Tail.Projected.check { stock with levels := 2 } 49200 = false := by decide +kernel
example : Tail.Projected.check { stock with inputMSE := 1/2048 } 49200 = false := by decide +kernel
example : maskOK stock (List.replicate 512 16 ++ List.replicate 118 0) = true := by decide +kernel
example : maskOK stock (List.replicate 512 16 ++ 1 :: List.replicate 117 0) = false := by decide +kernel
example : maskOK stock (List.replicate 629 0) = false := by decide +kernel
example : (∑ i : Fin 32, (Tail.roundingError i.val 5).natAbs) = 32 * 8 := by
  rw [← List.sum_ofFn]
  decide +kernel

-- Reflected fields straddle the ties-up boundary, including wraparound.
example : Tail.roundingError 8192 14 + Tail.roundingError 8191 14 = -1 :=
  reflect_rounding _ _ (by decide +kernel)
example : Tail.roundingError (2^32 - 1) 14 + Tail.roundingError 0 14 = -1 :=
  reflect_rounding _ _ (by decide +kernel)
example : (630 * 1155 / 2^38 : ℚ) ≤ 630 * 1156 / 2^38 := by decide +kernel

open Tail.Primitive Tail.Words Tail.Words.Fourier

-- The two fresh mask families and the three kinds of error word.
example : Fintype.card MaskSlot = 630 + 3870720 := by
  simp [MaskSlot, RoundIdx, Row, Index, stock, tfhepp]
example : Fintype.card (Slot stock) = 1 + 5516 + 3870720 := by
  simp [Slot, Tail.ksTerms, Tail.brTerms, Tail.switched, Tail.copied, Tail.halfStep, stock, tfhepp]

-- A half-turn and a coefficient at the negative digit limit both cost factors of two.
example (u : Poly) : ∃ v, Congr (shiftDiff 1024 (mulPoly (fun _ => -32) v)) ((128:ℤ) • u) :=
  mask_image _ 0 (by decide) (by decide) _ (by decide) _

example (t : Stockham.Twiddles) (b : Bool) :
    (stockExperiment (.normal stock)).real {d |
      Native.execute (t.library stock) (sampledSetup d) (encodeWord b) (values d.2.2) positive ≠ b}
        ≤ 1 / 2^40 :=
  boolean40 t b

-- Gate inputs contribute independent signed errors before switching.
example : Gate.nand.proxy stock = 2 * stock.bkSD^2 := by decide +kernel
example : Gate.xorGate.proxy stock = 8 * stock.bkSD^2 := by decide +kernel
example : (2:ℚ)/44 < 1/21 ∧ (1:ℚ)/21 < 4/44 := by norm_num
example : Tail.fits 43 (Gates.Renew.budget (Gates.params stock .xorGate))
    (Tail.addressProxy (Gates.params stock .xorGate)) = true := by decide +kernel
example : Tail.fits 43 (lowRadius (Gates.params stock .nand) + 2/44)
    (Tail.addressProxy (Gates.params stock .nand)) = false := by decide +kernel

example (t : Stockham.Twiddles) (a b c : Bool) (rows : RowLaws stock) :
    (Gates.Renew.chainLaw rows).real
      {v | Gates.Renew.circuitBad t .xorGate a b .nand c v} ≤ 1/2^40 :=
  Gates.Renew.circuit40 t .xorGate a b .nand c rows

example : Gates.joint.checkAll .nand && Gates.joint.checkAll .xorGate := by decide +kernel
example : Gates.bothLimit = 1935360000 ∧ Gates.joint.maxDistance = 97612893 := by decide +kernel
example : Gates.universal.maxDistance = 148102320 := by decide +kernel
example : ({ Gates.joint with d := 45 } : Gates.Limits).checkAll .xorGate = false := by decide +kernel
example : Gates.joint.checkEnergy .nand = false := by decide +kernel
example : (Gates.Limits.mk 315 578 51).checkPair = true := by decide +kernel
example : (Gates.Limits.mk 315 578 52).checkPair = false := by decide +kernel
example : (Gates.Limits.mk 0 0 67).checkPair = true := by decide +kernel
example : (Gates.Limits.mk 0 0 68).checkPair = false := by decide +kernel
example : (Gates.Limits.mk 0 0 68).checkMode true .nand = true := by decide +kernel
example : (Gates.Limits.mk 1 0 29).checkPair = false := by decide +kernel
example : (Gates.Limits.mk 100 495 29).checkPair = false := by decide +kernel
example : (Gates.Limits.mk 631 1024 29).checkPair = false := by decide +kernel
example : Gates.distance ⟨2^29 + 97612893, by decide⟩ true = 97612893 := by decide +kernel
example : Gates.distance ⟨2^32 - 2^29 - 97612894, by decide⟩ false = 97612894 := by decide +kernel

example : Gates.fixed.check .nand && Gates.sampled.check .xorGate := by decide +kernel
example : ({ Gates.tightFixed with d := 28 } : Gates.Limits).checkEnergy .nand = false := by decide +kernel
example : ({ Gates.tight with d := 41 } : Gates.Limits).checkEnergy .xorGate = false := by decide +kernel
example : ({ Gates.tight with high := 700 } : Gates.Limits).checkEnergy .xorGate = false := by decide +kernel
example : Gates.tight.checkEnergy .nand && Gates.tight.checkEnergy .xorGate := by decide +kernel
example : Gates.tight.check .xorGate = false := by decide +kernel
example : Gates.energyLimit = 2949488640 ∧ Gates.tight.units = 11815 := by decide +kernel
-- Reducing either weight cutoff by one exceeds its allocated tail.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
example : 2^630 < Exact.tail 0 222 * 2^45 ∧ 2^630*3^394 < Exact.tail 394 331 * 2^45 := by
  decide +kernel

example : Gates.fixed.units = 17425 ∧ Gates.sampled.units = 11968 := by decide +kernel
example : Fintype.card Gates.RowSlot = 5516 + 3870720 := by
  simp [Gates.RowSlot, Tail.ksTerms, Tail.brTerms, Tail.switched, Tail.copied, Tail.halfStep, stock, tfhepp]

-- Copied switch rows and packed spectra have the stock TFHEpp payload sizes.
example : Fintype.card (Suffix × Fin stock.ksRows × Fin (Tail.halfStep stock.ksBits) ×
    Option RoundIdx) * 2 = 6961192 := by
  simp [Suffix, RoundIdx, Tail.switched, Tail.copied, stock, tfhepp, Tail.halfStep]
example : Fintype.card (RoundIdx × Fin 6 × Bool × Fin 512) * 2 * 8 = 61931520 := by
  simp [RoundIdx, stock, tfhepp]

-- The two operands and the entire prepared key are independent of the gate name.
example (t : Stockham.Twiddles) (g : Gate) (a b : Bool) (d : Gates.StockDraw) :
    Gates.result t g a b d =
      Gates.evaluate t g (Gates.sampledKey t d) (Gates.operands a b d).1 (Gates.operands a b d).2 := rfl

-- Wraparound, low-field translations and both edges of the strict radius.
example : Gate.xorGate.component (2^32-1) 1 = 0 := by decide +kernel
example : Gate.nand.component 0 1 = 2^32-1 := by decide +kernel
example : Gate.xorGate.component (2^32-1 + 32768) 1 = 65536 := by decide +kernel
example : Gates.distance ⟨2^29 + 134217727, by decide⟩ true = 134217727 := by decide +kernel
example : Gates.distance ⟨2^32 - 2^29 - 134217728, by decide⟩ false = 134217728 := by decide +kernel
example : Gates.distance 0 false = 2^29 := by decide +kernel
example : Gates.distance ⟨2^32 - 1, by decide⟩ true = 2^29+1 := by decide +kernel

example : Gates.distance ⟨2^29 + 107374182, by decide⟩ true = 107374182 := by decide +kernel
example : Gates.distance ⟨2^32 - 2^29 - 107374183, by decide⟩ false = 107374183 := by decide +kernel

example (t : Stockham.Twiddles) (a b : Bool) (rows : RowLaws stock) :
    (Gates.stockExperiment rows).real {d |
      Gates.outside (Gates.outputPhase t .nand a b d) (!(a && b)) ∨
      Gates.outside (Gates.outputPhase t .xorGate a b d) (a != b)} ≤ 1/2^40 :=
  Gates.tightNandXor40 t a b rows

-- For arbitrary bits, the statements mention the actual output word.
example (t : Stockham.Twiddles) (a b : Bool) :
    (Gates.stockExperiment (.normal stock)).real {d |
      let w := Gates.outputPhase t .nand a b d
      Tail.decodeWord w ≠ (!(a && b)) ∨ ¬ Within w.val (encodeWord (!(a && b))) (1/32) ∨
        134217727 < Gates.distance w (!(a && b))} ≤ 1/2^40 :=
  Gates.nand40 t a b (.normal stock)

example (t : Stockham.Twiddles) (a b : Bool) (rows : RowLaws stock) :
    (Gates.stockExperiment rows).real {d |
      let w := Gates.outputPhase t .xorGate a b d
      Tail.decodeWord w ≠ (a != b) ∨ ¬ Within w.val (encodeWord (a != b)) (1/32) ∨
        134217727 < Gates.distance w (a != b)} ≤ 1/2^40 :=
  Gates.xor40 t a b rows

-- No independence across NAND and XOR. Both read the very same StockDraw.
example (t : Stockham.Twiddles) (a b : Bool) (rows : RowLaws stock) :
    (Gates.stockExperiment rows).real {d |
      Gates.violation (Gates.outputPhase t .nand a b d) (!(a && b)) ∨
      Gates.violation (Gates.outputPhase t .xorGate a b d) (a != b)} ≤ 1/2^40 :=
  Gates.nandXor40 t a b rows

-- Both choices of the downstream gate, with any first gate.
open Gates.Renew.Shared in
example (t : Stockham.Twiddles) (a b c : Bool) (rows : RowLaws stock) (f : Gate) :
    (circuitLaw rows).real {w | circuitBad t .nand a b f c w} ≤ 1/2^40 :=
  circuit40 t .nand a b rows f c (by decide)

open Gates.Renew.Shared in
example (t : Stockham.Twiddles) (a b c : Bool) (rows : RowLaws stock) (f : Gate) :
    (circuitLaw rows).real {w | circuitBad t .xorGate a b f c w} ≤ 1/2^40 :=
  circuit40 t .xorGate a b rows f c (by decide)


namespace Depth
open Gates.Renew.Shared

def two : List Link := [⟨.nand,false,by decide⟩,⟨.xorGate,true,by decide⟩]

example (t : Stockham.Twiddles) (a b : Bool) (rows : RowLaws stock) :
    (stockLaw rows 2).real (Set.ofPred (failure t .nand a b two)) ≤ 3/2^41 := by
  exact (depth41 t .nand a b rows two).trans (by norm_num [two])

example (t : Stockham.Twiddles) (a b : Bool) (rows : RowLaws stock) (ls : List Link) :
    (stockLaw rows ls.length).real (Set.ofPred (failure t .xorGate a b ls)) ≤
      ((ls.length:ℝ) + 1)/2^40 :=
  depth40 t .xorGate a b rows ls

end Depth

namespace Merge
open Gates.Renew.Shared.Circuit
example (t : Stockham.Twiddles) (rows : RowLaws stock) (x : Fin 4 → Bool) :
    (distribution rows 4 3).real (Set.ofPred (failed t x joinNand)) ≤ 1/2^40 :=
  joinNand40 t rows x

example (t : Stockham.Twiddles) (rows : RowLaws stock) (x : Fin 4 → Bool) :
    (distribution rows 4 5).real (Set.ofPred (failed t x joinXor)) ≤ 1/2^40 :=
  joinXor40 t rows x

-- Repeated use of one wire does not require independent operands.
example (bits : ℕ → Bool) (i : ℕ) (ops : List Op) :
    logic bits (xorOps i i ++ ops) 0 = false := by
  rw [xor_truth]
  simp
end Merge

namespace Conventional
open Gates.Renew.Direct
open scoped BigOperators

example (s : Setup stock) (t : Stockham.Twiddles) (x : Tape stock)
    (a b c d : Tree) (i j : Bool) (hk : FitsKey Gates.joint s) (hx : x none = 0) :
    (𝔼 R, 𝔼 W, flag (Gates.Renew.Direct.failure s t x (.gate a b) (.gate c d) i j R W)) ≤
      5121/2^53 + remainder s t x (.gate a b) (.gate c d) hk :=
  renewal s t x _ _ i j hk hx

-- One initial NAND can use exactly the same encrypted wire twice.
open Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (bits : Fin 1 → Bool) :
    (stockLaw rows 1).real (Set.ofPred (failed t bits [(0,0)])) ≤ 1/2^40 := by
  simpa using layer40 t bits rows [(0,0)] (by decide) (by decide)
    (by simp [onlyInputs,direct])

-- Repeated NAND feedback does not duplicate key draws.
open Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (bits : Fin 1 → Bool) (d : ℕ) :
    let os := List.replicate (d+1) ((0,0) : Op)
    (stockLaw rows 1).real (Set.ofPred (failed t bits os)) ≤
      os.length * (2973/2^53) + (stockLaw rows 1).real (Set.ofPred (remaining t bits os)) := by
  intro os
  apply stock_bound <;> simp [os]; omega

open Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (bits : Fin 1 → Bool) (d : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (failed t bits (chain (d+1)))) ≤
      ((d:ℝ)+1) * (2973/2^53) + d * (4921/2^53) +
        (stockLaw rows 1).real {u | transient t bits u (d+1)} :=
  chain_bound t rows d bits

-- Two child NANDs share register 0 from the initial state and reconverge.
open Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (bits : Fin 3 → Bool) :
    let os : List Op := [(0,1),(1,3),(0,1)]
    (stockLaw rows 3).real (Set.ofPred (failed t bits os)) ≤
      3 * (2973/2^53) + 1 * (4921/2^53) +
        (stockLaw rows 3).real (Set.ofPred (excess t bits os)) := by
  intro os
  simpa [os,feedbackCount] using excess_bound t bits rows os (by simp [os]) (by simp [os])

-- One encrypted bit, two consecutive gates, both operands aliased at each gate.
open Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (bits : Fin 1 → Bool) :
    (stockLaw rows 1).real (Set.ofPred (failed t bits [(0,0),(0,0)])) ≤ 1/2^40 :=
  Double.twice t bits rows


-- One shared key and one ciphertext, no auxiliary encryptions.
open Gates.Renew.Direct.History.Circuit in
example (t : Stockham.Twiddles) (bits : Fin 1 → Bool) :
    (stockLaw (.normal stock) 1).real
      (Set.ofPred (failed t bits [(0,0),(0,0),(0,0)])) ≤ 1/2^40 :=
  Double.thrice t bits (.normal stock)


-- A fourth successive aliased call. All intermediate outputs are covered.
open Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (bits : Fin 1 → Bool) :
    (stockLaw rows 1).real (Set.ofPred (failed t bits [(0,0),(0,0),(0,0),(0,0)])) ≤ 3/2^41 :=
  Four.four t bits rows


-- The first unresolved position follows the four certified calls.
open Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) (d : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (failed t b (chain (d+4)))) ≤
      (22635 + 14764*(d:ℝ))/2^54 + (stockLaw rows 1).real (Set.ofPred (After.afterFour t b d)) :=
  After.chain_extension t rows b d

open Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 3 → Bool) (os : List Op)
    (hi : 3 ≤ 2*os.length)
    (h : (stockLaw rows 3).real (Set.ofPred (excess t b os)) ≤ (8817+1620*(os.length:ℝ))/2^54) :
    (stockLaw rows 3).real (Set.ofPred (failed t b os)) ≤ os.length / 2^40 :=
  After.joint_sufficient t b rows os hi h



-- A joint bound on the input and the first four outputs at 1/48 turn.
open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t b (chain 4))) ≤ 5/2^44 :=
  Aggregate.prefix48 t b rows 4 le_rfl

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 2 → Bool) (os : List Op) :
    (stockLaw rows 2).real (Set.ofPred (Aggregate.failed48 t b os)) ≤
      (1/2^44 + 1/2^630 + (2:ℕ) * (1/2^80) + os.length * (1/2^45)) +
      (stockLaw rows 2).real (Set.ofPred (Aggregate.residual48 t b os)) :=
  Aggregate.circuit48 rows t b os



open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) (d : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t b (chain (d+4)))) ≤
      (4995 + 4608*(d:ℝ))/2^54 + (stockLaw rows 1).real (Set.ofPred (Stride.outstanding t b d)) :=
  Stride.extension t b rows d

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) (d : ℕ)
    (h : (stockLaw rows 1).real (Set.ofPred (Stride.outstanding t b d)) ≤
      (60541 + 11776*(d:ℝ))/2^54) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t b (chain (d+4)))) ≤ (d+4:ℝ)/2^40 :=
  Stride.sufficient t b rows d h


open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t b (chain 5))) ≤ 1/2^40 :=
  Five.five40 t b rows

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) (d : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t b (chain (d+5)))) ≤
      (11651 + 4608*(d:ℝ))/2^54 + (stockLaw rows 1).real (Set.ofPred (Five.later t b d)) :=
  Five.after_five t b rows d


open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : Layer.twoLayers os) :
    (stockLaw rows (n+1)).real {v | Layer.missed b t v os} ≤ os.length * (1/2^43) :=
  Layer.used43 b rows t os h

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 3 → Bool) :
    (stockLaw rows 3).real (Set.ofPred (Layer.outputFailure b t Layer.reconvergent)) ≤ 1/2^40 :=
  Layer.reconvergent40 rows t b


open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 847) :
    (stockLaw rows (n+1)).real {v | Layer.missed b t v os} ≤ os.length * (1/2^43) :=
  Fiber.used43 b rows t os h hn

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (o : Op) (h : Fiber.linked (o::os)) (hn : (o::os).length ≤ 847) :
    (stockLaw rows (n+1)).real (Set.ofPred (Fiber.localMiss b t os o)) ≤ 1/2^40 :=
  Fiber.local40 b rows t os o h hn

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (d : ℕ) (hn : d ≤ 29) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t b (chain d))) ≤ 1/2^40 :=
  Fiber.self29 rows t b d hn


open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : Slide.check n os) (hn : os.length ≤ 847) :
    (stockLaw rows (n+1)).real (Set.ofPred (Layer.outputFailure b t os)) ≤ os.length * (1/2^43) :=
  Slide.outputs43 b rows t os h hn

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 3 → Bool) :
    (stockLaw rows 3).real (Set.ofPred (Layer.outputFailure b t Slide.forks)) ≤ 1/2^40 :=
  Slide.forks40 rows t b


open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : Cone.accepts n 847 os) :
    (stockLaw rows (n+1)).real {v | Layer.missed b t v os} ≤ os.length * (1/2^40) :=
  Cone.used40 b rows t os h

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : Cone.accepts n 847 (Cone.distinct n os))
    (hn : Cone.total n (Cone.distinct n os) ≤ 959) :
    (stockLaw rows (n+1)).real {v | Layer.missed b t v os} ≤ 1/2^40 :=
  Cone.repeated40 b t rows os h hn

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (copies : ℕ) :
    (stockLaw rows 1).real {v | Layer.missed b t v (Cone.fan 28 copies)} ≤ 1/2^40 :=
  Cone.fan40 b rows t 28 copies (by decide)


open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example : Coupled.Rate 55 84 := Coupled.rate55

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (o : Op) (h : Slide.check n (o::os)) (hn : (o::os).length ≤ 847) :
    (stockLaw rows (n+1)).real (Set.ofPred (Coupled.fault 55 b t os o)) ≤ 1/2^40 :=
  Coupled.local55 b t rows os o h hn

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (o : Op) (h : Slide.check n (Cone.schedule n os o))
    (hn : (Cone.schedule n os o).length ≤ 847) :
    (stockLaw rows (n+1)).real (Set.ofPred (Coupled.fault 55 b t os o)) ≤ 1/2^40 :=
  Coupled.cone55 b t rows os o h hn


open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : Radius.accepts n os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Radius.outputFailure b t os)) ≤ os.length * (1/2^40) :=
  Radius.output55 b rows t os h

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : Slide.check n os) (hn : os.length ≤ 847) :
    (stockLaw rows (n+1)).real {v | Radius.missed b t 55 v os} ≤ os.length * (1/2^42) :=
  Radius.used42 b rows t os h hn

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 3 → Bool) :
    (stockLaw rows 3).real (Set.ofPred (Radius.outputFailure b t Cone.exampleGates)) ≤ 1/2^40 :=
  Radius.example55 rows t b

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) (k : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Radius.outputFailure b t (Cone.fan 10 k))) ≤ 1/2^40 :=
  Radius.fan55 rows t b 10 k (by decide)


open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : Route.accepts (Route.score n) 875 os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Radius.outputFailure b t os)) ≤ os.length * (1/2^40) :=
  Route.output55 b rows t os h

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 4 → Bool) :
    (stockLaw rows 4).real (Set.ofPred (Radius.outputFailure b t Route.triangle)) ≤ 1/2^40 :=
  Route.triangle55 rows t b


open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : Route.accepts (Cross.score n) 875 os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Radius.outputFailure b t os)) ≤ os.length * (1/2^40) :=
  Cross.output55 b rows t os h

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 3 → Bool) :
    (stockLaw rows 3).real (Set.ofPred (Radius.outputFailure b t Cross.complete)) ≤ 1/2^40 :=
  Cross.complete55 rows t b


open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (m : ℕ) (hm : m < 2502) :
    (stockLaw rows 1).real (Set.ofPred (Signed.transition b t m)) ≤ 1/2^40 :=
  Signed.local48 b rows t m hm

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (m : ℕ) (hm : m ≤ 2513) :
    (stockLaw rows 1).real (Set.ofPred (Layer.outputFailure b t (chain m))) ≤ m * (1/2^40) :=
  Signed.outputs b rows t m hm


open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 2514) :
    (stockLaw rows (n+1)).real (Set.ofPred (Radius.outputFailure b t os)) ≤ os.length * (1/2^40) :=
  FourStep.outputs b rows t os h hn

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 2 → Bool)
    (m : ℕ) (hm : m ≤ 2514) :
    (stockLaw rows 2).real (Set.ofPred (Radius.outputFailure b t (FourStep.adjacent m))) ≤
      m * (1/2^40) :=
  FourStep.adjacent55 rows t b m hm

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (m : ℕ) (hm : m < 2502) :
    (stockLaw rows 1).real (Set.ofPred (FourStep.miss 55 b t (chain m) (0,0))) ≤ 1/2^40 :=
  FourStep.self_local rows t b m hm


open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (hc : Branch.accepts n os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Radius.outputFailure b t os)) ≤
      os.length * (1/2^40) := Branch.outputs b rows t os hc

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (o : Op) (hc : Branch.score n os o < 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (FourStep.miss 55 b t os o)) ≤ 1/2^40 :=
  Branch.local55 b rows t os o hc

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 3 → Bool) :
    (stockLaw rows 3).real (Set.ofPred (Radius.outputFailure b t Slide.forks)) ≤ 1/2^40 :=
  Branch.example55 rows t b


open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : 6304 < os.length) :
    (stockLaw rows (n+1)).real (Set.ofPred (Signed.interrupted b t os)) = 1 :=
  Capacity.certain b t rows os h

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : Fiber.linked os) (hn : 847 ≤ os.length) :
    (stockLaw rows (n+1)).real {v | 6183 < Capacity.passed b t v os} ≤ 847/2^50 :=
  Capacity.likely b t rows os h hn

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) (m : ℕ) :
    (stockLaw rows 1).real {v | 43794 <
      Capacity.low (stockLaw rows 1) 6929 v (Capacity.views b t (chain m))} ≤ 1/2^80 :=
  Capacity.self t rows b m


open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (o : Op) (h : Fiber.linked (o::os)) (hn : os.length ≤ 2479) :
    (stockLaw rows (n+1)).real (Set.ofPred (Fine.excess b t os o)) ≤ 1/2^61 :=
  Fine.linked b rows t os o h hn

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (o : Op) (h : Branch.fits n os (ordered o)) (hn : os.length ≤ 2479) :
    (stockLaw rows (n+1)).real (Set.ofPred (Fine.excess b t os o)) ≤ 1/2^61 :=
  Fine.stock_bound b rows t os o h hn


open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 2512) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 66 os)) ≤ os.length * (1/2^40) :=
  Tilt.outputs66 b rows t os h hn

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (o : Op) (h : Fiber.linked (o::os)) (hn : os.length < 2502) :
    (stockLaw rows (n+1)).real (Set.ofPred (FourStep.miss 65 b t os o)) ≤ 1/2^40 :=
  Tilt.local65 b rows t os o h hn

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example : Tilt.limit 66 = 65075262 ∧ Tilt.limit 65 = 66076419 ∧ Tilt.limit 64 = 67108863 := by
  decide +kernel

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example : FourStep.Rate 66 735 ∧ Coupled.Rate 66 707 := Tilt.priced Tilt.check66


open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 66 os)) ≤ os.length * (1/2^40) :=
  Pivot.outputs66 b rows t os h hn

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (o : Op) (h : Fiber.linked (o::os)) (hn : os.length < 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (FourStep.miss 66 b t os o)) ≤ 1/2^40 :=
  Pivot.local66 b rows t os o h hn

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 66 (chain 4933))) ≤ ((4933:ℕ):ℝ) * (1/2^40) :=
  Pivot.self66 rows t b 4933 (by decide)

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (os : List Op) (h : Pivot.cones n os) :
    Route.accepts (Pivot.score n 735 707) 851 os := Pivot.from_cones os h

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example : Route.accepts (Pivot.score 1 735 707) 851 [(0,1),(0,0),(0,1)] := by
  decide +kernel

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : Verified.accepts n (Cone.distinct n os)) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 66 os)) ≤
      (Cone.distinct n os).length * (1/2^40) := Verified.shared66 b rows t os h

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example {n : ℕ} (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (q : ℕ) (h : Verified.check n 193 165 (Cone.distinct n os) q) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 65 os)) ≤ (q:ℝ)/2^79 :=
  Verified.compact b rows t (by decide) (by decide) Tilt.check65 os q h

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 3 → Bool) :
    (stockLaw rows 3).real (Set.ofPred (Tilt.failure b t 64 Cross.complete)) ≤ 1/2^40 :=
  Verified.complete64 rows t b

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example : ¬ Verified.accepts 1 (Cone.distinct 1 Verified.diamond) := Verified.needs_diamond

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 2 → Bool) :
    (stockLaw rows 2).real (Set.ofPred (Tilt.failure b t 65 Verified.diamond)) ≤ 1/2^40 :=
  Star.diamond65 rows t b

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 65 Verified.reunion)) ≤ 1/2^40 :=
  Star.reunion65 rows t b

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example : ¬ Verified.accepts 0 (Cone.distinct 0 Verified.reunion) ∧
    Star.check (Star.step 0) 0 193 165 (Cone.distinct 0 Verified.reunion) (2^39) :=
  ⟨Verified.needs_more.2,Star.reunion_check⟩

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 2 → Bool) :
    (stockLaw rows 2).real (Set.ofPred (Program.failure b t 65 Program.xorNet)) ≤ 1/2^40 :=
  Program.xor_bound rows t b

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example : Program.check 2 66 4 Program.xorNet = true ∧
    Program.check 2 66 1 Program.xorNet = false := by decide +kernel

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example : Program.check 1 61 1 [(0,1)] = false ∧
    Program.check 2 66 1 [(0,1),(1,0)] = true := by decide +kernel

open Gates.Renew.Direct.History Gates.Renew.Direct.History.Circuit in
example : Program.check 2 66 1 [(0,1),(0,3)] = false ∧
    Program.check 2 64 1 [(0,1),(2,2),(2,0),(3,4)] = true := by decide +kernel

open History History.Circuit
example (s : Setup stock) (t : Stockham.Twiddles) (r : Gates.RowWords) (i : Fin 2048) :
    (𝔼 R, Smooth.norm2 (Smooth.sample s t r i R)) ≤ 2^16 :=
  Smooth.average_bound s t r i

set_option maxRecDepth 8000 in
set_option exponentiation.threshold 8192 in
example (f : Slide.Field → Native.Cipher) (h : Slide.travels f) (p : Signed.Fingerprint) :
    (𝔼 u, flag (Signed.marks (f u) = p)) ≤ 1/2^5516 := Smooth.uniform_marks f h p

example {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (t : Stockham.Twiddles) (g : List Op) (h : Program.valid (n+1) g)
    (hg : g.length ≤ 604) :
    (stockLaw rows (n+1)).real (Set.ofPred (Program.failure bits t 66 g)) ≤ g.length / 2^40 :=
  Program.all66 bits rows t g h hg

example {n : ℕ} (g : List Op) (h : Program.valid (n+1) g) (h₀ : 0 < g.length)
    (hg : g.length ≤ 604) : Program.check (n+1) 66 g.length g :=
  Program.accepts66 g h h₀ hg

example {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (t : Stockham.Twiddles) (os : List Op) (o : Op)
    (h : (Cone.distinct n (Cone.schedule n os o)).length ≤ 594) :
    (stockLaw rows (n+1)).real (Set.ofPred (Coupled.fault 66 bits t os o)) ≤ 1/2^40 :=
  Chronology.cone66 bits rows t os o h

example {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (t : Stockham.Twiddles) (os : List Op) (h : Chronology.cones n os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 66 os)) ≤ os.length * (1/2^40) :=
  Chronology.each bits rows t os h

example (b : Fin 5 → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles) :
    (stockLaw rows 5).real {v | Program.number (Program.decoded b t v) ≠ Program.intended b ∨
      Program.failure b t 64 Program.adder v} ≤ 1/2^40 := Program.sum64 b t rows

example : Chronology.amount 707 604 ≤ 604 * 2^39 ∧ 605 * 2^39 < Chronology.amount 707 605 ∧
    Chronology.amount 50 19 ≤ 2^39 ∧ 2^39 < Chronology.amount 50 20 := by decide +kernel

example (b : Fin 1 → Bool) (r : RowLaws stock) (t : Stockham.Twiddles) (os : List Op)
    (h : (Cone.distinct 0 os).length ≤ 604) :
    (stockLaw r 1).real (Set.ofPred (Tilt.failure b t 66 os)) ≤
      (Cone.distinct 0 os).length * (1/2^40) := Chronology.used66 b r t os h

example : Schur.scale false = 8064 ∧ Fintype.card Schur.Location = 63712591872 :=
  ⟨rfl,Schur.locations⟩

example : Dense.bill 42 ≤ 1/2^123 ∧ Dense.bill 48 ≤ 1/2^95 :=
  ⟨Dense.bill42,Dense.bill48⟩

example (p : Trial) : (𝔼 R, flag (∃ j, p.omitted j (p.state R j.val))) ≤ 1/2^1005 :=
  Dense.rare p

example {n : ℕ} (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (o : Op) (P : Batch (n+1) → Prop) :
    (stockLaw r (n+1)).real {w | P w ∧ Transport.missed b t os o 42 w} ≤
      1/2^42 + Transport.excess b t os o r P (2^81) := Transport.local42 b t os o r P

example {n : ℕ} (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (o : Op) (P : Batch (n+1) → Prop)
    (h : Transport.pairs b t os o r P ≤ 2^11) :
    (stockLaw r (n+1)).real {w | P w ∧ Transport.missed b t os o 48 w} ≤ 1/2^42 :=
  Transport.pairs48 b t os o r P h

example {n : ℕ} (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (o : Op) (P : Batch (n+1) → Prop) :
    Transport.excess b t os o r P (2^81) ≤
      (stockLaw r (n+1)).real {w | P w ∧ ¬Transport.mobile b t os o w} :=
  Transport.compare_rank b t os o r P (by norm_num)

example : Address.bill 42 ≤ 1/2^118 ∧ Address.bill 48 ≤ 1/2^140 ∧
    Address.bill 66 ≤ 1/2^182 := ⟨Address.bill42,Address.bill48,Address.bill66⟩

example (k : BinaryKey) (v : Address.LowFields) :
    Address.decodeSum (Address.encodeSum k v) = Gates.Renew.signedSum k v :=
  Address.decode k v

example {n : ℕ} (b : Fin (n+1) → Bool) (t : Stockham.Twiddles) (os : List Op)
    (o : Op) (w : Batch (n+1)) (h : Address.outside b t os o 42 w) :
    Address.alert 42 (Address.actual b t os o w) := Address.detect b t os o 42 w h

example {n : ℕ} (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (o : Op) (P : Batch (n+1) → Prop) :
    (stockLaw r (n+1)).real {w | P w ∧ Address.outside b t os o 42 w} ≤
      1/2^42 + Address.excess b t os o r P (2^76) := Address.local42 b t os o r P

example {n : ℕ} (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (o : Op) (P : Batch (n+1) → Prop)
    (h : Address.pairs b t os o r P ≤ 2^56) :
    (stockLaw r (n+1)).real {w | P w ∧ Address.outside b t os o 48 w} ≤ 1/2^42 :=
  Address.pairs48 b t os o r P h

example {n : ℕ} (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : Profile.condition b t r os 56 11) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 48 os)) ≤ os.length * (1/2^40) :=
  Profile.joint48 b t r os h

example (b : Fin 1 → Bool) (r : RowLaws stock) (t : Stockham.Twiddles) (m : ℕ)
    (h : Profile.condition b t r (chain m) 34 39) :
    (stockLaw r 1).real (Set.ofPred (Tilt.failure b t 42 (chain m))) ≤ m * (1/2^40) :=
  Profile.self42 t r b m h

example {n : ℕ} (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : Profile.loss b t r os (2^76) (2^81) ≤ Profile.room os.length) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 42 os)) ≤ os.length * (1/2^40) :=
  Profile.loss42 b t r os h

example {Y : Type} [Fintype Y] (k : ℝ) (u v : Y → ℝ) (z : ℝ) :
    Profile.excess u v k ≤ z ↔
      ∀ B : Y → Prop, Profile.portion B u ≤ k * Profile.portion B v + z :=
  Profile.optimal k u v z

example {n : ℕ} (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : Fiber.linked os) (hg : os.length ≤ 4933) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 61 os)) ≤ 1/2^40 :=
  Mirror.linked61 b r t os h hg

example (b : Fin 1 → Bool) (r : RowLaws stock) (t : Stockham.Twiddles) :
    (stockLaw r 1).real (Set.ofPred (Tilt.failure b t 61 (chain 4933))) ≤ 1/2^40 :=
  Mirror.self61 r t b _ le_rfl

example {n : ℕ} (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Stockham.Twiddles)
    (g : List Op) (h : Program.valid (n+1) g) (hg : g.length ≤ 596) :
    (stockLaw r (n+1)).real (Set.ofPred (Program.failure b t 61 g)) ≤ 1/2^40 :=
  Mirror.numbered61 b r t g h hg

example : Mirror.check false 61 62 597 40 = false := by decide +kernel
example : Mirror.check false 62 60 596 40 = false := by decide +kernel
example : Mirror.check true 62 60 967 40 = false := by decide +kernel

example {n : ℕ} (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (o : Op) (hg : (Cone.distinct n (Cone.schedule n os o)).length ≤ 595) :
    (stockLaw r (n+1)).real (Set.ofPred (Coupled.fault 66 b t os o)) ≤ 1/2^40 :=
  Mirror.cone66 b r t os o hg

example (t : Stockham.Twiddles) (a b : Row stock → Poly)
    (ha : ∀ z j, |(a z j:ℝ)| ≤ Tail.maxDigit stock) (hb : ∀ z j, |(b z j:ℝ)| ≤ 2^31)
    (j : Index) :
    |(t.library stock).fused a b j - ∑ i, convolution (a i) (b i) j| ≤ 13 :=
  Precise.fused t a b ha hb j

example (b : Fin 1 → Bool) (r : RowLaws stock) (t : Stockham.Twiddles) :
    (stockLaw r 1).real (Set.ofPred (Tilt.failure b t 72 (chain 4933))) ≤ (4933:ℕ) * (1/2^41:ℝ) :=
  Precise.self72 r t b _ le_rfl

example {n : ℕ} (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : Fiber.linked os) (hg : os.length ≤ 4933) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 66 os)) ≤ 1/2^41 :=
  Precise.joint_link66 b r t os h hg

example {n : ℕ} (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Stockham.Twiddles)
    (g : List Op) (h : Program.valid (n+1) g) (hg : g.length ≤ 605) :
    (stockLaw r (n+1)).real (Set.ofPred (Program.failure b t 72 g)) ≤ g.length / 2^40 :=
  Precise.numbered72 b r t g h hg

example {n : ℕ} (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (o : Op) (hg : (Cone.distinct n (o::os)).length ≤ 596) :
    (stockLaw r (n+1)).real (Set.ofPred (Coupled.fault 72 b t os o)) ≤ 938/2^50 :=
  Precise.local72 b r t os o hg

example : Tilt.limit 72 = 59652323 := by decide +kernel
example : Precise.check false 72 51 3 (1/2^40) = false := by decide +kernel
example : Precise.perGate false 72 51 606 40 = false := by decide +kernel
example : Precise.perGate false 71 53 607 40 = false := by decide +kernel
example : Precise.check true 67 61 2457 (1/2^40) = false := by decide +kernel

open Gates.Renew.Direct.History.Circuit
example : Verifier.check 2 71 1 Program.xorNet := by decide +kernel
example : Verifier.check 2 72 1 Program.xorNet = false := by decide +kernel
example : Verifier.check 5 70 1 Program.adder := by decide +kernel
example : Verifier.check 5 71 1 Program.adder = false := by decide +kernel
example : Verifier.checkChain 72 4933 4933 41 := by decide +kernel
example : Verifier.checkChain 66 4933 1 40 := by decide +kernel
example : Verifier.checkChain 67 4933 1 40 = false := by decide +kernel
example : Verifier.check 1 72 2 [(0,0),(0,2)] = false := by decide +kernel
example : Verifier.check 0 72 1 [(0,0)] = false := by decide +kernel


open Gates.Renew.Direct.History.Circuit
example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (g : ℕ) (h : Merge.increase r t b 42 g ≤ g*(266287969565:ℝ)) :
    (stockLaw r 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) := Merge.chain42 r t b g h

example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) :
    (stockLaw r 1).real (Set.ofPred (Tilt.failure b t 48 (chain 2))) ≤
      (1+1:ℕ)*(1/2^40) := by
  exact Merge.chain48 r t b 1 (by simp [Merge.increase])


open Gates.Renew.Direct.History.Circuit
example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) :
    Merge.added r t b 42 0 ≤ 35048945250 := Coincide.first_gain r t b 42

example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) (g : ℕ)
    (h : Coincide.later r t b 42 g ≤ 266287969565 + (g:ℝ) * 231239024315) :
    (stockLaw r 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+2)))) ≤
      (g+2:ℕ)*(1/2^40) := Coincide.chain42 r t b g h


open Gates.Renew.Direct.History.Circuit
example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) :
    Merge.added r t b 48 0 ≤ 8357 := Edge.first_gain r t b 48

example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) (g : ℕ)
    (h : Coincide.later r t b 48 g ≤ 29981 + (g:ℝ) * 21624) :
    (stockLaw r 1).real (Set.ofPred (Tilt.failure b t 48 (chain (g+2)))) ≤
      (g+2:ℕ)*(1/2^40) := Edge.chain48 r t b g h


example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) :
    (stockLaw r 1).real (Set.ofPred (Tilt.failure b t 48 (chain 3))) ≤
      (3:ℝ)*(1/2^40) := Edge.three48 r t b

open Gates.Renew.Direct.History.Circuit
example (r : RowLaws stock) (t : Stockham.Twiddles) (z w : Merge.Frame) (i j : Bool) :
    Interior.risk r t z w i j 42 ≤ 1081/2^200 := Interior.address r t z w i j

example (r : RowLaws stock) (t : Stockham.Twiddles) (z : Merge.Frame) (i : Bool) :
    Interior.risk r t z z i i 42 ≤ 545/2^200 := Interior.repeated r t z i

open Gates.Renew.Direct.History.Circuit
example : Dyadic.bill Dyadic.use42 199 42 ≤ 1/2^183 := Dyadic.bill42
example : Dyadic.bill Dyadic.use44 180 44 ≤ 1/2^163 := Dyadic.bill44
example : Dyadic.bill Dyadic.use48 148 48 ≤ 1/2^132 := Dyadic.bill48

example (q : Dyadic.Rate) (n d k b : ℕ) (h : Dyadic.check q n d k b) :
    Dyadic.bill q n d ≤ 1/2^b := Dyadic.checked q n h

open Gates.Renew.Direct.History.Circuit
example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) (g : ℕ)
    (h : Renewal.running r t b 48 (min g (2^40)) 8191) :
    (stockLaw r 1).real (Set.ofPred (Tilt.failure b t 48 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) := Renewal.chain48 r t b g h

set_option exponentiation.threshold 8192 in
example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) (g : ℕ)
    (h : Renewal.coincide r t b Renewal.horizon ≤ 1/2^6839) :
    (stockLaw r 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) := Renewal.once42 r t b g h

open Gates.Renew.Direct.History.Circuit
example (r : RowLaws stock) (t : Stockham.Twiddles) (b c : Fin 1 → Bool) :
    ((Merge.keys r).prod ((inputLaw r 1).prod (inputLaw r 1))).real
      (Set.ofPred (Paired.failure t b c 1 1 44)) ≤ 1/2^44 :=
  Paired.five44 r t b c

example (r : RowLaws stock) (t : Stockham.Twiddles) (b c : Fin 1 → Bool) (m n : ℕ)
    (hx : Fintype.card Merge.Frame * Renewal.coincide r t b m ≤ 2^30)
    (hy : Fintype.card Merge.Frame * Renewal.coincide r t c n ≤ 2^30) :
    ((Merge.keys r).prod ((inputLaw r 1).prod (inputLaw r 1))).real
      (Set.ofPred (Paired.failure t b c m n 42)) ≤ (m+n+3:ℕ)*(1/2^40) :=
  Paired.terminal r t b c m n 42 Renewal.covers42 Paired.price42
    (by norm_num) (by norm_num) hx hy

open Gates.Renew.Direct.History.Circuit
example {n : ℕ} (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Stockham.Twiddles)
    (g : List (ℕ × ℕ)) (hv : Program.valid (n+1) g) (h : g.length ≤ 960) :
    (stockLaw r (n+1)).real (Set.ofPred (Program.failure b t 72 g)) ≤ g.length / 2^41 :=
  Grouped.numbered72 b r t g hv h

example {n : ℕ} (g : List (ℕ × ℕ)) (hv : Program.valid (n+1) g)
    (h₀ : 0 < g.length) (h : g.length ≤ 960) :
    Verifier.check (n+1) 72 g.length g := Verifier.accepts72 g hv h₀ h

example {n : ℕ} (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Stockham.Twiddles)
    (os : List (ℕ × ℕ)) (h : (Cone.distinct n os).length ≤ 960) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 67 os)) ≤ 1/2^41 :=
  Grouped.joint67 b r t os h

open Gates.Renew.Direct.History.Circuit
example (r : RowLaws stock) (n : ℕ) :
    (stockLaw r n).real (Set.ofPred Spectral.exception) ≤ 1/2^896 :=
  Spectral.shared r n

example (x y : Spectral.Family) (hx : Spectral.squares x ≤ 1360800000)
    (hy : Spectral.squares y ≤ Spectral.maskCap) :
    (∑ i, Spectral.allowance (x i) (y i)) ≤ 3200 :=
  Spectral.summed x y hx hy

open Gates.Renew.Direct.History.Circuit
example {n : ℕ} (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Stockham.Twiddles)
    (g : List (ℕ × ℕ)) (hv : Program.valid (n+1) g) (h : g.length ≤ 960) :
    (stockLaw r (n+1)).real (Set.ofPred (Program.failure b t 76 g)) ≤ g.length / 2^41 :=
  RMS.numbered76 b r t g hv h

example {n : ℕ} (g : List (ℕ × ℕ)) (hv : Program.valid (n+1) g)
    (h₀ : 0 < g.length) (h : g.length ≤ 960) :
    RMS.checkProgram (n+1) 76 g.length g := RMS.accepts76 g hv h₀ h

example {n : ℕ} (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Stockham.Twiddles)
    (os : List (ℕ × ℕ)) (h : (Cone.distinct n os).length ≤ 960) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 71 os)) ≤ 1/2^40 :=
  RMS.joint71 b r t os h

example : RMS.checkProgram 2 75 1 Program.xorNet := RMS.xor_check
example : RMS.checkProgram 2 76 1 Program.xorNet = false := RMS.xor_reject
example : RMS.checkProgram 5 74 1 Program.adder := RMS.adder_check
example : RMS.checkChain 76 4933 4933 41 := RMS.all_self
example : RMS.checkChain 70 4933 1 40 := RMS.joint_self
example : RMS.checkChain 71 4933 1 40 = false := RMS.reject_joint

open Gates.Renew.Direct.History.Circuit
example : Mixed.witness 42 197 := Mixed.at42
example : Mixed.witness 48 143 := Mixed.at48
example (r : RowLaws stock) (t : Stockham.Twiddles) (z w : Merge.Frame) (i j : Bool) :
    Interior.risk r t z w i j 42 ≤ 1/2^236 := Mixed.address r t z w i j

example (r : RowLaws stock) (t : Stockham.Twiddles) (i : Bool) :
    (𝔼 z, (Merge.keys r).real (Set.ofPred (Paired.reject t i i 42 (z,z)))) ≤ 1/2^197 :=
  Mixed.repeated42 r t i

open Gates.Renew.Direct.History.Circuit
set_option exponentiation.threshold 8192 in
example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (hp : Renewal.coincide r t b Renewal.horizon ≤ 1/2^6813) (g : ℕ) :
    (stockLaw r 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+1)))) ≤
      (g+1:ℕ) * (1/2^40) := Overflow.once42 r t b g hp

example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (hv : Overflow.value r t b Renewal.horizon (2^102) ≤ 4934/2^41) (g : ℕ) :
    (stockLaw r 1).real (Set.ofPred (Tilt.failure b t 48 (chain (g+1)))) ≤
      (g+1:ℕ) * (1/2^40) := Overflow.chain48 r t b g hv

open Gates.Renew.Direct.History.Circuit
example (r : RowLaws stock) (t : Stockham.Twiddles) (b c : Fin 1 → Bool) :
    ((Merge.keys r).prod ((inputLaw r 1).prod (inputLaw r 1))).real
      (Set.ofPred (Paired.failure t b c 1 1 48)) ≤ 3/2^40 :=
  Clipped.five48 r t b c

example (r : RowLaws stock) (t : Stockham.Twiddles) (b c : Fin 1 → Bool) (m n : ℕ)
    (hx : Overflow.value r t b m (2^78) ≤ (m+1:ℕ)*(1/2^40))
    (hy : Overflow.value r t c n (2^78) ≤ (n+1:ℕ)*(1/2^40)) :
    ((Merge.keys r).prod ((inputLaw r 1).prod (inputLaw r 1))).real
      (Set.ofPred (Paired.failure t b c m n 42)) ≤ (m+n+3:ℕ)*(1/2^40) :=
  Clipped.arms42 r t b c m n hx hy

open Gates.Renew.Direct.History.Circuit
example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) :
    (stockLaw r 1).real (Set.ofPred (Tilt.failure b t 42 (chain 4))) ≤ 1/2^39 :=
  Basin.four r t b

example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) (j : ℕ)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    Overflow.value r t b (j+1) (a*c) ≤
      Overflow.value r t b j a + a * (6964 / (4*c)) :=
  Basin.step r t b j ha hc

open Gates.Renew.Direct.History.Circuit

example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) :
    (stockLaw r 1).real (Set.ofPred (Tilt.failure b t 76 (chain 5173))) ≤ 5173/2^40 :=
  Folded.self76 r t b

example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (hl : Fiber.linked os) (hg : os.length ≤ 5111) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 70 os)) ≤ 1/2^40 :=
  Folded.joint70 b r t os hl hg

example : Folded.checkChain 76 5173 5173 40 := Folded.full
example : Folded.checkChain 76 5174 5174 40 = false := Folded.boundary
example : Folded.checkChain 75 5176 5176 40 := Folded.lower
example : Folded.checkChain 70 5111 1 40 := Folded.one_budget
example : Folded.checkChain 70 5112 1 40 = false := Folded.one_more

open Gates.Renew.Direct.History.Circuit
example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : (Cone.distinct n os).length ≤ 1356) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 71 os)) ≤ 1/2^40 :=
  Slope.joint71 b r t os h

example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : ∀ p o q, os = p ++ o::q →
      (Cone.distinct n (Cone.schedule n q o)).length ≤ 1356) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 76 os)) ≤
      os.length * (1/2^41) :=
  Slope.each1356 b r t os h

example {n : ℕ} (g : List Op) (hv : Program.valid (n+1) g)
    (h₀ : 0 < g.length) (h : g.length ≤ 1356) :
    Slope.checkProgram (n+1) 76 g.length g := Slope.accepts76 g hv h₀ h

set_option maxRecDepth 16000 in
example : Slope.checkProgram 2 75 1 Program.xorNet := by decide +kernel
set_option maxRecDepth 16000 in
example : Slope.checkProgram 2 76 1 Program.xorNet = false := by decide +kernel

example : Ticket.lookup [0,0,2,0,1] 0 = 2 ∧ Ticket.lookup [0,0,2,0,1] 2 = 4 := by
  decide +kernel

example : (Ticket.draw 16 [0,1] (false,⟨0,by decide⟩)).val = 65535 ∧
    (Ticket.draw 16 [0,1] (true,⟨0,by decide⟩)).val = 1 := by decide +kernel

example (q : Ticket.Table) (t : Stockham.Twiddles) (b : Fin 2 → Bool) :
    Ticket.misses q 2 (Program.failure b t 75 Program.xorNet) * 2^40 ≤
      1 * Ticket.total q 2 := by
  apply Ticket.numbered
  set_option maxRecDepth 16000 in decide +kernel

open Gates.Renew.Direct.History.Circuit
example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : (Cone.distinct n os).length ≤ 1356) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 76 os)) ≤ 1/2^40 :=
  Margin.joint76 b r t os h

example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : ∀ p o q, os = p ++ o::q →
      (Cone.distinct n (Cone.schedule n q o)).length ≤ 1356) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 82 os)) ≤
      os.length * (1/2^40) :=
  Margin.each1356 b r t os h

example {n : ℕ} (g : List Op) (hv : Program.valid (n+1) g)
    (h₀ : 0 < g.length) (h : g.length ≤ 1356) :
    Margin.checkProgram (n+1) 82 g.length g := Margin.accepts82 g hv h₀ h

example : Margin.checkProgram 2 81 1 Program.xorNet := Margin.xor_check
example : Margin.checkProgram 5 79 1 Program.adder := Margin.adder_check
example : Margin.checkChain 82 5172 5172 40 = false := Margin.stop_5172
example : Margin.checkChain 81 5175 5175 40 := Margin.self_5175
set_option maxRecDepth 16000 in
example : Margin.checkChain 42 5117 1 40 := by decide +kernel

open Gates.Renew.Direct.History.Circuit

example (r : RowLaws stock) (t : Stockham.Twiddles)
    (h : Backward.late r t 42 ≤ 11/2^55) (b : Fin 1 → Bool) (g : ℕ) :
    (stockLaw r 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  Backward.later42 r t b h g

example (r : RowLaws stock) (t : Stockham.Twiddles) :
    Backward.level r t 48 1 ≤ 1/2^73 :=
  Backward.level48 r t

open Gates.Renew.Direct.History.Circuit
example (s : Collapse.Key Collapse.points) (x : Fin Collapse.points) :
    Collapse.event s ((Collapse.advance s)^[6942] x) :=
  Collapse.fails s x

example : Fintype.card Merge.Frame = Collapse.points := Collapse.size

open Gates.Renew.Direct.History.Circuit
example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : (Cone.distinct n os).length ≤ 1356) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 79 os)) ≤ 1/2^40 :=
  Compensated.joint79 b r t os h

example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : ∀ p o q, os = p ++ o::q →
      (Cone.distinct n (Cone.schedule n q o)).length ≤ 1356) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 86 os)) ≤
      os.length * (1/2^40) :=
  Compensated.each1356 b r t os h

example {n : ℕ} (g : List Op) (hv : Program.valid (n+1) g)
    (h₀ : 0 < g.length) (h : g.length ≤ 1356) :
    Compensated.checkProgram (n+1) 86 g.length g := Compensated.accepts86 g hv h₀ h

example : Compensated.checkProgram 2 84 1 Program.xorNet := Compensated.xor_check
example : Compensated.checkProgram 5 83 1 Program.adder := Compensated.adder_check
example : Compensated.checkChain 86 5162 5162 40 = false := Compensated.stop_5162
example : Compensated.checkChain 84 5176 5176 40 := Compensated.self_5176
set_option maxRecDepth 16000 in
example : Compensated.checkChain 42 5117 1 40 := by decide +kernel

open Gates.Renew.Direct.History.Circuit
example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (hc : Window.covers r t b 48 256 16 256 240) (g : ℕ) :
    (stockLaw r 1).real (Set.ofPred (Tilt.failure b t 48 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  Window.medium r t b (by decide) (by decide) hc g

example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (hc : ∀ g, Window.price r t b 48 g ≤ (g+1:ℕ)*(1/2^40)) :
    Window.covers r t b 48 256 16 256 264 :=
  Window.need_medium r t b (by decide) hc

open Gates.Renew.Direct.History.Circuit
example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (hc : Response.later r t 42 3 43) (g : ℕ) :
    (stockLaw r 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  Response.via42 r t b hc g

example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (g : ℕ) :
    Response.shared r t b 48 g ≤ Window.price r t b 48 g ∧
      Window.price r t b 48 g ≤ Overflow.entry + g * Response.limit 171 + Response.shared r t b 48 g :=
  Response.sandwich r t b 48 (by decide) (by decide) Compensated.reference48 g

open Gates.Renew.Direct.History.Circuit
example : Hybrid.pairs [(0,1),(0,0),(0,0)] = 1 := by decide +kernel
example : Hybrid.pairs (chain 16) = 0 := by decide +kernel

example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) :
    Hybrid.shared t 42 b r os ≤ (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 42 os)) ∧
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 42 os)) ≤
      Hybrid.shared t 42 b r os + Hybrid.estimate 190 193 (Hybrid.pairs os) os.length :=
  Hybrid.interval t 42 b r os Hybrid.budget42

example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (h : Hybrid.condition t 48 b r 148) (os : List Op) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 48 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  Hybrid.via48 t b r h os

open Gates.Renew.Direct.History.Circuit

example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) :
    Stopped.total t 42 b r os ≤ (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 42 os)) ∧
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 42 os)) ≤
      Stopped.total t 42 b r os + Hybrid.estimate 190 193 (Hybrid.pairs os) os.length :=
  Stopped.precision t 42 b r Hybrid.budget42 os


open Gates.Renew.Direct.History.Circuit

example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 4379) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 42 os)) ≤ os.length * (1/2^190) :=
  Parity.linked42 t b r os h hn

example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 4096) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 48 os)) ≤ 1/2^136 :=
  Parity.joint48 t b r os h hn

example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 44 (chain 4096))) ≤ 1/2^182 :=
  Parity.self44 t b r 4096 le_rfl

example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (xs ys : List Op) (h : Fiber.linked ys) (hn : ys.length ≤ 5000) :
    |Hybrid.shared t 48 b r (ys ++ xs) - Parity.early t 48 b r xs ys| ≤ 1/2^61 :=
  Parity.last5000 t 48 b r xs ys h hn


open Gates.Renew.Direct.History.Circuit

example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 42 os)) =
      Forward.paid t 42 b r os + Forward.residual t 42 b r os :=
  Forward.partition t 42 b r os

example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 42 os)) ≤
      Forward.residual t 42 b r os + Hybrid.estimate 190 193 (Hybrid.pairs os) os.length :=
  (Forward.bracket t 42 b r os Hybrid.budget42).2.2


open Gates.Renew.Direct.History.Circuit

example : Padded.fits 1404 41 0 9 := by decide +kernel
example : ¬Padded.fits 1405 41 0 9 := by decide +kernel

example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : (Cone.distinct n os).length ≤ 1404) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 72 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  Padded.per72 t b r os h

example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : (Cone.distinct n os).length ≤ 1385) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 55 os)) ≤ 1/2^40 :=
  Padded.joint55 t b r os h

example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : ∀ i, Layer.depth os i ≤ 10) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 48 os)) ≤
      os.length * (1/2^137) :=
  Padded.ten48 t b r os h

example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : Padded.ancestors n 1385 os) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 55 os)) ≤
      os.length * (1/2^40) :=
  Padded.each1385 t b r os h


open Gates.Renew.Direct.History.Circuit

example : Leaf.accepts 3 1 (Leaf.join 12) := by decide +kernel
example : ¬Leaf.accepts 2 1 (Leaf.join 12) := by decide +kernel
example : ¬Fiber.linked (Leaf.join 12) := by decide +kernel

example {n : ℕ} (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin (n+1) → Bool)
    (os : List Op) (h : Leaf.accepts 1356 n os) (hn : os.length ≤ 5117) :
    (stockLaw r (n+1)).real (Set.ofPred (Tilt.failure b t 55 os)) ≤ 1/2^40 :=
  Leaf.once55 t b r os h.1 h.2 hn

example (r : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 2 → Bool) :
    (stockLaw r 2).real (Set.ofPred (Leaf.failed b t 55 1278)) ≤ 1/2^40 :=
  Leaf.xor5116 b t r


open Gates.Renew.Direct.History.Circuit

example (rows : RowLaws stock) (t : Stockham.Twiddles) (z : Response.Fixed → Merge.Frame)
    (j : ℕ) (hj : j ≤ 5516) :
    Response.mean rows (fun k => |Response.bias t 48 k (z k) j|) ≤ Parity.charge j :=
  Countdown.selected rows t 48 (by decide) z j hj

example (rows : RowLaws stock) (t : Stockham.Twiddles) :
    Response.running rows t 48 5103 ≤ 1/2^40 :=
  Countdown.block rows t 48 (by decide)

set_option synthInstance.maxSize 4096 in
example (rows : RowLaws stock) (t : Stockham.Twiddles) :
    Backward.mass (Merge.keys rows) (Backward.danger t 42 4096) ≤ 1/2^188 :=
  Countdown.uniform42 rows t

example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool) (g : ℕ)
    (h : Countdown.remainder rows t 48 ≤ 711/2^61) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  Countdown.all48 rows t b h g

open Gates.Renew.Direct.History.Circuit

example : Slope.area 6 = 6378880 ∧ Tent.ties 6 = 800512 := Tent.exact_count

set_option synthInstance.maxSize 4096 in
example {α : Type} [Fintype α] (f : RingTape → α → Smooth.Space) (h : Rectangle.Light f) :
    (𝔼 R, 𝔼 u, 𝔼 v, Tent.allowance (f R u) (f R v)) ≤ 1/2^2184 :=
  Tent.area_bound f h

example {n : ℕ} (b : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : (Cone.distinct n os).length ≤ 1676) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 72 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  FanIn.per72 t b rows os h

example : FanIn.fits 1676 41 10 = true := by decide +kernel
example : FanIn.fits 1677 41 10 = false := by decide +kernel

example : Rooted.fits 1 3 [(0,1),(0,2),(0,1)] := by decide +kernel
example : ¬Rooted.fits 1 2 [(0,1),(0,2),(0,1)] := by decide +kernel
example : Rooted.fits 1 1 [(2,1),(0,1)] := by decide +kernel

example {n : ℕ} (b : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : (Cone.distinct n os).length ≤ 1989) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 72 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  Rooted.per72 b t rows os h

example {n : ℕ} (b : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : (Cone.distinct n os).length ≤ 1957) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 55 os)) ≤ 1/2^40 :=
  Rooted.joint55 b t rows os h

example {n : ℕ} (b : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : Rooted.fits n 1641 os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 48 os)) ≤ os.length * (1/2^147) :=
  Rooted.eachStrong48 b t rows os h

open Gates.Renew.Direct.History.Circuit

example {n : ℕ} (t : Expansion.Term n) : 2 * (Expansion.front t).card ≤ 2 ^ Expansion.depth t :=
  Expansion.half t

example {n : ℕ} (b : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : ∀ i, Layer.depth os i ≤ 11) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 48 os)) ≤
      (Cone.distinct n os).length * (1/2^147) :=
  Expansion.eleven48 b t os rows h

example {n : ℕ} (b : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : ∀ i, Layer.depth os i ≤ 11) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 72 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  Expansion.eleven72 b t os rows h

example {n : ℕ} (b : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : ∀ i < os.length, (Expansion.nodes (Expansion.expr n os i)).length < 3292) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 72 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  Expansion.through72 b t os rows (Expansion.unfolded os n h (by decide))

example (loop : Bool) (y : Smooth.Space) (m : Rectangle.Marks) :
    (𝔼 z, flag (Diagonal.possible loop y m z)) ≤ 1/2^2628 :=
  Diagonal.uniform loop y m

example : DoubleView.fits 1876 52 9 = true := by decide +kernel
example : DoubleView.fits 1877 52 9 = false := by decide +kernel

example {n : ℕ} (b : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : (Cone.distinct n os).length ≤ 2297) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 72 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  DoubleView.per72 b t rows os h

example {n : ℕ} (b : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : (Cone.distinct n os).length ≤ 2254) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 55 os)) ≤ 1/2^40 :=
  DoubleView.joint55 b t rows os h

example {n : ℕ} (b : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : Rooted.fits n 2263 os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 72 os)) ≤ os.length * (1/2^40) :=
  DoubleView.each72 b t rows os h

example {n : ℕ} (s u : Finset Op) (a : ℕ) (ha : a < n+1)
    (hu : u ⊆ Relabel.image (Relabel.order s n) s) :
    (Grouped.high u a).card * (Grouped.high u a).card ≤ 2*s.card :=
  Relabel.square s u a ha hu

example : Balanced.fits 4100 1858 2051 57 9 2244 90 = true := by decide +kernel
example : Balanced.fits 4101 1858 2051 57 9 2244 90 = false := by decide +kernel

example {n : ℕ} (b : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : ∀ i, Layer.depth os i ≤ 12) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 69 os)) ≤
      (Cone.distinct n os).length * (1/2^45) :=
  Balanced.twelve69 b t os rows h

example {n : ℕ} (b : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : ∀ i, Layer.depth os i ≤ 12) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 72 os)) ≤
      (Cone.distinct n os).length * (1/2^41) :=
  Balanced.twelve72 b t os rows h

example : Charge.Fee 86 (Charge.rate Compensated.at86) :=
  Charge.quote Compensated.at86 (by decide)

example : Charge.Fee 42 (1/2^190) := Charge.hybrid Hybrid.budget42

example {n : ℕ} (b : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : ∀ i, Layer.depth os i ≤ 12) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 86 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  Estimate.twelve86 b t rows os h

example {n : ℕ} (b : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : (Cone.distinct n os).length ≤ 2254) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 76 os)) ≤ 1/2^40 :=
  Estimate.joint76 b t rows os h

example {n : ℕ} (b : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : (Cone.distinct n os).length ≤ 2285) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 86 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  Estimate.per86 b t rows os h

example : Inspect.globalFit Compensated.at86 2285 2285 := by decide +kernel
example : Inspect.globalFit Compensated.at86 2286 2286 = false := by decide +kernel
example : Inspect.globalFit Compensated.at79 1974 1 := by decide +kernel
example : Inspect.globalFit Compensated.at79 1975 1 = false := by decide +kernel
example : Inspect.fits 4100 (chain 12) := by decide +kernel
example : Inspect.fits 4100 (chain 13) = false := by decide +kernel
example : Inspect.checkProgram 2 84 1 Program.xorNet := by decide +kernel
example : Inspect.checkProgram 2 85 1 Program.xorNet = false := by decide +kernel
example : Inspect.checkProgram 1 86 1 [(0,1)] = false := by decide +kernel

example {n : ℕ} (g : List Op) (hv : Program.valid (n+1) g) (h : g.length ≤ 2285) :
    Inspect.checkProgram (n+1) 86 g.length g :=
  Inspect.gate86 g hv h

example {n : ℕ} (t : Stockham.Twiddles) (bits : Fin (n+1) → Bool)
    (rows : RowLaws stock) (os : List Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤
      Occupancy.total t 42 bits rows 190 193 41 os + os.length * (1/2^41) :=
  (Occupancy.interval t 42 bits rows os 190 193 41 Hybrid.budget42 (by decide)).2
example {n : ℕ} (t : Stockham.Twiddles) (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (os : List Op) :
    Occupancy.phaseBill t 48 bits rows os 148 159 63 ≤
      (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) :=
  (Occupancy.phase_interval t 48 bits rows os 148 159 63 Hybrid.budget48 (by decide)).1

example :
    Occupancy.allowance [(0,0),(0,0)] (0,1) 190 193 = (2786:ℝ)^2 * 2^110 :=
  Occupancy.allowance_pair _ _ _ _ (by decide) (by decide)

example : Occupancy.allowance [(0,0)] (0,0) 190 193 = (2786:ℝ) * 2^113 :=
  Occupancy.allowance_one _ _ _ _ (by decide) (by decide)

example : Occupancy.allowance [(0,0)] (0,1) 148 159 = (2786:ℝ) * 2^79 :=
  Occupancy.allowance_one _ _ _ _ (by decide) (by decide)

example {n : ℕ} (t : Stockham.Twiddles) (bits : Fin (n+1) → Bool) (rows : RowLaws stock) :
    Occupancy.phaseDebt t 42 bits rows [(0,0)] (1,1) 190 193 41 = 0 :=
  Occupancy.phase_free _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)

example : ¬ Frontier.fits {(2,1),(2,0)} 0 3 := by decide +kernel
example : Frontier.fits {(2,1),(2,0)} 0 4 := by decide +kernel
example : Frontier.fits {(2,1),(2,0),(3,3)} 2 0 := by decide +kernel

example {n : ℕ} (t : Stockham.Twiddles) (bits : Fin (n+1) → Bool)
    (rows : RowLaws stock) (os : List Op) (h : (Cone.distinct n os).length ≤ 2299) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 80 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  Frontier.per80 bits t rows os h


example (l : ℕ) : Sieve.number 0 (chain l) ≤ l - 5176 := Sieve.self_count l

example {n : ℕ} (t : Stockham.Twiddles) (bits : Fin (n+1) → Bool)
    (rows : RowLaws stock) (h : Sieve.enough bits t 42 rows 190 193 100) :
    Hybrid.goal t 42 bits rows :=
  Sieve.certify bits t 42 rows Hybrid.budget42 (by decide) (by decide) (by decide) h

example {n : ℕ} (t : Stockham.Twiddles) (bits : Fin (n+1) → Bool)
    (rows : RowLaws stock) (h : Sieve.squared bits t 48 rows 148 159) :
    Hybrid.goal t 48 bits rows :=
  Sieve.square_test bits t 48 rows Hybrid.budget48 (by decide) (by decide) h


set_option maxRecDepth 24000 in
example : AngleCount.fits Compensated.at82 5196 (5196/2^40) = true := by decide +kernel

set_option maxRecDepth 24000 in
example : AngleCount.fits Compensated.at69 5197 (5197/2^40) = false := by decide +kernel

set_option maxRecDepth 24000 in
example : AngleCount.fits Compensated.at76 5136 (1/2^40) = true := by decide +kernel

example (t : Stockham.Twiddles) (bits : Fin 1 → Bool) (rows : RowLaws stock) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure bits t 82 (chain 5196))) ≤
      (5196:ℕ) * (1/2^40) :=
  AngleCount.short_self t rows bits _ (by decide)

example {n : ℕ} (t : Stockham.Twiddles) (bits : Fin (n+1) → Bool)
    (rows : RowLaws stock) (os : List Op) (h : Fiber.linked os)
    (hc : AngleCount.cuts (Sieve.best (Sieve.collision bits t 48 rows 148 159 41) n) os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤ os.length * (1/2^40) :=
  AngleCount.collision_test bits t 48 rows os Hybrid.budget48 (by decide) (by decide) h hc


example {n : ℕ} (t : Stockham.Twiddles) (bits : Fin (n+1) → Bool)
    (rows : RowLaws stock) (os : List Op) (h : (Cone.distinct n os).length ≤ 2466) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 80 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  Narrow.per80 bits t rows os h

example : Narrow.cost Compensated.at77 2420 ≤ 1/2^40 := by decide +kernel
example : 1/2^40 < Narrow.cost Compensated.at77 2421 := by decide +kernel
example : Narrow.each Compensated.at86 2452 ≤ 1/2^40 := by decide +kernel
example : 1/2^40 < Narrow.each Compensated.at86 2453 := by decide +kernel
example : Narrow.exactTail (Charge.rate Compensated.at80) 2458 8 ≤ (2466:ℚ)/2^40 :=
  by decide +kernel
example : (2467:ℚ)/2^40 < Narrow.exactTail (Charge.rate Compensated.at80) 2459 8 :=
  by decide +kernel


set_option maxRecDepth 32000 in
example : Accept.checkChain 82 5196 5196 40 = true := by decide +kernel

set_option maxRecDepth 32000 in
example : Accept.checkChain 69 5197 5197 40 = true := by decide +kernel

set_option maxRecDepth 32000 in
example : Accept.checkChain 84 5189 5189 41 = true := by decide +kernel

set_option maxRecDepth 32000 in
example : Accept.checkChain 85 5183 5183 41 = true := by decide +kernel

example : Accept.whole 80 2466 2466 = true := by decide +kernel
example : Accept.whole 80 2467 2467 = true := by decide +kernel
example : Accept.whole 77 2420 1 = true := by decide +kernel
example : Accept.whole 77 2421 1 = true := by decide +kernel
example : Accept.whole 86 2452 2452 = true := by decide +kernel
example : Accept.whole 86 2453 2453 = true := by decide +kernel

example : Accept.checkProgram 2 84 1 [(0,1),(0,2),(1,2),(3,4)] = true := by decide +kernel
example : Accept.checkProgram 2 85 1 [(0,1),(0,2),(1,2),(3,4)] = false := by decide +kernel
example : Accept.checkProgram 1 42 1 [(0,0),(1,2)] = false := by decide +kernel

example : Bands.fits 2048 2455 46 9 = true := by decide +kernel
example : Bands.fits 2049 2455 46 9 = false := by decide +kernel
example : Bands.fits 1994 2395 61 9 = true := by decide +kernel

example {n : ℕ} (t : Stockham.Twiddles) (bits : Fin (n+1) → Bool)
    (rows : RowLaws stock) (os tail : List Op) (hc : Frontier.continues tail)
    (hp : os.length ≤ 2048) (hn : (Cone.distinct n (tail++os)).length ≤ 5196) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 82 (tail++os))) ≤
      (Cone.distinct n (tail++os)).length * (1/2^40) :=
  Bands.extend82 bits t rows os tail hc hp hn

example {n : ℕ} (t : Stockham.Twiddles) (bits : Fin (n+1) → Bool)
    (rows : RowLaws stock) (os tail : List Op) (hc : Frontier.continues tail)
    (hp : os.length ≤ 1994) (hn : (Cone.distinct n (tail++os)).length ≤ 5127) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 78 (tail++os))) ≤ 1/2^40 :=
  Bands.extend78 bits t rows os tail hc hp hn

example : (Bands.unused 1 [(0,1),(3,1),(1,0),(0,1)]).card = 1 := by decide +kernel
example : (Bands.unused 1 [(1,2),(0,1)]).card = 2 := by decide +kernel

example : Priority.fits Compensated.at76 2480 5050 5197 (1/2^40) = true := by decide +kernel
example : Priority.fits Compensated.at76 2480 5050 5198 (1/2^40) = true := by decide +kernel
example : Priority.enough 2510 5050 5239 (5101 * (1/2^40 - Margin.usage Compensated.at83)) =
    true := by decide +kernel
example : Priority.enough 2510 5050 5240 (5101 * (1/2^40 - Margin.usage Compensated.at83)) =
    true := by decide +kernel

example {n : ℕ} (t : Stockham.Twiddles) (bits : Fin (n+1) → Bool)
    (rows : RowLaws stock) (os : List Op) (hl : Fiber.linked os) (hg : os.length ≤ 5239) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 83 os)) ≤ os.length * (1/2^40) :=
  Priority.per83 bits rows t os hl hg

example {n : ℕ} (t : Stockham.Twiddles) (bits : Fin (n+1) → Bool)
    (rows : RowLaws stock) (os : List Op) (hl : Fiber.linked os) (hg : os.length ≤ 5190) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 78 os)) ≤ 1/2^40 :=
  Priority.joint78 bits rows t os hl hg
section
set_option maxRecDepth 32000

example : Accept.checkChain 83 5239 5239 40 = true := by decide +kernel
example : Accept.checkChain 69 5240 5240 40 = true := by decide +kernel
example : Accept.checkChain 84 5234 5234 41 = true := by decide +kernel
example : Accept.checkChain 85 5230 5230 41 = true := by decide +kernel
example : Accept.checkChain 86 5228 5228 40 = true := by decide +kernel
example : Accept.checkChain 86 5229 5229 40 = true := by decide +kernel
example : Accept.checkChain 76 5197 1 40 = true := by decide +kernel
example : Accept.checkChain 76 5198 1 40 = true := by decide +kernel
example : Accept.checkChain 78 5190 1 40 = true := by decide +kernel
example : Accept.branches [(0,3),(4,0),(1,1),(0,1)] = 2 := by decide +kernel
example : Accept.supports 82 2048 5196 5196 = true := by decide +kernel
example : Accept.supports 78 1994 5127 1 = true := by decide +kernel
example : Accept.supports 78 2048 5127 1 = false := by decide +kernel
example : Accept.supports 86 2048 5180 5180 = true := by decide +kernel

example : Accept.checkChain 85 5322 5322 40 = true := by decide +kernel
example : Accept.checkChain 85 5323 5323 40 = true := by decide +kernel
example : Accept.checkChain 83 5324 5324 40 = true := by decide +kernel
example : Accept.checkChain 69 5325 5325 40 = true := by decide +kernel
example : Accept.checkChain 84 5320 5320 41 = true := by decide +kernel
example : Accept.checkChain 84 5323 5323 40 = true := by decide +kernel
example : Accept.checkChain 85 5317 5317 41 = true := by decide +kernel
example : Accept.checkChain 86 5316 5316 40 = true := by decide +kernel
example : Accept.checkChain 86 5317 5317 40 = true := by decide +kernel
example : Accept.checkChain 76 5294 1 40 = true := by decide +kernel
example : Accept.checkChain 76 5295 1 40 = true := by decide +kernel
example : Accept.checkChain 78 5289 1 40 = true := by decide +kernel
example : Accept.supports 84 2048 5316 5316 = true := by decide +kernel
example : Accept.supports 78 1994 5282 1 = true := by decide +kernel
example : Accept.supports 86 2048 5309 5309 = true := by decide +kernel

example : Cone.distinct 0 [(0,0),(1,1),(0,0)] = chain 2 := by decide +kernel
example : Accept.recheck 0 84 1 [(0,0),(1,1),(0,0)] := by decide +kernel

end


example : Visits.verified 5207 7 := Visits.bank
example : Visits.verified 5232 1133 := Visits.near

example {n : ℕ} (t : Stockham.Twiddles) (bits : Fin (n+1) → Bool)
    (rows : RowLaws stock) (os : List Op)
    (hc : Visits.rawScore t 42 bits rows (Visits.rotation bits) [] 190 193 41 os ≤
      os.length * (1/2^39)) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤ os.length * (1/2^40) :=
  Visits.arbitrary42 t bits rows os hc

example (t : Stockham.Twiddles) (bits : Fin 1 → Bool) (rows : RowLaws stock) (m : ℕ)
    (hs : 5232 ≤ m) (hc : Visits.rawFits t 48 bits rows (chain m) 148 159 5232 1133) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure bits t 48 (chain m))) ≤ m * (1/2^40) := by
  apply Visits.self48 t rows bits m
  intro _
  exact ⟨5232,1133,by simpa only [chain,List.length_replicate] using hs,Visits.near,
    Visits.stricter _ _ _ _ _ _ _ hc⟩

example : (256 * (8+2*4099):ℚ) < (8+4099)^2 / 8 := by decide +kernel

example (t : Stockham.Twiddles) (bits : Fin 1 → Bool) (rows : RowLaws stock)
    (h : Lifetime.condition t 42 rows 190 193 bits) :
    ∀ m, (stockLaw rows 1).real (Set.ofPred (Tilt.failure bits t 42 (chain m))) ≤
      (m:ℝ) * (1/2^40) :=
  Lifetime.self42 t rows bits h

example {n : ℕ} (t : Stockham.Twiddles) (bits : Fin (n+1) → Bool)
    (rows : RowLaws stock) (os l : List Op)
    (h : Lifetime.overlap t 48 bits rows (Visits.rotation bits) [] 148 159 41 os 0 ≤
      1/(15*2^40)) (hm : os.length ≤ 2^40) (hl : l <:+ os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 l)) ≤ l.length * (1/2^40) :=
  Lifetime.all_prefixes t 48 bits rows os _ _ Hybrid.budget48 (by decide) hm h hl

example : Backward.harmonic (2^40) ≤ 29 := Lifetime.harmonic_limit le_rfl

example (t : Stockham.Twiddles) (f : Fin 1 → Bool) (rows : RowLaws stock) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure f t 83 (chain 5324))) ≤
      (5324:ℝ) * (1/2^40) := by
  have hl := Cascade.per83 f rows t _ (Fiber.self_linked 5324)
    (show (chain 5324).length ≤ 5324 from List.length_replicate.le)
  simpa only [chain,List.length_replicate,Nat.cast_ofNat] using hl

example {n : ℕ} (t : Stockham.Twiddles) (bits : Fin (n+1) → Bool)
    (rows : RowLaws stock) (os : List Op) (h : Fiber.linked os) (hg : os.length ≤ 5294) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 76 os)) ≤ 1/2^40 :=
  Cascade.joint76 bits rows t os h hg

example : Cascade.admissible 1 5050 (101/100) := by decide +kernel
example : Cascade.admissible 2048 5150 33 := by decide +kernel
example : Cascade.admissible 2048 5150 32 = false := by decide +kernel
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 24000 in
example : Cascade.fits Compensated.at69 2590 5050 5325 (5325/2^40) = false := by decide +kernel

example {n : ℕ} (t : Stockham.Twiddles) (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (xs ys : List Op) (hs : Frontier.continues xs) (hp : ys.length ≤ 2048)
    (hg : (Cone.distinct n (xs++ys)).length ≤ 5316) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 84 (xs++ys))) ≤
      (Cone.distinct n (xs++ys)).length * (1/2^40) :=
  Opening.per84 bits rows t ys xs hs hp hg

example {n : ℕ} (t : Stockham.Twiddles) (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (xs ys : List Op) (hs : Frontier.continues xs) (hp : ys.length ≤ 1994)
    (hg : (Cone.distinct n (xs++ys)).length ≤ 5282) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 78 (xs++ys))) ≤ 1/2^40 :=
  Opening.joint78 bits rows t ys xs hs hp hg

example {n : ℕ} (bits : Fin (n+1) → Bool) (t : Stockham.Twiddles)
    (rows : RowLaws stock) (os : List Op) (h : (Cone.distinct n os).length ≤ 2506) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 79 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  Strata.per79 bits t rows os h

example : Strata.cost Compensated.at76 2472 ≤ 1/2^40 := by decide +kernel
example : 1/2^40 < Strata.cost Compensated.at76 2473 := by decide +kernel
example : Strata.each Compensated.at84 2505 ≤ 1/2^40 := by decide +kernel
example : 1/2^40 < Strata.each Compensated.at84 2506 := by decide +kernel
example : Strata.exactTail (Charge.rate Compensated.at79) 2498 8 ≤ (2506:ℚ)/2^40 :=
  by decide +kernel
example : (2507:ℚ)/2^40 < Strata.exactTail (Charge.rate Compensated.at79) 2499 8 :=
  by decide +kernel
example : Accept.whole 79 2506 2506 = true := by decide +kernel
example : Accept.whole 79 2507 2507 = false := by decide +kernel
example : Accept.whole 84 2505 2505 = true := by decide +kernel
example : Accept.whole 84 2506 2506 = false := by decide +kernel
example : Accept.whole 86 2496 2496 = true := by decide +kernel
example : Accept.whole 86 2497 2497 = false := by decide +kernel
example : Accept.whole 77 2471 1 = true := by decide +kernel
example : Accept.whole 77 2472 1 = false := by decide +kernel



-- Allow the target to depend on the common ring tape.
set_option exponentiation.threshold 8000 in
example (s : Setup stock) (t : Stockham.Twiddles) (r : Gates.RowWords) (i j : Fin 2048)
    (a b : Basin.Bins → Gates.Renew.Direct.Vector) (target : RingTape → Mosaic.Stamp) :
    (𝔼 u, 𝔼 v, 𝔼 R, flag (Mosaic.fits 64
      (Mosaic.stamp s t r i (Merge.representative u) R + Mosaic.put (a u) -
        (Mosaic.stamp s t r j (Merge.representative v) R + Mosaic.put (b v) + target R))))
      ≤ 1/2^6928 :=
  Mosaic.offsets s t r i j a b target

example (x y z w : Native.Cipher) (hx : Triple.active x) (hy : Triple.active y)
    (hn : ¬Minor.difference x y z w) :
    ∃ a b, Minor.relation x y z w (Minor.value a) (Minor.value b) :=
  Minor.dependent x y z w hx hy hn

example (x y z w : Native.Cipher) (hx : Triple.active x) (h : Minor.multiple x y)
    (hn : ¬Minor.difference x y z w) :
    ∃ a, Minor.relation x y z w (Minor.twice a) 0 :=
  Minor.repeated x y z w hx h hn

-- Both earlier switch requests may use all the common ring masks.
set_option exponentiation.threshold 8000 in
example (t : Stockham.Twiddles) (k : Triple.Secret) (r : Gates.RowWords)
    (X Y : RingTape → Native.Cipher) :
    (𝔼 A, 𝔼 V, flag (TwoStep.rankTwo (X A) (Y A) ∧
      TwoStep.equalAngles t k r A (X A) (Y A) V)) ≤ 1/2^6897 :=
  TwoStep.distinct t k r X Y

set_option synthInstance.maxSize 4096 in
set_option exponentiation.threshold 2048 in
example (rows : RowLaws stock) (t : Stockham.Twiddles) :
    Backward.mass (Merge.keys rows) (fun q a => ¬Parallel.admitted t q a) ≤ 1/2^1238 :=
  Parallel.missed rows t

example (rows : RowLaws stock) (t : Stockham.Twiddles) :
    Merge.moment (Merge.keys rows) (uniform Merge.Frame) (Parallel.admitted t)
      (Parallel.double t) ≤ 2^45 :=
  Parallel.moment rows t

example (rows : RowLaws stock) (t : Stockham.Twiddles) :
    Backward.level rows t 42 2 ≤ 1/2^82 ∧ Backward.level rows t 44 2 ≤ 1/2^74 ∧
      Backward.level rows t 48 2 ≤ 1/2^57 :=
  ⟨Parallel.level42 rows t,Parallel.level44 rows t,Parallel.level48 rows t⟩

example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (h : Parallel.later rows t 48 ≤ 11/2^55) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  Parallel.chain48 rows t b h g

-- The mask comparison includes the 2048th carry bin.
example (v : Gates.Renew.Direct.Vector) (u : Nibble.Block) :
    Transport.angles (v + Nibble.offset (Nibble.bits v) u) = Transport.angles v :=
  Nibble.stays v u

example (t : Stockham.Twiddles) (k : Response.Fixed) (f : Hybrid.Registers)
    (os : List Op) (o : Op) (F : Gates.Renew.Direct.Vector → ℝ) (hn : ∀ v, 0 ≤ F v) :
    (𝔼 V, flag (Nibble.available (Nibble.replay t k f (fun _ => none) os V) os.length o) *
      F (Nibble.seen k (Hybrid.query (Hybrid.run t k f os V) o) V)) ≤
      (1 + 2048*(os.length:ℝ)) * 𝔼 v, F v :=
  Nibble.actual_mask t k f os o F hn

example (rows : RowLaws stock) (t : Stockham.Twiddles) {n : ℕ}
    (b : Fin (n+1) → Bool) (os : List Op) (h : os.length ≤ 2^40) :
    Pinned.interval t 42 b rows os 88 (Pinned.dynamic 2) ∧
    Pinned.interval t 44 b rows os 82 (Pinned.dynamic 2) ∧
    Pinned.interval t 48 b rows os 46 (Pinned.dynamic 2) :=
  ⟨Pinned.cells2_at42 t b rows os h,Pinned.cells2_at44 t b rows os h,
    Pinned.cells2_at48 t b rows os h⟩

example (rows : RowLaws stock) (t : Stockham.Twiddles) {n : ℕ}
    (b : Fin (n+1) → Bool) (os : List Op) (h : os.length ≤ 8192) :
    Pinned.interval t 42 b rows os 46 (Pinned.dynamic 6) ∧
    Pinned.interval t 48 b rows os 52 (Pinned.dynamic 4) :=
  ⟨Pinned.cells6_at42 t b rows os h,Pinned.cells4_at48 t b rows os h⟩

example (rows : RowLaws stock) (t : Stockham.Twiddles) {n : ℕ}
    (b : Fin (n+1) → Bool) (os : List Op)
    (h : Pinned.remainder t 48 b rows os (Pinned.dynamic 2) ≤
      os.length * (1/2^40 - 1/2^46)) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 48 os)) ≤
      os.length * (1/2^40) :=
  Pinned.certify48 t b rows os h

example (rows : RowLaws stock) (t : Stockham.Twiddles) (bits : Fin 14 → Bool) :
    0 < (Hybrid.base rows 13).real {x | ∀ W, Stair.separates t bits x W} :=
  Stair.positive t bits rows

example {L : Nibble.HistoryLog} {c : Native.Cipher} (h : Stair.realizes L 13)
    (hc : Stair.finalRow c 13) :
    Pinned.ready Stair.siteAt L 13 c ∧
      ∀ d, Nibble.silent L 13 d → Gates.Renew.Direct.coeff c d = 0 :=
  Stair.separate h hc

-- The last gate reads the first bootstrapped ciphertext twice.
example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 28 → Bool) :
    0 < (stockLaw rows 28).real (Set.ofPred (Panel.event t b)) :=
  Panel.positive rows t b

example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 28 → Bool) :
    (stockLaw rows 28).real (Set.ofPred (Panel.missed t 42 b)) ≤ 1/2^149 ∧
    (stockLaw rows 28).real (Set.ofPred (Panel.missed t 44 b)) ≤ 1/2^151 ∧
    (stockLaw rows 28).real (Set.ofPred (Panel.missed t 48 b)) ≤ 1/2^115 :=
  ⟨Panel.at42 rows t b,Panel.at44 rows t b,Panel.at48 rows t b⟩

example (L : Nibble.HistoryLog) (n : ℕ) : Reserve.total L n ≤ 6895 :=
  Reserve.limit L n

example (t : Stockham.Twiddles) (k : Response.Fixed) (f : Hybrid.Registers)
    (W : SwitchMasks) (os : List Op) (m : ℕ) :
    Reserve.hits t k f W (fun _ => none) (Pinned.dynamic m) os ≤ 6895 :=
  Reserve.dynamic t k f W _ os m

-- This concerns the test alone, including on fully correct executions.
example (rows : RowLaws stock) (t : Stockham.Twiddles) (bits : Fin 1 → Bool) :
    (stockLaw rows 1).real (Set.ofPred (Reserve.gap t (chain 6896) bits)) = 1 :=
  Reserve.self_chain t rows bits _ (by decide)

example : Bundle.discount < 1/2^22 := by norm_num [Bundle.discount]
example : Bundle.breadth (Bundle.record ∅ 0) ⟨0,by decide⟩ = 808568 := by
  simp [Bundle.breadth,Bundle.cost]
example : Bundle.binary (-2) ≠ Bundle.binary (-1) ∧
    Bundle.binary (-1) = Bundle.binary 1 := by decide +kernel

set_option synthInstance.maxSize 4096 in
example (rows : RowLaws stock) (t : Stockham.Twiddles) {d : ℕ}
    (hd : 42 ≤ d) (hu : d ≤ 55) :
    Backward.mass (Merge.keys rows) (Backward.danger t d 5000) ≤ 1/2^68 :=
  Revisit.medium rows t hd hu le_rfl

set_option synthInstance.maxSize 4096 in
example (rows : RowLaws stock) (t : Stockham.Twiddles) :
    Backward.mass (Merge.keys rows) (Backward.danger t 48 4800) ≤ 1/2^92 :=
  Revisit.short rows t (by decide) (by decide) le_rfl

example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (g : ℕ) (hg : g ≤ 4873) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 55 (chain g))) ≤ 1/2^81 :=
  Beyond.through4873 rows t b (by decide) (by decide) hg

example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (hc : Beyond.rest rows t 42 5000 ≤ 1/(2786*2^40) - 29/2^68) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  Beyond.every rows t b (by decide) (by decide) hc g

set_option maxRecDepth 24000 in
example : Beyond.fitsPrice 4873 81 = true ∧ Beyond.fitsPrice 4874 81 = false := by
  decide +kernel

example : Peak.peak * 2786 ≤ 311 * 32^630 := Peak.numeric

example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (g : ℕ) (hg : g ≤ 5001) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 55 (chain g))) ≤ 1/2^60 :=
  Polar.through5001 rows t b (by decide) (by decide) hg

example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (hc : Beyond.rest rows t 42 5000 ≤ 1/(311*2^40) - 29/2^68) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  Polar.every rows t b (by decide) (by decide) hc g

set_option maxRecDepth 24000 in
example : Polar.fitsPrice 5001 60 = true ∧ Polar.fitsPrice 5002 60 = false := by
  decide +kernel

example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (k : Response.Fixed) (d n : ℕ) (y : Merge.Frame) :
    Response.mass rows t b d k n y ≤ 311 / Fintype.card Merge.Frame :=
  Aperture.density rows t b d k n y

example : Parity.reserve 5127 ≤ 1/2^35 := Aperture.charge

example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (k : Response.Fixed) (i : ℕ) (f : Merge.Frame → ℝ) :
    (∑ y, Response.mass rows t b 42 k i y * f y) =
      Scalar.seed rows t b k (Scalar.iterate t 42 k f i) :=
  Scalar.exact rows t b 42 k (by decide) f i

example (rows : RowLaws stock) (t : Stockham.Twiddles) (j : ℕ) :
    Scalar.cost rows t 44 j ≤ 311 * Response.excess rows t 44 j :=
  Scalar.le_clipped rows t 44 j

example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (hc : Aperture.tests 51 (Scalar.cost rows t 48)) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  Scalar.via48 rows t b hc n

set_option synthInstance.maxSize 4096 in
example (rows : RowLaws stock) (t : Stockham.Twiddles) (g : ℕ) (hg : g ≤ 5294) :
    Backward.mass (Merge.keys rows) (Backward.danger t 55 g) ≤ 1/2^40 :=
  Ripple.through5294 rows t (by decide) (by decide) hg

example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (hc : Beyond.rest rows t 44 5226 ≤ 1/(311*2^40) - 29/2^68) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  Ripple.every rows t b (by decide) (by decide) hc g

example (rows : RowLaws stock) (t : Stockham.Twiddles) (b : Fin 1 → Bool)
    (hc : Ripple.tests (Scalar.cost rows t 42)) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  Ripple.via42 rows t b hc n

example (s : Setup stock) (t : Stockham.Twiddles) (r : Gates.RowWords) (R : RingTape)
    (i : Fin 2048) {u v : Vector} (h : Seam.bins u = Seam.bins v) :
    Layer.output s t r u i R = Layer.output s t r v i R := Seam.output s t r R i h

example (s : Setup stock) (p : Z) (y : Fin 2048 × Merge.Off) :
    (𝔼 u, flag (Seam.frame s p u = y)) ≤ (229:ℝ) / 2048 / Fintype.card Merge.Off :=
  Seam.point s p y

example {n : ℕ} (b : Fin (n+1) → Bool) (k : Triple.Secret) (t : Stockham.Twiddles)
    (e : Fin (n+1) → Word) (r : Gates.RowWords) (os : List Op) (j : ℕ) (hj : j < n+1+os.length) :
    Seam.ready (Chronology.trace b k t e r os) j :=
  Seam.available b k t e r os j hj

example (loop : Bool) (y : Smooth.Space) (m : Rectangle.Marks) :
    (𝔼 z, flag (Trit.possible loop y m z)) ≤ 1/2^2711 :=
  Trit.uniform loop y m

example : Fintype.card Trit.Ticket = 2^7 * 284416 := Trit.ticket_card

example {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (t : Stockham.Twiddles) (os : List Op) (h : (Cone.distinct n os).length ≤ 2539) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  Fringe.arbitrary bits t 42 rows os (by decide) (by decide) h

example : Fringe.whole 84 2539 2539 := by decide +kernel
example : Fringe.whole 84 2540 2540 = false := by decide +kernel
example : Fringe.whole 85 2538 2538 := by decide +kernel
example : Fringe.whole 86 2530 2530 := by decide +kernel
example : Fringe.whole 86 2531 2531 = false := by decide +kernel
example : Fringe.whole 77 2505 1 := by decide +kernel
example : Fringe.whole 77 2506 1 = false := by decide +kernel
example : Fringe.whole 78 2503 1 := by decide +kernel

-- Stage 3 (`Circuit.FringeWide`): unrestricted arbitrary-wiring 3,000-gate certification and multi-cone corollary.
example {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (t : Stockham.Twiddles) (os : List Op) (h : (Cone.distinct n os).length ≤ 3000) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 82 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  FringeWide.per82 bits t rows os h

example {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (t : Stockham.Twiddles) (os : List Op) (h : (Cone.distinct n os).length ≤ 3000) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 84 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  FringeWide.per84 bits t rows os h

example {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (t : Stockham.Twiddles) (os : List Op) (h : (Cone.distinct n os).length ≤ 2997) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 85 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  FringeWide.per85 bits t rows os h

example {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (t : Stockham.Twiddles) (os : List Op) (h : (Cone.distinct n os).length ≤ 2985) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 86 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  FringeWide.per86 bits t rows os h

example {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (t : Stockham.Twiddles) (os : List Op) (h : (Cone.distinct n os).length ≤ 3000) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  FringeWide.arbitrary bits t rows os (by decide) (by decide) h

example {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (t : Stockham.Twiddles) (os : List Op) (h : (Cone.distinct n os).length ≤ 2941) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 77 os)) ≤ 1/2^40 :=
  FringeWide.joint77 bits t rows os h

example {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (t : Stockham.Twiddles) (os : List Op) (h : (Cone.distinct n os).length ≤ 2938) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 78 os)) ≤ 1/2^40 :=
  FringeWide.joint78 bits t rows os h

example {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (t : Stockham.Twiddles) (os : List Op) (h : (Cone.distinct n os).length ≤ 2941) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤ 1/2^40 :=
  FringeWide.joint bits t rows os (by decide) (by decide) h

example : FringeWide.eachWide Compensated.at84 3000 ≤ 1/2^40 ∧
    ¬(FringeWide.eachWide Compensated.at84 3001 ≤ 1/2^40) := by decide +kernel
example : FringeWide.eachWide Compensated.at85 2997 ≤ 1/2^40 ∧
    ¬(FringeWide.eachWide Compensated.at85 2998 ≤ 1/2^40) := by decide +kernel
example : FringeWide.eachWide Compensated.at86 2985 ≤ 1/2^40 ∧
    ¬(FringeWide.eachWide Compensated.at86 2986 ≤ 1/2^40) := by decide +kernel
example : FringeWide.costWide Compensated.at77 2941 ≤ 1/2^40 ∧
    ¬(FringeWide.costWide Compensated.at77 2942 ≤ 1/2^40) := by decide +kernel
example : FringeWide.costWide Compensated.at78 2938 ≤ 1/2^40 ∧
    ¬(FringeWide.costWide Compensated.at78 2939 ≤ 1/2^40) := by decide +kernel

example : FringeWide.whole 84 3000 3000 := by decide +kernel
example : FringeWide.whole 84 3001 3001 = false := by decide +kernel
example : FringeWide.whole 85 2997 2997 := by decide +kernel
example : FringeWide.whole 86 2985 2985 := by decide +kernel
example : FringeWide.whole 77 2941 1 := by decide +kernel
example : FringeWide.whole 77 2942 1 = false := by decide +kernel
example : FringeWide.whole 78 2938 1 := by decide +kernel

example {n d : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (B : ℕ) (g : List Op) (h : FringeWide.Passed (n+1) d B g) :
    (stockLaw rows (n+1)).real (Set.ofPred (Program.failure bits t d g)) ≤ (B : ℝ) / 2^40 :=
  FringeWide.certified bits rows t B g h

example {n : ℕ} (g : List Op) (hv : Program.valid (n+1) g) (h : g.length ≤ 3000) :
    FringeWide.checkProgram (n+1) 84 g.length g = true :=
  FringeWide.gate84 g hv h

example {n : ℕ} (g : List Op) (hv : Program.valid (n+1) g) (h : g.length ≤ 2997) :
    FringeWide.checkProgram (n+1) 85 g.length g = true :=
  FringeWide.gate85 g hv h

example {n : ℕ} (g : List Op) (hv : Program.valid (n+1) g) (h : g.length ≤ 2985) :
    FringeWide.checkProgram (n+1) 86 g.length g = true :=
  FringeWide.gate86 g hv h

example {N d B : ℕ} (g : List Op) (h : Fringe.checkProgram N d B g = true) :
    FringeWide.checkProgram N d B g = true :=
  FringeWide.preserved g h

example {n d : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (hd : 42 ≤ d) (hu : d ≤ 77) (os : List Op) (h : FringeWide.allPaidWide n os = true) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ os.length * (1/2^40) :=
  FringeWide.cone_cover_per77 bits rows t hd hu os h

example (s : Setup stock) (p : Z) (u : Vector) (i : RoundIdx) :
    (Finset.univ.image (SliceCell.read s p u i)).card ≤ 4096 := SliceCell.count s p u i

example {m : ℕ} (f : Transcript.Log m Bool → Transcript.Log m Bool)
    (hf : Transcript.Prior f) : f (Transcript.play f) = Transcript.play f := Transcript.fixed f hf

example (s : Setup stock) (x : Errors stock) (c : Native.Cipher) (i : RoundIdx)
    (W : SwitchMasks) : mask s x c W i = mask s x c 0 i + coeff c (Response.column W i) :=
  ColumnLaw.affine s x c i W

set_option synthInstance.maxSize 4096 in
example {n : ℕ} (bits : Fin (n+1) → Bool) (t : Stockham.Twiddles) (rows : RowLaws stock)
    (os : List Op) (h : Logged.unpaid t 42 bits rows os 189 ≤
      (Cone.distinct n os).length * (1/2^40 - 1/2^189)) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤
      (Cone.distinct n os).length * (1/2^40) := Logged.stock42 t bits rows os h

example {n : ℕ} (bits : Fin (n+1) → Bool) (t : Stockham.Twiddles) (rows : RowLaws stock)
    (os : List Op) (h : 8020 ≤ (Cone.distinct n os).length)
    (hu : (Cone.distinct n os).length < 2^40) :
    ¬ Logged.unpaid t 42 bits rows os 189 ≤ (Cone.distinct n os).length * (1/2^40 - 1/2^189) :=
  LogLimit.incompatible t 42 bits rows os (p := 189) Hybrid.budget42 h hu

example : Endpoint.prefixes (fun b => (b.length : ℝ)) [(0,0),(0,0),(1,0)] = 6 := by
  norm_num [Endpoint.prefixes]

set_option synthInstance.maxSize 4096 in
example {n : ℕ} (bits : Fin (n+1) → Bool) (t : Stockham.Twiddles) (rows : RowLaws stock)
    (os : List Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) =
      Offset.baseline t 42 bits rows os + Offset.correction t 42 bits rows os :=
  Offset.exact_risk t 42 bits rows os (by decide)

example (n : ℕ) (os : List Op) (h : Fiber.linked os) :
    Screen.count n os ≤ os.length - 5297 := Screen.serial n os h

set_option synthInstance.maxSize 4096 in
example {n : ℕ} (bits : Fin (n+1) → Bool) (t : Stockham.Twiddles) (rows : RowLaws stock)
    (os : List Op) (h : Screen.count n os = 0) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤
      os.length * (1/2^40) := Screen.known t 48 bits rows os (by decide) (by decide) h

example {n : ℕ} (bits : Fin (n+1) → Bool) (t : Stockham.Twiddles) (rows : RowLaws stock)
    (h : Screen.condition t 42 bits rows 190) :
    Hybrid.goal t 42 bits rows := Screen.stock42 t bits rows h

example (a : Z) : Harmonic.chi a = 1 ↔ a = 0 := Harmonic.primitive a

example {m : ℕ} (cs : Fin m → Native.Cipher) (s : Setup stock) (x : Errors stock)
    (i : RoundIdx) (u : Fin m → Vector) (y : Fin m → ColumnLaw.Cell)
    (h : Function.Surjective (Harmonic.requests cs)) :
    Offset.contrast s x i cs u y = 0 := Harmonic.exact_of_free s x i cs u y h

set_option synthInstance.maxSize 4096 in
example {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : Chord.fits t bits rows os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤
      (Cone.distinct n os).length * (1/2^40) := Chord.stock48 t bits rows os h

example : ¬Function.Surjective (Harmonic.requests HalfWave.tape) := HalfWave.singular
example : Chord.ready HalfWave.tape 41 := HalfWave.passes

set_option synthInstance.maxSize 4096 in
example (s : Setup stock) (x : Errors stock) (P : (Fin 13 → ColumnLaw.Cell) → Prop) :
    |(𝔼 W, flag (P (ColumnLaw.rotation s x (fun _ => HalfWave.tape) W))) -
      (𝔼 z, flag (P (Transcript.fresh (fun _ => HalfWave.tape) (ColumnLaw.observe s x) z)))|
       ≤ 1/2^42 := HalfWave.rounded s x P

example : Sparse.cutoff 5517 = 550 := by decide
example : Sparse.cutoff 5518 = 470 := by decide
example : Sparse.cutoff 8019 = 470 := by decide
example : Sparse.cutoff (2^40) = 72 := by decide

section
set_option synthInstance.maxSize 4096
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
variable (os : List Op) (hl : Fiber.linked os)

include hl in
example (hn : os.length ≤ 2^40) :
    Sparse.risk rows bits t os 72 ≤ os.length * (1/2^190 + 1/2^88) :=
  Sparse.all72 rows bits t os hl hn

include hl in
example (hn : os.length ≤ 5517) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      Sparse.heavy rows bits t 550 os + os.length * (1/2^41) :=
  Sparse.price550 rows bits t os hl hn

include hl in
example (hn : os.length ≤ 8019) (ha : Sparse.fits rows bits t os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤
      os.length * (1/2^40) :=
  Sparse.certified rows bits t os 48 (by decide) (by decide) hl (by omega) ha

include hl in
example (hn : 8020 ≤ os.length) (hu : os.length < 2^40) :
    ¬ Sparse.fits rows bits t os := Sparse.incompatible rows bits t os hl hn hu
end

example : Pair.room 2602 = 3590 := by decide
example : Pair.room 2064 = 2514 := by decide

set_option synthInstance.maxSize 4096 in
example (s : Setup stock) (t : Stockham.Twiddles) (r : Gates.RowWords) (p : Fin 65536)
    (A : RingTape → Native.Cipher) :
    (𝔼 R, 𝔼 u, 𝔼 v, flag
      (Pair.records s t r true p R (A R) u = Pair.records s t r true p R (A R) v)) ≤
        1/2^5465 := Pair.same s t r true p A

example : Distance.cutoff 5517 = 922 := by decide
example : Distance.cutoff 5518 = 749 := by decide
example : Distance.cutoff 8019 = 749 := by decide
example : Distance.cutoff (2^40) = 104 := by decide

section
set_option synthInstance.maxSize 4096
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
variable (os : List Op) (hl : Fiber.linked os)

include hl in
example (hn : os.length ≤ 2^40) :
    Sparse.risk rows bits t os 72 ≤ 1/2^5516 + os.length * (1/2^313) :=
  Distance.base72 rows bits t os hl hn

include hl in
example (hn : os.length ≤ 5517) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      Sparse.heavy rows bits t (Distance.cutoff os.length) os + os.length * (1/2^41) :=
  Distance.transfer rows bits t os hl (by omega)

include hl in
example (hn : os.length ≤ 8019) (ha : Distance.fits rows bits t os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤
      os.length * (1/2^40) :=
  Distance.certified rows bits t os 48 (by decide) (by decide) hl (by omega) ha

include hl in
example (hn : 8020 ≤ os.length) (hu : os.length < 2^40) :
    ¬ Distance.fits rows bits t os := Distance.incompatible rows bits t os hl hn hu
end

example {n : ℕ} (cs : Fin n → Native.Cipher) (h : Prefix.full cs 5145) :
    (Harmonic.residual (Harmonic.requests cs)).card ≤ 65536^(n-5145) :=
  Prefix.total cs 5145 h

example : Quarter.low HalfWave.half := by unfold Quarter.low; decide +kernel
example : Quarter.low 16384 := by unfold Quarter.low; decide +kernel
example : ¬ Quarter.low 8192 := by unfold Quarter.low; decide +kernel

example {n : ℕ} (cs : Fin n → Native.Cipher) (k : Harmonic.Tuple n)
    (hk : k ∈ Quarter.remainder Quarter.paid cs) (hs : ¬ Sparse.small cs 922) :
    ¬ Quarter.basic k ∧ 923 ≤ (Sparse.supp k).card :=
  ⟨(Quarter.remaining cs k hk).2.1,Quarter.weak_count cs k hk hs⟩

section
set_option synthInstance.maxSize 4096
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
variable (os : List Op) (hl : Fiber.linked os) (hn : os.length ≤ 5517)

include hl hn in
example : (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
    Quarter.residualRisk rows bits t os + os.length * (1/2^41) :=
  Quarter.probability rows bits t os hl hn

include hl hn in
example (h : Quarter.fits rows bits t os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤
      os.length * (1/2^40) :=
  Quarter.certified rows bits t os 48 (by decide) (by decide) hl hn h

include hl hn in
example (h : Quarter.residualRisk rows bits t os ≤ os.length * (1/2^41)) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤
      os.length * (1/2^40) :=
  Quarter.check rows bits t os 42 (by decide) (by decide) hl hn h
end

example {A B : Type} [AddCommGroup A] [Fintype B] (v : B → A) (r D : ℕ)
    (h : PhaseSum.fibres v r D) :
    PhaseSum.fibres (PhaseSum.parallel (ι := Fin 3) v) r (D ^ Fintype.card (Fin 3)) :=
  PhaseSum.product v r D h

example (a : Fin 65536) (ha : ¬ Quarter.low a) :
    PhaseSum.fibres (PhaseSum.parallel (ι := Pivot.Site) (Letters.letter a)) 4 (28^2758) :=
  Letters.bound a ha

set_option synthInstance.maxSize 4096 in
example (t : Stockham.Twiddles) (k : Response.Fixed) (f : Hybrid.Registers)
    (bs : List Op) (h : Letters.valid k t) (hb : ∀ o ∈ bs, o = (0,0))
    (q : Harmonic.Tuple bs.length) (hq : Letters.repeated q) :
    (𝔼 u, flag (q ∈ Harmonic.residual (Harmonic.requests (Sparse.issued t k f bs u)))) ≤
      1/2^8192 := Letters.fixed k t f bs h hb q hq

example : (Eighth.menu 5517).card ≤ 2^8061 := Eighth.card le_rfl

section
set_option synthInstance.maxSize 4096
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
variable (g : ℕ) (hn : g ≤ 5517)

include hn in
example : (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 (chain g))) ≤
    Eighth.risk rows bits t (chain g) + g * (1/2^41) :=
  Eighth.probability rows bits t g hn

include hn in
example (h : Eighth.fits rows bits t g) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 (chain g))) ≤
      g * (1/2^40) :=
  Eighth.certified rows bits t 48 (by decide) (by decide) g hn h
end

open scoped Classical in
example {n : ℕ} (cs : Fin n → Native.Cipher) (d : ℕ) :
    ((Harmonic.residual (Harmonic.requests cs)).filter (Quarter.grid d)).card ≤
      2^(d * Greedy.gaps cs) := Greedy.grid cs d

section
set_option synthInstance.maxSize 4096
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
variable (os : List Op) (hl : Fiber.linked os) (hg : 5325 ≤ os.length)
include hl hg

example : Greedy.loss rows bits t os ≤ 230/2^40 := Greedy.rank rows bits t os hl hg
end

example : RelationBands.pad 5517 = 999 := by decide

section
set_option synthInstance.maxSize 4096
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
variable (os : List Op)

example : (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤
    os.length * (1/2^190) + RelationBands.risk rows bits t os + 1/2^47 :=
  RelationBands.arbitrary rows bits t os 42 Hybrid.budget42

example (hl : Fiber.linked os) (hn : os.length ≤ 5517) (h : RelationBands.fits rows bits t os 48) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤
      os.length * (1/2^40) :=
  RelationBands.certified rows bits t os 48 (by decide) (by decide) hl hn h
end

example : Letters.ways 15 0 4 ≤ 35770280 :=
  (OctSum.exact_value 15 le_rfl _ _).trans_le (OctSum.checked _ _)

example : (Sixteenth.menu 5517).card ≤ 2^10990 := Sixteenth.card le_rfl

section
set_option synthInstance.maxSize 4096
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
variable (g : ℕ) (hg : 5325 ≤ g) (hn : g ≤ 5517)

include hg hn in
example : (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 44 (chain g))) ≤
    Sixteenth.risk rows bits t (chain g) + g * (1/2^184 + 1/2^44) + 232/2^40 :=
  Sixteenth.probability rows bits t 44 Hybrid.budget44 g hg hn

include hn in
example (h : Sixteenth.fits rows bits t g 48) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 (chain g))) ≤
      g * (1/2^40) :=
  Sixteenth.certified rows bits t 48 (by decide) (by decide) g hn h
end

example : (ParityWalk.menu 5517 1490).card ≤ 2^4644 := ParityWalk.card (by decide : 5517 ≤ 2^40)

example {n : ℕ} (cs : Fin n → Native.Cipher) (h : ¬ParityWalk.lost cs)
    (q : Harmonic.Tuple n) (hq : q ∈ Harmonic.residual (Harmonic.requests cs))
    (hn : n ≤ 5517) : 1490 < (Sparse.supp q).card := by
  have hd := ParityWalk.distance cs q _ (not_or.mp h).2 hq
  rwa [show ParityWalk.cutoff n = 1490 by simp [ParityWalk.cutoff,hn]] at hd

section
set_option synthInstance.maxSize 4096
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
variable (g : ℕ) (hg : 5325 ≤ g) (hn : g ≤ 5517)

example : ParityWalk.risk rows bits t (chain (2^40)) ≤ 231/2^40 :=
  ParityWalk.chain_bound rows bits t _ (by decide) le_rfl

include hg hn in
example : (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 (chain g))) ≤
    ParityWalk.fine rows bits t (chain g) + g * (1/2^190) + 232/2^40 :=
  ParityWalk.probability rows bits t 42 Hybrid.budget42 g hg hn

include hn in
example (ha : ParityWalk.fits rows bits t g 48) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 (chain g))) ≤
      g * (1/2^40) :=
  ParityWalk.certified rows bits t 48 (by decide) (by decide) g hn ha
end

example {A B : Type} [AddCommGroup A] [Fintype B] {r D : ℕ} (W : Fin r → B → A)
    (h : ShuffleSum.fibres W D) :
    ShuffleSum.fibres (fun j => PhaseSum.parallel (ι := Fin 3) (W j))
      (D ^ Fintype.card (Fin 3)) :=
  ShuffleSum.product W h

section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option exponentiation.threshold 18000

example : Rotor.checker 645833859 6 12 30 := Rotor.check30

example {a : Rotor.C} (h : Rotor.odd a) :
    ShuffleSum.fibres (Letters.letter ∘ Rotor.input (Rotor.stripe 15 4 3) a) 2620000000 :=
  Rotor.transfer _ a h (Rotor.from_check (by decide) _ (Rotor.range _ (by decide) (by decide)))

example (t : Stockham.Twiddles) (k : Response.Fixed) (f : Hybrid.Registers)
    (bs : List Op) (h : Greedy.cool (Circuit.secret k.1) t k.2.2 k.2.1)
    (hb : ∀ o ∈ bs, o = (0,0)) (q : Harmonic.Tuple bs.length) (hq : Rotor.rich q) :
    (𝔼 u, flag (q ∈ Harmonic.residual (Harmonic.requests (Sparse.issued t k f bs u)))) ≤
      1/2^16291 := Rotor.fixed k t f bs h hb q hq
end

set_option exponentiation.threshold 18000 in
example : (Arc.menu 5517).card ≤ 2^15756 := Arc.card le_rfl

example : (Arc.rare 5517).card ≤ 2^11150 := Arc.cheap le_rfl

example {n : ℕ} (cs : Fin n → Native.Cipher) (q : Harmonic.Tuple n)
    (hq : q ∈ Arc.finer cs) :
    (∃ j, ¬ 2048 ∣ (q j).val) ∧ q ∈ Harmonic.residual (Harmonic.requests cs) :=
  Arc.strictly_finer q cs hq

section
set_option synthInstance.maxSize 4096
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
variable (g : ℕ) (hg : 5325 ≤ g) (hn : g ≤ 5517)

example : Arc.risk rows bits t (chain g) ≤ ParityWalk.fine rows bits t (chain g) :=
  Arc.improves rows bits t _

include hg hn in
example : (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 (chain g))) ≤
    Arc.risk rows bits t (chain g) + g * (1/2^190) + 231/2^40 :=
  Arc.probability rows bits t 42 Hybrid.budget42 g hg hn

include hn in
example (ha : Arc.fits rows bits t g 48) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 (chain g))) ≤
      g * (1/2^40) :=
  Arc.certified rows bits t 48 (by decide) (by decide) g hn ha
end

section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
set_option exponentiation.threshold 8192
example : Accept.checkChain 82 5327 5327 40 = true := by decide +kernel
example : Accept.checkChain 82 5328 5328 40 = false := by decide +kernel
example : Accept.checkChain 84 5323 5323 41 = true := by decide +kernel
example : Accept.checkChain 84 5324 5324 41 = false := by decide +kernel
example : Accept.checkChain 84 5326 5326 40 = true := by decide +kernel
example : Accept.checkChain 85 5325 5325 40 = true := by decide +kernel
example : Accept.checkChain 85 5326 5326 40 = false := by decide +kernel
example : Accept.checkChain 86 5319 5319 40 = true := by decide +kernel
example : Accept.checkChain 86 5320 5320 40 = false := by decide +kernel
example : Accept.checkChain 76 5297 1 40 = true := by decide +kernel
example : Accept.checkChain 76 5298 1 40 = false := by decide +kernel
example : Accept.checkChain 78 5292 1 40 = true := by decide +kernel
example {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (os : List Op) (h : Fiber.linked os) (hg : os.length ≤ 5327) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 82 os)) ≤
      os.length * (1/2^40) := Taper.per82 bits rows t os h hg
end

section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
set_option exponentiation.threshold 8192
example : Accept.supports 84 2048 5319 5319 = true := by decide +kernel
example : Accept.supports 86 2048 5311 5311 = true := by decide +kernel
example : Accept.supports 78 1994 5284 1 = true := by decide +kernel
example {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
    (ys xs : List Op) (ht : Frontier.continues xs) (hy : ys.length ≤ 2048)
    (hg : (Cone.distinct n (xs++ys)).length ≤ 5319) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 84 (xs++ys))) ≤
      (Cone.distinct n (xs++ys)).length * (1/2^40) := Ramp.per84 bits rows t ys xs ht hy hg
end

example (z : MixedCount.Pos) (L : List MixedCount.C)
    (hl : L.length = 16) (hL : ∀ b ∈ L, MixedCount.large b) :
    MixedCount.paths (List.replicate 16 1 ++ L) z ≤ 46356162580665324 :=
  MixedCount.at_large z L hl hL

section
set_option synthInstance.maxSize 4096
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
variable (os : List Op) (w : TwoWeights.Weight)

example : TwoWeights.risk w rows bits t os ≤ RelationBands.risk rows bits t os :=
  TwoWeights.improves w rows bits t os

example : (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤
    os.length * (1/2^148) + TwoWeights.risk TwoWeights.tuned rows bits t os + 1/2^47 :=
  TwoWeights.arbitrary TwoWeights.tuned rows bits t os 48 Hybrid.budget48
end

set_option exponentiation.threshold 26000 in
example : (LevelSix.menu 5517).card ≤ 2^19964 := LevelSix.card le_rfl

example : (LevelSix.wide 5517).card ≤ 2^14892 := LevelSix.cheap le_rfl

example {n : ℕ} (cs : Fin n → Native.Cipher) (q : Harmonic.Tuple n)
    (hq : q ∈ LevelSix.finer cs) :
    (∃ j, ¬ 1024 ∣ (q j).val) ∧ q ∈ Harmonic.residual (Harmonic.requests cs) :=
  LevelSix.strictly_finer q cs hq

section
set_option synthInstance.maxSize 4096
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
variable (g : ℕ) (hg : 5325 ≤ g) (hn : g ≤ 5517)

example : LevelSix.risk rows bits t (chain g) ≤ Arc.risk rows bits t (chain g) :=
  LevelSix.improves rows bits t _

include hg hn in
example : (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 (chain g))) ≤
    LevelSix.risk rows bits t (chain g) + g * (1/2^190) + 231/2^40 :=
  LevelSix.probability rows bits t 42 Hybrid.budget42 g hg hn

include hn in
example (ha : LevelSix.fits rows bits t g 48) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 (chain g))) ≤
      g * (1/2^40) :=
  LevelSix.certified rows bits t 48 (by decide) (by decide) g hn ha
end

set_option exponentiation.threshold 100000 in
example : PhaseSum.cost (1/2^5415) (Fintype.card Z) (5*16) ((272^16)^2758) ≤
    1/2^(4689*16) := OrderMix.number 16

section
set_option exponentiation.threshold 100000
example : OrderBand.fitsCount 5388 16 120 16 := by decide +kernel
example : ¬ OrderBand.fitsCount 5389 16 121 16 := by decide +kernel
example : OrderBand.fitsCount 5517 8 249 7 := by decide +kernel
example : OrderBand.fitsCount 5517 11 249 11 := by decide +kernel

example {n : ℕ} (cs : Fin n → Native.Cipher) (q : Harmonic.Tuple n)
    (h : OrderBand.remains cs) (hq : q ∈ LevelSix.finer cs)
    (hg : Quarter.grid 7 q) (hn : n ≤ 5339) :
    (OrderBand.orders q 7).card < 5 := OrderBand.seven cs q h hq hg hn

example {n : ℕ} (cs : Fin n → Native.Cipher) (q : Harmonic.Tuple n)
    (h : OrderBand.remains cs) (hq : q ∈ Harmonic.residual (Harmonic.requests cs)) :
    ¬ OrderBand.passes q (OrderBand.share 16 q) :=
  OrderBand.escape cs q h (by decide) le_rfl hq (fun _ => one_dvd _)

example {n : ℕ} (cs : Fin n → Native.Cipher) (q : Harmonic.Tuple n)
    (hn : n ≤ 5517) (h : LevelSeven.remains cs)
    (hq : q ∈ TwoWeights.unpaid TwoWeights.tuned cs) :
    ¬ Quarter.grid 7 q :=
  LevelSeven.unpaid_not_grid7 cs q hn h hq

example {n : ℕ} (cs : Fin n → Native.Cipher) (q : Harmonic.Tuple n)
    (hq : q ∈ LevelSeven.finer cs) :
    (∃ j, ¬ 512 ∣ (q j).val) ∧ q ∈ Harmonic.residual (Harmonic.requests cs) :=
  LevelSeven.strictly_finer cs q hq

example {n : ℕ} (cs : Fin n → Native.Cipher) (q : Harmonic.Tuple n)
    (h : LevelSeven.remains cs) (hq : q ∈ LevelSeven.finer cs)
    (hg : Quarter.grid 8 q) (hn : n ≤ 5517) :
    (OrderBand.orders q 8).card < 7 :=
  LevelSeven.eight cs q h hq hg hn
end

section
set_option synthInstance.maxSize 4096
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Stockham.Twiddles)
variable (g : ℕ) (hg : 5325 ≤ g) (hn : g ≤ 5517)

example : OrderBand.risk rows bits t (chain g) ≤ LevelSix.risk rows bits t (chain g) :=
  OrderBand.improves rows bits t _

example : LevelSeven.risk rows bits t (chain g) ≤ OrderBand.risk rows bits t (chain g) :=
  LevelSeven.improves rows bits t _

include hg hn in
example : (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 (chain g))) ≤
    OrderBand.risk rows bits t (chain g) + g * (1/2^190) + 231/2^40 :=
  OrderBand.probability rows bits t 42 Hybrid.budget42 g hg hn

include hg hn in
example : (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 (chain g))) ≤
    LevelSeven.risk rows bits t (chain g) + g * (1/2^190) + 231/2^40 :=
  LevelSeven.probability rows bits t 42 Hybrid.budget42 g hg hn

include hn in
example (ha : OrderBand.fits rows bits t g 48) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 (chain g))) ≤
      g * (1/2^40) :=
  OrderBand.certified rows bits t 48 (by decide) (by decide) g hn ha

include hn in
example (ha : LevelSeven.fits rows bits t g 48) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 (chain g))) ≤
      g * (1/2^40) :=
  LevelSeven.certified rows bits t 48 (by decide) (by decide) g hn ha

example : PostRank.risk rows bits t (chain g) ≤ ParityWalk.openRisk rows bits t (chain g) :=
  PostRank.improves_openRisk rows bits t _

include hg in
example (hl : g ≤ 2^40) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 (chain g))) ≤
      PostRank.risk rows bits t (chain g) + g * (1/2^190) + 231/2^40 :=
  PostRank.probability rows bits t 42 Hybrid.budget42 g hg hl

example (hl : g ≤ 2^40) (ha : PostRank.fits rows bits t g 48) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 (chain g))) ≤
      g * (1/2^40) :=
  PostRank.certified rows bits t 48 (by decide) (by decide) g hl ha

example {m d : ℕ} (cs : Fin m → Native.Cipher)
    (q : Harmonic.Tuple m)
    (h : LevelSeven.remains cs) (hd : 8 ≤ d) (hi : d ≤ 16)
    (hr : q ∈ LevelSeven.finer cs) (hg' : Quarter.grid d q)
    (hm : m ≤ QuarterMix.limit10 d) :
    (OrderBand.orders q d).card < d :=
  QuarterMix.levelSeven_all10 cs q h hd hi hr hg' hm

example {m d : ℕ} (cs : Fin m → Native.Cipher)
    (q : Harmonic.Tuple m)
    (h : PostRank.remains cs) (hd : 7 ≤ d) (hi : d ≤ 16)
    (hu : q ∈ TwoWeights.unpaid TwoWeights.tuned cs) (hg' : Quarter.grid d q)
    (hm : m ≤ QuarterMix.limit19 d) :
    (QuarterMix.orders19 q d).card < d :=
  PostRank.all19 cs q h hd hi hu hg' hm

example : PostLow.risk rows bits t (chain g) ≤ PostRank.risk rows bits t (chain g) :=
  PostLow.improves rows bits t _

include hg in
example (hl : g ≤ 2^40) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 (chain g))) ≤
      PostLow.risk rows bits t (chain g) + g * (1/2^190) + 231/2^40 :=
  PostLow.probability rows bits t 42 Hybrid.budget42 g hg hl

example (hl : g ≤ 2^40) (ha : PostLow.fits rows bits t g 48) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 (chain g))) ≤
      g * (1/2^40) :=
  PostLow.certified rows bits t 48 (by decide) (by decide) g hl ha

example {m : ℕ} (cs : Fin m → Native.Cipher) (q : Harmonic.Tuple m)
    (hm : m ≤ 5837) (h : PostLow.remains cs)
    (hu : q ∈ TwoWeights.unpaid TwoWeights.tuned cs) :
    (∃ j, ¬ 2048 ∣ (q j).val) ∧ q ∈ Harmonic.residual (Harmonic.requests cs) :=
  PostLow.strictly_finer5 cs q hm h hu

example {m : ℕ} (cs : Fin m → Native.Cipher) (q : Harmonic.Tuple m)
    (hm : m ≤ 5975) (h : PostLow.remains cs)
    (hu : q ∈ TwoWeights.unpaid TwoWeights.tuned cs) :
    ¬ Quarter.grid 4 q :=
  PostLow.unpaid_not_grid4 cs q hm h hu

example {m : ℕ} (cs : Fin m → Native.Cipher) (q : Harmonic.Tuple m)
    (hm : m ≤ 6780) (h : PostLow.remains cs)
    (hu : q ∈ TwoWeights.unpaid TwoWeights.tuned cs) (hnot1 : ¬ Quarter.grid 1 q) :
    ¬ Quarter.grid 2 q :=
  PostLow.unpaid_not_grid2_of_not_grid1 cs q hm h hu hnot1

example (d m : ℕ) (v : Batch (n+1)) {i j : ℕ} (hij : i < j)
    (he : SelfNandCycle.sampleOrbit bits t v i = SelfNandCycle.sampleOrbit bits t v j)
    (hf : ¬ Tilt.failure bits t d (chain j) v) :
    ¬ Tilt.failure bits t d (chain m) v :=
  SelfNandCycle.no_failure_of_repeat bits t d v hij he hf m

-- Stage 4 unconditional weighted AM-GM, Direct-L1 QuarterMix (>5,517), and min-CDF checks
example : BlockCDF.fitsL1 5697 16 (8 * 9812) = true := by decide +kernel
example : BlockCDF.fitsL1 5698 16 (8 * 9812) = false := by decide +kernel
example : BlockCDF.fitsL1 7149 7 (3 * 9812 + 4699) = true := by decide +kernel
example : BlockCDF.fitsL1 7150 7 (3 * 9812 + 4699) = false := by decide +kernel

example (k : Response.Fixed) (f : Hybrid.Registers) (bs : List Op)
    (h : OrderMixWeighted.coolTight (secret k.1) t k.2.2 k.2.1)
    (hb : ∀ o ∈ bs, o = ((0, 0) : Op)) (hg : bs.length ≤ 5695) :
    (2 : ℝ) ^ bs.length *
      ∑ b : Fin bs.length → Fin (2 ^ 16),
        flag ((QuarterMix.orders19 (OrderBand.spell 16 b) 16).card = 16) *
          (𝔼 u, flag (OrderBand.spell 16 b ∈
            Harmonic.residual (Harmonic.requests (Sparse.issued t k f bs u)))) *
          (TwoWeights.scale BlockCDF.unitWeight (OrderBand.spell 16 b))⁻¹ ≤ 1 / 2 ^ 110 :=
  BlockCDF.directL1_full19_eliminated k t f bs h hb (by decide) le_rfl hg

-- Stage 4 arbitrary-size, arbitrary-wiring conditional KSK-reuse reductions over stockLaw
example (os : List Op)
    (hm : (Cone.distinct n os).length ≤ 2 ^ 149)
    (hadv : Reuse.distinguish t 42 bits rows (Cone.distinct n os) ≤ 1 / 2 ^ 41) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤ 1 / 2 ^ 40 :=
  Reuse.joint40_42 t bits rows os hm hadv

example (os : List Op)
    (hm : (Cone.distinct n os).length ≤ 2 ^ 61)
    (hadv : Reuse.distinguish t 55 bits rows (Cone.distinct n os) ≤ 1 / 2 ^ 41) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤ 1 / 2 ^ 40 :=
  Reuse.joint40_55 t bits rows os hm hadv

example (d : ℕ) (hd : 42 ≤ d) (hu : d ≤ 72) (os : List Op)
    (hadv : Reuse.distinguish t 72 bits rows (Cone.distinct n os) ≤
      (Cone.distinct n os).length * (1 / 2 ^ 41)) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      (Cone.distinct n os).length * (1 / 2 ^ 40) :=
  Reuse.perGate40_range t bits rows d hd hu os hadv

example (gs : List Op) (hv : Program.valid (n+1) gs)
    (hm : (Cone.distinct n (Program.program (n+1) gs)).length ≤ 2 ^ 149)
    (hadv : Reuse.distinguish t 42 bits rows (Cone.distinct n (Program.program (n+1) gs)) ≤
      1 / 2 ^ 41) :
    (stockLaw rows (n+1)).real (Set.ofPred (Program.failure bits t 42 gs)) ≤ 1 / 2 ^ 40 :=
  Reuse.program_joint40_42 t bits rows gs hv hm hadv

-- Phase A: Boolean + MUX DAG lowering and stock TFHEpp certification
example : BooleanDAG.valid 3 [.gate .xorGate 0 1, .mux 2 0 1, .notGate 4, .gate .andGate 3 5] := by
  decide +kernel
example : (BooleanDAG.lower 3 [.gate .xorGate 0 1, .mux 2 0 1, .notGate 4, .gate .andGate 3 5]).length = 11 := by
  decide +kernel
example : FringeWide.Passed 3 77 1
    (BooleanDAG.lower 3 [.gate .xorGate 0 1, .mux 2 0 1, .notGate 4, .gate .andGate 3 5]) :=
  ⟨by decide +kernel⟩
example : FringeWide.ConePassed 3 77
    (BooleanDAG.lower 3 [.gate .xorGate 0 1, .mux 2 0 1, .notGate 4, .gate .andGate 3 5]) :=
  ⟨by decide +kernel⟩

example (bits : Fin 3 → Bool) :
    (stockLaw rows 3).real
      (Set.ofPred (BooleanDAG.failure bits t 77
        [.gate .xorGate 0 1, .mux 2 0 1, .notGate 4, .gate .andGate 3 5])) ≤ 1 / 2 ^ 40 := by
  simpa using BooleanDAG.certified_wide (n := 2) (d := 77) (B := 1) bits rows t
    [.gate .xorGate 0 1, .mux 2 0 1, .notGate 4, .gate .andGate 3 5]
    (by decide +kernel) ⟨by decide +kernel⟩

example (bits : Fin 3 → Bool) :
    (stockLaw rows 3).real
      (Set.ofPred (BooleanDAG.failure bits t 77
        [.gate .xorGate 0 1, .mux 2 0 1, .notGate 4, .gate .andGate 3 5])) ≤ 11 / 2 ^ 40 := by
  simpa [show (BooleanDAG.lower 3 [.gate .xorGate 0 1, .mux 2 0 1, .notGate 4, .gate .andGate 3 5]).length = 11 by decide +kernel,
    div_eq_mul_inv] using
    BooleanDAG.certified_cone (n := 2) (d := 77) bits rows t
      [.gate .xorGate 0 1, .mux 2 0 1, .notGate 4, .gate .andGate 3 5]
      (by decide +kernel) ⟨by decide +kernel⟩
end

-- Phase B: General-Params heterogeneous-weight native 2-input gate + free NOT + 2-PBS HomMUX DAG
section NativeDAGTest
open MeasureTheory
private def seqParams : Params :=
  { tfhepp with inputMSE := 0, ksRows := 2, ksBits := 8, levels := 9, bgBits := 3 }

-- Direct MUX -> AND (heterogeneous weights: w=2 at 52 bits, downstream w=3 at 18 bits)
private def sampleNativeProg : Fin 3 → Native.DAG.WiredStep 8
  | ⟨0, _⟩ => .freeNot ⟨3, by omega⟩ ⟨0, by omega⟩
  | ⟨1, _⟩ => .nativeMux ⟨6, by omega⟩ ⟨7, by omega⟩ ⟨4, by omega⟩
      ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ 52 52
  | ⟨2, _⟩ => .pbsOp ⟨5, by omega⟩ (.binary .andGate ⟨4, by omega⟩ ⟨1, by omega⟩) 18

example : Native.DAG.checkWired seqParams 18450 115 (fun _ => 1) sampleNativeProg = true := by
  decide +kernel

example : Native.DAG.wiredBudgetRat sampleNativeProg = 1 / 2 ^ 51 + 1 / 2 ^ 18 := by
  decide +kernel

example : ∀ j : Fin 8, Native.DAG.weightAt (fun _ => 1) sampleNativeProg 3 j * 8 < 115 := by
  decide +kernel

example {k c : ℕ} {ε : ℝ} {conv : Tail.Conversion}
    (lib : Library seqParams) (s : Setup seqParams) (rows' : RowLaws seqParams)
    (h : Accurate lib ε conv) (hc : Caps seqParams ε k c conv)
    (hu : Tail.componentBudget seqParams k c ≤ 18450)
    (init : Native.Registers 8)
    (hr : Native.DAG.ValidWeighted s 115 (fun _ => 1) init) :
    (Measure.pi (fun _ : Fin 3 => Native.DAG.pairKeyWords rows')).real
      {x | ∃ j ≤ 3, ¬ Native.DAG.ValidWeighted s 115
        (Native.DAG.weightAt (fun _ => 1) sampleNativeProg j)
        (Native.DAG.runProgram lib s (by decide +kernel) sampleNativeProg init x j)} ≤
      ((1 / 2 ^ 51 + 1 / 2 ^ 18 : Rat) : ℝ) := by
  have h1 := Native.DAG.certified_het lib s (by decide +kernel) rfl (by decide +kernel)
    rows' h hc hu (fun _ => 1) sampleNativeProg
    (Native.DAG.checkWired_sound (by decide +kernel)) init hr
  rw [← Native.DAG.wiredBudgetRat_cast] at h1
  simpa [show Native.DAG.wiredBudgetRat sampleNativeProg = 1 / 2 ^ 51 + 1 / 2 ^ 18 by decide +kernel] using h1

-- Refreshed MUX -> refresh -> AND (every PBS sees incoming weight ≤ 2 -> 4/2^52 = 1/2^50 total!)
private def sampleRefreshedProg : Fin 4 → Native.DAG.WiredStep 9
  | ⟨0, _⟩ => .freeNot ⟨3, by omega⟩ ⟨0, by omega⟩
  | ⟨1, _⟩ => .nativeMux ⟨7, by omega⟩ ⟨8, by omega⟩ ⟨4, by omega⟩
      ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ 52 52
  | ⟨2, _⟩ => .pbsOp ⟨5, by omega⟩ (.refresh ⟨4, by omega⟩) 52
  | ⟨3, _⟩ => .pbsOp ⟨6, by omega⟩ (.binary .andGate ⟨5, by omega⟩ ⟨1, by omega⟩) 52

example : Native.DAG.checkWired seqParams 18450 115 (fun _ => 1) sampleRefreshedProg = true := by
  decide +kernel

example : Native.DAG.wiredBudgetRat sampleRefreshedProg = 1 / 2 ^ 50 := by
  decide +kernel

example : ∀ j : Fin 9, Native.DAG.weightAt (fun _ => 1) sampleRefreshedProg 4 j * 8 < 115 := by
  decide +kernel
end NativeDAGTest
end Conventional

namespace ThreeNand
open Gates.Renew.Direct.Triple
example (rows : RowLaws stock) (t : Stockham.Twiddles) (i j k l : Bool) :
    (law rows).real {w | childFail t false i j w ∨ childFail t true k l w} ≤ 1/2^40 :=
  children40 rows t i j k l

example (rows : RowLaws stock) (t : Stockham.Twiddles) (i j k l : Bool) :
    (law rows).real (Set.ofPred (parentFail t false i j k l)) ≤
      5633/2^53 + unpaid t false i j k l rows :=
  parent_budget t false i j k l rows

example (t : Stockham.Twiddles) (i j k l : Bool) (v : Sample) :
    (wires t true i j k l v).1 = (wires t true i j k l v).2 := by
  rw [wires_eq]
  rfl

-- Arbitrary depth after using the same output twice. Only two initial NANDs.
example (rows : RowLaws stock) (t : Stockham.Twiddles) (bits : List Bool) (i j : Bool) :
    (Feedback.draws rows (Feedback.nandLinks bits).length).real
      (Set.ofPred (Feedback.failure t (Feedback.nandLinks bits) true i j false false)) ≤
        (2 + (bits.length : ℝ))/2^40 := by
  simpa [Feedback.gates] using Feedback.nand40 rows t true i j false false bits

-- Both distinct child outputs and a repeated wire. The event is joint.
example (rows : RowLaws stock) (t : Stockham.Twiddles) (reuse i j k l : Bool) :
    (law rows).real {v | parentFail t reuse i j k l v ∧ enabled t reuse i j k l v} ≤ 1/2^40 :=
  enabled40 t reuse i j k l rows

example (rows : RowLaws stock) (t : Stockham.Twiddles) (i j k l : Bool) :
    (law rows).real (Set.ofPred (parentFail t true i j k l)) ≤ 1/2^40 :=
  parent40 t true i j k l rows

example (rows : RowLaws stock) (t : Stockham.Twiddles) (reuse i j k l : Bool) :
    (law rows).real (Set.ofPred (anyFail t reuse i j k l)) ≤ 1/2^39 :=
  circuit39 t reuse i j k l rows

example (rows : RowLaws stock) (t : Stockham.Twiddles) (i j k l : Bool) :
    (law rows).real (Set.ofPred (parentFail t false i j k l)) ≤
      6815/2^53 + 1/2^630 + (law rows).real (Set.ofPred (dormancy t false i j k l)) :=
  parent_residual t false i j k l rows
end ThreeNand
end FormalProof4FHETest.PBSStock
