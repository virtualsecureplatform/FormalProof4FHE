import FormalProof4FHE.TFHE.PBSPairs
import FormalProof4FHE.TFHE.PBSStockExperiment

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

end FormalProof4FHETest.PBSStock
