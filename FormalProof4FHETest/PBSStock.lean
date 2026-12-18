import FormalProof4FHE.TFHE.PBSStock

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

end FormalProof4FHETest.PBSStock
