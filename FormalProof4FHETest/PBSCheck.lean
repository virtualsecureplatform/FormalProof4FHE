import FormalProof4FHE.TFHE.PBSLUT
import FormalProof4FHE.TFHE.PBSMassCheck
import FormalProof4FHE.TFHE.PBSSearch
import FormalProof4FHE.TFHE.PBSRootCheck

open FormalProof4FHE.TFHE.PBSCheck

#guard check tfhepp (1/512)
#guard !check tfhepp (1/1024)
#guard check tfhepp (bound tfhepp)
#guard !check { tfhepp with inputMSE := 1/2^16 } (1/512)
#guard !check { tfhepp with ksRows := 9 } (1/2)
#guard !check { tfhepp with levels := 0 } (1/2)
#guard !check { tfhepp with bgBits := 11 } (1/2)
#guard !check tfhepp 1

-- Python keyvariation.py and clpx.py reference values, normalized and truncated.
private def scaled (x : Rat) : Int := x.num * 10^15 / (x.den : Int)
#guard scaled (iks python128) == 38446333804
#guard scaled (address python128) == 3178914388
#guard scaled (636 * cmux python128) == 20892286077
#guard scaled (iks { tfhepp with subset := false }) == 61559057662
#guard scaled (iks tfhepp) == 23691933037
#guard scaled (630 * cmux tfhepp) == 1435191736

theorem tfheppConditionalCertificate (ts : List Trace)
    (h : Model { tfhepp with inputMSE := 1/2^30 } ts) :
    (failures 630 ts : Rat) ≤ (ts.length : Rat) * (1/512) :=
  sound { tfhepp with inputMSE := 1/2^30 } (1/512) ts (by decide +kernel) h

-- An example varying both decompositions.
private def candidate : Params :=
  { tfhepp with ksRows := 4, ksBits := 4, levels := 4, bgBits := 6, inputMSE := 1/2^30 }

#guard Tail.ksTerms tfhepp == 394 * 7
#guard Tail.ksTerms python128 == 1024 * 4
#guard Tail.halfStep 0 == 0
#guard Tail.halfStep 5 == 16
#guard Tail.addressRadius candidate == 5569/65536
#guard !Tail.check tfhepp 64 0
#guard !Tail.check candidate 84 1025
#guard !Tail.check candidate 64 1000000
#guard !Tail.check { candidate with inputMSE := 1/1024 } 64 1025
#guard !Tail.check { candidate with ksRows := 0 } 64 1025

example : Tail.check candidate 64 1025 = true := by decide +kernel

-- The primary target is a per-PBS error probability of 2^(-40).
private def stock40 : Params := { tfhepp with inputMSE := tfhepp.bkSD^2 }
private def extraRows40 : Params := { stock40 with ksRows := 8, levels := 4 }
private def threeLevels : Params := { stock40 with ksRows := 8, bgBits := 8 }
private def restored : Params :=
  { stock40 with ksRows := 4, ksBits := 4, levels := 7, bgBits := 4 }
#guard Tail.supportsStockham restored 45
#guard Tail.transformCaps restored 45 0 28 .nearest
#guard Tail.componentBudget restored 0 28 == 28700
#guard Tail.limits restored 40 30275 (.renew 1 90)
#guard (Tail.Search.Goal.renew 1 90).check { restored with inputMSE := 1/2^21 } 40 30275
#guard !(Tail.Search.Goal.renew 1 90).check { restored with inputMSE := 1/2^20 } 40 30275
#guard !(Tail.Search.Goal.renew 1 90).check restored 40 30276
#guard !(Tail.Search.Goal.renew 1 90).check threeLevels 40 196800
#guard !(Tail.Search.Goal.renew 2 90).check restored 40 28700
#guard !(Tail.Search.Goal.renew 0 8).check restored 40 0
#guard !(Tail.Search.Goal.renew 1 0).check restored 40 0
#guard Tail.Words.Gate.nand.weight == 2
#guard Tail.Words.Gate.xorGate.weight == 4
#guard Tail.supportsStockham threeLevels 45
#guard !Tail.supportsStockham threeLevels 46
#guard !Tail.supportsStockham { threeLevels with bgBits := 9 } 45
#guard Tail.supportsStockham { stock40 with levels := 31, bgBits := 1 } 44
#guard !Tail.supportsStockham { stock40 with levels := 16, bgBits := 1 } 45
#guard Tail.transformCaps threeLevels 45 0 192 .nearest
#guard Tail.transformCaps threeLevels 45 1 193
#guard Tail.check threeLevels 40 (Tail.componentBudget threeLevels 0 192)
#guard !Tail.check threeLevels 40 (Tail.componentBudget threeLevels 1 0)
#guard Tail.limits threeLevels 40 330560
#guard stock40.inputMSE == 1/2^50
#guard !check stock40 (1/2^40)
#guard !Tail.check stock40 40 0
#guard !Tail.check stock40 40 1025
#guard !Tail.check { stock40 with ksRows := 8 } 40 1025
#guard !Tail.check { stock40 with levels := 4 } 40 1025
#guard Tail.check extraRows40 40 1025
#guard Tail.limits extraRows40 40 608272
#guard !Tail.limits extraRows40 40 608271
#guard !Tail.limits extraRows40 40 608273
#guard Tail.check { extraRows40 with inputMSE := 1/2^21 } 40 608272
#guard !Tail.check extraRows40 40 608273
#guard !Tail.check extraRows40 41 1025
#guard Tail.transformCaps extraRows40 44 1 129
#guard Tail.componentBudget extraRows40 1 129 == 394369
#guard Tail.check extraRows40 40 394369
#guard Tail.transformCaps extraRows40 43 2 257
#guard !Tail.check extraRows40 40 (Tail.componentBudget extraRows40 2 257)
#guard Tail.transformCaps stock40 44 1 97
#guard Tail.checkMeans stock40 40 (Tail.componentBudget stock40 1 97) ⟨1,256⟩
#guard Tail.check { extraRows40 with inputMSE := 1/2^30 } 40 1025
#guard !Tail.check { extraRows40 with inputMSE := 1/2^20 } 40 1025
#guard Tail.checkMeans stock40 40 1025 ⟨1,256⟩
#guard !Tail.checkMeans stock40 40 1025 ⟨4,256⟩
#guard !Tail.checkMeans stock40 40 1025 ⟨1,1024⟩
#guard !Tail.checkMeans stock40 40 1000000 ⟨1,256⟩
#guard !Tail.checkMeans stock40 0 1025 ⟨1,256⟩
#guard !Tail.checkMeans { stock40 with ksBits := 0 } 40 1025 ⟨1,256⟩

open Tail.Search

#guard keyBytes stock40 == (6961192,61931520)
#guard keyBytes extraRows40 == (7955648,82575360)
#guard choose stock40 40 (.phase 0) == some ((8,2),(3,8))
#guard choose stock40 40 (.fft 45 .nearest) == some ((8,2),(3,8))
#guard choose stock40 40 (.components 1 1) == some ((8,2),(4,6))
#guard choose stock40 40 (.fft 44) == some ((8,2),(4,6))
#guard choose stock40 40 (.fft 43) == some ((8,2),(5,5))
#guard choose stock40 40 (.fft 40) == none
#guard choose { stock40 with inputMSE := 1/2^20 } 40 (.fft 44) == some ((5,3),(4,6))

section Table
open Tail.Words.Fourier.Stockham.Roots
#guard entryOK 0 one one
#guard !entryOK 0 one ⟨scale+1,0⟩
#guard !entryOK 0 one ⟨scale+2^57,0⟩
#guard entryOK 512 (half 0) ⟨1,scale⟩
#guard !checkTable [one, step one]
end Table

section Samplers

#guard Tail.Mass.check [1,2,1] 16 tfhepp.keySD 1
#guard Tail.Mass.check [0,1] 0 1 1
#guard !Tail.Mass.check [] 16 tfhepp.keySD 0
#guard !Tail.Mass.check [0,0] 32 tfhepp.bkSD 1
#guard !Tail.Mass.check [0,0,1] 0 1 2
-- Variance one, fourth moment 16. The variance alone would accept.
#guard Tail.Mass.moment [15,0,0,0,1] 1 == 16
#guard Tail.Mass.moment [15,0,0,0,1] 2 == 256
#guard !Tail.Mass.check [15,0,0,0,1] 0 1 8
-- Reject an incomplete check of the moments even on a passing law.
#guard !Tail.Mass.check [5,0,1] 0 1 0
#guard Tail.Mass.check [5,0,1] 0 1 (Tail.Mass.depth [5,0,1] 0 1)

end Samplers

open Tail.Words

-- Pairs consist of two half-polynomial bits. The second turn negates both.
#guard checkWindow (halves true false) (2^29) true
#guard checkWindow (halves true false) (3*2^29) false
#guard checkWindow (halves true false) (5*2^29) false
#guard checkWindow (halves true false) (7*2^29) true
#guard checkWindow (halves true false) (-(2^29)) true
#guard !checkWindow (halves true false) (2^29+1) true
#guard !checkWindow (halves true false) (2^29) false
#guard checkWindow (packed (2^512-1)) (2^29) true
#guard !checkWindow (packed (2^512-1-2^17)) (2^29) true
#guard checkWindow positive (-(2^29)) false
