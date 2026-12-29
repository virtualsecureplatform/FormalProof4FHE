module

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource.Assertions

inductive Kind
  | bound
  | division
  | remainder

inductive Operand
  | literal (n : Nat)
  | reg (d : Nat)
  deriving DecidableEq

structure Test where
  number : Nat
  ordinal : Nat
  target : Nat
  slot : Nat
  kind : Kind
  left : Operand
  right : Operand

def tests : Nat → List Test
  | 5 => -- direct
    [⟨112,4,115,131,.bound,.reg 130,.literal 4⟩]
  | 7 => -- prefixed
    [⟨71,7,74,82,.division,.reg 81,.literal 0⟩]
  | 9 => -- relation
    [⟨4,4,8,14,.bound,.reg 12,.reg 13⟩]
  | 12 => -- prefixMono
    [⟨17,5,19,30,.bound,.reg 28,.reg 29⟩,
     ⟨21,5,23,35,.bound,.reg 33,.reg 34⟩,
     ⟨25,7,27,42,.bound,.reg 40,.reg 41⟩]
  | 13 => -- pair
    [⟨7,15,12,23,.bound,.reg 22,.literal 2⟩,
     ⟨40,4,44,56,.bound,.reg 55,.literal 2⟩,
     ⟨44,5,47,59,.bound,.reg 58,.literal 2⟩]
  | 14 => -- batchPair
    [⟨38,11,40,52,.division,.literal 2,.literal 0⟩,
     ⟨46,6,49,61,.remainder,.reg 60,.literal 0⟩]
  | 23 => -- algebra
    [⟨158,9,160,276,.bound,.reg 274,.reg 275⟩,
     ⟨237,2,240,351,.bound,.reg 347,.reg 350⟩]
  | 24 => -- stackedAlgebra
    [⟨158,9,160,276,.bound,.reg 274,.reg 275⟩,
     ⟨237,2,240,351,.bound,.reg 347,.reg 350⟩]
  | 27 => -- packedVisits
    [⟨13,4,15,17,.bound,.reg 15,.reg 16⟩]
  | 28 => -- round
    [⟨2,9,5,15,.bound,.reg 12,.reg 14⟩,
     ⟨5,9,7,21,.bound,.reg 17,.reg 20⟩,
     ⟨9,5,11,25,.bound,.reg 23,.reg 24⟩]
  | 30 => -- checks
    [⟨18,14,22,39,.bound,.reg 37,.reg 38⟩]
  | 43 => -- dispatch
    [⟨342,3,350,607,.bound,.reg 605,.reg 606⟩,
     ⟨398,3,401,669,.bound,.reg 667,.reg 668⟩]
  | 50 => -- plainStep
    [⟨58,17,61,193,.bound,.reg 190,.reg 192⟩]
  | 51 => -- liftStep
    [⟨58,17,61,307,.bound,.reg 304,.reg 306⟩]
  | 52 => -- beep
    [⟨64,6,65,67,.bound,.reg 65,.reg 66⟩,
     ⟨70,4,72,89,.bound,.reg 87,.reg 88⟩]
  | 53 => -- liftStepOutsideFold
    [⟨58,17,61,307,.bound,.reg 304,.reg 306⟩]
  | 54 => -- plainStepOutsideFold
    [⟨58,17,61,193,.bound,.reg 190,.reg 192⟩]
  | 57 => -- helper2
    [⟨31,8,34,65,.bound,.reg 64,.literal 4⟩,
     ⟨34,9,38,70,.bound,.reg 69,.literal 4⟩,
     ⟨40,3,44,46,.bound,.reg 45,.literal 4⟩,
     ⟨144,3,148,161,.bound,.reg 160,.literal 4⟩]
  | 58 => -- helper3
    [⟨9,19,13,20,.bound,.reg 19,.literal 4⟩,
     ⟨13,5,16,23,.bound,.reg 22,.literal 4⟩,
     ⟨16,5,19,26,.bound,.reg 25,.literal 4⟩,
     ⟨19,5,21,29,.bound,.reg 28,.literal 4⟩]
  | 59 => -- parentContexts
    [⟨0,48,2,15,.bound,.reg 14,.literal 4⟩,
     ⟨2,5,4,18,.bound,.reg 17,.literal 4⟩,
     ⟨4,5,6,21,.bound,.reg 20,.literal 4⟩,
     ⟨6,5,8,24,.bound,.reg 23,.literal 4⟩]
  | 66 => -- virtualBind
    [⟨32,4,35,32,.bound,.reg 30,.reg 31⟩]
  | 67 => -- accBind
    [⟨13,3,15,21,.bound,.reg 20,.literal 2⟩,
     ⟨27,5,31,37,.bound,.reg 36,.literal 2⟩,
     ⟨39,5,42,44,.bound,.reg 43,.literal 2⟩,
     ⟨70,9,75,81,.bound,.reg 80,.literal 2⟩,
     ⟨80,6,83,88,.bound,.reg 87,.literal 2⟩,
     ⟨83,10,85,96,.bound,.reg 95,.literal 2⟩,
     ⟨91,6,94,103,.bound,.reg 102,.literal 2⟩]
  | 69 => -- rotationStep
    [⟨23,4,25,40,.bound,.reg 39,.literal 4⟩]
  | 72 => -- helper17
    [⟨25,11,27,36,.remainder,.literal 2,.literal 0⟩]
  | 88 => -- topProducts
    [⟨13,12,14,29,.bound,.reg 27,.reg 28⟩,
     ⟨14,9,15,36,.bound,.reg 34,.reg 35⟩]
  | 90 => -- productLayers
    [⟨12,12,14,27,.bound,.reg 25,.reg 26⟩]
  | 92 => -- directUsed
    [⟨12,8,15,20,.bound,.reg 18,.reg 19⟩,
     ⟨42,10,44,56,.bound,.reg 54,.reg 55⟩,
     ⟨46,8,48,63,.bound,.reg 61,.reg 62⟩]
  | 99 => -- helper44
    [⟨47,13,50,103,.bound,.reg 101,.reg 102⟩,
     ⟨68,5,70,127,.bound,.reg 125,.reg 126⟩]
  | 102 => -- stackedUsed
    [⟨12,8,15,20,.bound,.reg 18,.reg 19⟩,
     ⟨42,10,44,56,.bound,.reg 54,.reg 55⟩,
     ⟨46,8,48,63,.bound,.reg 61,.reg 62⟩]
  | 105 => -- directIssue
    [⟨4,4,7,15,.bound,.reg 13,.reg 14⟩]
  | 107 => -- repeatProducts
    [⟨12,1,15,27,.bound,.reg 24,.reg 26⟩]
  | 108 => -- productLayer
    [⟨21,14,23,43,.bound,.reg 41,.reg 42⟩,
     ⟨49,14,50,86,.bound,.reg 84,.reg 85⟩]
  | 112 => -- stageWeights
    [⟨26,9,30,99,.bound,.reg 97,.reg 98⟩,
     ⟨47,9,52,120,.bound,.reg 118,.reg 119⟩]
  | 115 => -- stackedIssue
    [⟨4,4,7,15,.bound,.reg 13,.reg 14⟩]
  | 116 => -- directBind
    [⟨6,4,10,16,.bound,.reg 14,.reg 15⟩]
  | 118 => -- productCubics
    [⟨8,4,10,15,.bound,.reg 13,.reg 14⟩]
  | 120 => -- variableStep
    [⟨4,8,6,27,.bound,.reg 26,.literal 2⟩,
     ⟨6,4,8,30,.bound,.reg 29,.literal 2⟩]
  | 126 => -- commitRoots
    [⟨10,4,12,19,.bound,.reg 17,.reg 18⟩,
     ⟨13,8,15,27,.bound,.reg 25,.reg 26⟩,
     ⟨14,8,16,37,.bound,.reg 35,.reg 36⟩,
     ⟨15,5,17,31,.bound,.reg 29,.reg 30⟩,
     ⟨16,5,18,41,.bound,.reg 39,.reg 40⟩,
     ⟨21,4,22,45,.bound,.reg 43,.reg 44⟩]
  | 128 => -- helper73
    [⟨25,22,27,41,.bound,.reg 39,.reg 40⟩]
  | 130 => -- indices
    [⟨14,0,15,25,.division,.literal 8,.literal 0⟩,
     ⟨19,0,21,32,.division,.literal 8,.literal 0⟩]
  | 131 => -- extensionPath
    [⟨26,12,29,42,.bound,.reg 40,.reg 41⟩]
  | 136 => -- helper81
    [⟨25,22,27,41,.bound,.reg 39,.reg 40⟩]
  | 137 => -- multiPath
    [⟨17,4,20,25,.bound,.reg 23,.reg 24⟩,
     ⟨27,7,32,36,.bound,.reg 33,.reg 35⟩,
     ⟨39,8,42,54,.bound,.reg 52,.reg 53⟩,
     ⟨42,5,46,58,.bound,.reg 56,.reg 57⟩,
     ⟨69,9,73,86,.remainder,.literal 2,.literal 0⟩,
     ⟨97,7,99,118,.remainder,.literal 2,.literal 0⟩,
     ⟨100,7,103,125,.division,.literal 2,.literal 0⟩]
  | 139 => -- stackedBind
    [⟨6,4,10,16,.bound,.reg 14,.reg 15⟩]
  | 140 => -- helper85
    [⟨25,22,27,41,.bound,.reg 39,.reg 40⟩]
  | 141 => -- helper86
    [⟨25,22,27,41,.bound,.reg 39,.reg 40⟩]
  | 144 => -- helper89
    [⟨25,22,27,41,.bound,.reg 39,.reg 40⟩]
  | 151 => -- internalNode
    [⟨4,12,7,17,.bound,.reg 16,.literal 4⟩,
     ⟨7,4,8,20,.bound,.reg 19,.literal 4⟩,
     ⟨8,4,9,23,.bound,.reg 22,.literal 4⟩,
     ⟨9,4,10,26,.bound,.reg 25,.literal 4⟩]
  | 156 => -- helper101
    [⟨25,22,27,41,.bound,.reg 39,.reg 40⟩]
  | 157 => -- helper102
    [⟨58,17,61,307,.bound,.reg 304,.reg 306⟩]
  | 159 => -- helper104
    [⟨3,8,6,12,.bound,.reg 10,.reg 11⟩]
  | 165 => -- helper110
    [⟨58,17,61,193,.bound,.reg 190,.reg 192⟩]
  | 170 => -- tableWorker
    [⟨0,24,2,12,.bound,.reg 9,.reg 11⟩,
     ⟨16,8,19,42,.bound,.reg 39,.reg 41⟩]
  | 173 => -- tableLeaves
    [⟨33,12,36,50,.bound,.reg 48,.reg 49⟩]
  | _ => []

end FormalProof4FHE.HasteBoots.HayateRustSource.Assertions
