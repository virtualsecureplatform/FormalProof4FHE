module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Blocks

@[expose] public section
-- Generated from Charon signatures and return places by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

/-- Whether the method returns a Result and whether a successful payload is unit. -/
def returnShape : Nat → Bool × Bool
  | 0 => (true,true) -- v16
  | 1 => (true,true) -- batch16
  | 2 => (true,true) -- wired
  | 3 => (true,true) -- v17
  | 4 => (true,true) -- general
  | 5 => (true,true) -- direct
  | 6 => (true,true) -- fused
  | 7 => (true,true) -- prefixed
  | 8 => (true,false) -- hadamard
  | 9 => (true,false) -- relation
  | 10 => (true,false) -- accumulator
  | 11 => (true,false) -- monomial
  | 12 => (true,false) -- prefixMono
  | 13 => (true,false) -- pair
  | 14 => (true,false) -- batchPair
  | 15 => (true,false) -- single
  | 16 => (true,false) -- batchSingle
  | 17 => (true,true) -- handoff
  | 18 => (true,true) -- handoffs
  | 19 => (true,true) -- key
  | 20 => (true,true) -- keyBatch
  | 21 => (true,false) -- lookup
  | 22 => (true,false) -- stacked
  | 23 => (true,false) -- algebra
  | 24 => (true,false) -- stackedAlgebra
  | 25 => (true,false) -- zero
  | 26 => (true,false) -- packedRounds
  | 27 => (true,false) -- packedVisits
  | 28 => (true,true) -- round
  | 29 => (true,false) -- zeroRounds
  | 30 => (true,false) -- checks
  | 31 => (true,true) -- batchFold
  | 32 => (true,true) -- batchFoldPlain
  | 33 => (true,true) -- lift
  | 34 => (true,true) -- plain
  | 35 => (true,false) -- liftChecks
  | 36 => (true,false) -- plainChecks
  | 37 => (true,true) -- liftOutsideFold
  | 38 => (true,true) -- plainOutsideFold
  | 39 => (true,false) -- liftChecksOutsideFold
  | 40 => (true,false) -- plainChecksOutsideFold
  | 41 => (true,true) -- plainEntry
  | 42 => (true,true) -- liftEntry
  | 43 => (true,true) -- dispatch
  | 44 => (true,true) -- plainEntryTrait
  | 45 => (true,true) -- liftEntryTrait
  | 46 => (true,true) -- callDirect
  | 47 => (true,true) -- callBatch
  | 48 => (true,true) -- callPrefix
  | 49 => (true,true) -- callWired
  | 50 => (true,false) -- plainStep
  | 51 => (true,false) -- liftStep
  | 52 => (true,false) -- beep
  | 53 => (true,false) -- liftStepOutsideFold
  | 54 => (true,false) -- plainStepOutsideFold
  | 55 => (false,false) -- profileHash
  | 56 => (true,false) -- trustedParent
  | 57 => (true,true) -- helper2
  | 58 => (true,true) -- helper3
  | 59 => (true,false) -- parentContexts
  | 60 => (true,false) -- mainOracles
  | 61 => (false,false) -- taus
  | 62 => (true,false) -- rotationLoop
  | 63 => (true,false) -- matrixContext
  | 64 => (true,true) -- helper9
  | 65 => (true,false) -- paramContexts
  | 66 => (true,true) -- virtualBind
  | 67 => (true,false) -- accBind
  | 68 => (true,true) -- helper13
  | 69 => (true,false) -- rotationStep
  | 70 => (true,false) -- matrixPoint
  | 71 => (false,false) -- matrixDigest
  | 72 => (true,true) -- helper17
  | 73 => (true,false) -- helper18
  | 74 => (true,false) -- helper19
  | 75 => (true,true) -- helper20
  | 76 => (true,false) -- helper21
  | 77 => (true,true) -- helper22
  | 78 => (true,true) -- inputBind
  | 79 => (true,false) -- knownPoint
  | 80 => (true,false) -- switchOracles
  | 81 => (true,false) -- stackDigest
  | 82 => (false,false) -- slotDigests
  | 83 => (true,true) -- helper28
  | 84 => (true,false) -- knownLoop
  | 85 => (true,false) -- extractLoop
  | 86 => (true,false) -- directPreflight
  | 87 => (false,false) -- multChild
  | 88 => (true,false) -- topProducts
  | 89 => (false,false) -- startProducts
  | 90 => (true,false) -- productLayers
  | 91 => (false,true) -- lookupFinish
  | 92 => (true,false) -- directUsed
  | 93 => (true,false) -- helper38
  | 94 => (false,false) -- helper39
  | 95 => (true,false) -- helper40
  | 96 => (false,false) -- beginDeferred
  | 97 => (false,false) -- plainGamma
  | 98 => (false,false) -- liftGamma
  | 99 => (true,true) -- helper44
  | 100 => (true,true) -- helper45
  | 101 => (true,false) -- stackedPreflight
  | 102 => (true,false) -- stackedUsed
  | 103 => (true,false) -- knownStep
  | 104 => (true,false) -- extractStep
  | 105 => (true,false) -- directIssue
  | 106 => (false,false) -- lookupChild
  | 107 => (true,false) -- repeatProducts
  | 108 => (true,false) -- productLayer
  | 109 => (false,false) -- helper54
  | 110 => (true,true) -- helper55
  | 111 => (false,false) -- variablePoint
  | 112 => (true,false) -- stageWeights
  | 113 => (true,true) -- helper58
  | 114 => (true,true) -- helper59
  | 115 => (true,false) -- stackedIssue
  | 116 => (true,false) -- directBind
  | 117 => (false,false) -- tupleDraw
  | 118 => (true,false) -- productCubics
  | 119 => (true,false) -- plainCube
  | 120 => (false,false) -- variableStep
  | 121 => (true,false) -- liftCube
  | 122 => (true,false) -- hiddenCube
  | 123 => (false,false) -- plainContext
  | 124 => (true,true) -- helper69
  | 125 => (true,false) -- helper70
  | 126 => (true,false) -- commitRoots
  | 127 => (true,false) -- quadraticSteps
  | 128 => (true,false) -- helper73
  | 129 => (true,true) -- proofOfWork
  | 130 => (false,false) -- indices
  | 131 => (true,false) -- extensionPath
  | 132 => (true,true) -- tablePaths
  | 133 => (false,false) -- liftContext
  | 134 => (false,false) -- extensionCoin
  | 135 => (false,false) -- drawRows
  | 136 => (true,false) -- helper81
  | 137 => (false,false) -- multiPath
  | 138 => (false,false) -- helper83
  | 139 => (true,false) -- stackedBind
  | 140 => (true,false) -- helper85
  | 141 => (true,false) -- helper86
  | 142 => (false,false) -- plainDigest
  | 143 => (true,false) -- helper88
  | 144 => (true,false) -- helper89
  | 145 => (true,true) -- helper90
  | 146 => (false,false) -- helper91
  | 147 => (false,false) -- helper92
  | 148 => (false,false) -- extensionHash
  | 149 => (true,true) -- helper94
  | 150 => (false,false) -- liftDigest
  | 151 => (false,false) -- internalNode
  | 152 => (false,false) -- helper97
  | 153 => (true,false) -- helper98
  | 154 => (true,true) -- helper99
  | 155 => (true,true) -- helper100
  | 156 => (true,false) -- helper101
  | 157 => (true,false) -- helper102
  | 158 => (true,true) -- helper103
  | 159 => (false,false) -- helper104
  | 160 => (false,false) -- helper105
  | 161 => (false,false) -- helper106
  | 162 => (false,false) -- extensionFixed
  | 163 => (true,true) -- tableCallback
  | 164 => (true,true) -- helper109
  | 165 => (true,false) -- helper110
  | 166 => (false,false) -- helper111
  | 167 => (false,false) -- helper112
  | 168 => (false,false) -- helper113
  | 169 => (false,false) -- helper114
  | 170 => (true,true) -- tableWorker
  | 171 => (false,false) -- helper116
  | 172 => (false,false) -- helper117
  | 173 => (true,false) -- tableLeaves
  | 174 => (false,false) -- tableBlock
  | 175 => (true,true) -- callReadyDirect
  | 176 => (true,true) -- callReadyBatch
  | 177 => (true,true) -- callReadyPrefix
  | 178 => (true,true) -- callReadyWired
  | 179 => (true,true) -- serveDirect
  | 180 => (true,true) -- serveBatch
  | 181 => (true,true) -- servePrefix
  | 182 => (true,true) -- serveWired
  | _ => (false,false)

def returnsUnit (i : Nat) : Bool := (returnShape i).2

def returnsTranscript : Nat → Bool
  | 56 => true -- trustedParent
  | 87 => true -- multChild
  | 96 => true -- beginDeferred
  | 106 => true -- lookupChild
  | _ => false

def visitsWhirRounds : Nat → Bool
  | 128 => true -- helper73
  | 136 => true -- helper81
  | 140 => true -- helper85
  | 141 => true -- helper86
  | 144 => true -- helper89
  | 156 => true -- helper101
  | _ => false

set_option maxHeartbeats 12000000 in
theorem return_tags :
    (List.range count).all (fun i => (returnShape i).1 == (methods i).checked) = true := by
  decide +kernel

end FormalProof4FHE.HasteBoots.HayateRustSource
