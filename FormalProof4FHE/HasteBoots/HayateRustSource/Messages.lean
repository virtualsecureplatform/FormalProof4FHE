module
public import FormalProof4FHE.HasteBoots.HayateRustFilter

@[expose] public section
-- Generated from the monomorphized release append_message signatures.
namespace FormalProof4FHE.HasteBoots.HayateRustSource.Messages

open HayateRustCalls HayateRustFilter
open HayateRustOffsets (post)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

inductive Tag where
  | beepEven
  | fusedMain
  | batchKey
  | lifted
  | directMain
  | claim
  | borrowPrefix
  | borrowBatch
  | mainEvals
  | mainProduct
  | keyEvals
  | keyProduct
  | batchInput
  | suite
  | packedRelation
  | prefixInit
  | prefixEvals
  | prefixProduct
  | prefixMain
  | cmuxHead
  | monomialHead
  | directKey
  | radix
  | relation
  | beepLift
  | veilTail
  | veilDeep
  | veilBlind
  | veilCombined
  | veilCommit
  | veilBatchCommit
  | veilBatchEval
  | liftFirst
  | liftSecond
  | liftCross
  | rowValues
  | rowLayouts
  | batchPoly
  | maskRoot
  | children
  | cubic
  | sources
  | top
  | beepPlain
  | nonce
  | hiddenInstance
  | plainCross
  | transform
  | finalPoly
  | ood
  | roundRoot
  | sigma
  | mask
  | plain
  | sumPoly
  | oneInput
  | oneProduct
  | requests
  | multiplicities
  | linear
  | trusted
  | deferred
  | algebra
  | counts
  | parentSeed
  | backend
  | pairRoots
  | keyRoots
  | claimed
  | terminals
  | packedRound
  | packedStart
  | packedFirst
  | packedZero
  | lookupCount
  | cmux
  | monomial
  deriving DecidableEq, Repr

def Tag.label : Tag → String
  | .beepEven => "BEEP fold even evals v1"
  | .fusedMain => "HasteBoots Fused Batched Virtual-CMux Role-0 v16"
  | .batchKey => "HasteBoots Fused Batched Virtual-Input Role-2 v16"
  | .lifted => "HasteBoots LiftWHIR multi-root v3"
  | .directMain => "HasteBoots Virtual-CMux Role-0 v16"
  | .claim => "HasteBoots deferred multi-stage WHIR claims v1"
  | .borrowPrefix => "HasteBoots fused K-gate Role-0 virtual decomposition v17-ro"
  | .borrowBatch => "HasteBoots fused K-gate Role-2 virtual decomposition v16"
  | .mainEvals => "HasteBoots fused Role-0 GKR per-gate evals v17-ro"
  | .mainProduct => "HasteBoots fused Role-0 shared-key hadamard evals v16"
  | .keyEvals => "HasteBoots fused Role-2 GKR per-gate evals v16"
  | .keyProduct => "HasteBoots fused Role-2 shared-key product evals v16"
  | .batchInput => "HasteBoots fused Role-2 virtual input digit evals v16"
  | .suite => "HasteBoots merkle hash suite v1"
  | .packedRelation => "HasteBoots packed relation v1"
  | .prefixInit => "HasteBoots prefix-acc fused monomial v17"
  | .prefixEvals => "HasteBoots prefix-acc fused monomial values v17"
  | .prefixProduct => "HasteBoots v17 fused Role-0 shared-key hadamard evals"
  | .prefixMain => "HasteBoots v17 prefix-acc fused multi-pbs v1"
  | .cmuxHead => "HasteBoots virtual-cmux accumulator v16"
  | .monomialHead => "HasteBoots virtual-cmux monomial product v16"
  | .directKey => "HasteBoots virtual-input key switch v16"
  | .radix => "HasteBoots virtual-input radix decomposition v16"
  | .relation => "HasteBoots whir canonical packed relation v1"
  | .beepLift => "LiftWHIR BEEP batch DEEP evals v2"
  | .veilTail => "LiftWHIR VEIL 2026-448 batch tail v1"
  | .veilDeep => "LiftWHIR VEIL ZK BEEP extra mask deep evals v1"
  | .veilBlind => "LiftWHIR VEIL ZK blinded y_eval_otp v1"
  | .veilCombined => "LiftWHIR VEIL ZK combined tail v1"
  | .veilCommit => "LiftWHIR VEIL ZK mask commit v3"
  | .veilBatchCommit => "LiftWHIR ZK BatchFold mask commit v1"
  | .veilBatchEval => "LiftWHIR ZK BatchFold mask eval v1"
  | .liftFirst => "LiftWHIR batch DEEP evals"
  | .liftSecond => "LiftWHIR batch DEEP evals round 2"
  | .liftCross => "LiftWHIR deferred cross evals v1"
  | .rowValues => "LiftWHIR deferred row evals v1"
  | .rowLayouts => "LiftWHIR deferred row layouts v1"
  | .batchPoly => "LiftWHIR sparse BatchFold polynomial v1"
  | .maskRoot => "Mult-GKR HyperPlonk ZK mask root v1"
  | .children => "Mult-GKR child evals v1"
  | .cubic => "Mult-GKR sumcheck poly v1"
  | .sources => "Mult-GKR terminal sources v1"
  | .top => "Mult-GKR top evals v1"
  | .beepPlain => "WHIR BEEP ood evals v2"
  | .nonce => "WHIR PoW nonce v1"
  | .hiddenInstance => "WHIR ZK instance v3"
  | .plainCross => "WHIR deferred cross evals v1"
  | .transform => "WHIR deferred stage virtual NTT v1"
  | .finalPoly => "WHIR final poly v1"
  | .ood => "WHIR ood eval v1"
  | .roundRoot => "WHIR round root v1"
  | .sigma => "WHIR shared ZK blinded sigma_otp v1"
  | .mask => "WHIR shared ZK mask v1"
  | .plain => "WHIR shared multi-root instance v2"
  | .sumPoly => "WHIR sumcheck poly v1"
  | .oneInput => "canonical key-switch virtual input digit evals v16"
  | .oneProduct => "canonical key-switch virtual known input v16"
  | .requests => "canonical mult-gkr extension lookups v1"
  | .multiplicities => "canonical mult-gkr multiplicities v1"
  | .linear => "canonical mult-gkr virtual linear v1"
  | .trusted => "classical trusted profile"
  | .deferred => "deferred multi-stage WHIR child v1"
  | .algebra => "extension lookup algebra transcript"
  | .counts => "extension lookup multiplicities"
  | .parentSeed => "extension lookup parent seed"
  | .backend => "packed canonical backend extension tuple lookup v1"
  | .pairRoots => "packed canonical virtual decomposition pair interior borrow roots v16"
  | .keyRoots => "packed canonical virtual decomposition single interior borrow roots v16"
  | .claimed => "packed claimed sum"
  | .terminals => "packed relation terminal values"
  | .packedRound => "packed round"
  | .packedStart => "packed sumcheck v1"
  | .packedFirst => "packed zero first message"
  | .packedZero => "packed zerocheck v1"
  | .lookupCount => "shared lookup challenge request"
  | .cmux => "virtual-cmux accumulator terminal values v16"
  | .monomial => "virtual-cmux monomial terminal values v16"

def tags : List Tag := [
  .beepEven,
  .fusedMain,
  .batchKey,
  .lifted,
  .directMain,
  .claim,
  .borrowPrefix,
  .borrowBatch,
  .mainEvals,
  .mainProduct,
  .keyEvals,
  .keyProduct,
  .batchInput,
  .suite,
  .packedRelation,
  .prefixInit,
  .prefixEvals,
  .prefixProduct,
  .prefixMain,
  .cmuxHead,
  .monomialHead,
  .directKey,
  .radix,
  .relation,
  .beepLift,
  .veilTail,
  .veilDeep,
  .veilBlind,
  .veilCombined,
  .veilCommit,
  .veilBatchCommit,
  .veilBatchEval,
  .liftFirst,
  .liftSecond,
  .liftCross,
  .rowValues,
  .rowLayouts,
  .batchPoly,
  .maskRoot,
  .children,
  .cubic,
  .sources,
  .top,
  .beepPlain,
  .nonce,
  .hiddenInstance,
  .plainCross,
  .transform,
  .finalPoly,
  .ood,
  .roundRoot,
  .sigma,
  .mask,
  .plain,
  .sumPoly,
  .oneInput,
  .oneProduct,
  .requests,
  .multiplicities,
  .linear,
  .trusted,
  .deferred,
  .algebra,
  .counts,
  .parentSeed,
  .backend,
  .pairRoots,
  .keyRoots,
  .claimed,
  .terminals,
  .packedRound,
  .packedStart,
  .packedFirst,
  .packedZero,
  .lookupCount,
  .cmux,
  .monomial]

def lookup (s : String) := tags.find? (fun t => t.label == s)

theorem recognized (k : Tag) : lookup k.label = some k := by
  cases k <;> decide +kernel

theorem unique {a b : Tag} (h : a.label = b.label) : a = b := by
  exact Option.some.inj ((recognized a).symm.trans ((congrArg lookup h).trans
    (recognized b)))

structure Language (F : Type) where
  byte : F
  word32 : F
  word64 : F
  usize : F
  prime : F
  ext : F
  digest : F
  descriptor : F
  text : F
  octets : F
  fixed : Nat → F
  list : F → F
  array : Nat → F → F
  opt : F → F
  tuple : List F → F

variable {F : Type} (l : Language F)

-- snarks::packed_pbs::Config
def visitPbsConfig : F :=
  (l.tuple [l.usize, l.usize, l.word32, l.word32, l.usize, l.usize])

-- pcs::matrix_weighted::Commitment
def visitCommitment : F :=
  (l.tuple [l.digest])

-- snarks::packed_bootstrap_key::PublicKey
def visitPublicKey : F :=
  (l.tuple [(l.list (visitCommitment l)), l.digest, l.usize, l.usize, l.word32])

-- snarks::packed_key_switch::Config
def visitSwitchConfig : F :=
  (l.tuple [l.usize, l.usize, l.word32, l.usize])

-- snarks::packed_key_switch::ExpectedKey
def visitExpectedKey : F :=
  (l.tuple [(visitSwitchConfig l), l.digest, (l.list (visitCommitment l))])

-- snarks::packed_pbs::VerifierSetup
def visitVerifierSetup : F :=
  (l.tuple [(visitPbsConfig l), (visitPublicKey l), (visitExpectedKey l), (l.opt (visitCommitment l))])

-- snarks::packed_pbs::canonical::PublicStatement
def visitPublicStatement : F :=
  (l.tuple [(l.list l.prime), l.prime, (l.list l.prime), l.prime, (l.list l.prime), l.prime])

-- snarks::packed_pbs::canonical::GeneralPbsStatement
def visitGeneralPbsStatement : F :=
  (l.tuple [(l.list l.prime), l.prime, (l.list l.prime), (l.list l.prime), l.prime])

-- snarks::packed_monomial::Plan
def visitPlan : F :=
  (l.tuple [l.usize, (l.list l.usize), l.usize])

-- snarks::packed_extension_lookup::canonical::gkr::VirtualLinear
def visitVirtualLinear : F :=
  (l.tuple [l.prime, (l.list (l.tuple [l.prime, l.usize]))])

-- pcs::whir::SumcheckPoly
def visitSumcheckPoly : F :=
  (l.tuple [l.ext, l.ext, l.ext])

-- snarks::packed_decomposition::Config
def visitRadixConfig : F :=
  (l.tuple [l.word32, l.usize, l.usize])

-- snarks::packed_accumulator::Shape
def visitShape : F :=
  (l.tuple [l.usize, l.usize, l.usize])

-- sumcheck::packed::PackedShape
def visitPackedShape : F :=
  (l.tuple [l.usize, l.usize, l.usize, (l.list (l.tuple [l.prime, (l.list l.usize)]))])

-- snarks::packed_tuple_lookup::Config
def visitTableConfig : F :=
  (l.tuple [l.usize, (l.list (l.list l.prime)), l.usize])

-- snarks::packed_extension_lookup::deferred::Request
def visitRequest : F :=
  (l.tuple [(visitTableConfig l), (l.list l.usize)])

-- algebra::matrix_weighted::Matrix
def visitMatrix : F :=
  (l.tuple [l.usize, (l.list l.prime)])

-- algebra::matrix_weighted::MatrixPair
def visitMatrixPair : F :=
  (l.tuple [(visitMatrix l), (visitMatrix l)])

-- pcs::whir::LiftRowLayout
def visitLiftRowLayout : F :=
  (l.tuple [l.usize, (l.list (l.opt l.usize))])

-- snarks::packed_extension_lookup::canonical::gkr::CubicPoly
def visitCubicPoly : F :=
  (l.tuple [l.ext, l.ext, l.ext, l.ext])

def format : Tag → F
  | .beepEven => (l.tuple [l.word64, l.word64, (l.list l.ext)])
  | .fusedMain => (l.tuple [l.word32, l.word64, l.usize, (visitVerifierSetup l), (l.list l.digest), (l.list (visitPublicStatement l)), (l.list (l.list (visitCommitment l))), (l.list (visitCommitment l)), (l.list (l.list (visitCommitment l))), (l.list (l.list l.prime))])
  | .batchKey => (l.tuple [l.word64, (visitExpectedKey l), l.usize, (l.list l.digest), (l.list (l.list l.prime)), (l.list (l.list l.prime)), (l.list l.prime), (l.list (l.list (visitCommitment l))), (l.list (l.list (visitCommitment l)))])
  | .lifted => (l.tuple [l.digest, (l.list l.digest), (l.list l.digest), (l.list l.word32), (l.list l.word32), (l.list (l.list l.ext))])
  | .directMain => (l.tuple [l.word32, l.usize, (visitVerifierSetup l), (l.list l.digest), (visitPublicStatement l), (l.list (visitCommitment l)), (visitCommitment l), (l.list l.prime)])
  | .claim => (l.tuple [l.digest, (l.list l.digest), (l.list (l.list l.usize)), (l.list (l.list (l.list (visitMatrixPair l)))), (l.list (l.list (l.list (l.list l.prime))))])
  | .borrowPrefix => (l.tuple [l.word64, l.word64, (l.list (l.list (visitCommitment l)))])
  | .borrowBatch => (l.tuple [l.word64, (l.list (l.list (visitCommitment l)))])
  | .mainEvals => (l.list (l.list (l.list l.prime)))
  | .mainProduct => (l.tuple [(l.list (l.list (l.list l.prime))), (l.list (l.list (l.list (l.list l.prime))))])
  | .keyEvals => (l.list (l.list (l.list l.prime)))
  | .keyProduct => (l.tuple [(l.list (l.list (l.list l.prime))), (l.list (l.list (l.list (l.list l.prime))))])
  | .batchInput => (l.list (l.list (l.list l.prime)))
  | .suite => l.text
  | .packedRelation => (l.tuple [(visitPackedShape l), (l.list (visitCommitment l))])
  | .prefixInit => (l.tuple [l.word64, l.word64, (l.list (visitPlan l)), l.digest])
  | .prefixEvals => (l.tuple [(l.list (l.list (l.list l.prime))), (l.list (l.list (l.list l.prime))), (l.list (l.list (l.list l.prime)))])
  | .prefixProduct => (l.tuple [(l.list (l.list (l.list l.prime))), (l.list (l.list (l.list (l.list l.prime))))])
  | .prefixMain => (l.tuple [l.word32, l.word32, l.word64, (visitVerifierSetup l), (l.list l.digest), (l.list (visitGeneralPbsStatement l)), (l.list (l.list (visitCommitment l))), (l.list (l.list (visitCommitment l))), (l.list (l.list l.prime))])
  | .cmuxHead => (l.tuple [l.octets, (visitShape l), (l.list l.prime), (l.list l.prime), (l.array 2 (l.tuple [l.digest, (visitCommitment l)]))])
  | .monomialHead => (l.tuple [(visitPlan l), l.prime, l.prime, l.digest, (l.tuple [l.digest, (visitCommitment l)]), (l.list (l.tuple [l.digest, (visitCommitment l)])), (l.list (l.tuple [l.digest, (visitCommitment l)]))])
  | .directKey => (l.tuple [(visitExpectedKey l), l.usize, (l.list l.digest), (l.list l.prime), (l.list l.prime), l.prime, (l.list (visitCommitment l))])
  | .radix => (l.tuple [(visitRadixConfig l), l.text, l.usize, l.digest, l.digest, (l.list (l.tuple [l.digest, (visitCommitment l)]))])
  | .relation => (l.tuple [(visitPackedShape l), (l.list l.digest), (l.list (visitCommitment l))])
  | .beepLift => (l.tuple [(l.list (l.list l.ext)), (l.list (l.list l.ext)), (l.list (l.list (l.list l.ext)))])
  | .veilTail => (l.tuple [(l.list l.ext), (l.list l.ext)])
  | .veilDeep => (l.list l.ext)
  | .veilBlind => l.ext
  | .veilCombined => (l.list l.ext)
  | .veilCommit => (l.tuple [l.digest, l.ext, l.ext, l.ext])
  | .veilBatchCommit => (l.tuple [l.digest, l.ext, l.word64])
  | .veilBatchEval => l.ext
  | .liftFirst => (l.list (l.list l.ext))
  | .liftSecond => (l.list (l.list l.ext))
  | .liftCross => (l.list (l.list l.ext))
  | .rowValues => (l.list (l.list (l.list (l.list l.prime))))
  | .rowLayouts => (l.list (visitLiftRowLayout l))
  | .batchPoly => (l.tuple [l.word64, (l.array 2 l.ext)])
  | .maskRoot => (l.tuple [l.digest, (l.list l.ext)])
  | .children => (l.tuple [l.word64, (l.list (l.array 2 l.ext))])
  | .cubic => (l.tuple [l.word64, l.word64, (visitCubicPoly l)])
  | .sources => (l.list (l.list l.prime))
  | .top => (l.list (l.array 2 l.ext))
  | .beepPlain => (l.tuple [l.word64, l.ext, (l.list l.ext)])
  | .nonce => l.word64
  | .hiddenInstance => (l.tuple [l.digest, l.word64, l.ext])
  | .plainCross => (l.list l.ext)
  | .transform => (l.list (l.opt l.word64))
  | .finalPoly => (l.list l.ext)
  | .ood => (l.tuple [l.word64, l.ext])
  | .roundRoot => (l.tuple [l.word64, l.digest])
  | .sigma => l.ext
  | .mask => (l.tuple [l.digest, l.ext])
  | .plain => (l.tuple [l.digest, (l.list l.digest), (l.list l.digest), (l.list l.word32), (l.list l.word32), (l.list l.ext)])
  | .sumPoly => (l.tuple [l.word64, l.word64, (visitSumcheckPoly l)])
  | .oneInput => (l.list (l.list l.prime))
  | .oneProduct => (l.tuple [l.digest, (l.list l.prime)])
  | .requests => (l.list (visitRequest l))
  | .multiplicities => (l.list (l.list l.word32))
  | .linear => (l.list (l.opt (visitVirtualLinear l)))
  | .trusted => l.descriptor
  | .deferred => (l.tuple [l.digest, (l.list l.digest), (l.list (l.list l.usize)), (l.list (l.list (l.list (visitMatrixPair l)))), (l.list (l.list (l.list (l.list l.prime)))), (l.fixed 32)])
  | .algebra => (l.fixed 32)
  | .counts => (l.list l.prime)
  | .parentSeed => l.octets
  | .backend => (l.tuple [(visitTableConfig l), l.usize, l.digest, (l.list (l.tuple [l.digest, (visitCommitment l)]))])
  | .pairRoots => (l.list (visitCommitment l))
  | .keyRoots => (l.list (visitCommitment l))
  | .claimed => (l.list l.prime)
  | .terminals => (l.list (l.list l.prime))
  | .packedRound => (l.list l.prime)
  | .packedStart => (visitPackedShape l)
  | .packedFirst => (l.list (l.list l.prime))
  | .packedZero => (visitPackedShape l)
  | .lookupCount => l.usize
  | .cmux => (l.tuple [(l.list (l.list l.prime)), (l.array 2 (l.list l.prime))])
  | .monomial => (l.tuple [(l.list l.prime), (l.list (l.list l.prime)), (l.list (l.list l.prime))])

def sites : List (Nat × Nat × Tag) := [
  (v16.id,10,.suite),
  (batch16.id,10,.suite),
  (general.id,10,.suite),
  (direct.id,11,.directMain),
  (fused.id,5,.fusedMain),
  (fused.id,10,.mainProduct),
  (prefixed.id,6,.prefixMain),
  (prefixed.id,11,.prefixProduct),
  (relation.id,6,.terminals),
  (accumulator.id,4,.cmux),
  (monomial.id,6,.monomial),
  (prefixMono.id,3,.prefixInit),
  (prefixMono.id,7,.prefixEvals),
  (pair.id,5,.pairRoots),
  (batchPair.id,1,.borrowPrefix),
  (batchPair.id,3,.mainEvals),
  (single.id,5,.keyRoots),
  (batchSingle.id,1,.borrowBatch),
  (batchSingle.id,3,.keyEvals),
  (key.id,7,.oneInput),
  (keyBatch.id,5,.batchKey),
  (keyBatch.id,7,.batchInput),
  (keyBatch.id,11,.keyProduct),
  (algebra.id,7,.maskRoot),
  (algebra.id,15,.sources),
  (algebra.id,19,.linear),
  (stackedAlgebra.id,7,.maskRoot),
  (stackedAlgebra.id,15,.sources),
  (stackedAlgebra.id,19,.linear),
  (packedVisits.id,2,.packedRound),
  (liftChecks.id,12,.lifted),
  (liftChecks.id,14,.liftFirst),
  (liftChecks.id,16,.liftSecond),
  (liftChecks.id,17,.beepLift),
  (liftChecks.id,20,.veilBlind),
  (liftChecks.id,21,.veilCombined),
  (liftChecks.id,22,.veilCommit),
  (liftChecks.id,25,.veilDeep),
  (liftChecks.id,28,.finalPoly),
  (liftChecks.id,32,.veilTail),
  (plainChecks.id,11,.plain),
  (plainChecks.id,13,.mask),
  (plainChecks.id,14,.sigma),
  (plainChecks.id,15,.finalPoly),
  (liftChecksOutsideFold.id,12,.lifted),
  (liftChecksOutsideFold.id,14,.liftFirst),
  (liftChecksOutsideFold.id,16,.liftSecond),
  (liftChecksOutsideFold.id,17,.beepLift),
  (liftChecksOutsideFold.id,20,.veilBlind),
  (liftChecksOutsideFold.id,21,.veilCombined),
  (liftChecksOutsideFold.id,22,.veilCommit),
  (liftChecksOutsideFold.id,25,.veilDeep),
  (liftChecksOutsideFold.id,28,.finalPoly),
  (liftChecksOutsideFold.id,32,.veilTail),
  (plainChecksOutsideFold.id,11,.plain),
  (plainChecksOutsideFold.id,13,.mask),
  (plainChecksOutsideFold.id,14,.sigma),
  (plainChecksOutsideFold.id,15,.finalPoly),
  (dispatch.id,26,.transform),
  (dispatch.id,27,.plainCross),
  (dispatch.id,29,.liftCross),
  (plainStep.id,9,.roundRoot),
  (plainStep.id,10,.ood),
  (plainStep.id,11,.beepPlain),
  (liftStep.id,10,.roundRoot),
  (liftStep.id,11,.ood),
  (liftStep.id,12,.beepPlain),
  (liftStep.id,16,.veilTail),
  (beep.id,4,.beepEven),
  (beep.id,5,.sumPoly),
  (liftStepOutsideFold.id,10,.roundRoot),
  (liftStepOutsideFold.id,11,.ood),
  (liftStepOutsideFold.id,12,.beepPlain),
  (liftStepOutsideFold.id,16,.veilTail),
  (plainStepOutsideFold.id,9,.roundRoot),
  (plainStepOutsideFold.id,10,.ood),
  (plainStepOutsideFold.id,11,.beepPlain),
  (trustedParent.id,6,.trusted),
  (virtualBind.id,4,.radix),
  (accBind.id,3,.cmuxHead),
  (helper13.id,5,.monomialHead),
  (helper20.id,1,.packedRelation),
  (helper20.id,2,.relation),
  (inputBind.id,3,.directKey),
  (knownPoint.id,2,.oneProduct),
  (directPreflight.id,1,.requests),
  (multChild.id,1,.multiplicities),
  (topProducts.id,1,.lookupCount),
  (startProducts.id,1,.top),
  (lookupFinish.id,4,.algebra),
  (helper38.id,1,.packedZero),
  (helper40.id,1,.packedFirst),
  (beginDeferred.id,1,.claim),
  (beginDeferred.id,6,.deferred),
  (plainGamma.id,1,.transform),
  (liftGamma.id,1,.rowLayouts),
  (liftGamma.id,2,.transform),
  (liftGamma.id,3,.rowValues),
  (helper44.id,2,.veilBatchCommit),
  (helper44.id,5,.veilBatchEval),
  (stackedPreflight.id,1,.requests),
  (lookupChild.id,1,.counts),
  (lookupChild.id,6,.parentSeed),
  (productLayer.id,3,.children),
  (helper55.id,1,.packedStart),
  (helper55.id,2,.claimed),
  (helper58.id,2,.hiddenInstance),
  (directBind.id,3,.backend),
  (productCubics.id,1,.cubic),
  (variableStep.id,1,.batchPoly),
  (helper70.id,3,.lifted),
  (helper70.id,5,.liftFirst),
  (helper70.id,7,.liftSecond),
  (helper70.id,8,.beepLift),
  (helper70.id,11,.veilBlind),
  (helper70.id,12,.veilCombined),
  (helper70.id,13,.veilCommit),
  (helper70.id,16,.veilDeep),
  (helper70.id,21,.finalPoly),
  (helper70.id,28,.veilTail),
  (quadraticSteps.id,1,.sumPoly),
  (proofOfWork.id,7,.nonce),
  (stackedBind.id,3,.backend),
  (helper88.id,3,.plain),
  (helper88.id,5,.mask),
  (helper88.id,6,.sigma),
  (helper88.id,9,.finalPoly),
  (helper102.id,1,.roundRoot),
  (helper102.id,3,.ood),
  (helper102.id,7,.beepPlain),
  (helper102.id,14,.veilTail),
  (helper110.id,1,.roundRoot),
  (helper110.id,3,.ood),
  (helper110.id,7,.beepPlain)]

def onSite (site : Site) (k : Tag) :=
  match site.target, site.operands with
  | .foreign name, [.hole :: .bytes bs :: _] => name == post && bs == bytes k.label
  | _,_ => false

theorem confirmed : sites.all (fun (i,j,k) => onSite ((library i).sites j) k) = true := by
  decide +kernel

theorem actual {α : Type} {m : Model α} {c a : Call α} {r : Local α}
    {i j : Nat} {k : Tag} (mem : (i,j,k) ∈ sites)
    (h : Bound m a r ((library i).sites j) j c) :
    c.arg 1 = .bytes (bytes k.label) := by
  have test : onSite ((library i).sites j) k = true := List.all_eq_true.mp confirmed _ mem
  have args := h.2.2
  unfold onSite at test
  generalize ((library i).sites j).operands = es at test args
  split at test
  next _ bs _ _ _ =>
    simp only [Bool.and_eq_true,beq_iff_eq] at test
    rw [← test.2]
    exact args.1
  contradiction

end FormalProof4FHE.HasteBoots.HayateRustSource.Messages
