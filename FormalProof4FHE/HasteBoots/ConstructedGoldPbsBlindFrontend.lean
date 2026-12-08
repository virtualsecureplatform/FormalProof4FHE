module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindSplit
public import FormalProof4FHE.HasteBoots.NativeGoldPbsFrontendMeaning
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalInitialFrames
@[expose] public section

/-! The public blind-rotation inputs of an accepted calibrated run are the
reference frontend of its decoded statement.

Claimed: `inputs` (an accepted standard-entry run computed its public inputs
from the calibrated configuration and the statement) and `frontend` (for a
reference whose stride and inputs are the statement's,
`ConstructedGoldPbsBlindSplit.WrongFrontend` is false), hence `chain`:
`BlindResidual` of such a run implies `ConstructedGoldPbsBlindSplit.Chain`.

Not claimed: that the public inputs are the ones the later accumulator and
monomial checks consume (by reading they are; no meaning theorem of those
checks exists), nor any probability bound. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindFrontend
open ConstructedGoldPbsBlindSplit (WrongFrontend Chain Links tables publicInputs publicInitial publicRotation front)
open ConstructedGoldPbsExperiment (Reference claimedInput)
open ConstructedGoldPbsStageSplit (BlindResidual)
open ConstructedGoldClassicalStandardEntry (Context program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchMeaning (address address_bound)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

variable {Memory : Type}

/-- An accepted run checked its proof header and source counts and computed the public inputs. -/
theorem header_inputs_and_counts (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (result : NativeGoldKeySwitchProgram.Outcome Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior result) :
    ctx.proof.profileId = ctx.id ∧ ctx.proof.protocolVersion = 12 ∧
      publicInputs ctx = some prior.prior.prior.inputs ∧
      ∃ length digits, NativeGoldPbsValidation.decomposition
        (ConstructedGoldPbsHadamardEntry.config ctx.lutStep ctx.repetitions) = some (length,digits) ∧
        NativeGoldPbsInnerBinding.counts
          (ConstructedGoldPbsHadamardEntry.setup ctx.lutStep ctx.repetitions ctx.binary
            (original ctx).monomial.accumulator.radix.ntt.switching) ctx.proof.payload.sources digits = true ∧
        ctx.proof.payload.ntt.val.length = 2*digits.val+1 ∧ ctx.proof.payload.decomposition.val.length = 2 := by
  let before := prior.prior.prior
  let first := (original ctx).monomial.accumulator.radix.ntt
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin (original ctx).monomial memory world prior.prior prior.context _ actual.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin (original ctx).monomial.accumulator memory world before
    prior.prior.shape prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have radix := ConstructedGoldClassicalRadixEntry.program_origin (original ctx).monomial.accumulator.radix memory world before
    prior.prior.shape prior.prior.ntt (.done prior.prior.radix) accumulator.1
  have ntt := ConstructedGoldClassicalNttEntry.program_origin first memory world before prior.prior.shape (.done prior.prior.ntt) radix.1
  have origin := ConstructedGoldClassicalPbsEntry.program_origin first.bundle first.id first.lutStep first.repetitions
    first.binary first.switching first.statement first.proof first.runtime first.single memory world before.profile _ ntt.1
  have outer := NativeGoldClassicalPbsEntry.program_origin before.profile (NativeGoldPbsParameters.retained first.bundle)
    (ConstructedGoldClassicalPbsEntry.expected first.id first.lutStep first.repetitions first.binary first.switching)
    first.statement first.proof first.runtime first.single memory world before.parent before.inputs _ origin.2
  let setup := (ConstructedGoldClassicalPbsEntry.expected first.id first.lutStep first.repetitions first.binary first.switching).inner
  let execution := NativeGoldClassicalPbsEntry.execution first.runtime before.parent
  have entered := NativeGoldPbsHadamardEntry.program_origin (NativeGoldPbsParameters.retained first.bundle)
    setup first.statement first.proof.payload execution first.single memory world before.binding before.keys before.built _
    outer.2.2.2.2.2.2.2
  have binding := NativeGoldPbsInnerBinding.start_origin (NativeGoldPbsParameters.retained first.bundle)
    setup first.statement first.proof.payload.sources execution.parent world before.binding entered.1
  obtain ⟨length,digits,decomposed,counted⟩ := binding.2.1
  obtain ⟨_,_,childDecomposition,nttCount,radixCount,_⟩ := entered.2.1
  rw [decomposed] at childDecomposition
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj childDecomposition)
  exact ⟨outer.2.2.1.trans outer.2.1.symm,outer.2.2.2.2.1,outer.2.2.2.2.2.2.1,
    length,digits,decomposed,counted,nttCount,radixCount⟩

/-- An accepted run checked its proof header and computed the public inputs. -/
theorem header_and_inputs (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (result : NativeGoldKeySwitchProgram.Outcome Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior result) :
    ctx.proof.profileId = ctx.id ∧ ctx.proof.protocolVersion = 12 ∧
      publicInputs ctx = some prior.prior.prior.inputs := by
  obtain ⟨id,version,built,_⟩ := header_inputs_and_counts ctx memory world prior result computed
  exact ⟨id,version,built⟩

/-- The accepted single-repetition run checked all five calibrated source lengths. -/
theorem calibrated_header_inputs_sources (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (result : NativeGoldKeySwitchProgram.Outcome Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior result)
    (repetitions : ctx.repetitions.val = 1) :
    let sources := ctx.proof.payload.sources
    ctx.proof.profileId = ctx.id ∧ ctx.proof.protocolVersion = 12 ∧
      publicInputs ctx = some prior.prior.prior.inputs ∧
      sources.coefficients.val.length = 17 ∧ sources.evaluations.val.length = 17 ∧
      sources.inputs.val.length = 2 ∧ sources.accumulators.val.length = 4 ∧
      sources.finalAccumulator.val.length = 2048 := by
  obtain ⟨id,version,built,length,digits,decomposed,counts,_,_⟩ :=
    header_inputs_and_counts ctx memory world prior result computed
  have repeatOne : ctx.repetitions = 1 := Fin.ext repetitions
  rw [repeatOne] at decomposed
  have fixed : NativeGoldPbsValidation.decomposition
      (ConstructedGoldPbsHadamardEntry.config ctx.lutStep 1) = some (2097152,8) := by
    change NativeGoldPbsValidation.decomposition (ConstructedGoldPbsHadamardEntry.config 1 1) = _
    decide +kernel
  rw [fixed] at decomposed
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj decomposed)
  simp only [NativeGoldPbsInnerBinding.counts,Bool.and_eq_true,decide_eq_true_eq] at counts
  obtain ⟨⟨⟨⟨coefficients,evaluations⟩,inputs⟩,accumulators⟩,finalAccumulator⟩ := counts
  exact ⟨id,version,built,coefficients,evaluations,inputs,accumulators,finalAccumulator⟩

/-- An accepted run computed its public inputs from the calibrated configuration and the statement. -/
theorem inputs (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (result : NativeGoldKeySwitchProgram.Outcome Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior result) :
    publicInputs ctx = some prior.prior.prior.inputs :=
  (header_and_inputs ctx memory world prior result computed).2.2

/-- The public inputs of an accepted run are the reference frontend of a
reference with the statement's stride and inputs. -/
theorem frontend (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (result : NativeGoldKeySwitchProgram.Outcome Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior result)
    (reference : Reference) (stride : reference.stride = ctx.lutStep.val) (input : reference.input = claimedInput ctx.statement) :
    ¬WrongFrontend ctx reference := by
  have found := inputs ctx memory world prior result computed
  have meaning := NativeGoldPbsFrontendMeaning.build_frontend (ConstructedGoldPbsHadamardEntry.config ctx.lutStep ctx.repetitions)
    ctx.statement prior.prior.prior.inputs rfl rfl found
  have same : front reference = NativePublic.frontend (n := 1024) ctx.lutStep.val
      (NativeGoldPbsFrontendMeaning.ciphertext ctx.statement.leftA.val ctx.statement.leftB)
      (NativeGoldPbsFrontendMeaning.ciphertext ctx.statement.rightA.val ctx.statement.rightB) := by
    unfold front
    rw [stride,input]
    rfl
  rintro (initial | ⟨round,rotation⟩)
  · apply initial
    funext half index
    have value := meaning.2.2.2 ⟨address 1024 half index,address_bound 1024 half index⟩
    rw [same]
    simp only [publicInitial,found,Option.map_some,Option.getD_some]
    exact value
  · apply rotation
    rw [same]
    simp only [publicRotation,found,Option.map_some,Option.getD_some]
    exact meaning.2.1 round

/-- A wrong claimed accumulator of an accepted run with the statement's
stride and inputs breaks a committed link. -/
theorem chain (dummy : Digest) (history : List Observation) (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (result : NativeGoldKeySwitchProgram.Outcome Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior result)
    (reference : Reference) (stride : reference.stride = ctx.lutStep.val) (input : reference.input = claimedInput ctx.statement)
    (primitive : IsPrimitiveRoot (ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables) (2^(10+1)))
    (blind : BlindResidual ctx reference) :
    Chain (ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables) (tables dummy world history ctx) ctx reference :=
  (ConstructedGoldPbsBlindSplit.split dummy world history ctx reference primitive blind).resolve_left
    (frontend ctx memory world prior result computed reference stride input)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindFrontend
