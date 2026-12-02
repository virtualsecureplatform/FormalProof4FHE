module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsTableDecoder
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCoefficientMention
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource
@[expose] public section

/-! The coefficient key opened by the final extraction of an accepted
calibrated run is a direct mention of the extraction parent transcript: the
earlier NTT coefficient batch of the same source wrote its batched row-code
binding frame into an ancestor of that parent, and the context digest of that
frame is the context of every source view of the final opening.

Claimed: this deterministic fact, hence `¬Unmentioned` for accepted
standard-entry runs and every view. Not claimed: any probability bound,
authentication of the root, or any statement about rejected runs. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsSourceMention
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program)
open ConstructedGoldClassicalExtractionObligations (nativeContext)
open ConstructedGoldPbsAmbientSplit (View)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeTranscriptFraming (Framed)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- The coefficient key of every view is mentioned by the extraction parent. -/
theorem initialized {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (bits : ctx.monomial.accumulator.radix.ntt.switching.config.bits.val ≤ 20)
    {prepared : NativeGoldPcsWorkers.Prepared} {history : List Observation}
    (view : View dummy ctx world prior reached work prepared history) :
    (view.context,work.terminal.source.root) ∈ NativeParentLedger.direct (nativeContext ctx prior reached).parent.input := by
  obtain ⟨child,childMember,_,_,receipt,member,index,_,parameters,root,checked,_⟩ :=
    ConstructedGoldClassicalExtractionEarlySource.initialized dummy ctx memory world prior reached work progress computed
  have framed : Framed (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.parent :=
    ConstructedGoldClassicalMonomialFrames.initialized_full ctx memory world prior reached _ computed
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have dimensions := ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions ctx memory world prior reached work progress computed
  obtain ⟨context,hashed,mention⟩ := NativeGoldKeySwitchCoefficientMention.program_mention
    (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior)
    ctx.monomial.accumulator.radix.ntt.single ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory world reached _ actual.2
    dimensions.2.2.1.le dimensions.2.2.2.le (ConstructedGoldPbsTableDecoder.bounds ctx prior) bits framed
    child childMember receipt member index checked
  rw [parameters] at hashed
  have sameContext : view.context = context := Option.some.inj (view.hashed.symm.trans hashed)
  rw [sameContext,← root]
  exact mention

/-- Standard entry: the coefficient key of an accepted run is mentioned. -/
theorem standard {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory)
    (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} {history : List Observation}
    (view : View dummy (ConstructedGoldClassicalStandardEntry.original ctx) world prior reached work prepared history) :
    ¬ConstructedGoldPbsAlgebraicWork.Unmentioned dummy ctx world prior reached work view :=
  fun unmentioned => unmentioned (initialized dummy (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior
    reached work progress computed (by change 5 ≤ 20; decide +kernel) view)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsSourceMention
