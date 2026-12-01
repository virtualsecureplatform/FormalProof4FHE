module
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut
@[expose] public section

/-! One actual terminal and batch owner work at every original scalar reader's
causal first cut. The complete source vector and full-history value are retained. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open ConstructedGoldNativeScalarSource (Original scalar)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeRootMessage (Digest)
open ConstructedGoldNativeScalarOpening (Terminal)
open InputIndexedOracle (Input World)
open OracleProgram (Program run runPrefix)
noncomputable section

variable {A Memory : Type} (bundle : Bundle) (stage : Stage) (original : Original stage)
    (program : Program A) (world : World) (dummy : Digest)
    (ctx : NativeGoldHelperVerification.Context (Vector Opening))
    (lookup : NativeGoldLookupVerification.Prepared Memory) (after : NativeDeferredBatchVerification.Progress Memory)

def OutcomeAtFirst {input : Input} (first : ProgramFirstStreamRead.First program world input)
    (receipt : NativeDeferredBatchVerification.Receipt Memory) (terminal : Terminal bundle stage receipt.work) : Prop :=
  NativeFieldWire.goldExtensionValue terminal.output =
    ExtensionQuery.evaluate _ terminal.pointValue
      (scalar bundle stage original dummy (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage)))
        receipt.call.oracle.root (runPrefix first.position program world).run.2) ∨
  OriginalGoldLookupScalarValues.Covered bundle stage program world dummy (receipt.call.context ctx.tables ctx.fieldFuel receipt.before)

def VerifiedAtFirst (slot : Fin ctx.registry.val.length) (expectedRow : List NativeFieldRepresentation.GoldWord) : Prop :=
  ∃ receipt : NativeDeferredBatchVerification.Receipt Memory,
    receipt ∈ after.receipts ∧ receipt.call.oracle.parameters = parameters bundle stage ∧
    receipt.call.oracle.root = (ctx.registry.val.get slot).root ∧
    ∃ terminal : Terminal bundle stage receipt.work,
      terminal.rawPoint = lookup.body.terminal.point ∧ terminal.rawQuery = lookup.body.terminal.pulled ∧
      ctx.proof.sources.val[slot.val]? = some terminal.received ∧ terminal.received.val = expectedRow ∧
      OriginalGoldLookupScalarValues.ScalarOutcome bundle stage ctx world original program dummy receipt terminal ∧
      ∀ entry ∈ lookup.body.machine.completed,
        ∀ first : ProgramFirstStreamRead.First program world entry.coefficients.phase.pending.input,
          OutcomeAtFirst bundle stage original program world dummy ctx first receipt terminal

theorem verified_upgrade
    (cuts : ConstructedGoldClassicalLookupDecoderCut.RegistryDecoderCut program world ctx.registry lookup.body bundle stage original)
    (slot : Fin ctx.registry.val.length) (expectedRow : List NativeFieldRepresentation.GoldWord)
    (verified : OriginalGoldLookupScalarValues.Verified bundle stage ctx world lookup after original program dummy slot expectedRow) :
    VerifiedAtFirst bundle stage original program world dummy ctx lookup after slot expectedRow := by
  obtain ⟨sources,computed,slots⟩ := cuts
  obtain ⟨receipt,member,params,root,terminal,pointEq,queryEq,rowAt,rowEq,outcome⟩ := verified
  refine ⟨receipt,member,params,root,terminal,pointEq,queryEq,rowAt,rowEq,outcome,?_⟩
  intro entry present first
  rcases outcome with correct | covered
  · left
    obtain ⟨key,keyAt,keyRoot,originalParams,context,selected,stable⟩ := slots entry present first slot
    have digest : key.1 = InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage)) := by
      rw [GoldContextCollision.context_run] at context
      exact (Option.some.inj context).symm
    have sameRoot : key.2 = receipt.call.oracle.root := keyRoot.trans root.symm
    have fixed := stable dummy
    rw [digest,sameRoot] at fixed
    exact correct.trans (congrArg (ExtensionQuery.evaluate _ terminal.pointValue) fixed)
  · exact Or.inr covered

def ValuesAtFirst : Prop :=
  ConstructedGoldClassicalLookupDecoderCut.RegistryDecoderCut program world ctx.registry lookup.body bundle stage original ∧
    ∃ actual : LookupExecutionOrigin.Origin NativeGoldBlockCode.description.row ctx.registry ctx.helper
        ctx.parent ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world lookup.body,
      ∀ index : Fin actual.ready.jobs.length, ∃ job : LookupExecutionJob.Job actual index,
        ∀ column : Fin ((actual.ready.jobs.get index).tag.request.columns),
          VerifiedAtFirst bundle stage original program world dummy ctx lookup after
            (job.slots.slot column) (List.ofFn (job.view.inputs column))

theorem upgrade
    (cuts : ConstructedGoldClassicalLookupDecoderCut.RegistryDecoderCut program world ctx.registry lookup.body bundle stage original)
    (values : OriginalGoldLookupScalarValues.Values bundle stage ctx world lookup after original program dummy) :
    ValuesAtFirst bundle stage original program world dummy ctx lookup after := by
  refine ⟨cuts,?_⟩
  obtain ⟨actual,jobs⟩ := values
  refine ⟨actual,?_⟩
  intro index
  obtain ⟨job,columns⟩ := jobs index
  exact ⟨job,fun column => verified_upgrade bundle stage original program world dummy ctx lookup after cuts
    (job.slots.slot column) (List.ofFn (job.view.inputs column)) (columns column)⟩

end
end FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst
