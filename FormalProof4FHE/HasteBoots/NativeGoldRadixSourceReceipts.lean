module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead
public import FormalProof4FHE.HasteBoots.LookupSourceParameterAssociation
@[expose] public section

/-! Actual completed radix execution supplies original batch owners for all
used registry slots. Parameter aliases share the containing program's hash event. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRadixSourceReceipts
open NativeGoldRadixProgram (Context Reached Completed lookupContext)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

def Sources {Memory : Type} (ctx : Context) (reached : Reached Memory) (after : Completed Memory) : Prop :=
  ∀ slot : Fin reached.assembly.registry.val.length,
    NativeSharedSourceClaims.used reached.requests slot = true →
      ∃ receipt : NativeDeferredBatchVerification.Receipt Memory,
        LookupSourceParameterAssociation.Associated (lookupContext ctx reached) after.prepared after.batches slot receipt

theorem completed {A Memory : Type} (dummy : NativeRootMessage.Digest) (program : Program A)
    (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory) (after : Completed Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (finished : NativeGoldRadixProgram.completion result = some after)
    (observed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2) :
    Sources ctx reached after ∨ NativeRootFamilyLifetime.Bad dummy (run program world).run.2 := by
  have original := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result computed
  have actual : (run (NativeGoldLookupVerification.program (lookupContext ctx reached) single batch reached.linear.memory) world).run.1.phase =
      .batches after.prepared after.sources (.verification (.done after.batches)) := by
    rw [original.2.2.2.2.2]
    exact NativeGoldRadixProgram.completion_spec result after finished
  exact LookupSourceParameterAssociation.all_associated_or_bad (lookupContext ctx reached) single batch reached.linear.memory world
    after.prepared after.sources after.batches actual dummy (run program world).run.2 ((OracleProgram.run_replay program).truthful world)
    ((NativeGoldRadixFirstRead.lookup_log ctx single batch memory world reached result computed).trans observed)

end
end FormalProof4FHE.HasteBoots.NativeGoldRadixSourceReceipts
