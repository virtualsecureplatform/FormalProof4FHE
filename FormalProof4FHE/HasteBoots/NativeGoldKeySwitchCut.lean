module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram
public import FormalProof4FHE.HasteBoots.NativeProgramComposition
@[expose] public section

/-! An executable cut immediately before final extraction. Resuming the cut
is a syntactic identity with the original key-switch program, including every
earlier stop. The packet contains only actual prior results and worker memory;
neither the cut nor its continuation receives an oracle-world argument. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut
open NativeGoldKeySwitchProgram (Context Product Reached Outcome extractionContext radixContext)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

abbrev Packet (Memory : Type) := Reached Memory ⊕ Outcome Memory

def afterRadix {Memory : Type} (product : Product Memory) (context : NativeGoldRadixProgram.Context) :
    NativeGoldRadixProgram.Outcome Memory → Program (Packet Memory)
  | .lookup radix lookup => match NativeGoldRadixProgram.completion lookup with
      | none => .pure (.inr (.radixStopped product context (.lookup radix lookup)))
      | some completed => .pure (.inl ⟨product,context,radix,lookup,completed⟩)
  | result => .pure (.inr (.radixStopped product context result))

def afterPrefix {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) : NativeGoldKeySwitchPrefix.Outcome Memory → Program (Packet Memory)
  | .verification before ntt context (.verification prepared machine claim query parent (.done progress)) =>
      let product : Product Memory := ⟨before,ntt,context,prepared,machine,claim,query,parent,progress⟩
      match radixContext ctx product with
      | none => .pure (.inr (.radixUnavailable product))
      | some context => bind (NativeGoldRadixProgram.program context single batch progress.memory) (afterRadix product context)
  | result => .pure (.inr (.front result))

def program {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) : Program (Packet Memory) :=
  bind (NativeGoldKeySwitchPrefix.program ctx.front single batch memory) (afterPrefix ctx single batch)

def resume {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) : Packet Memory → Program (Outcome Memory)
  | .inl reached => bind (NativeGoldKeySwitchExtraction.program (extractionContext ctx reached) single reached.completed.batches.memory)
      (fun result => .pure (.verification reached result))
  | .inr result => .pure result

theorem resume_afterRadix {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (product : Product Memory) (context : NativeGoldRadixProgram.Context) (previous : NativeGoldRadixProgram.Outcome Memory) :
    bind (afterRadix product context previous) (resume ctx single) =
      NativeGoldKeySwitchProgram.afterRadix ctx product context single previous := by
  cases previous <;> try rfl
  rename_i radix lookup
  simp only [afterRadix,NativeGoldKeySwitchProgram.afterRadix]
  cases completedAt : NativeGoldRadixProgram.completion lookup <;> rfl

theorem resume_afterPrefix {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (previous : NativeGoldKeySwitchPrefix.Outcome Memory) :
    bind (afterPrefix ctx single batch previous) (resume ctx single) =
      NativeGoldKeySwitchProgram.afterPrefix ctx single batch previous := by
  cases previous <;> try rfl
  rename_i before ntt context relation
  cases relation <;> try rfl
  rename_i prepared machine claim query parent openings
  cases openings with
  | stopped _ _ _ => rfl
  | done progress =>
    simp only [afterPrefix,NativeGoldKeySwitchProgram.afterPrefix]
    cases contextAt : radixContext ctx ⟨before,ntt,context,prepared,machine,claim,query,parent,progress⟩ with
    | none => rfl
    | some context =>
        rw [NativeProgramComposition.bind_assoc]
        congr 1
        funext previous
        exact resume_afterRadix ctx single _ context previous

theorem resume_program {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) :
    bind (program ctx single batch memory) (resume ctx single) = NativeGoldKeySwitchProgram.program ctx single batch memory := by
  unfold program NativeGoldKeySwitchProgram.program
  rw [NativeProgramComposition.bind_assoc]
  congr 1
  funext previous
  exact resume_afterPrefix ctx single batch previous

theorem initialized {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (reached : Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result) :
    (run (program ctx single batch memory) world).run =
      (.inl reached,(run (NativeGoldKeySwitchPrefix.program ctx.front single batch memory) world).run.2 ++
        (run (NativeGoldRadixProgram.program reached.context single batch reached.product.progress.memory) world).run.2) := by
  have origin := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached result computed
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind,origin.front,Product.outcome,afterPrefix,origin.context,
    origin.radix,afterRadix,origin.completed,run,CanonicalTranscriptSampler.run_pure,List.append_nil]

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut
