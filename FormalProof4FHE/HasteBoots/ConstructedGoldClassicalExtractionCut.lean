module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCut
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlyHistory
@[expose] public section

/-! A causal executable prefix of the complete initialized PBS verifier.
Its packet preserves every earlier stop or the actual pre-extraction state.
Resumption is the original program as an oracle tree, and its log is exactly
the earlier history used by the extraction source-freezing theorem. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionCut
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix Outcome nativeContext)
open NativeGoldKeySwitchProgram (Reached extractionContext)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

abbrev Packet (Memory : Type) := (Prefix Memory × Reached Memory) ⊕ Outcome Memory

def collect {Memory : Type} (prior : Prefix Memory) : NativeGoldKeySwitchCut.Packet Memory → Packet Memory
  | .inl reached => .inl (prior,reached)
  | .inr result => .inr (.verification prior result)

def afterMonomial {Memory : Type} (ctx : Context Memory) : ConstructedGoldClassicalMonomialEntry.Outcome Memory → Program (Packet Memory)
  | .verification prior context (.verification work (.done progress)) =>
      let before : Prefix Memory := ⟨prior,context,work,progress⟩
      bind (NativeGoldKeySwitchCut.program (nativeContext ctx before) ctx.monomial.accumulator.radix.ntt.single
        ctx.monomial.accumulator.radix.ntt.batch progress.memory) (fun packet => .pure (collect before packet))
  | previous => .pure (.inr (.prior previous))

def program {Memory : Type} (ctx : Context Memory) (memory : Memory) : Program (Packet Memory) :=
  bind (ConstructedGoldClassicalMonomialEntry.program ctx.monomial memory) (afterMonomial ctx)

def resume {Memory : Type} (ctx : Context Memory) : Packet Memory → Program (Outcome Memory)
  | .inl (prior,reached) =>
      bind (NativeGoldKeySwitchExtraction.program (extractionContext (nativeContext ctx prior) reached)
        ctx.monomial.accumulator.radix.ntt.single reached.completed.batches.memory)
        (fun result => .pure (.verification prior (.verification reached result)))
  | .inr previous => .pure previous

theorem resume_collect {Memory : Type} (ctx : Context Memory) (prior : Prefix Memory) (packet : NativeGoldKeySwitchCut.Packet Memory) :
    resume ctx (collect prior packet) =
      bind (NativeGoldKeySwitchCut.resume (nativeContext ctx prior) ctx.monomial.accumulator.radix.ntt.single packet)
        (fun result => .pure (.verification prior result)) := by
  cases packet with
  | inl reached =>
      simp only [collect,resume,NativeGoldKeySwitchCut.resume,NativeProgramComposition.bind_assoc,OracleProgram.bind]
  | inr previous => rfl

theorem resume_afterMonomial {Memory : Type} (ctx : Context Memory) (previous : ConstructedGoldClassicalMonomialEntry.Outcome Memory) :
    bind (afterMonomial ctx previous) (resume ctx) = ConstructedGoldClassicalKeySwitchEntry.afterMonomial ctx previous := by
  cases previous <;> try rfl
  rename_i prior context previous
  cases previous <;> try rfl
  rename_i work openings
  cases openings with
  | stopped _ _ _ => rfl
  | done progress =>
      simp only [afterMonomial,ConstructedGoldClassicalKeySwitchEntry.afterMonomial,NativeProgramComposition.bind_assoc,OracleProgram.bind]
      rw [←NativeGoldKeySwitchCut.resume_program,NativeProgramComposition.bind_assoc]
      congr 1
      funext packet
      exact resume_collect ctx _ packet

theorem resume_program {Memory : Type} (ctx : Context Memory) (memory : Memory) :
    bind (program ctx memory) (resume ctx) = ConstructedGoldClassicalKeySwitchEntry.program ctx memory := by
  unfold program ConstructedGoldClassicalKeySwitchEntry.program
  rw [NativeProgramComposition.bind_assoc]
  congr 1
  funext previous
  exact resume_afterMonomial ctx previous

theorem initialized {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.1 = .verification prior (.verification reached result)) :
    (run (program ctx memory) world).run =
      (.inl (prior,reached),ConstructedGoldClassicalExtractionEarlyHistory.before ctx memory world prior reached) := by
  have origin := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have cutRun := NativeGoldKeySwitchCut.initialized (nativeContext ctx prior) ctx.monomial.accumulator.radix.ntt.single
    ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory world reached result origin.2
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind,origin.1,ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome,
    afterMonomial,cutRun,collect,run,CanonicalTranscriptSampler.run_pure,List.append_nil,
    ConstructedGoldClassicalExtractionEarlyHistory.before]

theorem replay {Memory : Type} (ctx : Context Memory) (memory : Memory) :
    ObservationReplay.Replayable (run (program ctx memory)) := OracleProgram.run_replay _

theorem replay_worlds {Memory : Type} (ctx : Context Memory) (memory : Memory) (world other : World)
    (agrees : ObservationReplay.Agrees other (run (program ctx memory) world).run.2) :
    (run (program ctx memory) other).run = (run (program ctx memory) world).run :=
  (replay ctx memory).replay world other agrees

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionCut
