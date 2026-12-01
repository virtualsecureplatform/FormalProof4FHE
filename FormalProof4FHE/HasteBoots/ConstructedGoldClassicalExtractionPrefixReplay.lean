module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource
public import FormalProof4FHE.HasteBoots.OracleProgramHistory
@[expose] public section

/-! Counterfactual replay and measurable source events for the actual PBS
prefix. Source tables are functions of its packet and recorded past only.
This supplies measurability, not freshness or uniformity of later cached
Fiat--Shamir coordinates, adaptive probability bounds or attacker work. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix)
open ConstructedGoldClassicalExtractionOrigin (context)
open ConstructedGoldClassicalExtractionPrefixSource (Table parameters primitive capacity key table)
open ConstructedGoldClassicalExtractionSourceOutput (radius Coverage)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeRootMessage (Digest)
open InputIndexedOracle (World Coordinate Byte)
open OracleProgram (run)
open MeasureTheory
noncomputable section

theorem key_replay {Memory : Type} (ctx : Context Memory) (memory : Memory) (world other : World)
    (agrees : ObservationReplay.Agrees other (run (ConstructedGoldClassicalExtractionCut.program ctx memory) world).run.2) :
    key ctx (run (ConstructedGoldClassicalExtractionCut.program ctx memory) other).run =
      key ctx (run (ConstructedGoldClassicalExtractionCut.program ctx memory) world).run :=
  congrArg (key ctx) (ConstructedGoldClassicalExtractionCut.replay_worlds ctx memory world other agrees)

theorem table_replay {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world other : World)
    (agrees : ObservationReplay.Agrees other (run (ConstructedGoldClassicalExtractionCut.program ctx memory) world).run.2) (radius : ℕ) :
    table dummy ctx (run (ConstructedGoldClassicalExtractionCut.program ctx memory) other).run radius =
      table dummy ctx (run (ConstructedGoldClassicalExtractionCut.program ctx memory) world).run radius :=
  congrArg (fun packet => table dummy ctx packet radius) (ConstructedGoldClassicalExtractionCut.replay_worlds ctx memory world other agrees)

theorem table_update_unobserved {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World)
    (coordinate : Coordinate) (value : Byte)
    (unobserved : coordinate ∉ ObservationReplay.footprint (run (ConstructedGoldClassicalExtractionCut.program ctx memory) world).run.2)
    (radius : ℕ) :
    table dummy ctx (run (ConstructedGoldClassicalExtractionCut.program ctx memory) (Function.update world coordinate value)).run radius =
      table dummy ctx (run (ConstructedGoldClassicalExtractionCut.program ctx memory) world).run radius :=
  congrArg (fun packet => table dummy ctx packet radius)
    (ObservationReplay.update_unobserved (ConstructedGoldClassicalExtractionCut.replay ctx memory) world coordinate value unobserved)

theorem table_event_measurable {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (radius : ℕ)
    (event : Option (Table ctx) → Prop) :
    MeasurableSet {world | event (table dummy ctx (run (ConstructedGoldClassicalExtractionCut.program ctx memory) world).run radius)} := by
  apply OracleProgramHistory.event_measurable (ConstructedGoldClassicalExtractionCut.replay ctx memory)
    (fun packet _ => event (table dummy ctx packet radius))
  intro packet
  by_cases yes : event (table dummy ctx packet radius)
  · simp only [yes,Set.ofPred_true]
    exact MeasurableSet.univ
  · simp only [yes,Set.ofPred_false]
    exact MeasurableSet.empty

theorem initialized_output {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    ∃ child : NativeGoldPbsNttLoop.Receipt Memory, child ∈ reached.product.ntt.receipts ∧
      child.call.index = reached.product.front.bound.digits.val ∧
      ∃ receipt : NativeGoldNttRelationOpenings.Receipt Memory, receipt ∈ child.completion.receipts ∧ receipt.call.index = 0 ∧
        receipt.call.source = child.call.coefficients ∧ receipt.call.source.root = work.terminal.source.root ∧
        (¬NativeGoldBatchSourceRisk.Framed
          (receipt.call.context (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.tables
            (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.fieldFuel receipt.before) ∨
          ∃ source : Table ctx,
            table dummy ctx (run (ConstructedGoldClassicalExtractionCut.program ctx memory) world).run radius = some source ∧
            ∃ (prepared : NativeGoldPcsWorkers.Prepared) (completion : NativeGoldPcsAcceptance.Completion Memory prepared.jobs.length),
              (run (NativeGoldPcsProgram.program (context ctx prior reached work) ctx.monomial.accumulator.radix.ntt.single
                (ConstructedGoldClassicalExtractionObligations.nativeContext ctx prior reached).workerFuel reached.completed.batches.memory) world).run.1 =
                  .completed prepared completion ∧ completion.status = .accepted progress.parent ∧ completion.pool.memory = progress.memory ∧
              (¬SingleOpeningAvailability.Framed (context ctx prior reached work) ∨
                NativeRootFamilyLifetime.Bad dummy (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.2 ∨
                ∃ view : ConstructedGoldClassicalExtractionSource.View dummy ctx memory world prior reached work prepared,
                  view.table radius = source ∧ Coverage dummy ctx memory world prior reached work progress computed view)) := by
  obtain ⟨child,childMember,childIndex,receipt,member,index,source,root,early⟩ :=
    ConstructedGoldClassicalExtractionPrefixSource.initialized dummy ctx memory world prior reached work progress computed
  refine ⟨child,childMember,childIndex,receipt,member,index,source,root,?_⟩
  rcases early with framing | agreement
  · exact Or.inl framing
  · right
    obtain ⟨digest,_,keyAt⟩ := ConstructedGoldClassicalExtractionPrefixSource.initialized_key ctx memory world prior reached work progress computed
    let decoded := GoldCommonSourceTable.rectangular (parameters ctx) (primitive ctx) (capacity ctx) dummy digest work.terminal.source.root
      (SourceHistoryOwnerLog.selected (run (ConstructedGoldClassicalExtractionCut.program ctx memory) world).run.2 digest work.terminal.source.root) radius
    have tableAt : table dummy ctx (run (ConstructedGoldClassicalExtractionCut.program ctx memory) world).run radius = some decoded := by
      unfold table
      rw [keyAt]
      rfl
    obtain ⟨prepared,completion,executed,accepted,afterMemory,output⟩ :=
      ConstructedGoldClassicalExtractionSourceOutput.initialized dummy ctx memory world prior reached work progress computed
    refine ⟨decoded,tableAt,prepared,completion,executed,accepted,afterMemory,?_⟩
    rcases output with framing | bad | covered
    · exact Or.inl framing
    · exact Or.inr (Or.inl bad)
    · obtain ⟨view,_,coverage⟩ := covered
      exact Or.inr (Or.inr ⟨view,(Option.some.inj (tableAt.symm.trans (agreement prepared view radius))).symm,coverage⟩)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixReplay
