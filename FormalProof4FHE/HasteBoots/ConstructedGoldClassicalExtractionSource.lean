module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionOrigin
public import FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning
@[expose] public section

/-! Fix the final extraction candidate to the original single-PCS source in
the complete PBS history. Its immutable owner log and rectangular decoder
come from the actual accepted call and original allocation. Native framing
and the shared hash Bad remain explicit failure branches; neither is assumed
as an initialized certificate. This is not application knowledge extraction. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program)
open ConstructedGoldClassicalExtractionObligations (nativeContext initialized_native)
open ConstructedGoldClassicalExtractionOrigin (context origin)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldExtractionObligations (WrongValue query)
open NativeRootMessage (Digest)
open NativeFields (Goldilocks)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

abbrev View {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (prepared : NativeGoldPcsWorkers.Prepared) :=
  SingleOpeningRectangularAcceptance.View dummy (context ctx prior reached work) world prepared (run (program ctx memory) world).run.2
    (origin ctx prior reached work)

theorem initialized_models {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    (context ctx prior reached work).query.models = work.claim.query := by
  have reachedAt := initialized_native ctx memory world prior reached work progress computed
  have actual := NativeGoldKeySwitchExtraction.program_origin (nativeContext ctx prior reached) ctx.monomial.accumulator.radix.ntt.single
    reached.completed.batches.memory world work (.done progress) reachedAt
  exact (NativeGoldKeySwitchExtraction.prepare_spec _ _ _ _ actual.terminal).2.2.2.1

theorem initialized_root {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ctx.proof.coefficients.val[reached.product.front.bound.digits.val]? = some (context ctx prior reached work).root := by
  have actual := NativeGoldKeySwitchExtraction.program_origin (nativeContext ctx prior reached) ctx.monomial.accumulator.radix.ntt.single
    reached.completed.batches.memory world work (.done progress) (initialized_native ctx memory world prior reached work progress computed)
  exact (NativeGoldKeySwitchExtraction.prepare_spec _ _ _ _ actual.terminal).2.2.2.2.2

def candidate {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} (view : View dummy ctx memory world prior reached work prepared) (radius : ℕ) :
    MatrixFold.Cube work.claim.query.length → Fin ((nativeContext ctx prior reached).input.parameters 0).width.val → Goldilocks :=
  QueryReindex.source (congrArg List.length (initialized_models ctx memory world prior reached work progress computed)).symm
    (NativeGoldSingleSourceMeaning.View.cube view radius)

theorem candidate_unique {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} (left right : View dummy ctx memory world prior reached work prepared) (radius : ℕ) :
    candidate dummy ctx memory world prior reached work progress computed left radius =
      candidate dummy ctx memory world prior reached work progress computed right radius := by
  unfold candidate
  rw [NativeGoldSingleSourceMeaning.View.cube_unique left right radius]

theorem candidate_fold {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} (view : View dummy ctx memory world prior reached work prepared) (radius : ℕ) :
    (query (nativeContext ctx prior reached) work).fold (candidate dummy ctx memory world prior reached work progress computed view radius) =
      matrixEvaluation (SingleOpeningRectangularData.left (context ctx prior reached work) world prepared view.prepared)
        (SingleOpeningRectangularData.right (context ctx prior reached work) world prepared view.prepared) (view.table radius) := by
  exact (NativeGoldSingleSourceMeaning.fold_models _ _ _ (initialized_models ctx memory world prior reached work progress computed).symm _).trans
    (NativeGoldSingleSourceMeaning.View.fold_cube view radius)

theorem wrong_value_iff {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} (view : View dummy ctx memory world prior reached work prepared) (radius : ℕ) :
    WrongValue (nativeContext ctx prior reached) work (candidate dummy ctx memory world prior reached work progress computed view radius) ↔
      SingleOpeningRectangularData.claimed (context ctx prior reached work) ≠
        matrixEvaluation (SingleOpeningRectangularData.left (context ctx prior reached work) world prepared view.prepared)
          (SingleOpeningRectangularData.right (context ctx prior reached work) world prepared view.prepared) (view.table radius) := by
  unfold WrongValue
  rw [candidate_fold]
  let answer := matrixEvaluation (SingleOpeningRectangularData.left (context ctx prior reached work) world prepared view.prepared)
    (SingleOpeningRectangularData.right (context ctx prior reached work) world prepared view.prepared) (view.table radius)
  change ((context ctx prior reached work).claimed.val.map NativeFieldRepresentation.goldValue ≠ List.ofFn answer) ↔
    SingleOpeningRectangularData.claimed (context ctx prior reached work) ≠ answer
  rw [←NativeGoldSingleSourceMeaning.claimed_words (context ctx prior reached work) world prepared view.prepared]
  exact List.ofFn_injective.ne_iff

theorem selected_log {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) {prepared : NativeGoldPcsWorkers.Prepared}
    (view : View dummy ctx memory world prior reached work prepared) :
    SourceHistoryOwnerLog.selected (run (program ctx memory) world).run.2 view.context work.terminal.source.root = view.log :=
  NativeGoldSingleSourceMeaning.View.selected_log view

theorem initialized {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ∃ (prepared : NativeGoldPcsWorkers.Prepared) (completion : NativeGoldPcsAcceptance.Completion Memory prepared.jobs.length),
      (run (NativeGoldPcsProgram.program (context ctx prior reached work) ctx.monomial.accumulator.radix.ntt.single
        (nativeContext ctx prior reached).workerFuel reached.completed.batches.memory) world).run.1 = .completed prepared completion ∧
      completion.status = .accepted progress.parent ∧ completion.pool.memory = progress.memory ∧
      (¬SingleOpeningAvailability.Framed (context ctx prior reached work) ∨
        NativeRootFamilyLifetime.Bad dummy (run (program ctx memory) world).run.2 ∨ Nonempty (View dummy ctx memory world prior reached work prepared)) := by
  classical
  obtain ⟨prepared,completion,executed,accepted,afterMemory,observed,_⟩ :=
    ConstructedGoldClassicalExtractionOrigin.initialized ctx memory world prior reached work progress computed
  refine ⟨prepared,completion,executed,accepted,afterMemory,?_⟩
  by_cases framed : SingleOpeningAvailability.Framed (context ctx prior reached work)
  · right
    rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy (context ctx prior reached work) world prepared
        (origin ctx prior reached work) (run (program ctx memory) world).run.2 ctx.monomial.accumulator.radix.ntt.single
        (nativeContext ctx prior reached).workerFuel reached.completed.batches.memory
        ⟨framed,completion,progress.parent,executed,accepted,observed⟩ ((OracleProgram.run_replay (program ctx memory)).truthful world) with view | bad
    · exact Or.inr view
    · exact Or.inl bad
  · exact Or.inl framed

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource
