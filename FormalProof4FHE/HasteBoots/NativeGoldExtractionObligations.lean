module
public import FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning
@[expose] public section

/-! Accepted native extraction gives an honest terminal equation or a wrong
private opening value, for each candidate source. The public factors are
actual computed folds. No source truth or authentication certificate is input. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations
open NativeGoldKeySwitchExtraction (Context Work)
open NativeGoldExtractionTerminalMeaning (words words_eq)
open NativeGoldPackedFold (Table)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldPackedMeaning (pairValue value)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def query (ctx : Context) (work : Work) := NativeGoldPackedFoldQuery.query (ctx.input.parameters 0).width.val work.claim.query
def source (ctx : Context) (work : Work) (row : List GoldWord) :
    MatrixFold.Cube work.claim.query.length → Fin (ctx.input.parameters 0).width.val → Goldilocks :=
  fun position => value ⟨work.claim.query.length,(ctx.input.parameters 0).width.val,row⟩ (FlatMatrixFold.index work.claim.query.length position).val
def TerminalEquation (ctx : Context) (work : Work)
    (candidate : MatrixFold.Cube work.claim.query.length → Fin (ctx.input.parameters 0).width.val → Goldilocks) : Prop :=
  ∃ (equalitySize : work.claim.equality.length = (ctx.input.parameters 0).width.val)
    (expectedSize : work.claim.expected.length = (ctx.input.parameters 0).width.val),
    ∀ lane, ((query ctx work).fold candidate lane * (query ctx work).fold (source ctx work work.tables.1.values) lane -
      (query ctx work).fold (source ctx work work.tables.2.values) lane) * words _ work.claim.equality equalitySize lane =
      words _ work.claim.expected expectedSize lane
def WrongValue (ctx : Context) (work : Work)
    (candidate : MatrixFold.Cube work.claim.query.length → Fin (ctx.input.parameters 0).width.val → Goldilocks) : Prop :=
  ctx.input.proof.extraction.value.val.map goldValue ≠ List.ofFn ((query ctx work).fold candidate)
def Nonvanishing (ctx : Context) (work : Work)
    (candidate : MatrixFold.Cube work.claim.query.length → Fin (ctx.input.parameters 0).width.val → Goldilocks) : Prop :=
  ∃ position lane, candidate position lane * source ctx work work.tables.1.values position lane - source ctx work work.tables.2.values position lane ≠ 0

theorem folded (table : Table) (width : ℕ) (widthAt : table.width = width) (pairs : List Pair) (result : List GoldWord)
    (computed : NativeGoldPackedFold.evaluate table pairs = some result) :
    result.map goldValue = List.ofFn ((NativeGoldPackedFoldQuery.query width pairs).fold
      (fun position => value ⟨pairs.length,width,table.values⟩ (FlatMatrixFold.index pairs.length position).val)) := by
  cases table with
  | mk vars actualWidth row =>
      dsimp only at widthAt
      subst actualWidth
      exact NativeGoldPackedFoldQuery.evaluation _ _ _ computed
theorem public_values {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 = .verification work (.done progress)) :
    work.terminal.mask.val.map goldValue = List.ofFn ((query ctx work).fold (source ctx work work.tables.1.values)) ∧
      work.terminal.target.val.map goldValue = List.ofFn ((query ctx work).fold (source ctx work work.tables.2.values)) := by
  have origin := NativeGoldKeySwitchExtraction.program_origin ctx single memory world work (.done progress) computed
  have prepared := NativeGoldKeySwitchExtraction.prepare_spec _ _ _ _ origin.terminal
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,maskAt,targetAt⟩ := NativeGoldKeySwitchWrites.extraction_origin ctx.input work.tables origin.tables
  have mask := NativeGoldKeySwitchTables.checked_spec _ _ _ _ maskAt
  have target := NativeGoldKeySwitchTables.checked_spec _ _ _ _ targetAt
  exact ⟨folded _ _ mask.2.1 _ _ prepared.1,folded _ _ target.2.1 _ _ prepared.2.1⟩
theorem initialized {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 = .verification work (.done progress)) :
    ∀ candidate, TerminalEquation ctx work candidate ∨ WrongValue ctx work candidate := by
  classical
  have publicValues := public_values ctx single memory world work progress computed
  obtain ⟨firstSize,maskSize,targetSize,equalitySize,expectedSize,checked⟩ :=
    NativeGoldExtractionTerminalMeaning.initialized ctx single memory world work progress computed
  have mask := words_eq _ _ maskSize _ publicValues.1
  have target := words_eq _ _ targetSize _ publicValues.2
  intro candidate
  by_cases received : ctx.input.proof.extraction.value.val.map goldValue = List.ofFn ((query ctx work).fold candidate)
  · have first := words_eq _ _ firstSize _ received
    refine Or.inl ⟨equalitySize,expectedSize,?_⟩
    intro lane
    have result := checked lane
    rw [first,mask,target] at result
    exact result
  · exact Or.inr received
theorem initialized_events {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 = .verification work (.done progress)) :
    ∀ candidate, Nonvanishing ctx work candidate →
      (Nonvanishing ctx work candidate ∧ TerminalEquation ctx work candidate) ∨ WrongValue ctx work candidate := by
  intro candidate nonvanishing
  rcases initialized ctx single memory world work progress computed candidate with truthful | wrong
  · exact Or.inl ⟨nonvanishing,truthful⟩
  · exact Or.inr wrong

end
end FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations
