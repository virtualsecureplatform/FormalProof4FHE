module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputKernel
public import FormalProof4FHE.HasteBoots.ProgramSourceReadCut
@[expose] public section

/-! Exposure of a wrong known-input table of an accepted key-switch
known-input stage. If the candidate table decoded from the owner log selected
by the full program history differs from the public table while the two folds
along the sampled compression pairs agree, then some compression request has
a kernel witness at the first positive read of its stream, unless the program
hits the receipt coverage or collision event. The source key of the binding
frame is a direct mention of every compression request input, so the owner
log selected by the full history is the one selected before the first read.

Claimed: `witness_of_agreement` for any request width and cube decoder, and
`input_event` for width 4 and a flat reader (read at side `false`), with the
table differing at a flat position below `2^arity*4` and the flat fold of the
reader table equal to the evaluated public fold.
Not claimed: any probability bound (see
`NativeGoldKeySwitchInputKernel.conditional`), or that the PCS opening binds
the claimed value to the candidate table. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputExposure
open NativeGoldKeySwitchInputKernel (Witness Hazard four decoder)
open NativeGoldKeySwitchInput (Context Work)
open NativeGoldKeySwitchInputCandidate (Decoder difference source)
open NativeGoldNttCompressionKernel (Reader)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldTailSource (fold)
open NativeUsizeMessage (Usize)
open NativeRootMessage (Digest)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (Program run runPrefix)
noncomputable section

/-- A decoded source table that differs from the public table and agrees with
it at the accepted known-input query has a kernel witness at the first read
of an erasing compression request. -/
theorem witness_of_agreement {A Memory : Type} (dummy : Digest) (outer : Program A) (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2.Sublist (run outer world).run.2)
    (framed : Framed ctx.parent) (size : ctx.table.values.length ≤ 2048)
    (width : Usize) (sameWidth : width = (ctx.input.parameters 3).width) (positive : width.val ≠ 0)
    {arity : ℕ} (decoder : Decoder arity width.val)
    (query : PackedSumcheckSubclaim.Query Goldilocks width.val arity)
    (sampled : query.toList = work.sampled.pairs.map (NativeGoldPackedMeaning.pairValue width.val))
    (different : difference decoder work.bound.context ctx.input.proof.input (run outer world).run.2 ctx.table.values ≠ 0)
    (agrees : query.fold (source decoder work.bound.context ctx.input.proof.input (run outer world).run.2) =
      query.fold (fun cell => NativeGoldPackedMeaning.value ⟨arity,width.val,ctx.table.values⟩
        (FlatMatrixFold.index arity cell).val))
    (safe : ¬ProgramReceiptCoverage.Bad outer world) (collisionSafe : ¬ProgramReceiptCollision.Bad outer world) :
    ∃ position, Nonempty (Witness outer Memory width decoder position world) := by
  subst width
  let candidate := source decoder work.bound.context ctx.input.proof.input (run outer world).run.2
  let reference : MatrixFold.Cube arity → Fin (ctx.input.parameters 3).width.val → Goldilocks :=
    fun cell => NativeGoldPackedMeaning.value ⟨arity,(ctx.input.parameters 3).width.val,ctx.table.values⟩
      (FlatMatrixFold.index arity cell).val
  have unequal : candidate ≠ reference := by
    intro same
    apply different
    change (fun cell => candidate cell - reference cell) = 0
    rw [same]
    funext cell
    exact sub_self _
  obtain ⟨round,entry,_,found,_,checked,prior,remaining,table,priorEntries,requested,_,folded,nonzero,killed,⟨first⟩⟩ :=
    NativeGoldKeySwitchInput.compression_agreement_first_read outer ctx single memory world
      work progress computed observed positive query sampled reference candidate unequal agrees
  have origin := NativeGoldKeySwitchInput.program_origin ctx single memory world work (.done progress) computed
  have trace := NativeGoldKeySwitchSampling.compress_trace (ctx.input.parameters 3).width ctx.fieldFuel
    (ctx.input.parameters 3).numVariables.val ⟨work.bound.parent,[]⟩ world
  have count := (trace.completed work.sampled origin.2.1).1
  change work.sampled.entries.length = 0 + (ctx.input.parameters 3).numVariables.val at count
  have inside := (List.getElem?_eq_some_iff.mp found).1
  let index : Fin (ctx.input.parameters 3).numVariables.val := ⟨round.val,by omega⟩
  have direct := NativeGoldKeySwitchInputFrames.compression_source_direct ctx single memory world work progress computed
    framed size index entry found
  have frozen : SourceHistoryOwnerLog.selected (run outer world).run.2 work.bound.context ctx.input.proof.input =
      SourceHistoryOwnerLog.selected (runPrefix first.position outer world).run.2 work.bound.context
        ctx.input.proof.input :=
    ProgramSourceReadCut.resolved dummy first (work.bound.context,ctx.input.proof.input) (List.mem_append_left _ direct)
  have sameDifference : difference decoder work.bound.context ctx.input.proof.input
      (runPrefix first.position outer world).run.2 ctx.table.values =
      difference decoder work.bound.context ctx.input.proof.input (run outer world).run.2 ctx.table.values := by
    unfold difference source
    rw [frozen]
  rcases entry with ⟨⟨originalRequest,state,after⟩,pair⟩
  change originalRequest = NativeGoldKeySwitchSampling.request (ctx.input.parameters 3).width prior.parent at requested
  subst originalRequest
  have incoming : ((work.sampled.pairs.take index.val).map
      (NativeGoldPackedMeaning.pairValue (ctx.input.parameters 3).width.val)).foldl
      PackedSumcheckSubclaim.Query.partialFoldStep
        ⟨arity,difference decoder work.bound.context ctx.input.proof.input (run outer world).run.2 ctx.table.values⟩ =
      ⟨remaining+1,table⟩ := by
    unfold difference
    simpa only [NativeGoldNttRelationSampling.Compression.pairs,priorEntries,List.map_take,index,candidate,reference]
      using folded
  exact ⟨first.position,⟨{
    ctx := ctx
    single := single
    memory := memory
    work := work
    progress := progress
    computed := computed
    observed := observed
    framed := framed
    size := size
    ordinal := index
    parent := prior.parent
    state := state
    after := after
    pair := pair
    entryAt := found
    checked := checked
    remaining := remaining
    table := table
    incoming := by rw [sameDifference]; exact incoming
    nonzero := nonzero
    killed := killed
    first := first
    atPosition := rfl
    safe := safe
    collisionSafe := collisionSafe }⟩⟩

/-- A flat table whose width-4 fold equals the evaluated fold of a public
table folds like the flat reading of the public words. -/
theorem reference_fold (table : NativeGoldPackedFold.Table) (pairs : List Pair) (value : List GoldWord)
    (flat : ℕ → Fin 4 → Goldilocks) (computed : NativeGoldPackedFold.evaluate table pairs = some value)
    (agree : value.map goldValue = List.ofFn (fold 4 pairs flat 0)) :
    fold 4 pairs flat 0 =
      fold 4 pairs (fun cell lane => goldValue (table.values[cell*4+lane.val]?.getD 0)) 0 := by
  obtain ⟨numVars,width,values⟩ := table
  have evaluated := NativeGoldTailSource.evaluation _ pairs value computed
  have widthEq : width = 4 := by
    have lengths := congrArg List.length (evaluated.symm.trans agree)
    simpa only [List.length_ofFn] using lengths
  subst widthEq
  exact List.ofFn_injective (agree.symm.trans evaluated)

/-- Equal flat folds are equal folds of the ordered query on the cube. -/
theorem cube_query (pairs : List Pair) (arity : ℕ) (count : pairs.length = arity) (left right : ℕ → Fin 4 → Goldilocks)
    (same : fold 4 pairs left 0 = fold 4 pairs right 0) :
    ∃ query : PackedSumcheckSubclaim.Query Goldilocks 4 arity,
      query.toList = pairs.map (NativeGoldPackedMeaning.pairValue 4) ∧
      query.fold (fun cell => left (FlatMatrixFold.index arity cell).val) =
        query.fold (fun cell => right (FlatMatrixFold.index arity cell).val) := by
  subst count
  exact ⟨NativeGoldPackedFoldQuery.query 4 pairs,NativeGoldPackedFoldQuery.query_list 4 pairs,by
    rw [NativeGoldTailSource.query_fold,NativeGoldTailSource.query_fold,same]⟩

/-- A wrong known-input table of an accepted width-4 stage whose flat fold
agrees with the evaluated public fold is a kernel hazard at the first read of
one of its compression streams, outside the receipt events. -/
theorem input_event {A Memory : Type} (dummy : Digest) (outer : Program A) (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2.Sublist (run outer world).run.2)
    (framed : Framed ctx.parent) (size : ctx.table.values.length ≤ 2048)
    (width : (ctx.input.parameters 3).width.val = 4)
    (read : Reader) (arity : ℕ) (rounds : (ctx.input.parameters 3).numVariables.val = arity)
    (wrong : ∃ position, ∃ _ : position < 2^arity*4,
      read false (work.bound.context,ctx.input.proof.input)
          (SourceHistoryOwnerLog.selected (run outer world).run.2 work.bound.context ctx.input.proof.input) 4
          (position/4) ⟨position%4,Nat.mod_lt _ (by decide)⟩ ≠
        goldValue (ctx.table.values.getD position 0))
    (agree : ∃ value, NativeGoldPackedFold.evaluate ctx.table work.sampled.pairs = some value ∧
      value.map goldValue = List.ofFn (fold 4 work.sampled.pairs
        (read false (work.bound.context,ctx.input.proof.input)
          (SourceHistoryOwnerLog.selected (run outer world).run.2 work.bound.context ctx.input.proof.input) 4) 0)) :
    (∃ position, Hazard outer Memory read arity position world) ∨
      ProgramReceiptCoverage.Bad outer world ∨ ProgramReceiptCollision.Bad outer world := by
  by_cases coverage : ProgramReceiptCoverage.Bad outer world
  · exact Or.inr (Or.inl coverage)
  by_cases collision : ProgramReceiptCollision.Bad outer world
  · exact Or.inr (Or.inr collision)
  left
  have facts := NativeGoldKeySwitchInput.initialized ctx single memory world work progress computed
  have count : work.sampled.pairs.length = arity := by
    rw [NativeGoldNttRelationSampling.Compression.pairs,List.length_map,facts.2.1,rounds]
  obtain ⟨value,evaluated,agreed⟩ := agree
  have folded := reference_fold ctx.table work.sampled.pairs value _ evaluated agreed
  obtain ⟨query,sampled,agrees⟩ := cube_query work.sampled.pairs arity count _ _ folded
  have sameWidth : four = (ctx.input.parameters 3).width := Fin.ext width.symm
  have different : difference (decoder read arity) work.bound.context ctx.input.proof.input (run outer world).run.2
      ctx.table.values ≠ 0 := by
    intro zero
    obtain ⟨position,inside,differs⟩ := wrong
    apply differs
    have cellBound : position/4 < 2^arity := Nat.div_lt_of_lt_mul (by omega)
    have vanishes := congrFun (congrFun zero ((FlatMatrixFold.index arity).symm ⟨position/4,cellBound⟩))
      ⟨position%4,Nat.mod_lt _ (by decide)⟩
    change read false (work.bound.context,ctx.input.proof.input)
        (SourceHistoryOwnerLog.selected (run outer world).run.2 work.bound.context ctx.input.proof.input) 4
        (FlatMatrixFold.index arity ((FlatMatrixFold.index arity).symm ⟨position/4,cellBound⟩)).val
        ⟨position%4,Nat.mod_lt _ (by decide)⟩ -
      goldValue (ctx.table.values[(FlatMatrixFold.index arity
        ((FlatMatrixFold.index arity).symm ⟨position/4,cellBound⟩)).val*4+position%4]?.getD 0) = 0 at vanishes
    rw [Equiv.apply_symm_apply,Nat.div_add_mod' position 4] at vanishes
    rw [List.getD_eq_getElem?_getD]
    exact sub_eq_zero.mp vanishes
  exact witness_of_agreement dummy outer ctx single memory world work progress computed observed framed size four
    sameWidth (by decide) (decoder read arity) query sampled different agrees coverage collision

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputExposure
