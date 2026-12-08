module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorCyclicMismatch
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorCyclicOpenings
open NativeGoldAccumulatorProgram
open NativeGoldAccumulatorArithmeticMiss (Flat)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldAccumulatorEndpointValues (lanes)
open NativeGoldTailSource (fold)
open NativeGoldNttRelationOpenings (Progress Receipt)
open OracleProgram (run)
noncomputable section

/-- For one native accumulator batch, all returned vectors agree with the
folds of the raw query family, or its receipt exhibits a public opening error. -/
theorem family_cases {M : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : Prepared) (progress : Progress M)
    (verified : (run (program ctx choose memory) world).run.1 = .verification work (.done progress))
    (width : work.queries.bound.first.parameters.width.val = 4) (j : Fin 7) (family : List (List Pair))
    (raw : work.queries.raw[j.val]? = some family) (bundle : ClassicalGoldRoleBundle.Bundle)
    (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation) (source : Flat)
    (identity : ∀ src, ctx.sources.val[j.val]? = some src →
      src.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients ∧ source =
        ConstructedGoldPbsBlindSplit.table bundle dummy history (ConstructedGoldPbsBlindSplit.contextDigest bundle world,src.root) 4) :
    ∃ r ∈ progress.receipts, r.call.index = j.val ∧ ctx.proof.values.val[j.val]? = some r.call.value ∧
      ((r.call.value.val.map (fun row => lanes 4 row.val)) = family.map (fun q => fold 4 q source 0) ∨
       let runtime := r.call.context ctx.tables ctx.fieldFuel r.before
       ∃ prep, ConstructedGoldNativeOpening.PublicWrong bundle .coefficients runtime dummy world r.work prep history) := by
  classical
  have facts := initialized ctx choose memory world work progress verified
  have bound : j.val < progress.receipts.length := by
    rw [NativeGoldAccumulatorProgram.initialized_count ctx choose memory world work progress verified]
    exact j.isLt
  let r := progress.receipts[j.val]
  have length := congrArg List.length facts.calls
  simp only [List.length_map] at length
  have atCall := congrArg (fun xs : List NativeGoldNttRelationOpenings.Call => xs[j.val]?) facts.calls
  have inCalls : j.val < (calls ctx work.queries).length := by omega
  let items := ((ctx.sources.val.zip work.queries.packed.val).zip ctx.proof.values.val).zip ctx.proof.openings.val
  have fit : j.val < items.length := by simpa only [calls,List.length_map,List.length_zipIdx] using inCalls
  have sizes := fit
  simp only [items,List.length_zip,lt_min_iff] at sizes
  have zippedAt := List.getElem?_eq_getElem (l := items.zipIdx 0) (by simpa only [List.length_zipIdx] using fit)
  change (progress.receipts.map NativeGoldNttRelationOpenings.Receipt.call)[j.val]? =
    ((items.zipIdx 0).map _)[j.val]? at atCall
  simp only [List.getElem?_map,List.getElem?_eq_getElem bound,zippedAt,Option.map_some] at atCall
  have selected := Option.some.inj atCall
  simp only [List.getElem_zipIdx,items,List.getElem_zip,Nat.zero_add] at selected
  have valueAt : ctx.proof.values.val[j.val]? = some r.call.value := by
    rw [congrArg NativeGoldNttRelationOpenings.Call.value selected]
    exact List.getElem?_eq_getElem sizes.1.2
  have sourceAt : ctx.sources.val[j.val]? = some r.call.source := by
    rw [congrArg NativeGoldNttRelationOpenings.Call.source selected]
    exact List.getElem?_eq_getElem sizes.1.1.1
  have familyAt := congrArg NativeGoldNttRelationOpenings.Call.query selected
  change r.call.query = work.queries.packed.val[j.val] at familyAt
  refine ⟨r,List.getElem_mem bound,congrArg NativeGoldNttRelationOpenings.Call.index selected,valueAt,?_⟩
  let runtime := r.call.context ctx.tables ctx.fieldFuel r.before
  obtain ⟨role,table⟩ := identity _ sourceAt
  have same : ConstructedGoldNativeOpening.context bundle .coefficients runtime = runtime := by
    change {runtime with parameters := _} = runtime
    have h : runtime.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients := role
    rw [←h]
  have checked := (facts.receipts r (List.getElem_mem bound)).1
  have prep := (NativeGoldBatchPcsProgram.completed_origin runtime choose ctx.workerFuel r.memory world r.work r.completion checked).prepared
  have orig := NativeGoldBatchPcsProgram.prepared_binding runtime world r.work prep
  have count := (NativeGoldBatchPcsProgram.prepared_counts runtime world r.work prep).2.2.2
  rw [orig.2.2.1,orig.2.2.2] at count
  change r.call.value.val.length = r.call.query.val.length at count
  rw [←same] at prep
  by_cases bad : ConstructedGoldNativeOpening.PublicWrong bundle .coefficients runtime dummy world r.work prep history
  · exact Or.inr ⟨prep,bad⟩
  left
  have related := NativeGoldAccumulatorQueries.packed_spec _ _ facts.origin.packed
  obtain ⟨rb,rEq⟩ := List.getElem?_eq_some_iff.mp raw
  have matchQ := (List.forall₂_iff_get.mp related).2 j.val rb sizes.1.1.2
  simp only [List.get_eq_getElem,rEq,←familyAt] at matchQ
  have total : work.queries.packed.val.length = 7 := by
    have sz := congrArg List.length facts.queryCounts
    simpa only [List.length_map,List.length_cons,List.length_nil] using sz
  have widths := proofCounts_widths ctx work.queries total facts.origin.counts
  apply List.ext_getElem
  · simp only [List.length_map,count,matchQ.length_eq]
  · intro k leftBound rightBound
    simp only [List.length_map] at leftBound rightBound
    have kb : k < r.call.query.val.length := count ▸ leftBound
    have matchAt := (List.forall₂_iff_get.mp matchQ).2 k rightBound kb
    simp only [List.get_eq_getElem] at matchAt
    have actual := NativeGoldAccumulatorArithmeticMiss.main_claim bundle runtime dummy world r.work history prep bad
      r.call.query.val[k] r.call.value.val[k] (List.getElem?_eq_getElem kb) (List.getElem?_eq_getElem leftBound)
      ((widths _ (List.mem_of_getElem? valueAt) _ (List.getElem_mem leftBound)).trans width)
    change _ = List.ofFn (fold 4 _ (ConstructedGoldPbsBlindSplit.table bundle dummy history
      (ConstructedGoldPbsBlindSplit.contextDigest bundle world,r.call.source.root) 4) 0) at actual
    rw [←table,matchAt] at actual
    simpa only [List.getElem_map] using NativeGoldAccumulatorEndpointValues.lanes_of_map (width := 4) _ _ actual

/-- The cyclic equation of an accepted run is tested on the committed input
and output tables, unless one of those two actual receipts is false. -/
theorem accepted_cases {M : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : Prepared) (progress : Progress M)
    (verified : (run (program ctx choose memory) world).run.1 = .verification work (.done progress))
    (width : work.queries.bound.first.parameters.width.val = 4) (arity : work.queries.bound.first.parameters.numVariables.val = 19)
    (n : ctx.shape.polynomialSize.val = 1024) (padded : ctx.shape.paddedRounds.val = 1024) (rounds : ctx.shape.rounds.val ≤ 1024)
    (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation)
    (input output : Flat) (source : ∀ (side : Bool) src, ctx.sources.val[if side then 3 else 0]? = some src →
      src.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients ∧
        (if side then output else input) = ConstructedGoldPbsBlindSplit.table bundle dummy history
          (ConstructedGoldPbsBlindSplit.contextDigest bundle world,src.root) 4) :
    (∃ r ∈ progress.receipts, (r.call.index = 0 ∨ r.call.index = 3) ∧
      let runtime := r.call.context ctx.tables ctx.fieldFuel r.before
      ∃ prepared, ConstructedGoldNativeOpening.PublicWrong bundle .coefficients runtime dummy world r.work prepared history) ∨
    fold 4 work.queries.compression.pairs (NativeGoldAccumulatorShiftFold.residual input output ctx.initial ctx.final
      (ctx.shape.paddedRounds.val-1) (ctx.shape.rounds.val-1)) 0 = 0 := by
  have facts := initialized ctx choose memory world work progress verified
  have families := facts.origin.families
  unfold NativeGoldAccumulatorQueries.families at families
  obtain ⟨first,_,next⟩ := Option.bind_eq_some_iff.mp families
  obtain ⟨branches,built,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨lastRow,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨left,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨right,_,rawEq⟩ := Option.map_eq_some_iff.mp next
  obtain ⟨ri,memberI,indexI,atI,accurateI | error⟩ := family_cases ctx choose memory world work progress verified width 0
    (work.queries.compression.pairs::first::branches) (by rw [←rawEq]; rfl) bundle dummy history input (source false)
  · obtain ⟨ro,memberO,indexO,atO,accurateO | error⟩ := family_cases ctx choose memory world work progress verified width 3
      [work.queries.compression.pairs,lastRow] (by rw [←rawEq]; rfl) bundle dummy history output (source true)
    · right
      have outputAt := congrArg (fun xs : List (Fin 4 → NativeFields.Goldilocks) => xs[0]?) accurateO
      simp only [List.getElem?_map,List.map_cons,List.getElem?_cons_zero] at outputAt
      obtain ⟨answer,atRow,answerEq⟩ := Option.map_eq_some_iff.mp outputAt
      let base := work.queries.compression.pairs
      have len : base.length = 19 := by
        simpa only [base,NativeGoldNttRelationSampling.Compression.pairs,List.length_map] using facts.draws.trans arity
      let front := base.take 8
      let tail := base.drop 8
      let middle := tail.take 10
      have size : front.length = 8 := by simp [front,len]
      have tailLen : tail.length = 11 := by simp [tail,len]
      have rows : middle.length = 10 := by simp [middle,tailLen]
      obtain ⟨last,single⟩ := List.length_eq_one_iff.mp (show (tail.drop 10).length = 1 by simp [tailLen])
      have layout : base = front ++ middle ++ [last] := by
        rw [←single,List.append_assoc,List.take_append_drop,List.take_append_drop]
      apply NativeGoldAccumulatorShiftFold.accepted_zero ctx choose memory world work progress verified width n padded rounds
        front middle last layout size rows input output ri.call.value ro.call.value answer atI atO atRow branches built _ answerEq
      simpa only [←List.map_drop,List.map_cons,List.drop_succ_cons,List.drop_zero] using congrArg (List.drop 2) accurateI
    · exact Or.inl ⟨ro,memberO,Or.inr indexO,error⟩
  · exact Or.inl ⟨ri,memberI,Or.inl indexI,error⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorCyclicOpenings
