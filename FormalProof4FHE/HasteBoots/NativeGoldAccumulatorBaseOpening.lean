module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorBaseOpening
open NativeGoldAccumulatorProgram (Context Prepared program calls initialized)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldNttRelationOpenings (Progress Receipt)
open OracleProgram (run)
noncomputable section

private theorem first_query (shape : NativeGoldAccumulatorWire.Shape) (width : NativeUsizeMessage.Usize)
    (base : List Pair) (raw : List (List (List Pair)))
    (computed : NativeGoldAccumulatorQueries.families shape width base = some raw) :
    ∀ family ∈ raw, family.head? = some base := by
  unfold NativeGoldAccumulatorQueries.families at computed
  obtain ⟨first,_,next⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨shifted,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨last,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨left,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨right,_,same⟩ := Option.map_eq_some_iff.mp next
  subst raw
  simp

/-- Each of the seven completed batches has the original compression query
at index zero, and its values and source come from the matching proof slot. -/
theorem receipt {M : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : Prepared) (progress : Progress M)
    (verified : (run (program ctx choose memory) world).run.1 = .verification work (.done progress))
    (j : Fin 7) :
    ∃ r ∈ progress.receipts, r.call.index = j.val ∧ ctx.sources.val[j.val]? = some r.call.source ∧
      ctx.proof.values.val[j.val]? = some r.call.value ∧
      ∃ query, r.call.query.val[0]? = some query ∧ query.models = work.queries.compression.pairs := by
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
  refine ⟨r,List.getElem_mem bound,congrArg NativeGoldNttRelationOpenings.Call.index selected,?_,?_,?_⟩
  · rw [congrArg NativeGoldNttRelationOpenings.Call.source selected]
    exact List.getElem?_eq_getElem sizes.1.1.1
  · rw [congrArg NativeGoldNttRelationOpenings.Call.value selected]
    exact List.getElem?_eq_getElem sizes.1.2
  · rw [congrArg NativeGoldNttRelationOpenings.Call.query selected]
    have aligned := NativeGoldAccumulatorQueries.packed_spec _ _ facts.origin.packed
    have familyBound : j.val < work.queries.packed.val.length := by
      exact sizes.1.1.2
    have rawBound : j.val < work.queries.raw.length := by rw [aligned.length_eq]; exact familyBound
    have related := (List.forall₂_iff_get.mp aligned).2 j.val rawBound familyBound
    have head := first_query _ _ _ _ facts.origin.families _ (List.getElem_mem rawBound)
    cases h : work.queries.raw[j.val] with
    | nil => rw [h] at head; cases head
    | cons x xs =>
      rw [h] at head
      have hx := Option.some.inj head
      rw [List.get_eq_getElem,h,List.forall₂_cons_left_iff] at related
      obtain ⟨q,qs,models,_,eq⟩ := related
      refine ⟨q,?_,models.trans hx⟩
      simp only [List.get_eq_getElem] at eq
      rw [eq]
      rfl

end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorBaseOpening
