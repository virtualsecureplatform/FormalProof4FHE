module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorBaseOpening
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorHalfOpening
open NativeGoldAccumulatorProgram
open NativeGoldCoefficientsQuery (Pair)
open OracleProgram (run)
noncomputable section

/-- The difference-source opening contains both native half queries after its base query. -/
theorem family (ctx : Context) (work : Prepared) {M : Type} (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (progress : NativeGoldNttRelationOpenings.Progress M)
    (verified : (run (program ctx choose memory) world).run.1 = .verification work (.done progress))
    (half : Bool) :
    ∃ raw wire queries, NativeGoldAccumulatorQueries.halfQuery work.queries.bound.first.parameters.width
      work.queries.compression.pairs half = some raw ∧
      work.queries.packed.val[2]? = some queries ∧ queries.val[if half then 2 else 1]? = some wire ∧
      wire.models = raw := by
  have orig := program_origin ctx choose memory world work _ verified
  have shape := orig.families
  unfold NativeGoldAccumulatorQueries.families at shape
  obtain ⟨first,_,next⟩ := Option.bind_eq_some_iff.mp shape
  obtain ⟨shift,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨last,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨left,lh,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨right,rh,rawEq⟩ := Option.map_eq_some_iff.mp next
  have aligned := NativeGoldAccumulatorQueries.packed_spec _ _ orig.packed
  rw [←rawEq] at aligned
  rw [List.forall₂_cons_left_iff] at aligned
  obtain ⟨_,_,_,aligned,rfl'⟩ := aligned
  rw [List.forall₂_cons_left_iff] at aligned
  obtain ⟨_,_,_,aligned,rest⟩ := aligned
  rw [List.forall₂_cons_left_iff] at aligned
  obtain ⟨queries,_,related,_,tailEq⟩ := aligned
  have atFamily : work.queries.packed.val[2]? = some queries := by rw [rfl',rest,tailEq]; rfl
  rw [List.forall₂_cons_left_iff] at related
  obtain ⟨_,_,_,related,e0⟩ := related
  rw [List.forall₂_cons_left_iff] at related
  obtain ⟨l,_,matchesL,related,e1⟩ := related
  rw [List.forall₂_cons_left_iff] at related
  obtain ⟨r,_,matchesR,_,e2⟩ := related
  cases half
  · exact ⟨left,l,queries,lh,atFamily,by rw [e0,e1]; rfl,matchesL⟩
  · exact ⟨right,r,queries,rh,atFamily,by rw [e0,e1,e2]; rfl,matchesR⟩

/-- The half query and the proof values belong to the same completed receipt at slot two. -/
theorem receipt {M : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : Prepared) (progress : NativeGoldNttRelationOpenings.Progress M)
    (verified : (run (program ctx choose memory) world).run.1 = .verification work (.done progress))
    (half : Bool) :
    ∃ r ∈ progress.receipts, r.call.index = 2 ∧ ctx.sources.val[2]? = some r.call.source ∧
      ctx.proof.values.val[2]? = some r.call.value ∧ ∃ wire,
      r.call.query.val[if half then 2 else 1]? = some wire ∧
      NativeGoldAccumulatorQueries.halfQuery work.queries.bound.first.parameters.width work.queries.compression.pairs half =
        some wire.models := by
  obtain ⟨r,member,index,src,values,_⟩ := NativeGoldAccumulatorBaseOpening.receipt ctx choose memory world work progress verified 2
  obtain ⟨raw,wire,queries,built,atFamily,atWire,models⟩ := family ctx work choose memory world progress verified half
  have facts := initialized ctx choose memory world work progress verified
  have hit := List.mem_map_of_mem (f := NativeGoldNttRelationOpenings.Receipt.call) member
  rw [facts.calls] at hit
  obtain ⟨entry,found,same⟩ := List.mem_map.mp hit
  have pos := congrArg NativeGoldNttRelationOpenings.Call.index same
  have query := congrArg NativeGoldNttRelationOpenings.Call.query same
  obtain ⟨j,inside,pair⟩ := List.mem_iff_getElem.mp found
  rw [←pair,List.getElem_zipIdx] at pos query
  change 0+j = r.call.index at pos
  have atTwo : j = 2 := (Nat.zero_add j).symm.trans (pos.trans index)
  subst j
  simp only [List.getElem_zip] at query
  obtain ⟨_,atQ⟩ := List.getElem?_eq_some_iff.mp atFamily
  have sameQ : r.call.query = queries := query.symm.trans atQ
  exact ⟨r,member,index,src,values,wire,by rw [sameQ]; exact atWire,by rw [models]; exact built⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorHalfOpening
