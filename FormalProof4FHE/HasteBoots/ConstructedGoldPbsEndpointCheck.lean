module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsEndpointKernel
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsEndpointCheck
open NativeGoldAccumulatorProgram
open ConstructedGoldPbsEndpointFirstRead (endpoint boundRow)
open NativeGoldAccumulatorEndpointValues (lanes endpointFold)
open NativeGoldTailSource (step fold)
open NativeGoldNttRelationSampling (Draw)
open NativeGoldCoefficientsQuery (Pair)
open NativeFieldRepresentation (goldValue)
open OracleProgram (run)
noncomputable section

private theorem lookup_related {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (related : List.Forall₂ R xs ys) (i : ℕ) (x : α) (hit : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ R x y := by
  induction related generalizing i with
  | nil => simp at hit
  | cons rel _ ih =>
    cases i with
    | zero => cases Option.some.inj hit; exact ⟨_,rfl,rel⟩
    | succ i => exact ih i hit

/-- The second query in each endpoint source receipt is the row selector
built for that endpoint. -/
theorem receipt {M : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : Prepared) (progress : NativeGoldNttRelationOpenings.Progress M)
    (verified : (run (program ctx choose memory) world).run.1 = .verification work (.done progress))
    (side : Bool) :
    let slot := if side then 3 else 0
    ∃ r ∈ progress.receipts, r.call.index = slot ∧ ctx.sources.val[slot]? = some r.call.source ∧
      ctx.proof.values.val[slot]? = some r.call.value ∧ ∃ wire, r.call.query.val[1]? = some wire ∧
      NativeGoldAccumulatorQueries.selectRow ctx.shape work.queries.bound.first.parameters.width
        work.queries.compression.pairs (boundRow ctx.shape side) = some wire.models := by
  intro slot
  let j : Fin 7 := ⟨slot,by cases side <;> decide⟩
  obtain ⟨r,member,index,src,values,_⟩ := NativeGoldAccumulatorBaseOpening.receipt ctx choose memory world work progress verified j
  have facts := initialized ctx choose memory world work progress verified
  have shape := facts.origin.families
  unfold NativeGoldAccumulatorQueries.families at shape
  obtain ⟨first,hFirst,next⟩ := Option.bind_eq_some_iff.mp shape
  obtain ⟨shift,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨last,hLast,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨left,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨right,_,rawEq⟩ := Option.map_eq_some_iff.mp next
  have aligned := NativeGoldAccumulatorQueries.packed_spec _ _ facts.origin.packed
  rw [←rawEq] at aligned
  let family := if side then [work.queries.compression.pairs,last] else work.queries.compression.pairs::first::shift
  let raw := if side then last else first
  obtain ⟨queries,atFamily,related⟩ := lookup_related aligned slot family (by cases side <;> rfl)
  obtain ⟨wire,atWire,models⟩ := lookup_related related 1 raw (by cases side <;> rfl)
  have hit := List.mem_map_of_mem (f := NativeGoldNttRelationOpenings.Receipt.call) member
  rw [facts.calls] at hit
  obtain ⟨entry,found,same⟩ := List.mem_map.mp hit
  have pos := congrArg NativeGoldNttRelationOpenings.Call.index same
  have query := congrArg NativeGoldNttRelationOpenings.Call.query same
  obtain ⟨k,inside,pair⟩ := List.mem_iff_getElem.mp found
  rw [←pair,List.getElem_zipIdx] at pos query
  change 0+k = r.call.index at pos
  have atSlot : k = slot := (Nat.zero_add k).symm.trans (pos.trans index)
  subst k
  simp only [List.getElem_zip] at query
  have sameQ := query.symm.trans (List.getElem?_eq_some_iff.mp atFamily).2
  refine ⟨r,member,index,src,values,wire,by rw [sameQ]; exact atWire,?_⟩
  rw [models]
  cases side
  · exact hFirst
  · exact hLast

/-- The native endpoint identity connects each accurate source opening to
the public fold consumed by the first-read probability bound. -/
theorem accepted_fold {M : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : Prepared) (progress : NativeGoldNttRelationOpenings.Progress M)
    (verified : (run (program ctx choose memory) world).run.1 = .verification work (.done progress))
    (width : work.queries.bound.first.parameters.width.val = 4)
    (n : ctx.shape.polynomialSize.val = 1024) (rounds : ctx.shape.rounds.val ≤ 1024)
    (rowVars : NativeGoldAccumulatorWire.rowVariables ctx.shape = 10)
    (initialSize : ctx.initial.val.length = 2048) (finalSize : ctx.final.val.length = 2048)
    (front middle : List (Draw × Pair)) (last : Draw × Pair)
    (layout : work.queries.compression.entries = front ++ middle ++ [last])
    (size : front.length = 8) (rows : middle.length = 10)
    (side : Bool) (query : List Pair)
    (built : NativeGoldAccumulatorQueries.selectRow ctx.shape work.queries.bound.first.parameters.width
      work.queries.compression.pairs (boundRow ctx.shape side) = some query)
    (source : NativeGoldAccumulatorArithmeticMiss.Flat)
    (accurate : ∀ lane : Fin 4, (NativeGoldAccumulatorChecks.entry ctx.proof.values
      (if side then 3 else 0) 1 lane.val).map goldValue = some (fold 4 query source 0 lane)) :
    step 4 last.2 (fun half => fold 4 (front.map Prod.snd) source (1024*half+boundRow ctx.shape side)) 0 =
      endpointFold (endpoint ctx.initial ctx.final side) work.queries.compression.pairs last.2 := by
  have facts := initialized ctx choose memory world work progress verified
  have four := facts.width.trans width
  have coeff : NativeGoldAccumulatorWire.coefficientVariables ctx.shape work.queries.bound.first.parameters.width = some 8 := by
    rw [NativeGoldAccumulatorWire.coefficientVariables,width,n]
    decide
  have base : work.queries.compression.pairs = front.map Prod.snd ++ middle.map Prod.snd ++ [last.2] := by
    simp only [NativeGoldNttRelationSampling.Compression.pairs,layout,List.map_append,List.map_cons,List.map_nil]
  have rowLt : boundRow ctx.shape side < 1024 := by cases side <;> simp only [boundRow,Bool.false_eq_true,ite_false,ite_true] <;> omega
  rw [base] at built
  have folded := NativeGoldAccumulatorRowQuery.endpoint_fold ctx.shape _ width coeff rowVars _ _ last.2
    (by simpa using size) (by simpa using rows) _ rowLt query built source
  have prepared := NativeGoldAccumulatorEndpointValues.prepared_endpoints ctx.shape ctx.initial ctx.final
    work.queries.compression.pairs last.2 ctx.proof.values work.expected facts.origin.expected four n initialSize finalSize
    (by rw [base]; simp)
  rw [← folded]
  have compare (lane : Fin 4) := facts.lanes lane.val (by rw [four]; exact lane.isLt)
  cases side
  · change fold 4 query source 0 = endpointFold ctx.initial _ _
    rw [←prepared.1]
    funext lane
    obtain ⟨a,b,ha,hb,ab⟩ := (compare lane).initial
    have eq := accurate lane
    change (NativeGoldAccumulatorChecks.entry ctx.proof.values 0 1 lane.val).map goldValue = _ at eq
    rw [ha,Option.map_some] at eq
    simpa only [lanes,hb,Option.getD_some] using (Option.some.inj eq).symm.trans ab
  · change fold 4 query source 0 = endpointFold ctx.final _ _
    rw [←prepared.2]
    funext lane
    obtain ⟨a,b,ha,hb,ab⟩ := (compare lane).final
    have eq := accurate lane
    change (NativeGoldAccumulatorChecks.entry ctx.proof.values 3 1 lane.val).map goldValue = _ at eq
    rw [ha,Option.map_some] at eq
    simpa only [lanes,hb,Option.getD_some] using (Option.some.inj eq).symm.trans ab

/-- For the calibrated geometry, a completed native verifier with an
incorrect endpoint either used a false authenticated opening or incurred
the endpoint lifetime charge. -/
theorem accepted_cases {M B : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : Prepared) (progress : NativeGoldNttRelationOpenings.Progress M)
    (verified : (run (program ctx choose memory) world).run.1 = .verification work (.done progress))
    (framed : NativeTranscriptFraming.Framed ctx.parent) (width : work.queries.bound.first.parameters.width.val = 4)
    (arity : work.queries.bound.first.parameters.numVariables.val = 19)
    (n : ctx.shape.polynomialSize.val = 1024) (rounds : ctx.shape.rounds.val ≤ 1024)
    (rowVars : NativeGoldAccumulatorWire.rowVariables ctx.shape = 10)
    (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest)
    (machine : OracleProgram.Program B)
    (observed : (run (program ctx choose memory) world).run.2.Sublist (run machine world).run.2)
    (side : Bool) :
    let history := (run machine world).run.2
    let sources := work.queries.bound.keys.val.map fun key => ConstructedGoldPbsBlindSplit.table bundle dummy history key 4
    let source := ConstructedGoldPbsEndpointFirstRead.boundSource sources side
    let slot := if side then 3 else 0
    let target := endpoint ctx.initial ctx.final side
    (∀ src, ctx.sources.val[slot]? = some src →
      src.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients ∧ source =
        ConstructedGoldPbsBlindSplit.table bundle dummy history (ConstructedGoldPbsBlindSplit.contextDigest bundle world,src.root) 4) →
    ConstructedGoldPbsBlindSplit.poly source (boundRow ctx.shape side) ≠ (fun half i =>
      goldValue (target.val.getD (NativeGoldKeySwitchMeaning.address 1024 half i) 0)) →
    (∃ r ∈ progress.receipts, r.call.index = slot ∧
      let runtime := r.call.context ctx.tables ctx.fieldFuel r.before
      ∃ prepared, ConstructedGoldNativeOpening.PublicWrong bundle .coefficients runtime dummy world r.work prepared history) ∨
      ConstructedGoldPbsEndpointKernel.Charged M bundle dummy machine world := by
  classical
  intro history sources source slot target binding different
  obtain ⟨r,member,index,src,value,wire,atWire,selected⟩ := receipt ctx choose memory world work progress verified side
  by_cases accurate : ∀ lane : Fin 4, (NativeGoldAccumulatorChecks.entry ctx.proof.values slot 1 lane.val).map goldValue =
      some (fold 4 wire.models source 0 lane)
  · right
    have facts := initialized ctx choose memory world work progress verified
    have valid := (NativeGoldAccumulatorWire.binding_origin _ _ _ _ _ world _ facts.origin.bound).2.1
    simp only [NativeGoldAccumulatorWire.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
    have initialSize : ctx.initial.val.length = 2048 := by rw [valid.1.1.1.2.1,n]
    have finalSize := valid.1.1.1.2.2.trans initialSize
    let entries := work.queries.compression.entries
    have len : entries.length = 19 := facts.draws.trans arity
    let front := entries.take 8
    let tail := entries.drop 8
    let middle := tail.take 10
    have size : front.length = 8 := by simp [front,len]
    have tailLen : tail.length = 11 := by simp [tail,len]
    have rows : middle.length = 10 := by simp [middle,tailLen]
    obtain ⟨last,single⟩ := List.length_eq_one_iff.mp (show (tail.drop 10).length = 1 by simp [tailLen])
    have layout : entries = front ++ middle ++ [last] := by
      rw [←single,List.append_assoc,List.take_append_drop,List.take_append_drop]
    have equal := accepted_fold ctx choose memory world work progress verified width n rounds rowVars initialSize finalSize
      front middle last layout size rows side wire.models selected source accurate
    exact ConstructedGoldPbsEndpointKernel.charge_miss ctx choose memory world work _ verified framed n.le width
      front middle last layout size rows bundle dummy machine observed side different equal
  · obtain ⟨lane,wrong⟩ := not_forall.mp accurate
    obtain ⟨role,table⟩ := binding _ src
    exact Or.inl ⟨r,member,index,NativeGoldAccumulatorArithmeticMiss.receipt_error bundle dummy ctx choose memory world work
      progress verified history width r member slot 1 lane source wire value atWire role table wrong⟩


end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsEndpointCheck
