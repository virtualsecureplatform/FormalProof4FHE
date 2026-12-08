module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorDuplicate
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorHalfOpening
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorDuplicateMiss
open NativeGoldAccumulatorProgram
open NativeGoldAccumulatorDuplicate (residual)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldTailSource (fold)
open ConstructedGoldPbsBlindSplit (Tables WrongDuplicate)
open OracleProgram (run)
noncomputable section

theorem pair_valid (words : List NativeFieldRepresentation.GoldWord) (pair : Pair)
    (four : words.length = 4) (built : NativeGoldPackedChallengePair.challengePair words = some pair) :
    NativeGoldMatrix.validate pair.zero 4 = true ∧ NativeGoldMatrix.validate pair.one 4 = true := by
  unfold NativeGoldPackedChallengePair.challengePair at built
  rw [four] at built
  simp only [show ¬(4 = 0 ∨ ¬4*4 < 2^64 ∨ ¬2*4 < 2^64) by decide,ite_false] at built
  obtain ⟨blocks,_,formed⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨z,hz,rest⟩ := Option.bind_eq_some_iff.mp formed
  obtain ⟨o,ho,eq⟩ := Option.map_eq_some_iff.mp rest
  subst pair
  have valid (values) (m : NativeGoldMatrix.Matrix) (h : NativeGoldMatrix.checked 4 values = some m) :
      NativeGoldMatrix.validate m 4 = true := by
    obtain ⟨positive,limit,length,rfl⟩ := (NativeGoldMatrix.checked_iff _ _ _).mp h
    exact (NativeGoldMatrix.validate_iff _ _).mpr ⟨positive,rfl,limit,length⟩
  exact ⟨valid _ _ hz,valid _ _ ho⟩

/-- If the two true query evaluations agree for both ciphertext halves, a false
duplicate row yields a four-root event at an actual native compression draw. -/
theorem roots {M : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : Prepared) (progress : NativeGoldNttRelationOpenings.Progress M)
    (verified : (run (program ctx choose memory) world).run.1 = .verification work (.done progress))
    (width : work.queries.bound.first.parameters.width.val = 4) (arity : work.queries.bound.first.parameters.numVariables.val = 19)
    (s : Tables) (wrong : WrongDuplicate s)
    (equal : ∀ half query, NativeGoldAccumulatorQueries.halfQuery work.queries.bound.first.parameters.width
      work.queries.compression.pairs half = some query →
      fold 4 work.queries.compression.pairs (s.radix half) 0 = fold 4 query s.difference 0) :
    let es := work.queries.compression.entries
    let pairs := es.map Prod.snd
    let nodes := NativePackedInterpolation.nodes NativeFields.goldilocksModulus (by decide : 2*4 ≤ NativeFields.goldilocksModulus)
    ∃ half index e, es[index]? = some e ∧ NativeGoldNttCompressionLayout.Drawn world e.1 (run (program ctx choose memory) world).run.2 ∧
      let poly := NativeGoldNttCompressionRounds.polynomial nodes (pairs.length-index-1) (fold 4 (pairs.take index) (residual s half))
      poly ≠ 0 ∧ poly.natDegree ≤ 7 ∧ ∀ lane : Fin 4, poly.eval ((e.1.state.values[lane.val]?.getD 0 : ℕ) : NativeFields.Goldilocks) = 0 := by
  intro es pairs nodes
  have facts := initialized ctx choose memory world work progress verified
  have count : es.length = 19 := facts.draws.trans arity
  have ne : es ≠ [] := by intro empty; rw [empty] at count; cases count
  let e := es.getLast ne
  have member := List.getLast_mem ne
  have atLast := List.dropLast_append_getLast ne
  have split : work.queries.compression.pairs = es.dropLast.map Prod.snd ++ [e.2] := by
    change es.map Prod.snd = _
    simpa [e] using (congrArg (List.map Prod.snd) atLast).symm
  have front : (es.dropLast.map Prod.snd).length = 18 := by simp [count]
  have location : es[es.length-1]? = some e := by rw [←List.getLast?_eq_getElem?,List.getLast?_eq_some_getLast ne]
  have drawn := (NativeGoldAccumulatorChallengeLayout.verified_pair ctx choose memory world work _ verified width _ e location).2.1
  have checked := facts.checked e member
  have four : e.1.values.length = 4 := by
    rw [NativeGoldNttRelationSampling.Draw.values,List.length_map,drawn.length,(facts.requests e member).2,width]
  obtain ⟨vl,vr⟩ := pair_valid _ _ four checked.2
  obtain ⟨half,cell,bound,nz⟩ := NativeGoldAccumulatorDuplicate.nonzero s wrong
  obtain ⟨query,_,_,built,_,_,_⟩ := NativeGoldAccumulatorHalfOpening.family ctx work choose memory world progress verified half
  have same := equal half query built
  rw [split] at built same
  refine ⟨half,NativeGoldAccumulatorChallengeLayout.missed_table_roots ctx choose memory world work _ verified width _
    ⟨cell,by change cell < 2^(es.map Prod.snd).length; rw [List.length_map,count]; exact bound,nz⟩ ?_⟩
  change fold 4 work.queries.compression.pairs _ 0 = 0
  rw [split]
  exact NativeGoldAccumulatorDuplicate.folded_zero s _ front e.2 _ width half query built vl vr same

/-- One of the checked duplicate lanes disagrees with its candidate table. -/
def IncorrectOpening (ctx : Context) (work : Prepared) (s : Tables) : Prop :=
  ∃ (half : Bool) (query : List Pair), NativeGoldAccumulatorQueries.halfQuery work.queries.bound.first.parameters.width
    work.queries.compression.pairs half = some query ∧ ∃ lane : Fin 4,
    (NativeGoldAccumulatorChecks.entry ctx.proof.values 2 (if half then 2 else 1) lane.val).map NativeFieldRepresentation.goldValue ≠
        some (fold 4 query s.difference 0 lane) ∨
      (NativeGoldAccumulatorChecks.entry ctx.proof.values (if half then 6 else 5) 0 lane.val).map NativeFieldRepresentation.goldValue ≠
        some (fold 4 work.queries.compression.pairs (s.radix half) 0 lane)

/-- A completed accumulator with mismatched duplicate rows has a false query
lane or a recorded four-root event. -/
theorem accepted_cases {M : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : Prepared) (progress : NativeGoldNttRelationOpenings.Progress M)
    (verified : (run (program ctx choose memory) world).run.1 = .verification work (.done progress))
    (width : work.queries.bound.first.parameters.width.val = 4) (arity : work.queries.bound.first.parameters.numVariables.val = 19)
    (s : Tables) (wrong : WrongDuplicate s) :
    let es := work.queries.compression.entries
    let pairs := es.map Prod.snd
    let nodes := NativePackedInterpolation.nodes NativeFields.goldilocksModulus (by decide : 2*4 ≤ NativeFields.goldilocksModulus)
    IncorrectOpening ctx work s ∨ ∃ half index e, es[index]? = some e ∧ NativeGoldNttCompressionLayout.Drawn world e.1 (run (program ctx choose memory) world).run.2 ∧
      let poly := NativeGoldNttCompressionRounds.polynomial nodes (pairs.length-index-1) (fold 4 (pairs.take index) (residual s half))
      poly ≠ 0 ∧ poly.natDegree ≤ 7 ∧ ∀ lane : Fin 4, poly.eval ((e.1.state.values[lane.val]?.getD 0 : ℕ) : NativeFields.Goldilocks) = 0 := by
  classical
  by_cases bad : IncorrectOpening ctx work s
  · exact Or.inl bad
  · right
    apply roots ctx choose memory world work progress verified width arity s wrong
    intro half query built
    funext lane
    have facts := initialized ctx choose memory world work progress verified
    have checks := facts.lanes lane.val (by rw [facts.width,width]; exact lane.isLt)
    have related : NativeGoldAccumulatorChecks.Related
        (NativeGoldAccumulatorChecks.entry ctx.proof.values 2 (if half then 2 else 1) lane.val)
        (NativeGoldAccumulatorChecks.entry ctx.proof.values (if half then 6 else 5) 0 lane.val) := by
      cases half
      · exact checks.inputA
      · exact checks.inputB
    obtain ⟨a,b,ha,hb,ab⟩ := related
    have accurate := not_or.mp (fun err => bad ⟨half,query,built,lane,err⟩)
    have l := not_not.mp accurate.1
    have r := not_not.mp accurate.2
    rw [ha,Option.map_some] at l
    rw [hb,Option.map_some] at r
    exact (Option.some.inj r).symm.trans (ab.symm.trans (Option.some.inj l))


open ConstructedGoldClassicalAccumulatorEntry ConstructedGoldPbsBlindSplit in
/-- Accumulator slots five and six name the two radix tables used by the
duplicate-row relation in the standard PBS execution. -/
theorem radix_source {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (built : Built)
    (computed : build (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator prior = some built)
    (dummy : NativeRootMessage.Digest) (world : InputIndexedOracle.World) (history : List NativeTranscript.Observation)
    (half : Bool) (src : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)
    (atSlot : built.sources.val[if half then 6 else 5]? = some src) :
    src.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients ∧
      (tables dummy world history ctx).radix half =
        table ctx.bundle dummy history (contextDigest ctx.bundle world,src.root) 4 := by
  have facts := build_spec _ _ _ computed
  obtain ⟨co,a,b,_,ha,hb,sources⟩ := facts.2.1
  have size : built.accumulators.length = 4 := by simpa using facts.1.length_eq.symm
  change ctx.proof.payload.sources.inputs.val[0]? = some a at ha
  change ctx.proof.payload.sources.inputs.val[1]? = some b at hb
  cases half <;> rw [sources,List.getElem?_append_right (by simp; omega),size] at atSlot
  all_goals
    change some _ = some src at atSlot
    cases Option.some.inj atSlot
    refine ⟨rfl,?_⟩
    change table _ _ _ (_,List.getD _ _ dummy) 4 = _
    rw [List.getD_eq_getElem?_getD]
  · simp [ha]
  · simp [hb]

open ConstructedGoldPbsBlindSplit in
/-- A false lane in either duplicate equality identifies a wrong completed
public opening, including the two non-base queries on the difference source. -/
theorem public_opening {M : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : Prepared) (progress : NativeGoldNttRelationOpenings.Progress M)
    (verified : (run (program ctx choose memory) world).run.1 = .verification work (.done progress))
    (width : work.queries.bound.first.parameters.width.val = 4) (bundle : ClassicalGoldRoleBundle.Bundle)
    (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation) (s : Tables)
    (difference : ∀ src, ctx.sources.val[2]? = some src →
      src.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients ∧
      s.difference = table bundle dummy history (contextDigest bundle world,src.root) 4)
    (radix : ∀ (half : Bool) src, ctx.sources.val[if half then 6 else 5]? = some src →
      src.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients ∧
      s.radix half = table bundle dummy history (contextDigest bundle world,src.root) 4)
    (wrong : IncorrectOpening ctx work s) :
    ∃ r ∈ progress.receipts, let runtime := r.call.context ctx.tables ctx.fieldFuel r.before
      ∃ prepared, ConstructedGoldNativeOpening.PublicWrong bundle .coefficients runtime dummy world r.work prepared history := by
  obtain ⟨half,query,built,lane,left | right⟩ := wrong
  · obtain ⟨r,member,_,src,value,wire,atWire,selected⟩ :=
      NativeGoldAccumulatorHalfOpening.receipt ctx choose memory world work progress verified half
    obtain ⟨role,source⟩ := difference _ src
    have models := Option.some.inj (selected.symm.trans built)
    refine ⟨r,member,NativeGoldAccumulatorArithmeticMiss.receipt_error bundle dummy ctx choose memory world work progress
      verified history width r member 2 _ lane s.difference wire value atWire role source ?_⟩
    simpa only [models] using left
  · let slot : Fin 7 := ⟨if half then 6 else 5,by cases half <;> decide⟩
    obtain ⟨r,member,_,src,value,wire,atWire,models⟩ :=
      NativeGoldAccumulatorBaseOpening.receipt ctx choose memory world work progress verified slot
    obtain ⟨role,source⟩ := radix half _ src
    refine ⟨r,member,NativeGoldAccumulatorArithmeticMiss.receipt_error bundle dummy ctx choose memory world work progress
      verified history width r member slot.val 0 lane (s.radix half) wire value atWire role source ?_⟩
    simpa only [models] using right


open ConstructedGoldClassicalStandardEntry (original)
open NativeGoldAccumulatorArithmeticMiss (accumulator_observed)
open ConstructedGoldPbsBlindSplit (tables table contextDigest)

/-- Read the compared radix and difference tables directly from the accumulator binding. -/
def boundResidual (sources : List NativeGoldAccumulatorArithmeticMiss.Flat) (half : Bool) : NativeGoldAccumulatorArithmeticMiss.Flat :=
  sources.getD (if half then 6 else 5) 0 - NativeGoldAccumulatorDuplicate.duplicate (sources.getD 2 0) half

def roundTest (half : Bool) (index : ℕ) (_ : NativeGoldAccumulatorWire.Shape) (_ _ : NativeLookupRequestWire.Row)
    (sources : List NativeGoldAccumulatorArithmeticMiss.Flat) (previous : List Pair) : Polynomial NativeFields.Goldilocks :=
  NativeGoldNttCompressionRounds.polynomial (NativePackedInterpolation.nodes NativeFields.goldilocksModulus
    (by decide : 2*4 ≤ NativeFields.goldilocksModulus)) (19-index-1) (fold 4 previous (boundResidual sources half))

theorem residual_of_binding {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (built : ConstructedGoldClassicalAccumulatorEntry.Built)
    (constructed : ConstructedGoldClassicalAccumulatorEntry.build (original ctx).monomial.accumulator prior = some built)
    (dummy : NativeRootMessage.Digest) (world : InputIndexedOracle.World) (history : List NativeTranscript.Observation)
    (parent : NativeTranscript.Transcript) (bound : NativeGoldAccumulatorWire.Bound)
    (success : (run (NativeGoldAccumulatorWire.binding parent built.shape built.initial built.final built.sources) world).run.1 = some bound)
    (half : Bool) :
    boundResidual (bound.keys.val.map (fun key => table ctx.bundle dummy history key 4)) half =
      residual (tables dummy world history ctx) half := by
  let acc := (original ctx).monomial.accumulator
  have keys := NativeGoldAccumulatorOwnerCut.bound_keys acc prior built constructed parent world bound success
  have size := congrArg List.length (ConstructedGoldClassicalAccumulatorEntry.build_parameters acc prior built constructed)
  simp only [List.length_map,List.length_cons,List.length_nil] at size
  let idx := if half then 6 else 5
  have bi : idx < built.sources.val.length := by dsimp [idx]; split <;> omega
  dsimp only [idx] at bi
  have bd : 2 < built.sources.val.length := by omega
  have r := (radix_source ctx prior built constructed dummy world history half _ (List.getElem?_eq_getElem bi)).2
  obtain ⟨_,d⟩ := NativeGoldAccumulatorArithmeticMiss.accumulator_source_at acc prior built constructed 2 _ (List.getElem?_eq_getElem bd)
  change ctx.proof.payload.sources.accumulators.val[2]? = some built.sources.val[2].root at d
  have diff : (tables dummy world history ctx).difference = table ctx.bundle dummy history
      (contextDigest ctx.bundle world,built.sources.val[2].root) 4 := by
    change table _ _ _ (_,List.getD _ 2 dummy) 4 = _
    rw [List.getD_eq_getElem?_getD,d,Option.getD_some]
  unfold boundResidual NativeGoldAccumulatorDuplicate.residual
  rw [keys,r,diff]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem bi,List.getElem?_eq_getElem bd,
    Option.map_some,Option.getD_some]
  rfl

/-- A duplicate-row failure in a completed standard verifier has a false public
opening or one recorded four-lane root witness in the full verifier transcript. -/
theorem standard_cases {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (work : NativeGoldKeySwitchExtraction.Work)
    (progress : NativeGoldRelationOpenings.Progress M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation)
    (wrong : WrongDuplicate (tables dummy world history ctx)) :
    let native := ConstructedGoldClassicalAccumulatorEntry.nativeContext (original ctx).monomial.accumulator prior.prior.built prior.prior.radix
    (∃ r ∈ prior.prior.progress.receipts, let runtime := r.call.context native.tables native.fieldFuel r.before
      ∃ prepared, ConstructedGoldNativeOpening.PublicWrong ctx.bundle .coefficients runtime dummy world r.work prepared history) ∨
      ∃ (half : Bool) (i : Fin 19) (a : NativeGoldAccumulatorChallengeBinding.At M i.val),
        a.world = world ∧ a.work = prior.prior.work ∧
        (run (program a.ctx a.choose a.memory) a.world).run.2.Sublist (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2 ∧
        NativeGoldNttCompressionLayout.Drawn world a.entry.1 (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2 ∧
        let poly := a.difference (NativeGoldAccumulatorOwnerCut.readTables ctx.bundle dummy (roundTest half i.val)) history
        poly ≠ 0 ∧ poly.natDegree ≤ 7 ∧ ∀ lane : Fin 4, poly.eval ((a.entry.1.state.values[lane.val]?.getD 0 : ℕ) : NativeFields.Goldilocks) = 0 := by
  let parent := (original ctx).monomial.accumulator
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have mono := ConstructedGoldClassicalMonomialEntry.program_origin (original ctx).monomial memory world prior.prior prior.context _ outer.1
  have acc := ConstructedGoldClassicalAccumulatorEntry.program_origin parent memory world _ _ _ _ _ _ mono.1
  have facts := initialized _ _ _ _ _ _ acc.2.2
  have width := (ConstructedGoldClassicalAccumulatorEntry.initialized_lanes parent memory world _ _ _ _ _ _ _ mono.1).1
  have size := (ConstructedGoldClassicalAccumulatorEntry.initialized_queries parent memory world _ _ _ _ _ _ _ mono.1).1
  rcases accepted_cases _ _ _ _ _ _ acc.2.2 (facts.width.symm.trans width) (facts.draws.symm.trans size) _ wrong with
    opening | ⟨half,index,e,atIndex,drawn,miss⟩
  · left
    apply public_opening _ _ _ _ _ _ acc.2.2 (facts.width.symm.trans width) ctx.bundle dummy history _ _
      (radix_source ctx _ _ acc.2.1 dummy world history) opening
    intro src h
    obtain ⟨role,root⟩ := NativeGoldAccumulatorArithmeticMiss.accumulator_source_at parent _ _ acc.2.1 2 src h
    refine ⟨role,?_⟩
    change ctx.proof.payload.sources.accumulators.val[2]? = some src.root at root
    change table _ _ _ (_,List.getD _ 2 dummy) 4 = _
    rw [List.getD_eq_getElem?_getD,root,Option.getD_some]
  · let native := ConstructedGoldClassicalAccumulatorEntry.nativeContext parent prior.prior.built prior.prior.radix
    have frame := (ConstructedGoldClassicalRadixFullFrames.initialized_full (original ctx) memory world prior reached _ computed).1
    have dims := (ConstructedGoldClassicalAccumulatorEntry.initialized_shape parent memory world _ _ _ _ _ _ mono.1).1
    let a : NativeGoldAccumulatorChallengeBinding.At M index :=
      ⟨native,ctx.batch,prior.prior.radix.memory,world,prior.prior.work,.done prior.prior.progress,acc.2.2,
        frame,dims.le,facts.width.symm.trans width,e,atIndex⟩
    have inside := (List.getElem?_eq_some_iff.mp atIndex).1
    rw [size] at inside
    have observed := accumulator_observed ctx memory world prior _ computed
    refine Or.inr ⟨half,⟨index,inside⟩,a,rfl,rfl,observed,drawn.mono observed,?_⟩
    have bound := residual_of_binding ctx _ _ acc.2.1 dummy world history prior.prior.radix.parent
      prior.prior.work.queries.bound facts.origin.bound half
    simpa only [a,NativeGoldAccumulatorChallengeBinding.At.difference,NativeGoldAccumulatorChallengeBinding.At.previous,
      NativeGoldAccumulatorOwnerCut.readTables,roundTest,bound,List.length_map,size,List.map_take] using miss

open NativeGoldAccumulatorChallengeBinding (At)
open NativeGoldAccumulatorOwnerCut (readTables)
open MeasureTheory ProbabilityTheory
open InputIndexedOracle (law)
open CompletedFirstReadKernel (completed)
open NativeFields (Goldilocks)

/-- Conditional on a completed first-read prefix, the duplicate-row
polynomial has the four-lane root bound for the selected half and round. -/
theorem conditional_duplicate_roots {M N A : Type} {i : ℕ} (ambient : OracleProgram.Program A) (a : At M i)
    (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest) (half : Bool)
    (history : (run (NativeGoldAccumulatorProgram.program a.ctx a.choose a.memory) a.world).run.2.Sublist (run ambient a.world).run.2)
    (first : ProgramFirstStreamRead.First ambient a.world a.entry.1.state.phase.pending.input)
    (safe : ¬ProgramReceiptCoverage.Bad ambient a.world) (collisionSafe : ¬ProgramReceiptCollision.Bad ambient a.world) :
    let read := readTables bundle dummy (roundTest half i)
    let poly := a.difference read (run ambient a.world).run.2
    poly ≠ 0 → poly.natDegree ≤ 7 →
    (law[|{w | (completed ambient first.position w).run = (completed ambient first.position a.world).run}])
      {w | ∃ b : At N i, b.world = w ∧
        (run (NativeGoldAccumulatorProgram.program b.ctx b.choose b.memory) b.world).run.2.Sublist (run ambient b.world).run.2 ∧
        a.entry.1.state.phase.pending.input = b.entry.1.state.phase.pending.input ∧
        ¬ProgramReceiptCoverage.Bad ambient b.world ∧
        ∃ access : ProgramFirstStreamRead.First ambient b.world b.entry.1.state.phase.pending.input,
          access.position = first.position ∧ ∀ lane : Fin 4, (b.difference read (run ambient w).run.2).eval
            (b.entry.1.state.values[lane.val]?.getD 0 : Goldilocks) = 0} ≤
      ((7 : ENNReal) / Fintype.card Goldilocks)^4 :=
  NativeGoldAccumulatorOwnerCut.conditional_table_roots ambient a bundle dummy (roundTest half i)
    history first safe collisionSafe

end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorDuplicateMiss
