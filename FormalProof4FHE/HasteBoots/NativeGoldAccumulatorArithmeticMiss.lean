module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsNttOpenings
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindSplit
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorChallengeLayout
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixFullFrames
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOwnerCut
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorBaseOpening
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorArithmeticMiss
open ConstructedGoldPbsBlindSplit (Tables WrongArithmetic poly)
open NativeFields (Goldilocks)
open NativeFieldRepresentation (goldValue)
open NativeGoldAccumulatorChecks (entry binary Related)
open NativeGoldTailSource (fold)
open NativeGoldCoefficientsQuery (Pair)
noncomputable section

abbrev Flat := ℕ → Fin 4 → Goldilocks

/-- Slots 0 through 4 of the accumulator's batch of openings. -/
def slots (s : Tables) : Fin 5 → Flat := ![s.input,s.product,s.difference,s.output,s.external]

def residual (s : Tables) (output : Bool) : Flat :=
  if output then s.output - (s.input + s.external) else s.difference - (s.product - s.input)

/-- A failed coefficient equation is already nonzero on the native
19-variable cube, including padded rows. -/
theorem nonzero (s : Tables) (wrong : WrongArithmetic s) :
    ∃ which cell, cell < 2^19 ∧ residual s which cell ≠ 0 := by
  by_contra! zero
  apply wrong
  constructor <;> intro row <;> funext half index
  all_goals
    let pos := (row.val + 1024*(if half then 1 else 0))*1024+index.val
    have small : pos/4 < 2^19 := by
      have r : row.val < 1024 := row.isLt
      have k : index.val < 1024 := index.isLt
      dsimp [pos]
      split <;> omega
    let lane : Fin 4 := ⟨pos%4,Nat.mod_lt _ (by decide)⟩
  · have equal := congrFun (zero false (pos/4) small) lane
    change s.difference (pos/4) lane - (s.product (pos/4) lane - s.input (pos/4) lane) = 0 at equal
    exact sub_eq_zero.mp equal
  · have equal := congrFun (zero true (pos/4) small) lane
    change s.output (pos/4) lane - (s.input (pos/4) lane + s.external (pos/4) lane) = 0 at equal
    exact sub_eq_zero.mp equal

/-- Interpret a returned lane as a field element. A missing lane cannot
satisfy the corresponding native equality. -/
def returned (ctx : NativeGoldAccumulatorProgram.Context) (slot : Fin 5) (lane : Fin 4) : Option Goldilocks :=
  (entry ctx.proof.values slot.val 0 lane.val).map goldValue

private theorem equation (op : NativeFieldRepresentation.GoldWord → NativeFieldRepresentation.GoldWord →
    NativeFieldRepresentation.GoldWord) (fieldOp : Goldilocks → Goldilocks → Goldilocks)
    (meaning : ∀ x y, goldValue (op x y) = fieldOp (goldValue x) (goldValue y))
    (x y z : Option NativeFieldRepresentation.GoldWord) (relation : Related z (binary op x y))
    (a b c : Goldilocks) (left : x.map goldValue = some a) (right : y.map goldValue = some b)
    (out : z.map goldValue = some c) : c = fieldOp a b := by
  obtain ⟨l,r,hl,hr,same⟩ := relation
  cases x <;> cases y <;> simp_all [binary]
  rw [←out,←hr,meaning,left,right]

/-- For the main-source role, the cube tested by the existing batch
soundness theorem is precisely the physical candidate table of the blind rotation. -/
theorem natural_main (bundle : ClassicalGoldRoleBundle.Bundle) (runtime : NativeGoldBatchPcsProgram.Context)
    (dummy digest root : NativeRootMessage.Digest) (history : List NativeTranscript.Observation) (w : ℕ) :
    NativeGoldKeySwitchProductCandidates.natural (ConstructedGoldNativeOpening.publicCube bundle .coefficients
      runtime dummy digest root history) w = ConstructedGoldPbsBlindSplit.table bundle dummy history (digest,root) w := by
  rw [ConstructedGoldNativeOpening.publicCube_eq_analysis]
  unfold GoldHistorySourceTable.table GoldCommonSourceTable.table GoldCommonSourceTable.cube
    ConstructedGoldPbsBlindSplit.table NativeGoldRelationCandidates.reading
  refine (NativeGoldRelationCandidates.natural_reindex _ _ w).trans ?_
  let p := ClassicalGoldRoleBundle.parameters bundle .coefficients
  have length : p.code.messageLength.val = 2^(p.numVariables.val-p.leftVariables.val) :=
    (ConstructedGoldNativeOpening.geometry bundle .coefficients runtime).2
  rw [dite_eq_left length]
  rfl

/-- Each query of an accurate main-source batch opening returns the
native fold on the entire selected table. -/
theorem main_claim (bundle : ClassicalGoldRoleBundle.Bundle) (runtime : NativeGoldBatchPcsProgram.Context)
    (dummy : NativeRootMessage.Digest) (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (history : List NativeTranscript.Observation)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram
      (ConstructedGoldNativeOpening.context bundle .coefficients runtime)) world).run.1 = .prepared work)
    (right : ¬ConstructedGoldNativeOpening.PublicWrong bundle .coefficients runtime dummy world work prepared history)
    (query : NativeGoldPcsWire.Query) (value : NativeLookupRequestWire.Row)
    {j : ℕ} (queryAt : runtime.queries.val[j]? = some query) (valueAt : runtime.values.val[j]? = some value)
    (width : value.val.length = 4) :
    value.val.map goldValue = List.ofFn (fold 4 query.models
      (ConstructedGoldPbsBlindSplit.table bundle dummy history
        (ConstructedGoldPbsBlindSplit.contextDigest bundle world,runtime.root) 4) 0) := by
  have w : (ClassicalGoldRoleBundle.parameters bundle .coefficients).width.val = 4 :=
    (ClassicalGoldRoleBundle.stage_geometry bundle .coefficients).2.1
  have folded := ConstructedGoldPbsNttOpenings.claims_public bundle .coefficients dummy runtime world work history
    prepared right j query value queryAt valueAt (width.trans w.symm)
  have key (p : _) : NativeGoldPbsParameters.contextInput p = GoldContextInput.bytes p := by
    unfold NativeGoldPbsParameters.contextInput
    simp [GoldContextInput.input_eq]
  unfold ConstructedGoldPbsBlindSplit.contextDigest
  rw [key]
  rw [natural_main,w] at folded
  exact folded

/-- A false lane at any query position in a completed main-role receipt
witnesses failure of that batch's public opening. -/
theorem receipt_error {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest)
    (ctx : NativeGoldAccumulatorProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : NativeGoldAccumulatorProgram.Prepared)
    (progress : NativeGoldNttRelationOpenings.Progress M)
    (verified : (OracleProgram.run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (history : List NativeTranscript.Observation) (width : work.queries.bound.first.parameters.width.val = 4)
    (r : NativeGoldNttRelationOpenings.Receipt M) (member : r ∈ progress.receipts) (slot j : ℕ) (lane : Fin 4)
    (source : Flat) (query : NativeGoldPcsWire.Query) (value : ctx.proof.values.val[slot]? = some r.call.value)
    (first : r.call.query.val[j]? = some query) (parameters : r.call.source.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients)
    (table : source = ConstructedGoldPbsBlindSplit.table bundle dummy history (ConstructedGoldPbsBlindSplit.contextDigest bundle world,r.call.source.root) 4)
    (different : (entry ctx.proof.values slot j lane.val).map goldValue ≠ some (fold 4 query.models source 0 lane)) :
    let runtime := r.call.context ctx.tables ctx.fieldFuel r.before
    ∃ prepared, ConstructedGoldNativeOpening.PublicWrong bundle .coefficients runtime dummy world r.work prepared history := by
  classical
  let runtime := r.call.context ctx.tables ctx.fieldFuel r.before
  have same : ConstructedGoldNativeOpening.context bundle .coefficients runtime = runtime := by
    change {runtime with parameters := _} = runtime
    have h : runtime.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients := parameters
    rw [←h]
  have facts := NativeGoldAccumulatorProgram.initialized ctx choose memory world work progress verified
  have checked := (facts.receipts r member).1
  have prep := (NativeGoldBatchPcsProgram.completed_origin runtime choose ctx.workerFuel r.memory world r.work r.completion checked).prepared
  have orig := NativeGoldBatchPcsProgram.prepared_binding runtime world r.work prep
  have count := (NativeGoldBatchPcsProgram.prepared_counts runtime world r.work prep).2.2.2
  rw [orig.2.2.1,orig.2.2.2] at count
  have before : j < runtime.queries.val.length := (List.getElem?_eq_some_iff.mp first).1
  have inside : j < runtime.values.val.length := by rw [count]; exact before
  let row := runtime.values.val[j]
  have present : runtime.values.val[j]? = some row := List.getElem?_eq_getElem inside
  have familyCount : work.queries.packed.val.length = 7 := by
    have sizes := congrArg List.length facts.queryCounts
    simpa only [List.length_map,List.length_cons,List.length_nil] using sizes
  have lengths := NativeGoldAccumulatorProgram.proofCounts_widths ctx work.queries familyCount facts.origin.counts
  have size := (lengths _ (List.mem_of_getElem? value) row (List.mem_of_getElem? present)).trans width
  rw [←same] at prep
  refine ⟨prep,?_⟩
  by_contra right
  have accurate := main_claim bundle runtime dummy world r.work history prep right query row first present size
  have atLane := congrArg (fun xs : List Goldilocks => xs[lane.val]?) accurate
  have root : runtime.root = r.call.source.root := rfl
  rw [List.getElem?_map,List.getElem?_ofFn,root,← table] at atLane
  apply different
  unfold entry
  rw [value,Option.bind_some]
  change (runtime.values.val[j]?.bind (fun row => row.val[lane.val]?)).map goldValue = _
  rw [present,Option.bind_some]
  simpa [lane.isLt] using atLane

/-- A wrong returned base lane gives a public-cube error on the completed
batch opening for that very source slot. -/
theorem opening_error {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle) (s : Tables)
    (dummy : NativeRootMessage.Digest) (ctx : NativeGoldAccumulatorProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (work : NativeGoldAccumulatorProgram.Prepared) (progress : NativeGoldNttRelationOpenings.Progress M)
    (verified : (OracleProgram.run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.1 =
      .verification work (.done progress)) (history : List NativeTranscript.Observation)
    (width : work.queries.bound.first.parameters.width.val = 4)
    (slot : Fin 5) (lane : Fin 4)
    (sourceAt : ∀ src, ctx.sources.val[slot.val]? = some src →
      src.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients ∧ slots s slot =
        ConstructedGoldPbsBlindSplit.table bundle dummy history
          (ConstructedGoldPbsBlindSplit.contextDigest bundle world,src.root) 4)
    (different : returned ctx slot lane ≠ some (fold 4 work.queries.compression.pairs (slots s slot) 0 lane)) :
    ∃ r ∈ progress.receipts, r.call.index = slot.val ∧
      let runtime := r.call.context ctx.tables ctx.fieldFuel r.before
      ∃ prepared, ConstructedGoldNativeOpening.PublicWrong bundle .coefficients runtime dummy world r.work prepared history := by
  classical
  obtain ⟨r,member,index,source,value,query,first,models⟩ :=
    NativeGoldAccumulatorBaseOpening.receipt ctx choose memory world work progress verified
      ⟨slot.val,lt_trans slot.isLt (by decide)⟩
  obtain ⟨parameters,table⟩ := sourceAt r.call.source source
  apply Exists.intro r
  refine ⟨member,index,?_⟩
  apply receipt_error bundle dummy ctx choose memory world work progress verified history width r member slot.val 0 lane
    (slots s slot) query value first parameters table
  simpa only [returned,models] using different

/-- When the five base openings give the actual folds, an accepted native
accumulator check makes both folded arithmetic residuals zero. -/
theorem folded_zero (s : Tables) (ctx : NativeGoldAccumulatorProgram.Context)
    (work : NativeGoldAccumulatorProgram.Prepared) (pairs : List Pair)
    (checked : NativeGoldAccumulatorChecks.check work.expected ctx.proof.values = some true)
    (width : work.expected.width.val = 4)
    (accurate : ∀ slot lane, returned ctx slot lane = some (fold 4 pairs (slots s slot) 0 lane))
    (which : Bool) : fold 4 pairs (residual s which) 0 = 0 := by
  funext lane
  have facts := NativeGoldAccumulatorChecks.check_spec _ _ checked lane.val (by rw [width]; exact lane.isLt)
  cases which
  · have eq := equation _ _ NativeGoldArithmetic.sub_value _ _ _ facts.external _ _ _
      (accurate 1 lane) (accurate 0 lane) (accurate 2 lane)
    simp only [residual,Bool.false_eq_true,ite_false,NativeGoldNttCompressionRounds.fold_sub,Pi.sub_apply,Pi.zero_apply]
    exact sub_eq_zero.mpr eq
  · have eq := equation _ _ NativeGoldArithmetic.add_value _ _ _ facts.output _ _ _
      (accurate 0 lane) (accurate 4 lane) (accurate 3 lane)
    simp only [residual,ite_true,NativeGoldNttCompressionRounds.fold_sub,NativeGoldNttCompressionRounds.fold_add,
      Pi.sub_apply,Pi.add_apply,Pi.zero_apply]
    exact sub_eq_zero.mpr eq

/-- On an actual accumulator verification, false arithmetic entails a false
base opening or four roots of one nonzero round polynomial. -/
theorem accepted_cases {M : Type} (s : Tables) (ctx : NativeGoldAccumulatorProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (work : NativeGoldAccumulatorProgram.Prepared) (progress : NativeGoldNttRelationOpenings.Progress M)
    (verified : (OracleProgram.run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.1 =
      .verification work (.done progress))
    (width : work.queries.bound.first.parameters.width.val = 4)
    (size : work.queries.bound.first.parameters.numVariables.val = 19)
    (wrong : WrongArithmetic s) :
    let entries := work.queries.compression.entries
    let pairs := entries.map Prod.snd
    let nodes := NativePackedInterpolation.nodes NativeFields.goldilocksModulus
      (by decide : 2*4 ≤ NativeFields.goldilocksModulus)
    (∃ slot lane, returned ctx slot lane ≠ some (fold 4 pairs (slots s slot) 0 lane)) ∨
      ∃ which index e, entries[index]? = some e ∧
        NativeGoldNttCompressionLayout.Drawn world e.1
          (OracleProgram.run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.2 ∧
        let poly := NativeGoldNttCompressionRounds.polynomial nodes (pairs.length-index-1)
          (fold 4 (pairs.take index) (residual s which))
        poly ≠ 0 ∧ poly.natDegree ≤ 7 ∧ ∀ lane : Fin 4,
          poly.eval ((e.1.state.values[lane.val]?.getD 0 : ℕ) : Goldilocks) = 0 := by
  intro entries pairs nodes
  classical
  by_cases accurate : ∀ slot lane, returned ctx slot lane = some (fold 4 pairs (slots s slot) 0 lane)
  · right
    obtain ⟨which,cell,small,nonzeroCell⟩ := nonzero s wrong
    have facts := NativeGoldAccumulatorProgram.initialized ctx choose memory world work progress verified
    have count : pairs.length = 19 := by
      change (work.queries.compression.entries.map Prod.snd).length = 19
      rw [List.length_map,facts.draws,size]
    refine ⟨which,NativeGoldAccumulatorChallengeLayout.missed_table_roots ctx choose memory world work _ verified width
      (residual s which) ⟨cell,by simpa only [←count] using small,nonzeroCell⟩ ?_⟩
    exact folded_zero s ctx work pairs facts.origin.checked (facts.width.trans width) accurate which
  · push Not at accurate
    exact Or.inl accurate

open ConstructedGoldClassicalAccumulatorEntry in
/-- Each of the first four receipts uses the accumulator root at its exact
position in the proof payload, including when two roots are equal. -/
theorem accumulator_source_at {M : Type} (ctx : ConstructedGoldClassicalAccumulatorEntry.Context M)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (built : Built) (computed : build ctx prior = some built)
    (i : Fin 4) (src : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)
    (atSlot : built.sources.val[i.val]? = some src) :
    src.parameters = parameters ctx ⟨6+i.val,by have := i.isLt; omega⟩ ∧
      ctx.radix.ntt.proof.payload.sources.accumulators.val[i.val]? = some src.root := by
  have facts := build_spec ctx prior built computed
  obtain ⟨_,_,_,_,_,_,sources⟩ := facts.2.1
  have size : built.accumulators.length = 4 := by simpa using facts.1.length_eq.symm
  have bound : i.val < built.accumulators.length := by rw [size]; exact i.isLt
  rw [sources,List.getElem?_append_left bound,List.getElem?_eq_getElem bound] at atSlot
  cases Option.some.inj atSlot
  apply accumulator_spec
  have linked := facts.1.get (i := i.val) (by simp) bound
  simp only [List.get_eq_getElem,List.getElem_finRange] at linked
  convert linked using 2
  exact Fin.ext rfl

open ConstructedGoldClassicalAccumulatorEntry in
/-- The fifth receipt has the external-product coefficient root selected by
the native digit count. -/
theorem external_source_at {M : Type} (ctx : ConstructedGoldClassicalAccumulatorEntry.Context M)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (built : Built) (computed : build ctx prior = some built)
    (src : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)
    (atSlot : built.sources.val[4]? = some src) :
    src.parameters = parameters ctx 0 ∧
      ctx.radix.ntt.proof.payload.sources.coefficients.val[2*prior.built.digits.val]? = some src.root := by
  have facts := build_spec ctx prior built computed
  obtain ⟨co,a,b,root,_,_,sources⟩ := facts.2.1
  have size : built.accumulators.length = 4 := by simpa using facts.1.length_eq.symm
  rw [sources,List.getElem?_append_right (by omega),size] at atSlot
  change some _ = some src at atSlot
  cases Option.some.inj atSlot
  exact ⟨rfl,root⟩

open ConstructedGoldClassicalAccumulatorEntry ConstructedGoldPbsBlindSplit in
/-- Bind every arithmetic candidate to the main-role source in the standard
PBS payload, with the calibrated eight-digit decomposition. -/
theorem standard_sources {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (built : Built)
    (computed : build (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator prior = some built)
    (digits : prior.built.digits.val = 8) (dummy : NativeRootMessage.Digest)
    (world : InputIndexedOracle.World) (history : List NativeTranscript.Observation)
    (slot : Fin 5) (src : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)
    (found : built.sources.val[slot.val]? = some src) :
    src.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients ∧
      slots (tables dummy world history ctx) slot =
        table ctx.bundle dummy history (contextDigest ctx.bundle world,src.root) 4 := by
  let parent := (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator
  have first (i : Fin 4) (h : built.sources.val[i.val]? = some src) :
      src.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients ∧
      rootTable ctx.bundle dummy world history ctx.proof.payload.sources.accumulators.val i.val =
        table ctx.bundle dummy history (contextDigest ctx.bundle world,src.root) 4 := by
    obtain ⟨role,root⟩ := accumulator_source_at parent prior built computed i src h
    constructor
    · rw [role]
      fin_cases i <;> rfl
    · change ctx.proof.payload.sources.accumulators.val[i.val]? = some src.root at root
      unfold rootTable
      rw [List.getD_eq_getElem?_getD,root,Option.getD_some]
  fin_cases slot
  · exact first 0 found
  · exact first 1 found
  · exact first 2 found
  · exact first 3 found
  · obtain ⟨role,root⟩ := external_source_at parent prior built computed src found
    refine ⟨role,?_⟩
    rw [digits] at root
    change ctx.proof.payload.sources.coefficients.val[16]? = some src.root at root
    change table _ _ _ (_,List.getD _ 16 dummy) 4 = _
    rw [List.getD_eq_getElem?_getD,root,Option.getD_some]

open ConstructedGoldClassicalAccumulatorEntry ConstructedGoldPbsBlindSplit in
/-- The full-history table used in the arithmetic test is the table named by
the serialized binding at the same position. -/
theorem bound_slot {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (built : Built)
    (computed : build (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator prior = some built)
    (digits : prior.built.digits.val = 8) (dummy : NativeRootMessage.Digest)
    (world : InputIndexedOracle.World) (history : List NativeTranscript.Observation)
    (parent : NativeTranscript.Transcript) (bound : NativeGoldAccumulatorWire.Bound)
    (success : (OracleProgram.run (NativeGoldAccumulatorWire.binding parent built.shape built.initial built.final built.sources) world).run.1 = some bound)
    (slot : Fin 5) :
    (bound.keys.val.map (fun key => table ctx.bundle dummy history key 4))[slot.val]? =
      some (slots (tables dummy world history ctx) slot) := by
  let acc := (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator
  have keys := NativeGoldAccumulatorOwnerCut.bound_keys acc prior built computed parent world bound success
  have size := congrArg List.length (build_parameters acc prior built computed)
  simp only [List.length_map,List.length_cons,List.length_nil] at size
  have inside : slot.val < built.sources.val.length := by have := slot.isLt; omega
  have found := List.getElem?_eq_getElem inside
  have source := (standard_sources ctx prior built computed digits dummy world history slot _ found).2
  rw [keys,List.getElem?_map,List.getElem?_map,found,Option.map_some,Option.map_some,source]
  rfl

/-- Residual computed directly from the accumulator binding's ordered source tables. -/
def boundResidual (sources : List Flat) (output : Bool) : Flat :=
  if output then sources.getD 3 0 - (sources.getD 0 0 + sources.getD 4 0)
  else sources.getD 2 0 - (sources.getD 1 0 - sources.getD 0 0)

theorem boundResidual_eq (sources : List Flat) (s : Tables)
    (bound : ∀ i : Fin 5, sources[i.val]? = some (slots s i)) (which : Bool) :
    boundResidual sources which = residual s which := by
  have atSlot (i : Fin 5) : sources.getD i.val 0 = slots s i := by
    rw [List.getD_eq_getElem?_getD,bound,Option.getD_some]
  have h0 : sources.getD 0 0 = s.input := atSlot 0
  have h1 : sources.getD 1 0 = s.product := atSlot 1
  have h2 : sources.getD 2 0 = s.difference := atSlot 2
  have h3 : sources.getD 3 0 = s.output := atSlot 3
  have h4 : sources.getD 4 0 = s.external := atSlot 4
  cases which
  · exact congrArg₂ (· - ·) h2 (congrArg₂ (· - ·) h1 h0)
  · exact congrArg₂ (· - ·) h3 (congrArg₂ (· + ·) h0 h4)

/-- Round polynomial reconstructed from the five bound sources and only
the challenge pairs preceding the selected read. -/
def roundTest (which : Bool) (index : ℕ) (_ : NativeGoldAccumulatorWire.Shape)
    (_ _ : NativeLookupRequestWire.Row) (sources : List Flat) (previous : List Pair) :
    Polynomial Goldilocks :=
  NativeGoldNttCompressionRounds.polynomial
    (NativePackedInterpolation.nodes NativeFields.goldilocksModulus (by decide : 2*4 ≤ NativeFields.goldilocksModulus))
    (19-index-1) (fold 4 previous (boundResidual sources which))

/-- With the five arithmetic sources bound, a false accepted relation yields a completed
public opening error or a recorded four-lane polynomial miss. -/
theorem public_cases {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle)
    (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation) (s : Tables) (ctx : NativeGoldAccumulatorProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (work : NativeGoldAccumulatorProgram.Prepared) (progress : NativeGoldNttRelationOpenings.Progress M)
    (verified : (OracleProgram.run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.1 =
      .verification work (.done progress))
    (width : work.queries.bound.first.parameters.width.val = 4)
    (size : work.queries.bound.first.parameters.numVariables.val = 19)
    (sourceAt : ∀ (slot : Fin 5) src, ctx.sources.val[slot.val]? = some src →
      src.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients ∧ slots s slot =
        ConstructedGoldPbsBlindSplit.table bundle dummy history
          (ConstructedGoldPbsBlindSplit.contextDigest bundle world,src.root) 4)
    (wrong : WrongArithmetic s) :
    let entries := work.queries.compression.entries
    let pairs := entries.map Prod.snd
    let nodes := NativePackedInterpolation.nodes NativeFields.goldilocksModulus
      (by decide : 2*4 ≤ NativeFields.goldilocksModulus)
    (∃ r ∈ progress.receipts, r.call.index < 5 ∧
      let runtime := r.call.context ctx.tables ctx.fieldFuel r.before
      ∃ prepared, ConstructedGoldNativeOpening.PublicWrong bundle .coefficients runtime dummy world r.work prepared history) ∨
      ∃ which index e, entries[index]? = some e ∧
        NativeGoldNttCompressionLayout.Drawn world e.1
          (OracleProgram.run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.2 ∧
        let poly := NativeGoldNttCompressionRounds.polynomial nodes (pairs.length-index-1)
          (fold 4 (pairs.take index) (residual s which))
        poly ≠ 0 ∧ poly.natDegree ≤ 7 ∧ ∀ lane : Fin 4,
          poly.eval ((e.1.state.values[lane.val]?.getD 0 : ℕ) : Goldilocks) = 0 := by
  rcases accepted_cases s ctx choose memory world work progress verified width size wrong with
    ⟨slot,lane,different⟩ | roots
  · obtain ⟨r,member,index,failure⟩ := opening_error bundle s dummy ctx choose memory world work progress
      verified history width slot lane (sourceAt slot) different
    exact Or.inl ⟨r,member,by rw [index]; exact slot.isLt,failure⟩
  · exact Or.inr roots

open ConstructedGoldClassicalStandardEntry (original program)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPbsParameters (retained)
open OracleProgram (run)

/-- A completed PBS run records all observations of its accumulator subcall in order. -/
theorem accumulator_observed {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : Prefix M) (result : NativeGoldKeySwitchProgram.Outcome M)
    (computed : (run (program ctx memory) world).run.1 = .verification prior result) :
    let parent := (original ctx).monomial.accumulator
    let native := ConstructedGoldClassicalAccumulatorEntry.nativeContext parent prior.prior.built prior.prior.radix
    (run (NativeGoldAccumulatorProgram.program native ctx.batch prior.prior.radix.memory) world).run.2.Sublist
      (run (program ctx memory) world).run.2 := by
  intro parent native
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin (original ctx).monomial memory world prior.prior prior.context _ actual.1
  have acc := ConstructedGoldClassicalAccumulatorEntry.program_origin parent memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have sub : (run (NativeGoldAccumulatorProgram.program native ctx.batch prior.prior.radix.memory) world).run.2.Sublist
      (run (ConstructedGoldClassicalAccumulatorEntry.program parent memory) world).run.2 := by
    simp only [ConstructedGoldClassicalAccumulatorEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind,
      acc.1,ConstructedGoldClassicalAccumulatorEntry.afterRadix,acc.2.1,OracleProgram.run,
      CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact List.sublist_append_right _ _
  have mono : (run (ConstructedGoldClassicalAccumulatorEntry.program parent memory) world).run.2.Sublist
      (run (ConstructedGoldClassicalMonomialEntry.program (original ctx).monomial memory) world).run.2 := by
    simp only [ConstructedGoldClassicalMonomialEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  apply (sub.trans mono).trans
  unfold program ConstructedGoldClassicalKeySwitchEntry.program
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
  exact List.sublist_append_left _ _

/-- A false accumulator arithmetic relation in a completed standard PBS execution
has a wrong public opening or a four-root witness in that execution's accumulator call. -/
theorem standard_cases {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : InputIndexedOracle.World) (prior : Prefix Memory) (reached : Reached Memory)
    (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation)
    (wrong : WrongArithmetic (ConstructedGoldPbsBlindSplit.tables dummy world history ctx)) :
    let native := ConstructedGoldClassicalAccumulatorEntry.nativeContext (original ctx).monomial.accumulator prior.prior.built prior.prior.radix
    (∃ r ∈ prior.prior.progress.receipts, r.call.index < 5 ∧
      let runtime := r.call.context native.tables native.fieldFuel r.before
      ∃ prepared, ConstructedGoldNativeOpening.PublicWrong ctx.bundle .coefficients runtime dummy world r.work prepared history) ∨
      ∃ (which : Bool) (index : Fin 19) (a : NativeGoldAccumulatorChallengeBinding.At Memory index.val),
        a.world = world ∧ a.work = prior.prior.work ∧
        (run (NativeGoldAccumulatorProgram.program a.ctx a.choose a.memory) a.world).run.2.Sublist
          (run (program ctx memory) world).run.2 ∧
        NativeGoldNttCompressionLayout.Drawn world a.entry.1 (run (program ctx memory) world).run.2 ∧
        let poly := a.difference (NativeGoldAccumulatorOwnerCut.readTables ctx.bundle dummy (roundTest which index.val)) history
        poly ≠ 0 ∧ poly.natDegree ≤ 7 ∧ ∀ lane : Fin 4,
          poly.eval ((a.entry.1.state.values[lane.val]?.getD 0 : ℕ) : Goldilocks) = 0 := by
  let first := (original ctx).monomial.accumulator.radix.ntt
  let before := prior.prior.prior
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin (original ctx).monomial memory world prior.prior prior.context _ actual.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin (original ctx).monomial.accumulator memory world before prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have radix := ConstructedGoldClassicalRadixEntry.program_origin (original ctx).monomial.accumulator.radix memory world before prior.prior.shape
    prior.prior.ntt (.done prior.prior.radix) accumulator.1
  have ntt := ConstructedGoldClassicalNttEntry.program_origin first memory world before prior.prior.shape (.done prior.prior.ntt) radix.1
  have construction := ConstructedGoldClassicalPbsEntry.program_origin first.bundle first.id first.lutStep first.repetitions first.binary first.switching
    first.statement first.proof first.runtime first.single memory world before.profile _ ntt.1
  have outer := NativeGoldClassicalPbsEntry.program_origin before.profile (retained first.bundle)
    (ConstructedGoldClassicalPbsEntry.expected first.id first.lutStep first.repetitions first.binary first.switching)
    first.statement first.proof first.runtime first.single memory world before.parent before.inputs _ construction.2
  have inner := NativeGoldPbsHadamardEntry.program_origin (retained first.bundle) _ first.statement first.proof.payload
    (NativeGoldClassicalPbsEntry.execution first.runtime before.parent) first.single memory world before.binding before.keys before.built _ outer.2.2.2.2.2.2.2
  obtain ⟨length,digits,decomposed,_,_,constructed⟩ := inner.2.1
  have matched : NativeGoldPbsHadamardEntry.input (retained first.bundle)
      (ConstructedGoldClassicalPbsEntry.expected first.id first.lutStep first.repetitions first.binary first.switching).inner
      first.proof.payload.sources length = ConstructedGoldPbsHadamardContext.input first.bundle 8 first.repetitions
        first.proof.payload.sources.evaluations first.binary.roots :=
    ConstructedGoldPbsHadamardEntry.original_input first.bundle first.lutStep first.repetitions first.binary first.switching
      first.proof.payload.sources length digits decomposed
  rw [matched] at constructed
  have count := ConstructedGoldPbsHadamardContext.digits_eight first.bundle first.repetitions
    first.proof.payload.sources.evaluations first.binary.roots _ before.built constructed
  let parent := (original ctx).monomial.accumulator
  have facts := NativeGoldAccumulatorProgram.initialized _ _ _ _ _ _ accumulator.2.2
  have width := (ConstructedGoldClassicalAccumulatorEntry.initialized_lanes parent memory world _ _ _ _ _ _ _ monomial.1).1
  have size := (ConstructedGoldClassicalAccumulatorEntry.initialized_queries parent memory world _ _ _ _ _ _ _ monomial.1).1
  have casesAt := public_cases ctx.bundle dummy history _ _ _ _ world _ _ accumulator.2.2
    (facts.width.symm.trans width) (facts.draws.symm.trans size)
    (standard_sources ctx before prior.prior.built accumulator.2.1 count dummy world history) wrong
  rcases casesAt with opening | ⟨which,index,e,atIndex,drawn,roots⟩
  · exact Or.inl opening
  · let native := ConstructedGoldClassicalAccumulatorEntry.nativeContext parent prior.prior.built prior.prior.radix
    have framed := (ConstructedGoldClassicalRadixFullFrames.initialized_full (original ctx) memory world prior reached _ computed).1
    have dimension := (ConstructedGoldClassicalAccumulatorEntry.initialized_shape parent memory world _ _ _ _ _ _ monomial.1).1
    let a : NativeGoldAccumulatorChallengeBinding.At Memory index :=
      ⟨native,ctx.batch,prior.prior.radix.memory,world,prior.prior.work,.done prior.prior.progress,accumulator.2.2,
        framed,dimension.le,facts.width.symm.trans width,e,atIndex⟩
    have small := (List.getElem?_eq_some_iff.mp atIndex).1
    rw [size] at small
    have observed := accumulator_observed ctx memory world prior _ computed
    refine Or.inr ⟨which,⟨index,small⟩,a,rfl,rfl,observed,drawn.mono observed,?_⟩
    have bound := bound_slot ctx before prior.prior.built accumulator.2.1 count dummy world history
      prior.prior.radix.parent prior.prior.work.queries.bound facts.origin.bound
    have same := boundResidual_eq _ _ bound which
    simpa only [a,NativeGoldAccumulatorChallengeBinding.At.difference,NativeGoldAccumulatorChallengeBinding.At.previous,NativeGoldAccumulatorOwnerCut.readTables,roundTest,same,List.length_map,size,List.map_take] using roots

end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorArithmeticMiss
