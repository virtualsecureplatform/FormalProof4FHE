module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsOpeningWork
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsAlgebraicExposure
public import FormalProof4FHE.HasteBoots.FirstReadMissKernel
public import FormalProof4FHE.HasteBoots.NativeRootMentionSize
@[expose] public section

/-! The equality-point disjunct of the ZeroCheck residual of the calibrated
native Goldilocks PBS verifier is charged to specified work. For a view in
the machine history, the candidate relation is a member of a slice family
computed at the first read of the equality stream from the earlier
observations and the stream input: the candidate table is the common decoder
at a source key mentioned by that input with the owner log already selected
before the read, and the two public extraction tables are read from the input
by an arbitrary decoder `decode`. `FirstReadMissKernel` bounds the event for
all tapes and horizons; no hash event is used.

Claimed: the bound for `AlgebraicCase` and the partial union bound with the
smaller `Residual`, for every `decode`. Not claimed: any bound for `Residual`,
which keeps the wrong claimed accumulator, the increment event, the
equality-point event when the coefficient key is not mentioned by the parent
transcript (`Unmentioned`) or when `decode` does not return the two public
tables (`Undecoded`), the first-round hiding event and the tail-round root
event. No decoder is constructed here. `decoding` remains a free parameter. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsAlgebraicWork
open ConstructedGoldPbsExperiment (Run Decoding WrongOutput publicFields claimedOutput)
open ConstructedGoldPbsStageSplit (BlindResidual)
open ConstructedGoldPbsAmbientSplit (View candidate IncrementResidual)
open ConstructedGoldPbsAlgebraicExposure (EqualityResidual HidingResidual TailResidual)
open ConstructedGoldPbsOpeningWork (OpeningCase targetOrigin)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open ConstructedGoldClassicalExtractionObligations (nativeContext)
open ConstructedGoldClassicalExtractionOrigin (context)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work shape)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPcsWorkers (Prepared)
open NativeGoldPackedShape (Admitted)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeFieldRepresentation (GoldWord)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World law)
open OracleProgram (Program run runPrefix)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

/-- Final-coefficient parameters of the bundle. -/
abbrev parameters (bundle : Bundle) := ClassicalGoldRoleBundle.parameters bundle .finalCoefficients

/-- ZeroCheck shape of the final extraction. -/
abbrev stage (bundle : Bundle) := NativeGoldMonomialWire.productShape (parameters bundle)

abbrev back (bundle : Bundle) := (parameters bundle).numVariables.val-(parameters bundle).leftVariables.val

abbrev Table (bundle : Bundle) :=
  Fin (2^(parameters bundle).leftVariables.val) → Fin (parameters bundle).code.messageLength.val →
    Fin (parameters bundle).width.val → Goldilocks

/-- The three extraction factors from a rectangular source table and the raw
words of the two public tables. -/
def source (bundle : Bundle) (length : (parameters bundle).code.messageLength.val = 2^back bundle) (table : Table bundle)
    (mask target : List GoldWord) : Fin (stage bundle).numFactors.val → ℕ → Fin (stage bundle).width.val → Goldilocks :=
  fun factor =>
    if factor.val = 0 then NativeGoldTailSource.extend _ ((parameters bundle).leftVariables.val+back bundle)
      (QueryRectangularNativeMeaning.source (parameters bundle) (back bundle) length table)
    else if factor.val = 1 then
      NativeGoldPackedMeaning.value ⟨(parameters bundle).leftVariables.val+back bundle,(parameters bundle).width.val,mask⟩
    else NativeGoldPackedMeaning.value ⟨(parameters bundle).leftVariables.val+back bundle,(parameters bundle).width.val,target⟩

theorem source_cast {factors width len mid n : ℕ} (first : len = mid) (second : mid = n)
    (table : MatrixFold.Cube n → Fin width → Goldilocks) (mask target : List GoldWord) :
    (fun factor : Fin factors => if factor.val = 0 then
        NativeGoldTailSource.extend width len (QueryReindex.source first (QueryReindex.source second table))
      else if factor.val = 1 then NativeGoldPackedMeaning.value ⟨len,width,mask⟩
      else NativeGoldPackedMeaning.value ⟨len,width,target⟩) =
    (fun factor : Fin factors => if factor.val = 0 then NativeGoldTailSource.extend width n table
      else if factor.val = 1 then NativeGoldPackedMeaning.value ⟨n,width,mask⟩
      else NativeGoldPackedMeaning.value ⟨n,width,target⟩) := by
  cases first
  cases second
  rfl

open Classical in
/-- Slice tables available at a first read: one for each source key directly
mentioned by the input, decoded with the owner log selected so far, and with
the two public tables read from the input by `decode`. -/
def family (bundle : Bundle) (dummy : Digest) (decode : Input → Option (List GoldWord × List GoldWord)) :
    FirstReadMissKernel.Family (stage bundle).width.val ((stage bundle).numVariables.val-1) :=
  fun history input =>
    if admitted : Admitted (stage bundle) then
      if length : (parameters bundle).code.messageLength.val = 2^back bundle then
        match decode input with
        | none => []
        | some tables => (NativeParentLedger.direct input).map (fun key =>
            NativeGoldSingleEqualityValues.slices (stage bundle) admitted (source bundle length
              (GoldCommonSourceTable.rectangular (parameters bundle) (targetOrigin bundle).primitive (targetOrigin bundle).capacity
                dummy key.1 key.2 (SourceHistoryOwnerLog.selected history key.1 key.2) radius) tables.1 tables.2))
      else []
    else []

theorem family_size (bundle : Bundle) (dummy : Digest) (decode : Input → Option (List GoldWord × List GoldWord))
    (history : List Observation) (input : Input) : (family bundle dummy decode history input).length ≤ input.length := by
  unfold family
  split
  · split
    · split
      · exact Nat.zero_le _
      · rw [List.length_map]
        exact NativeRootMentionSize.direct_size input
    · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- The per-member rate of the family is at most `1/2^240`. -/
theorem rate_le (bundle : Bundle) :
    FirstReadMissKernel.rate (stage bundle).width.val ((stage bundle).numVariables.val-1) ≤ 1/(2 : ENNReal)^240 := by
  have geometry := ClassicalGoldRoleBundle.stage_geometry bundle .finalCoefficients
  have width : (stage bundle).width.val = 4 := geometry.2.1
  have arity : (stage bundle).numVariables.val-1 = 8 := by
    have vars : (stage bundle).numVariables.val = 9 := geometry.1
    omega
  unfold FirstReadMissKernel.rate
  rw [width,arity,Nat.cast_ofNat]
  exact NativeGoldEqualityVectorLaw.production_rate

/-- The coefficient key of the view is not mentioned by the parent transcript
of the extraction. -/
def Unmentioned {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) {prepared : Prepared} {history : List Observation}
    (view : View dummy (original ctx) world prior reached work prepared history) : Prop :=
  (view.context,work.terminal.source.root) ∉ NativeParentLedger.direct (nativeContext (original ctx) prior reached).parent.input

/-- `decode` does not return the two public extraction tables on the input of
an equality stream of the run. -/
def Undecoded {Memory : Type} (decode : Input → Option (List GoldWord × List GoldWord))
    (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) : Prop :=
  let native := nativeContext (original ctx) prior reached
  ∃ draw points, NativeGoldSingleEqualityData.Facts world native.parent (shape native) work.machine.inner draw points ∧
    decode (fieldPhase draw.request).pending.input ≠ some (work.tables.1.values,work.tables.2.values)

/-- The equality-point event of a view in an ambient history, with a
mentioned key and decoded tables, is a kernel event of the ambient program. -/
theorem equality_event {Memory A : Type} (dummy : Digest) (decode : Input → Option (List GoldWord × List GoldWord))
    (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory) (world : World) (outer : Program A)
    (observed : (run (program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : Prepared} (view : View dummy (original ctx) world prior reached work prepared (run outer world).run.2)
    (failed : EqualityResidual dummy ctx memory world prior reached work progress computed view)
    (mentioned : ¬Unmentioned dummy ctx world prior reached work view)
    (decoded : ¬Undecoded decode ctx world prior reached work) :
    FirstReadMissKernel.Event (family ctx.bundle dummy decode) outer world := by
  obtain ⟨admitted,points,count,widths,stored,miss⟩ := failed
  obtain ⟨draw,otherPoints,facts,⟨first⟩,kept,event⟩ := ConstructedGoldPbsAlgebraicExposure.ambient (original ctx) memory world outer
    observed prior reached work progress computed (by change 5 ≤ 20; decide +kernel)
  have tables : decode (fieldPhase draw.request).pending.input = some (work.tables.1.values,work.tables.2.values) :=
    Classical.not_not.mp (fun wrong => decoded ⟨draw,otherPoints,facts,wrong⟩)
  have key : (view.context,work.terminal.source.root) ∈ NativeParentLedger.direct (fieldPhase draw.request).pending.input :=
    kept.subset (Classical.not_not.mp mentioned)
  have length : (parameters ctx.bundle).code.messageLength.val = 2^back ctx.bundle :=
    (SingleOpeningExtractedTableMeaning.prepared_dimensions (context (original ctx) prior reached work) world prepared view.prepared).2
  have accepted : Admitted (stage ctx.bundle) := admitted
  have missed : FirstReadMissKernel.Missed (NativeGoldSingleEqualityValues.slices (stage ctx.bundle) accepted
      (NativeGoldExtractionRecovery.original (nativeContext (original ctx) prior reached) work
        (candidate dummy (original ctx) memory world prior reached work progress computed view radius)))
      (fieldPhase draw.request).pending.input world :=
    FirstReadMissKernel.missed_of_phase _ (fieldPhase draw.request) world rfl (event admitted _ points count widths stored miss)
  refine ⟨_,first,_,?_,missed⟩
  have owner : SourceHistoryOwnerLog.selected (run outer world).run.2 view.context work.terminal.source.root = view.log :=
    NativeGoldSingleSourceMeaning.View.selected_log view
  have frozen : SourceHistoryOwnerLog.selected (run outer world).run.2 view.context work.terminal.source.root =
      SourceHistoryOwnerLog.selected (runPrefix first.position outer world).run.2 view.context work.terminal.source.root :=
    ProgramSourceReadCut.resolved dummy first (view.context,work.terminal.source.root) (by
      rw [← ProgramSourceReadCut.sourceKeys_eq_native]
      exact (ProgramSourceReadCut.direct_sourceKeys _ _).subset key)
  have table : GoldCommonSourceTable.rectangular (parameters ctx.bundle) (targetOrigin ctx.bundle).primitive
      (targetOrigin ctx.bundle).capacity dummy view.context work.terminal.source.root
      (SourceHistoryOwnerLog.selected (runPrefix first.position outer world).run.2 view.context work.terminal.source.root) radius =
      view.table radius := by
    rw [← frozen,owner,NativeGoldSingleSelectedTable.view_table view radius]
    rfl
  have same : NativeGoldExtractionRecovery.original (nativeContext (original ctx) prior reached) work
      (candidate dummy (original ctx) memory world prior reached work progress computed view radius) =
      source ctx.bundle length (view.table radius) work.tables.1.values work.tables.2.values :=
    source_cast (factors := (stage ctx.bundle).numFactors.val) (width := (parameters ctx.bundle).width.val)
      (congrArg List.length (ConstructedGoldClassicalExtractionSource.initialized_models (original ctx) memory world prior reached
        work progress computed)).symm
      ((SingleOpeningRectangularData.query_length (context (original ctx) prior reached work) world prepared view.prepared).trans
        (SingleOpeningExtractedTableMeaning.prepared_dimensions (context (original ctx) prior reached work) world prepared
          view.prepared).1)
      (QueryRectangularNativeMeaning.source (parameters ctx.bundle) (back ctx.bundle) length (view.table radius))
      work.tables.1.values work.tables.2.values
  unfold family
  rw [dite_eq_left accepted,dite_eq_left length,tables]
  apply List.mem_map.mpr
  refine ⟨(view.context,work.terminal.source.root),key,?_⟩
  change NativeGoldSingleEqualityValues.slices (stage ctx.bundle) accepted (source ctx.bundle length
    (GoldCommonSourceTable.rectangular (parameters ctx.bundle) (targetOrigin ctx.bundle).primitive (targetOrigin ctx.bundle).capacity
      dummy view.context work.terminal.source.root
      (SourceHistoryOwnerLog.selected (runPrefix first.position outer world).run.2 view.context work.terminal.source.root) radius)
    work.tables.1.values work.tables.2.values) = _
  rw [table,same]

/-- At some horizon the machine history contains an accepted calibrated run
and a source view whose candidate relation misses the equality points, with
the coefficient key mentioned by the parent transcript and the public tables
returned by `decode`. -/
def AlgebraicCase (Memory : Type) (bundle : Bundle) (decode : Input → Option (List GoldWord × List GoldWord))
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest)
    (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
      (computed : (run (program witness.ctx witness.memory) execution.2).run.1 =
        .verification prior (.verification reached (.verification work (.done progress))))
      (prepared : Prepared)
      (view : View dummy (original witness.ctx) execution.2 prior reached work prepared
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2),
      EqualityResidual dummy witness.ctx witness.memory execution.2 prior reached work progress computed view ∧
        ¬Unmentioned dummy witness.ctx execution.2 prior reached work view ∧
        ¬Undecoded decode witness.ctx execution.2 prior reached work

/-- The algebraic case is a kernel event of the machine at the same horizon. -/
theorem algebraicCase_event (Memory : Type) (bundle : Bundle) (decode : Input → Option (List GoldWord × List GoldWord))
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest)
    (execution : Tape × World) (failed : AlgebraicCase Memory bundle decode code publicData privateData dummy execution) :
    ∃ fuel, FirstReadMissKernel.Joint (family bundle dummy decode) code publicData privateData fuel execution := by
  obtain ⟨fuel,⟨ctx,calibrated,memory,_,observed⟩,prior,reached,work,progress,computed,prepared,view,equality,mentioned,decoded⟩ := failed
  subst calibrated
  exact ⟨fuel,equality_event dummy decode ctx memory execution.2 _ observed prior reached work progress computed view
    equality mentioned decoded⟩

/-- The algebraic case is charged to expected specified work; no hash event is excluded. -/
theorem algebraicCase_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle)
    (decode : Input → Option (List GoldWord × List GoldWord)) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | AlgebraicCase Memory bundle decode code publicData privateData dummy execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * (1/(2 : ENNReal)^240) :=
  (measure_mono (fun execution failed =>
    algebraicCase_event Memory bundle decode code publicData privateData dummy execution failed)).trans
    ((FirstReadMissKernel.lifetime_bound (family bundle dummy decode) (family_size bundle dummy decode) coins code publicData
      privateData dummy).trans (mul_le_mul' le_rfl (rate_le bundle)))

/-- Everything not yet bounded: a wrong-output witness at a horizon with a
wrong claimed accumulator, or, for a source view of the machine history, the
increment event, the equality-point event with an unmentioned key or with
undecoded public tables, the first-round hiding event or the tail-round root
event. -/
def Residual (Memory : Type) (bundle : Bundle) (decoding : Decoding) (decode : Input → Option (List GoldWord × List GoldWord))
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest)
    (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, decoding (publicFields witness.ctx) reference ∧ claimedOutput witness.ctx.statement ≠ reference.output ∧
      ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
        (computed : (run (program witness.ctx witness.memory) execution.2).run.1 =
          .verification prior (.verification reached (.verification work (.done progress)))),
        BlindResidual witness.ctx reference ∨
          ∃ (prepared : Prepared)
            (view : View dummy (original witness.ctx) execution.2 prior reached work prepared
              (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2),
            SourceHistoryOwnerLog.selected (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
              view.context work.terminal.source.root = view.log ∧
            (IncrementResidual dummy witness.ctx witness.memory execution.2 prior reached work progress computed view reference ∨
              (EqualityResidual dummy witness.ctx witness.memory execution.2 prior reached work progress computed view ∧
                Unmentioned dummy witness.ctx execution.2 prior reached work view) ∨
              (EqualityResidual dummy witness.ctx witness.memory execution.2 prior reached work progress computed view ∧
                Undecoded decode witness.ctx execution.2 prior reached work) ∨
              HidingResidual dummy witness.ctx witness.memory execution.2 prior reached work progress computed view ∨
              TailResidual dummy witness.ctx witness.memory execution.2 prior reached work progress computed view)

/-- Every wrong-output execution is a machine-history hash failure, an
opening case outside it, an algebraic case, or residual. -/
theorem wrongOutput_cases (Memory : Type) (bundle : Bundle) (decoding : Decoding)
    (decode : Input → Option (List GoldWord × List GoldWord)) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : WrongOutput Memory bundle decoding code publicData privateData execution) :
    (∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      (OpeningCase Memory bundle code publicData privateData dummy execution ∧
        ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      AlgebraicCase Memory bundle decode code publicData privateData dummy execution ∨
      Residual Memory bundle decoding decode code publicData privateData dummy execution := by
  rcases ConstructedGoldPbsOpeningWork.wrongOutput_cases Memory bundle decoding code publicData privateData dummy execution failed with
    root | opening | rest
  · exact Or.inl root
  · exact Or.inr (Or.inl opening)
  · obtain ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,blind | source⟩ := rest
    · exact Or.inr (Or.inr (Or.inr ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,Or.inl blind⟩))
    · obtain ⟨prepared,view,selected,increment | algebraic⟩ := source
      · exact Or.inr (Or.inr (Or.inr ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,
          Or.inr ⟨prepared,view,selected,Or.inl increment⟩⟩))
      · rcases ConstructedGoldPbsAlgebraicExposure.algebraic_cases dummy witness.ctx witness.memory execution.2 prior reached work
            progress computed view algebraic with equality | hidden | tail
        · by_cases unmentioned : Unmentioned dummy witness.ctx execution.2 prior reached work view
          · exact Or.inr (Or.inr (Or.inr ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,
              Or.inr ⟨prepared,view,selected,Or.inr (Or.inl ⟨equality,unmentioned⟩)⟩⟩))
          · by_cases undecoded : Undecoded decode witness.ctx execution.2 prior reached work
            · exact Or.inr (Or.inr (Or.inr ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,
                Or.inr ⟨prepared,view,selected,Or.inr (Or.inr (Or.inl ⟨equality,undecoded⟩))⟩⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨fuel,witness,prior,reached,work,progress,computed,prepared,view,
                equality,unmentioned,undecoded⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,
            Or.inr ⟨prepared,view,selected,Or.inr (Or.inr (Or.inr (Or.inl hidden)))⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,
            Or.inr ⟨prepared,view,selected,Or.inr (Or.inr (Or.inr (Or.inr tail)))⟩⟩))

/-- Shared-hash rate, calibrated single-opening rate and equality-point rate:
`1/2^159 + (17/2^141 + 1/2^255) + 1/2^240`. -/
def rate : ENNReal := ConstructedGoldPbsOpeningWork.rate + 1/(2 : ENNReal)^240

theorem rate_eq : rate = 1/(2 : ENNReal)^159 + ((17 : ENNReal)/2^141 + 1/(2 : ENNReal)^255) + 1/(2 : ENNReal)^240 := rfl

/-- Partial union bound: the hash, opening and equality-point terms are
charged to expected specified work; no bound is claimed for the residual. -/
theorem wrongOutput_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (decoding : Decoding)
    (decode : Input → Option (List GoldWord × List GoldWord)) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | WrongOutput Memory bundle decoding code publicData privateData execution} ≤
      rate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (coins.prod law) {execution | Residual Memory bundle decoding decode code publicData privateData dummy execution} := by
  have cover : {execution | WrongOutput Memory bundle decoding code publicData privateData execution} ⊆
      {execution | ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ∪
        ({execution | OpeningCase Memory bundle code publicData privateData dummy execution ∧
            ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ∪
          ({execution | AlgebraicCase Memory bundle decode code publicData privateData dummy execution} ∪
            {execution | Residual Memory bundle decoding decode code publicData privateData dummy execution})) :=
    fun execution failed => wrongOutput_cases Memory bundle decoding decode code publicData privateData dummy execution failed
  apply (measure_mono cover).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add (PrivateCoinSharedHash.lifetime_bound coins code publicData privateData dummy)
    ((measure_union_le _ _).trans (add_le_add
      (ConstructedGoldPbsOpeningWork.openingCase_bound coins Memory bundle code publicData privateData dummy)
      ((measure_union_le _ _).trans (add_le_add
        (algebraicCase_bound coins Memory bundle decode code publicData privateData dummy) le_rfl))))).trans
  exact le_of_eq (by simp only [rate,ConstructedGoldPbsOpeningWork.rate,ConstructedGoldPbsResidualWork.rate]; ring)

/-- The same statement at the `2^128` scale of the neighbouring work theorems. -/
theorem wrongOutput_work_128 (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (decoding : Decoding)
    (decode : Input → Option (List GoldWord × List GoldWord)) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | WrongOutput Memory bundle decoding code publicData privateData execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^8 +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
        (2 : ENNReal)^128 * (coins.prod law)
          {execution | Residual Memory bundle decoding decode code publicData privateData dummy execution} := by
  have first : (2 : ENNReal)^128 * ConstructedGoldPbsOpeningWork.rate ≤ (2^8 : ENNReal)⁻¹ := by
    have split : (2 : ENNReal)^136 = 2^128 * 2^8 := by rw [← pow_add]
    apply (mul_le_mul' le_rfl ConstructedGoldPbsOpeningWork.rate_le).trans
    rw [one_div,split,ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  have second : (2 : ENNReal)^128 * (1/(2 : ENNReal)^240) = (2^112 : ENNReal)⁻¹ := by
    have split : (2 : ENNReal)^240 = 2^128 * 2^112 := by rw [← pow_add]
    rw [one_div,split,ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  calc
    _ ≤ (2 : ENNReal)^128 * (rate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (coins.prod law) {execution | Residual Memory bundle decoding decode code publicData privateData dummy execution}) :=
      mul_le_mul' le_rfl (wrongOutput_bound coins Memory bundle decoding decode code publicData privateData dummy)
    _ = ((2 : ENNReal)^128 * ConstructedGoldPbsOpeningWork.rate) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((2 : ENNReal)^128 * (1/(2 : ENNReal)^240)) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (2 : ENNReal)^128 * (coins.prod law)
          {execution | Residual Memory bundle decoding decode code publicData privateData dummy execution} := by
      simp only [rate]
      ring
    _ ≤ (2^8 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (2^112 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (2 : ENNReal)^128 * (coins.prod law)
          {execution | Residual Memory bundle decoding decode code publicData privateData dummy execution} :=
      add_le_add (add_le_add (mul_le_mul' first le_rfl) (le_of_eq (by rw [second]))) le_rfl
    _ = _ := by rw [div_eq_mul_inv,div_eq_mul_inv,mul_comm (2^8 : ENNReal)⁻¹,mul_comm (2^112 : ENNReal)⁻¹]

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsAlgebraicWork
