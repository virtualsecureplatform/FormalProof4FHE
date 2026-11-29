module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames
public import FormalProof4FHE.HasteBoots.GoldHistorySourceTable
public import FormalProof4FHE.HasteBoots.EqualityCollectorInputCongruence
@[expose] public section

/-! The public known-input opening uses the immutable source owner selected
at the first read of its compression query. A decoder may use the bound
context, root and selected log to compute its candidate table. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputCandidate
open NativeGoldKeySwitchInput (Context Work)
open NativeGoldKeySwitchReceiptSequence (Entry)
open NativeRootMessage (Digest)
open InputIndexedOracle (World)
open OracleProgram (Program run runPrefix)
noncomputable section

abbrev Decoder (arity width : ℕ) :=
  Digest → Digest → NativeRootFamilySourceSelection.Log →
    MatrixFold.Cube arity → Fin width → NativeFields.Goldilocks

def source {arity width : ℕ} (decoder : Decoder arity width)
    (context root : Digest) (history : List NativeTranscript.Observation) :
    MatrixFold.Cube arity → Fin width → NativeFields.Goldilocks :=
  decoder context root (SourceHistoryOwnerLog.selected history context root)

theorem source_native_table (parameters : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (primitive : GoldCommonSourceTable.Primitive parameters) (capacity : GoldCommonSourceTable.Capacity parameters)
    (dummy context root : Digest) (history : List NativeTranscript.Observation) (radius : ℕ)
    (geometry : GoldHistorySourceTable.Geometry parameters) :
    source (fun c r log => GoldCommonSourceTable.table parameters primitive capacity dummy c r log radius geometry)
      context root history =
      GoldHistorySourceTable.table parameters primitive capacity dummy context root history radius geometry := rfl

/-- Equality of the selected receipt-completed first-read packets fixes the
whole decoded input-role table and the reference words. -/
theorem source_on_fiber {A Memory : Type} (program : Program A)
    {arity width : ℕ} (decoder : Decoder arity width) (dummy : Digest)
    (ctx otherCtx : Context) (single otherSingle : NativeGoldPcsProgram.Scheduler Memory)
    (memory otherMemory : Memory) (world other : World) (work otherWork : Work)
    (progress otherProgress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (otherComputed : (run (NativeGoldKeySwitchInput.program otherCtx otherSingle otherMemory) other).run.1 =
      .verification otherWork (.done otherProgress))
    (framed : NativeTranscriptFraming.Framed ctx.parent) (otherFramed : NativeTranscriptFraming.Framed otherCtx.parent)
    (size : ctx.table.values.length ≤ 2048) (otherSize : otherCtx.table.values.length ≤ 2048)
    (j : Fin (ctx.input.parameters 3).numVariables.val) (otherJ : Fin (otherCtx.input.parameters 3).numVariables.val)
    (selected otherSelected : Entry)
    (selectedAt : work.sampled.entries[j.val]? = some selected)
    (otherSelectedAt : otherWork.sampled.entries[otherJ.val]? = some otherSelected)
    (same : (NativeGoldKeySwitchSampling.phase selected.1.request).pending.input =
      (NativeGoldKeySwitchSampling.phase otherSelected.1.request).pending.input)
    (first : ProgramFirstStreamRead.First program world (NativeGoldKeySwitchSampling.phase selected.1.request).pending.input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run) :
    ctx.table.values = otherCtx.table.values ∧
      source decoder work.bound.context ctx.input.proof.input (run program world).run.2 =
      source decoder otherWork.bound.context otherCtx.input.proof.input (run program other).run.2 := by
  obtain ⟨_, context, root, reference⟩ := NativeGoldKeySwitchInputFrames.compression_reference_matches
    ctx otherCtx single otherSingle memory otherMemory world other work otherWork progress otherProgress
    computed otherComputed framed otherFramed size otherSize j otherJ selected otherSelected selectedAt otherSelectedAt same
  have logEq := NativeGoldKeySwitchInputFrames.compression_bound_owner_on_fiber program dummy ctx single memory
    world other work progress computed framed size j selected selectedAt first fiber
  refine ⟨reference, ?_⟩
  rw [←context, ←root]
  unfold source
  rw [logEq]

/-- The deviation between the decoded source and the public reference at
native cube addresses, before applying any compression matrices. -/
def difference {arity width : ℕ} (decoder : Decoder arity width) (context root : Digest)
    (history : List NativeTranscript.Observation)
    (words : List NativeFieldRepresentation.GoldWord) :
    MatrixFold.Cube arity → Fin width → NativeFields.Goldilocks :=
  fun cell =>
    source decoder context root history cell -
      NativeGoldPackedMeaning.value ⟨arity, width, words⟩
        (FlatMatrixFold.index arity cell).val

/-- For the actual packed ciphertext shape, the difference is exactly the
candidate minus the typed reference used in the original accepted claim. -/
theorem difference_eq_packed (columns lanes : ℕ) (decoder : Decoder (columns+1) (2^lanes))
    (context root : Digest) (history : List NativeTranscript.Observation)
    (words : List NativeFieldRepresentation.GoldWord) (size : words.length = 2*(2^(columns+lanes))) :
    difference decoder context root history words = fun cell =>
      source decoder context root history cell -
        KeySwitchExtraction.pack (c := columns) (lanes := lanes)
          (NativeGoldKeySwitchMeaning.cipher (2^(columns+lanes)) words size) cell := by
  have reference := (NativeGoldKeySwitchPacking.source_eq_native columns lanes words size).symm.trans
    (NativeGoldKeySwitchPacking.source_eq columns lanes words size)
  funext cell
  exact congrArg (fun value => source decoder context root history cell - value) (congrFun reference cell)

/-- With the same original source and matrix prefix, all native coordinates
entering the selected round are fixed on the receipt-completed fiber. -/
theorem incoming_on_fiber {A Memory : Type} (program : Program A)
    {arity width : ℕ} (decoder : Decoder arity width) (dummy : Digest)
    (ctx otherCtx : Context) (single otherSingle : NativeGoldPcsProgram.Scheduler Memory)
    (memory otherMemory : Memory) (world other : World) (work otherWork : Work)
    (progress otherProgress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (otherComputed : (run (NativeGoldKeySwitchInput.program otherCtx otherSingle otherMemory) other).run.1 =
      .verification otherWork (.done otherProgress))
    (observed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2.Sublist (run program world).run.2)
    (otherObserved : (run (NativeGoldKeySwitchInput.program otherCtx otherSingle otherMemory) other).run.2.Sublist (run program other).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (otherFramed : NativeTranscriptFraming.Framed otherCtx.parent)
    (size : ctx.table.values.length ≤ 2048) (otherSize : otherCtx.table.values.length ≤ 2048)
    (j : Fin (ctx.input.parameters 3).numVariables.val) (otherJ : Fin (otherCtx.input.parameters 3).numVariables.val)
    (selected otherSelected : Entry)
    (selectedAt : work.sampled.entries[j.val]? = some selected)
    (otherSelectedAt : otherWork.sampled.entries[otherJ.val]? = some otherSelected)
    (same : (NativeGoldKeySwitchSampling.phase selected.1.request).pending.input =
      (NativeGoldKeySwitchSampling.phase otherSelected.1.request).pending.input)
    (first : ProgramFirstStreamRead.First program world (NativeGoldKeySwitchSampling.phase selected.1.request).pending.input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) (otherSafe : ¬ ProgramReceiptCoverage.Bad program other)
    (collisionSafe : ¬ ProgramReceiptCollision.Bad program world) :
    let matrices := NativeGoldPackedMeaning.pairValue width
    let left := difference decoder work.bound.context ctx.input.proof.input (run program world).run.2 ctx.table.values
    let right := difference decoder otherWork.bound.context otherCtx.input.proof.input (run program other).run.2 otherCtx.table.values
    ((work.sampled.pairs.take j.val).map matrices).foldl PackedSumcheckSubclaim.Query.partialFoldStep ⟨arity, left⟩ =
      ((otherWork.sampled.pairs.take otherJ.val).map matrices).foldl PackedSumcheckSubclaim.Query.partialFoldStep ⟨arity, right⟩ := by
  dsimp only
  have pairs := NativeGoldKeySwitchInputFrames.compression_pair_prefix_on_fiber program ctx otherCtx
    single otherSingle memory otherMemory world other work otherWork progress otherProgress computed otherComputed
    observed otherObserved framed otherFramed size otherSize j otherJ selected otherSelected selectedAt otherSelectedAt
    same first fiber safe otherSafe collisionSafe
  obtain ⟨words, candidate⟩ := source_on_fiber program decoder dummy ctx otherCtx single otherSingle memory otherMemory
    world other work otherWork progress otherProgress computed otherComputed framed otherFramed size otherSize
    j otherJ selected otherSelected selectedAt otherSelectedAt same first fiber
  apply NativeGoldKeySwitchInputFrames.compression_incoming_congr pairs
  unfold difference
  rw [words, candidate]

/-- At a fixed native request width the erasure event depends on the
first-read key and the incoming table. -/
theorem erases_same_pending (width : NativeUsizeMessage.Usize)
    (left right : NativeTranscript.Transcript) (world : World)
    (small : 2 * width.val ≤ NativeFields.goldilocksModulus)
    {remaining : ℕ} (table : MatrixFold.Cube (remaining + 1) → Fin width.val → NativeFields.Goldilocks)
    (same : (NativeGoldKeySwitchSampling.phase (NativeGoldKeySwitchSampling.request width left)).pending.input =
      (NativeGoldKeySwitchSampling.phase (NativeGoldKeySwitchSampling.request width right)).pending.input) :
    NativeGoldKeySwitchSampling.erases (NativeGoldKeySwitchSampling.request width left) small table world ↔
      NativeGoldKeySwitchSampling.erases (NativeGoldKeySwitchSampling.request width right) small table world := by
  unfold NativeGoldKeySwitchSampling.erases
  change (∃ fuel, (NativeFieldVectorLaw.values NativeFields.goldilocksModulus fuel width.val
    (NativeGoldKeySwitchSampling.phase (NativeGoldKeySwitchSampling.request width left)) world).elim False _) ↔
      (∃ fuel, (NativeFieldVectorLaw.values NativeFields.goldilocksModulus fuel width.val
        (NativeGoldKeySwitchSampling.phase (NativeGoldKeySwitchSampling.request width right)) world).elim False _)
  apply exists_congr
  intro fuel
  rw [EqualityCollectorInputCongruence.coefficients NativeFields.goldilocksModulus fuel width.val _ _ world same rfl]
  rfl

/-- A completed native erasure can be charged to the same pending stream
from another execution once the incoming dependent tables agree. -/
theorem completed_erasure_on_key (width : NativeUsizeMessage.Usize)
    (left right : NativeTranscript.Transcript) (world : World)
    (widthFour : width.val = 4) {fuel : ℕ}
    (state : NativeFieldVector.State) (after : NativeTranscript.Transcript)
    (pair : NativeGoldCoefficientsQuery.Pair)
    (checked : NativeGoldNttRelationSampling.Checked fuel world
      (⟨NativeGoldKeySwitchSampling.request width right, state, after⟩, pair))
    (small : 2 * width.val ≤ NativeFields.goldilocksModulus)
    (same : (NativeGoldKeySwitchSampling.phase (NativeGoldKeySwitchSampling.request width left)).pending.input =
      (NativeGoldKeySwitchSampling.phase (NativeGoldKeySwitchSampling.request width right)).pending.input)
    {remaining otherRemaining : ℕ}
    (table : MatrixFold.Cube (remaining + 1) → Fin width.val → NativeFields.Goldilocks)
    (otherTable : MatrixFold.Cube (otherRemaining + 1) → Fin width.val → NativeFields.Goldilocks)
    (fixed : (⟨remaining+1, table⟩ : Σ n, MatrixFold.Cube n → Fin width.val → NativeFields.Goldilocks) =
      ⟨otherRemaining+1, otherTable⟩)
    (killed : MatrixFold.foldFirst (NativeGoldPackedMeaning.pairValue width.val pair) otherTable = 0) :
    NativeGoldKeySwitchSampling.erases (NativeGoldKeySwitchSampling.request width left) small table world := by
  have arity := congrArg Sigma.fst fixed
  change remaining + 1 = otherRemaining + 1 at arity
  have ordinal : remaining = otherRemaining := Nat.add_right_cancel arity
  subst otherRemaining
  have tableEq : table = otherTable := eq_of_heq (Sigma.mk.inj_iff.mp fixed).2
  have positive : width.val ≠ 0 := by rw [widthFour]; decide
  have square : width.val * width.val < 2^64 := by rw [widthFour]; decide +kernel
  apply (erases_same_pending width left right world small table same).mpr
  exact NativeGoldKeySwitchSampling.completed_erases world fuel _ checked positive square small table (by rw [tableEq]; exact killed)

open MeasureTheory ProbabilityTheory in
/-- Bound the probability of a native completed erasure on a given
receipt-completed first-read history. Each realization of the event may
have its own rejected draws, fuel, transcript parent and matrix pair. -/
theorem conditional_completed_erasure {A : Type} (program : Program A) (world : World)
    (width : NativeUsizeMessage.Usize) (widthFour : width.val = 4)
    (parent : NativeTranscript.Transcript)
    (first : ProgramFirstStreamRead.First program world
      (NativeGoldKeySwitchSampling.phase (NativeGoldKeySwitchSampling.request width parent)).pending.input)
    (frames : List TranscriptFrame.Frame) (framed : parent.input = TranscriptFrame.encodeMany frames)
    {n : ℕ} (table : MatrixFold.Cube (n+1) → Fin width.val → NativeFields.Goldilocks)
    (nonzero : table ≠ 0) (event : Set World) :
    let past := ReceiptCandidateCompletion.extend (fun other => runPrefix first.position program other)
    let fiber := {other | (past other).run = (past world).run}
    (∀ other ∈ fiber, other ∈ event →
      ∃ otherParent fuel state after pair,
        (NativeGoldKeySwitchSampling.phase (NativeGoldKeySwitchSampling.request width parent)).pending.input =
          (NativeGoldKeySwitchSampling.phase (NativeGoldKeySwitchSampling.request width otherParent)).pending.input ∧
        NativeGoldNttRelationSampling.Checked fuel other
          (⟨NativeGoldKeySwitchSampling.request width otherParent, state, after⟩, pair) ∧
        ∃ (m : ℕ) (otherTable : MatrixFold.Cube (m+1) → Fin width.val → NativeFields.Goldilocks),
          (⟨n+1, table⟩ : Σ k, MatrixFold.Cube k → Fin width.val → NativeFields.Goldilocks) = ⟨m+1, otherTable⟩ ∧
          MatrixFold.foldFirst (NativeGoldPackedMeaning.pairValue width.val pair) otherTable = 0) →
    (InputIndexedOracle.law[|fiber]) event ≤ (1 : ENNReal) / 2^244 := by
  dsimp only
  intro witnesses
  have small : 2 * width.val ≤ NativeFields.goldilocksModulus := by rw [widthFour]; decide +kernel
  have replay := ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay first.position program)
  have bound := NativeGoldKeySwitchSampling.conditional_erases program world
    (NativeGoldKeySwitchSampling.request width parent) first frames framed NativeGoldColumnAuthentication.encoding
    (fun _ => 0) NativeMerkleShapeFamily.shape small table nonzero
  refine (le_trans ?_ bound).trans ?_
  · apply measure_mono_ae
    filter_upwards [ae_cond_mem (μ := InputIndexedOracle.law) (ObservationReplay.fiber_measurable replay world)]
      with other inFiber inEvent
    obtain ⟨otherParent, fuel, state, after, pair, same, checked, _, otherTable, fixed, killed⟩ :=
      witnesses other inFiber inEvent
    exact completed_erasure_on_key width parent otherParent other widthFour state after pair checked small same
      table otherTable fixed killed
  · change ((((2 * width.val - 1 : ℕ) : ENNReal) / Fintype.card NativeFields.Goldilocks)^width.val) ≤ _
    rw [widthFour]
    exact NativeGoldKeySwitchSampling.width_four_erasure_rate

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputCandidate
