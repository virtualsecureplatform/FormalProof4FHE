module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptMatching
public import FormalProof4FHE.HasteBoots.NativeGoldLinearProgramSequence
public import FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage
public import FormalProof4FHE.HasteBoots.NativeGoldLinearMatchedSlots
public import FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw
public import FormalProof4FHE.HasteBoots.ProgramReceiptCollision
@[expose] public section

/-! Prior actual native coefficient lists are fixed on the analysis-only
receipt-completed first-read fiber. Native ordinals and receipt positions
come from actual bytes and traces. Existing receipt coverage and collision
ledgers remain explicit, without replacing the whole query by private coins. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber
open NativeGoldLinearProgram (Context Prepared)
open NativeGoldLinearReaders (Reader)
open NativeGoldLinearReaderCuts (phase)
open InputIndexedOracle (Input World)
open OracleProgram (Program run runPrefix)
open OracleSpec OracleComp MeasureTheory ProbabilityTheory
noncomputable section

theorem coefficients {A : Type} (program : Program A) (ctx otherContext : Context) (world other : World) (work otherWork : Prepared)
    (views : NativeGoldLinearProgramViews.Views program ctx world work)
    (otherViews : NativeGoldLinearProgramViews.Views program otherContext other otherWork)
    (sequence : NativeGoldLinearProgramSequence.Ordered program ctx world work)
    (otherSequence : NativeGoldLinearProgramSequence.Ordered program otherContext other otherWork)
    (lineage : NativeGoldLinearProgramLineage.Facts program ctx world work)
    (otherLineage : NativeGoldLinearProgramLineage.Facts program otherContext other otherWork)
    (i j : Fin work.bound.first.parameters.numVariables.val) (otherI otherJ : Fin otherWork.bound.first.parameters.numVariables.val)
    (earlier : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 i.val)
    (current : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 j.val)
    (otherEarlier : Reader otherWork.bound.first.parameters.width otherContext.fieldFuel other otherWork.bound.parent otherWork.compression (run program other).run.2 otherI.val)
    (otherCurrent : Reader otherWork.bound.first.parameters.width otherContext.fieldFuel other otherWork.bound.parent otherWork.compression (run program other).run.2 otherJ.val)
    (same : (phase current).pending.input = (phase otherCurrent).pending.input) (ordinal : i.val = otherI.val) (less : i.val < j.val)
    (first : ProgramFirstStreamRead.First program world (phase current).pending.input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) (otherSafe : ¬ ProgramReceiptCoverage.Bad program other) :
    otherEarlier.entry.1.state.values = earlier.entry.1.state.values ∨ ProgramReceiptCollision.Bad program world := by
  have matched := NativeGoldLinearMatchedSlots.binding program program ctx otherContext world other work otherWork views otherViews j otherJ current otherCurrent same
  have currentOrdinal : j.val = otherJ.val := matched.2.2.1
  have leftOrder := sequence j current
  have rightOrder := otherSequence otherJ otherCurrent
  have transfer (old new : ℕ) (equal : old = new) (input : Input) :
      NativeGoldLinearReceiptSequence.Ordered otherWork.bound.parent other otherWork.compression 0 old input →
      NativeGoldLinearReceiptSequence.Ordered otherWork.bound.parent other otherWork.compression 0 new input := by
    cases equal
    exact id
  have rightAt := transfer otherJ.val j.val currentOrdinal.symm _ rightOrder
  have suffix := NativeGoldLinearReceiptMatching.suffix _ _ world other _ _ 0 0 j.val _ _ leftOrder rightAt same
  have selected := congrArg (fun entries => entries[i.val]?) suffix
  have otherAt : otherWork.compression.entries[i.val]? = some otherEarlier.entry := by
    exact (congrArg (fun position => otherWork.compression.entries[position]?) ordinal).trans otherEarlier.atEntry
  simp only [List.drop_zero,List.getElem?_map,List.getElem?_take,less,ite_true,earlier.atEntry,otherAt,Option.map_some] at selected
  have frames := Option.some.inj selected
  rw [NativeGoldLinearReceiptSequence.frame_eq earlier,NativeGoldLinearReceiptSequence.frame_eq otherEarlier] at frames
  have messages := congrArg TranscriptFrame.Frame.message frames
  have leftNamed := (lineage i j earlier current less).2.2.2 first safe
  have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix first.position program candidate) world other fiber
  have rightNaming : ∀ input (witness : ProgramFirstStreamRead.First program other input), input = (phase otherCurrent).pending.input →
      otherEarlier.entry.1.state.phase.consumed ∈ ReceiptPayloadView.payloads (runPrefix witness.position program other).run.2 := by
    intro input witness matching
    cases matching
    exact (otherLineage otherI otherJ otherEarlier otherCurrent (by omega)).2.2.2 witness otherSafe
  have rightNamed := rightNaming _ (ProgramFirstReadFiber.transport first other old) same
  simp only [ProgramFirstReadFiber.position] at rightNamed
  rcases ReceiptDigestFixation.coefficients_on_fiber (OracleProgram.prefix_replay first.position program) world other NativeFields.goldilocksModulus
      (by decide +kernel) earlier.entry.1.state otherEarlier.entry.1.state (NativeGoldLinearPhaseLineage.traced earlier)
      (NativeGoldLinearPhaseLineage.traced otherEarlier) leftNamed rightNamed fiber
      (ReceiptDigestFixation.receipt_digest_equal _ _ _ _ messages) with equal | bad
  · exact Or.inl equal
  · exact Or.inr (ProgramReceiptCollision.prefix_covers program world first.position bad)


theorem fresh {A : Type} (program : Program A) (ctx : Context) (world : World) (work : Prepared)
    (views : NativeGoldLinearProgramViews.Views program ctx world work)
    (index : Fin work.bound.first.parameters.numVariables.val)
    (reader : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 index.val)
    (first : ProgramFirstStreamRead.First program world (phase reader).pending.input) :
    FreshShakeTail.Fresh (NativeShakeKernel.observed
      (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run.2 world)
      (phase reader).pending.input 0 := by
  have view := views.2 index reader
  unfold NativeGoldLinearFrameView.fromInput at view
  obtain ⟨frames,decoded,_⟩ := Option.bind_eq_some_iff.mp view
  have bytes := (TranscriptFrame.decodeAll_sound _ _ decoded).2
  have unseen := ReceiptCandidateCompletion.framed_unseen_extended
    (fun candidate => runPrefix first.position program candidate) world frames (by rw [←bytes]; exact first.fresh)
  rw [←bytes] at unseen
  apply FreshShakeTail.observed_fresh
  intro position beyond
  exact CausalStreamExposure.unseen_coordinates _ _ unseen position

theorem conditional_uniform {A : Type} (program : Program A) (ctx : Context) (world : World) (work : Prepared)
    (views : NativeGoldLinearProgramViews.Views program ctx world work)
    (index : Fin work.bound.first.parameters.numVariables.val)
    (reader : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 index.val)
    (first : ProgramFirstStreamRead.First program world (phase reader).pending.input)
    (budget : ℕ) (event : (Fin work.bound.first.parameters.width.val → NativeFields.Goldilocks) → Prop) :
    (InputIndexedOracle.law[|{other | (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run}])
      {other | (NativeFieldVectorLaw.values NativeFields.goldilocksModulus budget work.bound.first.parameters.width.val (phase reader) other).elim False event} =
        BudgetedUniformSequence.completion (CanonicalCoefficientVector.scalar NativeFields.goldilocksModulus 1) budget work.bound.first.parameters.width.val *
          Pr{let value ← $ᵗ (Fin work.bound.first.parameters.width.val → NativeFields.Goldilocks)}[event value] :=
  NativeFieldVectorLaw.conditional_uniform (ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay first.position program)) world
    NativeGoldColumnAuthentication.encoding (fun _ => 0) NativeMerkleShapeFamily.shape
    (NativeGoldLinearReaderLaw.samplerState (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run.2)
    rfl NativeFields.goldilocksModulus (by decide +kernel) budget work.bound.first.parameters.width.val (phase reader)
    (fresh program ctx world work views index reader first) event

theorem eventual_le_uniform {A : Type} (program : Program A) (ctx : Context) (world : World) (work : Prepared)
    (views : NativeGoldLinearProgramViews.Views program ctx world work)
    (index : Fin work.bound.first.parameters.numVariables.val)
    (reader : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 index.val)
    (first : ProgramFirstStreamRead.First program world (phase reader).pending.input)
    (event : (Fin work.bound.first.parameters.width.val → NativeFields.Goldilocks) → Prop) :
    (InputIndexedOracle.law[|{other | (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run}])
      {other | ∃ budget, (NativeFieldVectorLaw.values NativeFields.goldilocksModulus budget work.bound.first.parameters.width.val (phase reader) other).elim False event} ≤
        Pr{let value ← $ᵗ (Fin work.bound.first.parameters.width.val → NativeFields.Goldilocks)}[event value] :=
  NativeFieldVectorLaw.eventual_le_uniform (ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay first.position program)) world
    NativeGoldColumnAuthentication.encoding (fun _ => 0) NativeMerkleShapeFamily.shape
    (NativeGoldLinearReaderLaw.samplerState (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run.2)
    rfl NativeFields.goldilocksModulus (by decide +kernel) work.bound.first.parameters.width.val (phase reader)
    (fresh program ctx world work views index reader first) event

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber
