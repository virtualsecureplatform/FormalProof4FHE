module
public import FormalProof4FHE.HasteBoots.NativeGoldTerminalQuery
public import FormalProof4FHE.HasteBoots.LookupExecutionJob
@[expose] public section

/-! Successful native terminal folding exposes the literal raw post-map
receipts for every processed source, including sources with zero weights.
The actual lookup producer supplies the complete untruncated power vector. -/
namespace FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts
open NativeGoldExtensionArithmetic (Word)
open NativeFieldRepresentation (GoldWord)
open NativeGoldCoefficientsQuery (Query)
noncomputable section

theorem compressFrom_receipts (width : ℕ) (query : Query) (pairs : List (List GoldWord × Word))
    (initial output : Word) (success : NativeGoldTerminalQuery.compressFrom width query pairs initial = some output) :
    ∀ pair ∈ pairs, ∃ value, NativeGoldPostMap.project width query.post pair.1 = some value := by
  induction pairs generalizing initial with
  | nil => simp only [List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  | cons pair rest ih =>
    obtain ⟨value,projected,continued⟩ := Option.bind_eq_some_iff.mp success
    intro selected member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨value,projected⟩
    · exact ih _ continued selected later

theorem check_receipts (width : ℕ) (query : Query) (eqPoint point : List Word)
    (count : NativeUsizeMessage.Usize) (r : Word) (sources : List (List GoldWord))
    (powers : List Word) (helper expected : Word)
    (passed : NativeGoldTerminalQuery.check width query eqPoint point count r sources powers helper expected = some true) :
    ∀ pair ∈ sources.zip powers, ∃ value, NativeGoldPostMap.project width query.post pair.1 = some value := by
  obtain ⟨actual,computed,_⟩ := Option.map_eq_some_iff.mp passed
  obtain ⟨compressed,folded,_⟩ := Option.bind_eq_some_iff.mp computed
  exact compressFrom_receipts width query _ _ compressed folded

/-- Every original typed source is visited; no zip tail is dropped. -/
theorem check_projection {count : ℕ} (width : ℕ) (query : Query) (eqPoint point : List Word)
    (logical : NativeUsizeMessage.Usize) (r : Word) (sources : Fin count → List GoldWord)
    (powers : Fin count → Word) (helper expected : Word)
    (passed : NativeGoldTerminalQuery.check width query eqPoint point logical r
      (List.ofFn sources) (List.ofFn powers) helper expected = some true) (index : Fin count) :
    ∃ value, NativeGoldPostMap.project width query.post (sources index) = some value := by
  have inside : index.val < ((List.ofFn sources).zip (List.ofFn powers)).length := by
    simpa only [List.length_zip,List.length_ofFn,Nat.min_self] using index.isLt
  have visited := check_receipts width query eqPoint point logical r _ _ helper expected passed
    _ (List.getElem_mem inside)
  simpa only [List.getElem_zip,List.getElem_ofFn] using visited

/-- The completed native producer fixes the power count. The check itself
provides the raw post-map receipt, without a decoded-source premise. -/
theorem produced_projection {count : ℕ} (width : ℕ) (query : Query) (eqPoint point : List Word)
    (logical : NativeUsizeMessage.Usize) (table : List (List GoldWord))
    (selection : NativeLookupChallenge.Machine NativeExtensionFields.Goldilocks3)
    (output : NativeGoldLookupProducer.Output)
    (produced : NativeGoldLookupProducer.produce count table selection = some output)
    (sources : Fin count → List GoldWord) (helper expected : Word)
    (passed : NativeGoldTerminalQuery.check width query eqPoint point logical output.r
      (List.ofFn sources) output.powers helper expected = some true) (index : Fin count) :
    ∃ value, NativeGoldPostMap.project width query.post (sources index) = some value := by
  have counts := congrArg List.length (LookupTerminalDecoding.produced_power_values count table selection output produced)
  simp only [List.length_map,List.length_ofFn] at counts
  let powers : Fin count → Word := fun index => output.powers[index.val]'(by rw [counts]; exact index.isLt)
  have exactPowers : List.ofFn powers = output.powers := by
    apply List.ext_getElem (by simpa only [List.length_ofFn] using counts.symm)
    intro index left right
    simp only [List.getElem_ofFn,powers]
  rw [←exactPowers] at passed
  exact check_projection width query eqPoint point logical output.r sources _ helper expected passed index

/-- Every original column of the actually executed lookup job has a raw
post-map receipt for the caller's own pulled scalar query. -/
theorem job_projection {C S B : Type} {row : NativeBrakedownContext.RowDescription C}
    {registry : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle C)}
    {helper : NativeBrakedownContext.Parameters C} {parent : NativeTranscript.Transcript}
    {requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request}
    {proof : NativeSharedLookupProofData.Proof S B} {lookupFuel equalityFuel scalarFuel : ℕ}
    {world : InputIndexedOracle.World} {result : NativeSharedLookupBody.Bound}
    {origin : LookupExecutionOrigin.Origin row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result}
    {index : Fin origin.ready.jobs.length} (job : LookupExecutionJob.Job origin index)
    (column : Fin (origin.ready.jobs.get index).tag.request.columns) :
    ∃ value, NativeGoldPostMap.project (3+origin.padding) result.terminal.pulled.post
      (List.ofFn (job.view.inputs column)) = some value := by
  have guarded := NativeSharedLookupGuard.guard_spec _ _ _ _ _ origin.guarded
  have built : NativeGoldScalarQuery.scalarQuery result.sourceVariables (3+origin.padding) result.terminal.point =
      some result.terminal.pulled := by
    rw [←origin.width]
    exact guarded.query
  have passed := job.view.terminal
  unfold NativeGoldTerminalQuery.constructedCheck at passed
  rw [job.view.pointEq,built,Option.bind_some] at passed
  exact produced_projection (3+origin.padding) result.terminal.pulled _ _ _ _ _ _ job.view.produced
    (fun selected => List.ofFn (job.view.inputs selected)) _ _ passed column

end
end FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts
