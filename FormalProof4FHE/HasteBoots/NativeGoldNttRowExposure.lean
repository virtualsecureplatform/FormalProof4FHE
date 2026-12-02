module
public import FormalProof4FHE.HasteBoots.NativeGoldNttRowKernel
public import FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram
public import FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension
public import FormalProof4FHE.HasteBoots.ProgramSourceReadCut
import all Init.Data.String.Defs
@[expose] public section

/-! Exposure of the row-point miss of an accepted native folded NTT link as an
event of the first-read kernel `NativeGoldNttRowKernel.family`.

Claimed: for an accepted NTT link whose observations occur in an ambient
program with a framed parent, the row-point stream has a first positive read
in the ambient history; the decoder returns the bound NTT frame on that
stream input; the owner logs selected before the read equal those of the full
ambient history for both bound source keys; the row points used by the
verifier are the regrouped collected vector. Hence a `RowMiss` of the tables
read from the full-history owner logs is a kernel event (`row_event`).

Not claimed: any meaning of the reader's tables, that a false NTT relation
gives a `RowMiss`, or any statement about the compression requests and the
two batch openings. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttRowExposure
open NativeGoldNttRowKernel (Reader Named decode fields family member Shaped)
open NativeRootInputView (nttLabel nttBindingCodec nttSourcePair nttBindingSources)
open NativeGoldNttLinkEvents (RowMiss)
open NativeGoldNttRelationWire (rowVariables log)
open NativeTranscript (Transcript utf8)
open NativeTranscriptFraming (Framed AvoidingExtension)
open NativeFields (Goldilocks goldilocksModulus)
open NativeFieldRepresentation (goldValue)
open NativeRootMessage (Digest)
open NativeUsizeMessage (Usize)
open TranscriptFrame (Frame)
open InputIndexedOracle (Input World)
open OracleProgram (Program run runPrefix)
noncomputable section

/-- A finished prime request is a completed run of the original collector on
the phase of the request, inside the request's own observations. -/
theorem request_source (p fuel : ℕ) (transcript : Transcript) (kind : TypedFieldRequest.Kind) (label : Input)
    (count : Usize) (world : World) (state : NativeFieldVector.State) (next : Transcript)
    (finished : (run (NativePrimeRequest.request p fuel transcript kind label count) world).run.1 = .finished state next) :
    NativeFieldCollectorLogs.Source p (NativePrimeRequest.phase p transcript kind label count) count.val state world
      (run (NativePrimeRequest.request p fuel transcript kind label count) world).run.2 ∧ state.remaining = 0 := by
  have status := NativeFieldVector.request_status p fuel (NativePrimeRequest.prepare transcript kind) label count.val world
  rw [NativePrimeRequest.request_eq_collector] at finished ⊢
  rw [finished] at status
  refine ⟨⟨fuel,?_,?_⟩,status⟩
  · have same := congrArg NativeFieldVector.stateOf finished
    rw [NativeFieldVector.run_request] at same
    simp only [NativeFieldVector.driveExecute,NativeFieldVector.finish_state] at same
    exact same
  · rw [NativeFieldVector.run_request]
    simp only [NativeFieldVector.driveExecute]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

/-- The header frames of a prime vector request avoid the NTT binding label. -/
theorem request_avoiding (before : Transcript) (label : Input) (count : Usize)
    (fits : label.length < TranscriptFrame.lengthLimit) (marker : Frame) (named : Named marker) :
    AvoidingExtension marker before (NativePrimeRequest.phase goldilocksModulus before .vector label count).pending := by
  have typed : AvoidingExtension marker before (TypedFieldRequest.prepare before .vector) :=
    AvoidingExtension.absorb marker _ ⟨1,utf8 "typed request kind",TypedFieldRequest.kindBytes .vector⟩
      (by unfold TranscriptFrame.Valid; decide +kernel)
      (fun equal => absurd (named.2.symm.trans (congrArg (·.label) equal)) (by decide +kernel))
  have prime : AvoidingExtension marker (TypedFieldRequest.prepare before .vector) (NativePrimeRequest.prepare before .vector) :=
    AvoidingExtension.absorb marker _ ⟨1,utf8 "field challenge kind",utf8 "prime vector"⟩
      (by unfold TranscriptFrame.Valid; decide +kernel)
      (fun equal => absurd (named.2.symm.trans (congrArg (·.label) equal)) (by decide +kernel))
  exact typed.trans (prime.trans
    (AvoidingExtension.beginField marker _ label goldilocksModulus count.val fits (by rw [named.1]; decide)))

/-- The verifier's row points of a canonical draw are the regrouped collected vector. -/
theorem points_collected (w rv : ℕ) (values : List ℕ) (length : values.length = w*rv)
    (valid : ∀ value ∈ values, value < goldilocksModulus) :
    NativeGoldNttLinkEvents.points w rv (values.map NativePrimeRequest.goldWord) =
      NativeGoldEqualityVectorLaw.points w rv (fun index : Fin (w*rv) => (values[index.val]?.getD 0 : Goldilocks)) := by
  funext point coordinate
  rw [NativeGoldEqualityVectorLaw.points_apply]
  have index : (finProdFinEquiv (point,coordinate)).val = point.val*rv+coordinate.val := by
    change coordinate.val+rv*point.val = _
    rw [Nat.mul_comm,Nat.add_comm]
  have bound : point.val*rv+coordinate.val < values.length := by
    rw [length,← index]
    exact (finProdFinEquiv (point,coordinate)).isLt
  unfold NativeGoldNttLinkEvents.points
  simp only [index,List.getElem?_map,List.getElem?_eq_getElem bound,Option.map_some,Option.getD_some]
  unfold goldValue
  rw [NativePrimeRequest.goldWord_exact _ (valid _ (List.getElem_mem bound))]

/-- A row miss of an accepted NTT link against the tables read from the
full-history owner logs of its two bound sources is a first-read kernel event
of the ambient program. -/
theorem row_event {A Memory : Type} (dummy : Digest) (outer : Program A) (ctx : NativeGoldNttRelationProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : NativeGoldNttRelationSampling.Prepared) (progress : NativeGoldNttRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.2.Sublist (run outer world).run.2)
    (framed : Framed ctx.parent)
    (rows : 0 < rowVariables ctx.shape)
    (read : Reader) (root : NativeGoldSolinas.Word)
    (loaded : ctx.tables.load (log ctx.shape.polynomialSize.val) = some root)
    (miss : RowMiss (log ctx.shape.polynomialSize.val) (rowVariables ctx.shape) (NativeGoldSolinas.value root)
      (read false (work.bound.contexts.1,ctx.coefficients.root)
        (SourceHistoryOwnerLog.selected (run outer world).run.2 work.bound.contexts.1 ctx.coefficients.root)
        ctx.shape.width.val)
      (read true (work.bound.contexts.2,ctx.evaluations.root)
        (SourceHistoryOwnerLog.selected (run outer world).run.2 work.bound.contexts.2 ctx.evaluations.root)
        ctx.shape.width.val)
      (NativeGoldNttLinkEvents.points ctx.shape.width.val (rowVariables ctx.shape) work.rows.values)) :
    FirstReadVectorKernel.Event
      (family read (log ctx.shape.polynomialSize.val) (rowVariables ctx.shape) ctx.shape.width.val) outer world := by
  have facts := NativeGoldNttRelationProgram.initialized ctx choose memory world work progress computed
  obtain ⟨validCo,_,loadedAt,_,_,parentAt⟩ := NativeGoldNttRelationWire.binding_origin ctx.tables ctx.parent ctx.shape
    ctx.coefficients ctx.evaluations world work.bound facts.binding
  have sameRoot : work.bound.root = root := Option.some.inj (loadedAt.symm.trans loaded)
  have spec := NativeGoldNttRelationSampling.rowRequest_spec ctx.shape work.bound work.rows.request facts.rowRequest
  have checks := validCo
  simp only [NativeGoldNttRelationWire.validate,NativeGoldNttRelationWire.powerOfTwo,Bool.and_eq_true,
    decide_eq_true_eq] at checks
  obtain ⟨⟨⟨⟨⟨_,widthPositive,_⟩,_,power⟩,_⟩,_⟩,_⟩ := checks
  have source := request_source goldilocksModulus ctx.fieldFuel work.rows.request.before .vector work.rows.request.label
    work.rows.request.count world work.rows.state work.rows.after facts.rows
  have canonical := NativePrimeRequest.finished_gold_exact ctx.fieldFuel work.rows.request.before .vector work.rows.request.label
    work.rows.request.count world work.rows.state work.rows.after facts.rows
  have inSampling : (run (NativeGoldNttRelationSampling.sample ctx.fieldFuel work.rows.request) world).run.2.Sublist
      (run (NativeGoldNttRelationProgram.sampling ctx) world).run.2 := by
    unfold NativeGoldNttRelationProgram.sampling NativeGoldNttRelationSampling.program
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,facts.binding,facts.rowRequest]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have inProgram : (run (NativeGoldNttRelationSampling.sample ctx.fieldFuel work.rows.request) world).run.2.Sublist
      (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.2 := by
    rw [facts.origin.log]
    exact inSampling.trans (List.sublist_append_left _ _)
  have inside := NativeFieldCollectorLogs.mono source.1 (inProgram.trans observed)
  rw [spec.2.2] at inside
  have positive : ctx.shape.width.val*rowVariables ctx.shape ≠ 0 := Nat.mul_ne_zero widthPositive rows.ne'
  obtain ⟨first⟩ := NativeFieldCollectorLogs.first outer inside source.2 positive (by decide +kernel)
  obtain ⟨budget,sampled⟩ := NativeFieldCollectorLogs.values inside source.2
  have labelFits : work.rows.request.label.length < TranscriptFrame.lengthLimit := by
    rw [spec.2.1]
    decide +kernel
  have before : work.rows.request.before = NativeTranscript.appendBytes ctx.parent nttLabel (nttBindingCodec.encode
      (fields ctx.shape root work.bound.contexts ctx.coefficients.root ctx.evaluations.root)) := by
    rw [spec.1,parentAt,sameRoot]
    unfold NativeGoldNttRelationWire.append
    rw [NativeGoldNttRowKernel.payload_fields]
    rfl
  have decoded : decode (NativePrimeRequest.phase goldilocksModulus work.rows.request.before .vector work.rows.request.label
      work.rows.request.count).pending.input =
      some (fields ctx.shape root work.bound.contexts ctx.coefficients.root ctx.evaluations.root) := by
    refine NativeGoldNttRowKernel.decode_complete ctx.parent _ framed _ ?_ ?_
    · rw [← NativeGoldNttRowKernel.payload_fields ctx.shape root work.bound.contexts ctx.coefficients ctx.evaluations]
      exact ⟨by change nttLabel.length < TranscriptFrame.lengthLimit; decide +kernel,
        lt_of_le_of_lt (NativeGoldNttTranscriptExtension.payload_length ctx.shape root work.bound.contexts
          ctx.coefficients ctx.evaluations) (by decide +kernel)⟩
    · intro marker named
      rw [← before]
      exact request_avoiding work.rows.request.before work.rows.request.label work.rows.request.count labelFits marker named
  have shaped : Shaped (log ctx.shape.polynomialSize.val) (rowVariables ctx.shape) ctx.shape.width.val
      (fields ctx.shape root work.bound.contexts ctx.coefficients.root ctx.evaluations.root) := ⟨power,rfl,rfl⟩
  have mentioned (key : NativeCanonicalLookupWire.Source)
      (bound : key ∈ nttBindingSources (fields ctx.shape root work.bound.contexts ctx.coefficients.root ctx.evaluations.root)) :
      SourceHistoryOwnerLog.selected (run outer world).run.2 key.1 key.2 =
        SourceHistoryOwnerLog.selected (runPrefix first.position outer world).run.2 key.1 key.2 :=
    ProgramSourceReadCut.resolved dummy first key (by
      rw [← ProgramSourceReadCut.sourceKeys_eq_native]
      exact (ProgramSourceReadCut.direct_sourceKeys _ _).subset
        (NativeGoldNttRowKernel.decode_mentions _ _ decoded bound))
  have frozenCo := mentioned (work.bound.contexts.1,ctx.coefficients.root) List.mem_cons_self
  have frozenEv := mentioned (work.bound.contexts.2,ctx.evaluations.root) (List.mem_cons_of_mem _ List.mem_cons_self)
  have regrouped := points_collected ctx.shape.width.val (rowVariables ctx.shape) work.rows.state.values facts.rowCount
    (fun value inside => (canonical.2 value inside).1 ▸ (canonical.2 value inside).2)
  refine ⟨_,first,member read (log ctx.shape.polynomialSize.val) (rowVariables ctx.shape) ctx.shape.width.val
    (runPrefix first.position outer world).run.2
    (fields ctx.shape root work.bound.contexts ctx.coefficients.root ctx.evaluations.root),?_,?_⟩
  · unfold family
    rw [decoded]
    dsimp only
    rw [ite_eq_left shaped]
    exact List.mem_singleton.mpr rfl
  · apply NativeGoldVectorEventLaw.collected_of_phase (ctx.shape.width.val*rowVariables ctx.shape) _
      (NativePrimeRequest.phase goldilocksModulus work.rows.request.before .vector work.rows.request.label
        work.rows.request.count) world rfl
    refine ⟨budget,?_⟩
    rw [sampled]
    change RowMiss (log ctx.shape.polynomialSize.val) (rowVariables ctx.shape) (NativeGoldSolinas.value root)
      (read false (work.bound.contexts.1,ctx.coefficients.root)
        (SourceHistoryOwnerLog.selected (runPrefix first.position outer world).run.2 work.bound.contexts.1 ctx.coefficients.root)
        ctx.shape.width.val)
      (read true (work.bound.contexts.2,ctx.evaluations.root)
        (SourceHistoryOwnerLog.selected (runPrefix first.position outer world).run.2 work.bound.contexts.2 ctx.evaluations.root)
        ctx.shape.width.val)
      (NativeGoldEqualityVectorLaw.points ctx.shape.width.val (rowVariables ctx.shape)
        (fun index => (work.rows.state.values[index.val]?.getD 0 : Goldilocks)))
    rw [← frozenCo,← frozenEv,← regrouped]
    exact miss

end
end FormalProof4FHE.HasteBoots.NativeGoldNttRowExposure
