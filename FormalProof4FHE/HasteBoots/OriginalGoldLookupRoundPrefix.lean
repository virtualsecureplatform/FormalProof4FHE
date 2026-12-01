module
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors
public import FormalProof4FHE.HasteBoots.OpeningReceiptProofSource
public import FormalProof4FHE.HasteBoots.LookupHelperClaimMeaning
public import FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead
@[expose] public section

/-! The literal factory prefix is the actual producing scalar sampler's
retained raw challenge list, recovered from the original lookup execution. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeGoldHelperVerification (Context)
open NativeBrakedownContext (RowDescription Parameters)
open NativeSharedLookupParent (Oracle)
open NativeLookupRequestWire (Request)
open NativeTranscript (Transcript)
open LookupExecutionOrigin (Origin)
open NativeSharedLookupBody (Bound)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem actual_machine {C S B : Type} {row : RowDescription C} {registry : Vector (Oracle C)} {helper : Parameters C}
    {parent : Transcript} {requests : Vector Request} {proof : NativeSharedLookupProofData.Proof S B}
    {lookupFuel equalityFuel scalarFuel : ℕ} {world : World} {result : Bound}
    (origin : Origin row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result)
    (computed : (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.1 = some (.bound result)) :
    result.machine = (NativeScalarBatchVerifier.execute origin.ready.statement proof.algebra scalarFuel
      (NativeScalarBatchVerifier.initial origin.ready.equality.transcript origin.ready.statement proof.algebra) world).1 := by
  obtain ⟨geometry,launched,_,preflight,executed,body⟩ := NativeSharedLookupExecution.bound_origin row registry helper parent requests proof
    lookupFuel equalityFuel scalarFuel world result computed
  have launch := NativeSharedLookupChild.launch_spec requests.property.le (NativeSharedLookupParent.models requests) .retain
    (registry.val.map Oracle.geometry) geometry proof lookupFuel equalityFuel _ world launched.1 launched.2 executed
  have actual := NativeSharedLookupBody.body_bound (NativeSharedLookupParent.models requests) (registry.val.map Oracle.geometry) geometry.geometry.2.val
    launched.1 launched.2 proof scalarFuel world result body
  let recovered : Origin row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result :=
    ⟨geometry,preflight,launched.2,launch.2.2.2,LookupExecutionOrigin.shape_complete _ _ _ _ _ launch.2.1,
      by rw [← actual.1]; exact actual.2.scalar,actual.2.guarded,actual.2.source⟩
  rw [LookupScalarTrace.origin_unique origin recovered]
  exact actual.1


def machine (ctx : Context (Vector Opening)) (world : World) (body : Bound)
    (origin : AllocatedLookupIdentity.NativeOrigin ctx world body) (tick : ℕ) : NativeScalarBatchVerifier.Machine :=
  (NativeScalarBatchVerifier.execute origin.ready.statement ctx.proof.algebra tick
    (NativeScalarBatchVerifier.initial origin.ready.equality.transcript origin.ready.statement ctx.proof.algebra) world).1

structure Reader (ctx : Context (Vector Opening)) (world : World) (body : Bound)
    (origin : AllocatedLookupIdentity.NativeOrigin ctx world body) (entry : NativeScalarBatchVerifier.CompletedRound) : Prop where
  meaning : NativeScalarBatchRoundMeaning.RoundMeaning origin.ready.statement entry
  packet : NativeScalarBatchRoundPacket.packet entry.packet.round ctx.proof.algebra = some entry.packet
  challenge : NativeFieldWire.goldExtensionValue entry.challenge =
    TypedFieldRequest.scalarValue NativeExtensionFields.goldilocksBasis entry.coefficients.values
  ordinal : entry.packet.round.val < body.machine.completed.length
  priorCount : (OriginalGoldLookupFactors.prior body entry).length = entry.packet.round.val
  producer : ∃ tick < ctx.scalarFuel, ScalarCompletedOrigin.Produced (machine ctx world body origin tick) world entry ∧
    entry.priorExpected = (machine ctx world body origin tick).state.expected ∧
    OriginalGoldLookupFactors.prior body entry = (machine ctx world body origin tick).state.point ∧
    body.machine.completed.take entry.packet.round.val = (machine ctx world body origin tick).completed ∧
    entry.packet.round.val = (machine ctx world body origin tick).state.round

def Rounds (ctx : Context (Vector Opening)) (world : World) (body : Bound) : Prop :=
  (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
    ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound body) ∧
  ∀ origin : AllocatedLookupIdentity.NativeOrigin ctx world body,
    ∀ entry ∈ body.machine.completed, Reader ctx world body origin entry

theorem protocol (ctx : Context (Vector Opening)) (world : World) (body : Bound)
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound body)) : Rounds ctx world body := by
  refine ⟨computed,?_⟩
  intro origin entry member
  have same := actual_machine origin computed
  have nativeMember : entry ∈ (machine ctx world body origin ctx.scalarFuel).completed := by simpa only [machine,←same] using member
  obtain ⟨bound,first,accepted,head⟩ := NativeSharedLookupBody.finished_preflight _ _ _ _ _ _ origin.scalar
  have chain := (NativeScalarBatchHistory.initialized_linked origin.ready.equality.transcript bound origin.ready.statement ctx.proof.algebra
    accepted ctx.scalarFuel world).1
  obtain ⟨before,after,parts⟩ := List.mem_iff_append.mp member
  have nativeParts : (machine ctx world body origin ctx.scalarFuel).completed = before++entry::after := by simpa only [machine,←same] using parts
  have ordinal := ScalarCompletedPrefix.ordinal _ _ _ _ chain before entry after nativeParts
  have taken : body.machine.completed.take entry.packet.round.val = before := by rw [parts,ordinal]; simp
  have meaning := NativeScalarBatchRoundMeaning.initialized_rounds origin.ready.equality.transcript bound origin.ready.statement ctx.proof.algebra
    accepted ctx.scalarFuel world entry nativeMember
  refine ⟨meaning.1,meaning.2.1,meaning.2.2,?_,?_,?_⟩
  · rw [ordinal,parts,List.length_append,List.length_cons]
    omega
  · rw [OriginalGoldLookupFactors.prior,taken,List.length_map,ordinal]
  · obtain ⟨tick,bounded,produced⟩ := ScalarCompletedOrigin.initialized origin.ready.equality.transcript origin.ready.statement ctx.proof.algebra
      ctx.scalarFuel world entry nativeMember
    have earlier := ScalarCompletedPrefix.producing_before origin.ready.equality.transcript bound origin.ready.statement ctx.proof.algebra
      accepted ctx.scalarFuel tick (Nat.le_of_lt bounded) world entry produced before after nativeParts
    have point := ScalarCompletedPrefix.producing_point origin.ready.equality.transcript bound origin.ready.statement ctx.proof.algebra
      accepted ctx.scalarFuel tick (Nat.le_of_lt bounded) world entry produced before after nativeParts
    have preserved := produced
    obtain ⟨field,_,active,_,expected,_,_⟩ := preserved
    have preflight := (NativeScalarBatchPreflight.beginVerify_ok_iff _ _ _ _).mp accepted
    have valid := NativeScalarBatchVerifierInvariant.execute_valid origin.ready.statement ctx.proof.algebra first preflight.1 preflight.2.1 head tick
      _ world (NativeScalarBatchVerifierInvariant.initial_valid _ _ _ _ first accepted)
    have phase := valid.2.2.2.2
    rw [active] at phase
    refine ⟨tick,bounded,produced,expected,?_,?_,phase.2.1⟩
    · rw [OriginalGoldLookupFactors.prior,taken]
      exact point.symm
    · exact taken.trans earlier.symm

theorem chain (ctx : Context (Vector Opening)) (world : World) (body : Bound)
    (origin : AllocatedLookupIdentity.NativeOrigin ctx world body)
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound body)) :
    NativeScalarBatchHistory.Chain origin.ready.statement ctx.proof.algebra body.machine.completed body.machine.state.expected := by
  have same := actual_machine origin computed
  obtain ⟨bound,first,accepted,head⟩ := NativeSharedLookupBody.finished_preflight _ _ _ _ _ _ origin.scalar
  rw [same]
  exact (NativeScalarBatchHistory.initialized_linked origin.ready.equality.transcript bound origin.ready.statement ctx.proof.algebra
    accepted ctx.scalarFuel world).1

theorem output (ctx : Context (Vector Opening)) (world : World) (body : Bound)
    (origin : AllocatedLookupIdentity.NativeOrigin ctx world body)
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound body)) :
    body.claims = body.machine.state.expected.map (fun expected =>
      (⟨body.machine.completed.map (fun entry => entry.challenge),expected⟩ : NativeScalarBatchVerifier.SubClaim)) := by
  have same := actual_machine origin computed
  obtain ⟨bound,first,accepted,head⟩ := NativeSharedLookupBody.finished_preflight _ _ _ _ _ _ origin.scalar
  have contract := NativeScalarBatchContract.finished_contract _ bound _ _ first accepted head ctx.scalarFuel world _ origin.scalar
  rw [same]
  exact contract.2.2.2.2.1

theorem round_count (ctx : Context (Vector Opening)) (world : World) (body : Bound)
    (origin : AllocatedLookupIdentity.NativeOrigin ctx world body)
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
      ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound body))
    (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index) :
    body.machine.completed.length = NativeScalarQueryShape.laneBits (3+origin.padding)+body.sourceVariables := by
  have same := actual_machine origin computed
  obtain ⟨bound,first,accepted,head⟩ := NativeSharedLookupBody.finished_preflight _ _ _ _ _ _ origin.scalar
  have contract := NativeScalarBatchContract.finished_contract _ bound _ _ first accepted head ctx.scalarFuel world _ origin.scalar
  have length := ((NativeScalarBatchContract.contract_output _ _ _ _ _ contract).2.2 job.view.checked.identityClaim
    (List.mem_of_getElem? job.view.claimAt)).2
  rw [job.view.claimPoint,List.length_ofFn] at length
  rw [same]
  exact contract.2.1.trans length.symm

theorem completed {Memory : Type} (ctx : Context (Vector Opening))
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (sources : NativeSharedSourceClaims.Progress) (after : NativeDeferredBatchVerification.Progress Memory)
    (computed : (run (NativeGoldLookupVerification.program ctx single batch memory) world).run.1.phase =
      .batches lookup sources (.verification (.done after))) : Rounds ctx world lookup.body := by
  have helpers := OpeningReceiptProofSource.helper_execution ctx single batch memory world lookup sources after computed
  exact protocol ctx world lookup.body (LookupHelperClaimMeaning.native_body ctx single memory world lookup.body lookup.plan lookup.helpers helpers)

theorem radix {Memory : Type} (ctx : NativeGoldRadixProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldRadixProgram.Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (after : NativeGoldRadixProgram.Completed Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (finished : NativeGoldRadixProgram.completion result = some after) :
    Rounds (NativeGoldRadixProgram.lookupContext ctx reached) world after.prepared.body := by
  have original := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result computed
  have phase := (congrArg NativeGoldLookupVerification.Outcome.phase original.2.2.2.2.2).trans (NativeGoldRadixProgram.completion_spec result after finished)
  exact completed (NativeGoldRadixProgram.lookupContext ctx reached) single batch reached.linear.memory world after.prepared after.sources after.batches phase

end
end FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix
