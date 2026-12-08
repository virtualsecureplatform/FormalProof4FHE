module

public import FormalProof4FHE.HasteBoots.CausalHashWorkerPool
public import FormalProof4FHE.HasteBoots.NativeGoldPcsExecution
public import FormalProof4FHE.HasteBoots.NativeGoldPcsPaths
@[expose] public section

/-! The original checked native PCS prefix, interleaved raw workers and
computed suffix/claim acceptance in one causal mixed-oracle program.
No functional SHAKE reader or supplied pool/prefix-success certificate is
used. Raw authentication follows in the common history cache. Availability,
global Fiat–Shamir bounds, physical work and Rust/Rayon refinement remain open. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPcsProgram
open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript Observation)
open NativeGoldPcsWorkers (Prepared)
open NativeGoldPcsExecution (Context)
open OracleProgram (Program bind run)
open OracleSpec OracleComp
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

abbrev Scheduler (Memory : Type) := (work : Prepared) → HashWorkerPool.Workers Input Digest work.jobs.length → Memory →
  Program (Option (Fin work.jobs.length) × Memory)

def workers (work : Prepared) := NativeGoldColumnWorker.workers work.geometry work.width work.random work.structured
  work.test work.evaluation work.root work.jobs

inductive Outcome (Memory : Type) where
  | prefix (prior : NativeGoldPcsWorkers.Outcome)
  | completed (work : Prepared) (completion : NativeGoldPcsAcceptance.Completion Memory work.jobs.length)

def program {Memory : Type} (ctx : Context) (choose : Scheduler Memory) (fuel : ℕ) (memory : Memory) : Program (Outcome Memory) :=
  bind ctx.prefix (fun prior => match prior with
  | .prepared work => bind (CausalHashWorkerPool.program (choose work) fuel (workers work) memory) (fun pool =>
      .pure (.completed work ⟨pool,NativeGoldPcsAcceptance.finish ctx.parameters ctx.query ctx.opening ctx.claimed work pool⟩))
  | prior => .pure (.prefix prior))

/-- The single-opening verifier with the register worker array behind the
same checked prefix and final claim check. -/
def registerProgram {Memory : Type} (ctx : Context) (choose : Scheduler Memory) (fuel : ℕ)
    (memory : Memory) : Program (Outcome Memory) :=
  bind ctx.prefix (fun prior => match prior with
  | .prepared work =>
    bind (CausalHashWorkerPool.program (choose work) fuel (NativeGoldPcsPaths.registerWorkers work) memory)
      (fun pool => .pure (.completed work ⟨pool,
        NativeGoldPcsAcceptance.finish ctx.parameters ctx.query ctx.opening ctx.claimed work pool⟩))
  | prior => .pure (.prefix prior))

/-- The register worker substitution preserves the complete single-opening
result and mixed-oracle trace, including prefix and suffix rejections. -/
theorem registerProgram_run {Memory : Type} (ctx : Context) (choose : Scheduler Memory) (fuel : ℕ)
    (memory : Memory) (world : World) (constructorTables : NativeGoldBlockCode.Tables)
    (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok ctx.parameters.code) :
    (run (registerProgram ctx choose fuel memory) world).run =
      (run (program ctx choose fuel memory) world).run := by
  simp only [registerProgram, program, OracleProgram.run_bind, ObservationReplay.run_bind]
  cases prefixResult : (run ctx.prefix world).run.1 with
  | «prefix» prior => rfl
  | pairingUnavailable => rfl
  | prepared work =>
    have pool := NativeGoldPcsPaths.prepared_register_pool ctx.tables ctx.parameters ctx.transcript ctx.root
      ctx.query ctx.claimed ctx.opening ctx.fieldFuel world work prefixResult constructorTables message block blowup
      constructed (choose work) fuel memory
    simp only [pool, workers]

/-- A distinct-column mismatch stops at sampling. Encoding, worker
scheduling and Merkle authentication add no work on this path. -/
theorem distinct_count_rejection {Memory : Type} (ctx : Context) (choose : Scheduler Memory)
    (workerFuel : ℕ) (memory : Memory) (world : World)
    (geometry : NativeBrakedownParameters.Geometry) (state : NativeFieldVector.State)
    (afterField : Transcript) (preludeLog : List Observation)
    (prelude : (run (NativeGoldPcsPrelude.protocol NativeGoldBlockCode.description ctx.parameters
      ctx.transcript ctx.root ctx.query ctx.claimed ctx.opening ctx.fieldFuel) world).run =
        (.sampling geometry (.finished state afterField), preludeLog))
    (weights : List NativeFieldRepresentation.GoldWord)
    (structured : NativeGoldPcsArithmetic.structured ctx.parameters.width.val ctx.parameters.leftVariables.val
      ctx.query.models = some weights)
    (sample : NativeIndexRequest.Result) (sampleLog : List Observation)
    (sampled : (run (NativeIndexRequest.request
      (NativeGoldPcsWire.bindResponses afterField ctx.opening.test ctx.opening.evaluation)
      NativeGoldPcsColumns.label (NativeGoldBlockCode.description.row.blocks ctx.parameters.code)
      ctx.parameters.queries) world).run = (some sample, sampleLog))
    (mismatch : ctx.opening.columns.val.length ≠ sample.indices.length) :
    (run (program ctx choose workerFuel memory) world).run =
      (.prefix (.prefix (.prefix (.rejected .distinctCount))), preludeLog ++ sampleLog) := by
  have columns : (run (NativeGoldPcsColumns.protocol NativeGoldBlockCode.description ctx.parameters
      ctx.transcript ctx.root ctx.query ctx.claimed ctx.opening ctx.fieldFuel) world).run =
        (.rejected .distinctCount, preludeLog ++ sampleLog) := by
    rw [NativeGoldPcsColumns.run_protocol, prelude]
    simp only [NativeGoldPcsColumns.continuePrelude, NativeGoldPcsColumns.run_afterField,
      structured, sampled, ite_eq_right mismatch]
  simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind, Context.prefix,
    NativeGoldPcsWorkers.run_protocol, NativeGoldPcsEncoding.run_protocol, columns,
    NativeGoldPcsEncoding.continueColumns, NativeGoldPcsWorkers.advance,
    run, CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- The preparation phase accounts for all SHAKE outputs when the hash
scheduler issues no SHAKE reads. -/
theorem output_mem_iff {Memory : Type} (ctx : Context) (choose : Scheduler Memory)
    (fuel : ℕ) (memory : Memory) (world : World)
    (quiet : ∀ work workers state current input offset bytes,
      NativeTranscript.Observation.output input offset bytes ∉ (run (choose work workers state) current).run.2)
    (input : Input) (offset : ℕ) (bytes : Input) :
    NativeTranscript.Observation.output input offset bytes ∈ (run (program ctx choose fuel memory) world).run.2 ↔
      NativeTranscript.Observation.output input offset bytes ∈ (run (ctx.prefix) world).run.2 := by
  simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind, List.mem_append]
  cases prepared : (run (ctx.prefix) world).run.1 with
  | prepared work =>
    have absent := CausalHashWorkerPool.output_free (choose work)
      (quiet work) fuel (workers work) memory world input offset bytes
    simp only [OracleProgram.run_bind, ObservationReplay.run_bind, run,
      CanonicalTranscriptSampler.run_pure, List.append_nil, absent, or_false]
  | _ =>
    simp only [run, CanonicalTranscriptSampler.run_pure, List.not_mem_nil, or_false]

structure Origin {Memory : Type} (ctx : Context) (choose : Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (world : World) (work : Prepared) (completion : NativeGoldPcsAcceptance.Completion Memory work.jobs.length) : Prop where
  prepared : (run ctx.prefix world).run.1 = .prepared work
  pool : completion.pool = (run (CausalHashWorkerPool.program (choose work) fuel (workers work) memory) world).run.1
  status : completion.status = NativeGoldPcsAcceptance.finish ctx.parameters ctx.query ctx.opening ctx.claimed work completion.pool
  log : (run (program ctx choose fuel memory) world).run.2 =
    (run ctx.prefix world).run.2 ++ (run (CausalHashWorkerPool.program (choose work) fuel (workers work) memory) world).run.2

theorem completed_origin {Memory : Type} (ctx : Context) (choose : Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (world : World) (work : Prepared) (completion : NativeGoldPcsAcceptance.Completion Memory work.jobs.length)
    (executed : (run (program ctx choose fuel memory) world).run.1 = .completed work completion) :
    Origin ctx choose fuel memory world work completion := by
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at executed
  cases prior : (run ctx.prefix world).run.1 with
  | «prefix» previous => simp only [prior,OracleProgram.run,CanonicalTranscriptSampler.run_pure] at executed; contradiction
  | pairingUnavailable => simp only [prior,OracleProgram.run,CanonicalTranscriptSampler.run_pure] at executed; contradiction
  | prepared original =>
    simp only [prior,OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run,CanonicalTranscriptSampler.run_pure] at executed
    cases executed
    refine ⟨prior,rfl,rfl,?_⟩
    simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind,prior,OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil]

theorem accepted_flags {Memory : Type} (ctx : Context) (choose : Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (world : World) (work : Prepared) (completion : NativeGoldPcsAcceptance.Completion Memory work.jobs.length)
    (executed : (run (program ctx choose fuel memory) world).run.1 = .completed work completion)
    (next : Transcript) (accepted : completion.status = .accepted next) :
    HashWorkerPool.allAccepted completion.pool.workers = true ∧
      NativeGoldPcsClaim.verify ctx.parameters ctx.query ctx.opening.evaluation.val ctx.claimed = .ok () ∧ next = work.transcript := by
  have origin := completed_origin ctx choose fuel memory world work completion executed
  rw [origin.status] at accepted
  exact (NativeGoldPcsAcceptance.accepted_iff _ _ _ _ _ _ _).mp accepted

/-- Preparing the opening, accepting every column worker and verifying
the reconstructed claim are sufficient as well as necessary for acceptance. -/
theorem accepted_iff {Memory : Type} (ctx : Context) (choose : Scheduler Memory)
    (fuel : ℕ) (memory : Memory) (world : World) (work : Prepared) (next : Transcript) :
    (∃ completion, (run (program ctx choose fuel memory) world).run.1 = .completed work completion ∧
      completion.status = .accepted next) ↔
    (run ctx.prefix world).run.1 = .prepared work ∧
      HashWorkerPool.allAccepted
        (run (CausalHashWorkerPool.program (choose work) fuel (workers work) memory) world).run.1.workers = true ∧
      NativeGoldPcsClaim.verify ctx.parameters ctx.query ctx.opening.evaluation.val ctx.claimed = .ok () ∧
      next = work.transcript := by
  constructor
  · rintro ⟨completion, executed, accepted⟩
    have origin := completed_origin ctx choose fuel memory world work completion executed
    have flags := accepted_flags ctx choose fuel memory world work completion executed next accepted
    exact ⟨origin.prepared, by simpa only [origin.pool] using flags.1, flags.2⟩
  · rintro ⟨prepared, workersAccepted, claim, transcript⟩
    let pool := (run (CausalHashWorkerPool.program (choose work) fuel (workers work) memory) world).run.1
    refine ⟨⟨pool, NativeGoldPcsAcceptance.finish ctx.parameters ctx.query ctx.opening ctx.claimed work pool⟩, ?_, ?_⟩
    · simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind, prepared, run,
        CanonicalTranscriptSampler.run_pure, pool]
    · exact (NativeGoldPcsAcceptance.accepted_iff _ _ _ _ _ _ _).mpr ⟨workersAccepted, claim, transcript⟩

theorem accepted_value {Memory : Type} (ctx : Context) (choose : Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (world : World) (work : Prepared) (completion : NativeGoldPcsAcceptance.Completion Memory work.jobs.length)
    (executed : (run (program ctx choose fuel memory) world).run.1 = .completed work completion)
    (next : Transcript) (accepted : completion.status = .accepted next) :
    next = work.transcript ∧ ctx.claimed.val.map NativeFieldRepresentation.goldValue = List.ofFn (FlatMatrixFold.foldAll
      ((ctx.query.models.drop ctx.parameters.leftVariables.val).map (NativeGoldPackedMeaning.pairValue ctx.parameters.width.val))
      (fun index lane => NativeFieldRepresentation.goldValue
        (ctx.opening.evaluation.val[lane.val*2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val)+index.val]?.getD 0))) := by
  have origin := completed_origin ctx choose fuel memory world work completion executed
  have flags := accepted_flags ctx choose fuel memory world work completion executed next accepted
  have query := (NativeGoldPcsFinishComplete.prepared_finish ctx.tables ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed ctx.opening ctx.fieldFuel
    world work origin.prepared).1
  exact ⟨flags.2.2,NativeGoldPcsClaim.accepted_value _ _ _ _ query flags.2.1⟩

/-- Authentication and both coordinate checks use the final common cache of this whole causal run. -/
theorem accepted_workers {Memory : Type} (ctx : Context) (choose : Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (world : World) (work : Prepared) (completion : NativeGoldPcsAcceptance.Completion Memory work.jobs.length)
    (executed : (run (program ctx choose fuel memory) world).run.1 = .completed work completion)
    (next : Transcript) (accepted : completion.status = .accepted next)
    (history : List Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (run (program ctx choose fuel memory) world).run.2.Sublist history) :
    ∀ job ∈ work.jobs, ∃ leaf siblings, NativeGoldColumnAuthentication.decodePath work.geometry.height job.column.path.val = some (leaf,siblings) ∧
      job.column.path.val = leaf :: siblings.toList ∧
      simulateQ (JointHashCache.project history).cache.toPartialImpl
        (NativeMerkleVerifier.verifyPayload NativeGoldColumnAuthentication.encoding work.geometry.height job.index job.column.values leaf work.root siblings) = some true ∧
      NativeGoldColumnChecks.check work.geometry work.width work.random work.structured work.test work.evaluation job.column.values.val job.index = true := by
  have origin := completed_origin ctx choose fuel memory world work completion executed
  have flags := (accepted_flags ctx choose fuel memory world work completion executed next accepted).1
  have poolAccepted := flags
  rw [origin.pool] at poolAccepted
  have known : CausalHashWorkerPool.Known
      (JointHashCache.project history).cache
      (run (CausalHashWorkerPool.program (choose work) fuel (workers work) memory) world).run.2 := by
    intro input digest member
    have contained : Observation.hash input (List.ofFn digest) ∈ (run (program ctx choose fuel memory) world).run.2 := by
      rw [origin.log]
      exact List.mem_append_right _ member
    exact NativeHashOracleBridge.cache_known world _ truthful input digest
      (observed.subset contained)
  intro job member
  obtain ⟨index,same⟩ := List.mem_iff_get.mp member
  subst job
  exact NativeGoldColumnWorker.worker_raw_replay _ _ _ _ _ _ _ _ _ _
    (CausalHashWorkerPool.accepted_replays (choose work) fuel (workers work) memory world _ known poolAccepted index)

end
end FormalProof4FHE.HasteBoots.NativeGoldPcsProgram
