module
public import FormalProof4FHE.HasteBoots.CausalHashWorkerPoolCost
public import FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram
public import FormalProof4FHE.HasteBoots.NativeGoldPcsProgram
public import FormalProof4FHE.HasteBoots.ClosedByteMachineRootBudget
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldColumnWorkerCost
open CausalHashWorkerPool (logCost scheduled_cost_le)
open InputIndexedOracle (Input World)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open NativeGoldColumnAuthentication (Column columnCodec leafInput nodeInput nodes verify verifyDecoded decodePath)
open NativeGoldColumnWorker (Job)
open NativeBrakedownParameters (Geometry)
open NativeFieldRepresentation (GoldWord)
open OracleProgram (Program run)
noncomputable section

/-- One charge simultaneously dominates the oracle volume and 64 times the call count. -/
def charge (o : Observation) := max 64 (1 + (NativeParentLedgerPools.inputOf o).length)

theorem charge_bounds (log : List Observation) :
    64*log.length ≤ logCost charge log ∧
    log.length + ClosedByteMachineRootBudget.inputWork log ≤ logCost charge log := by
  induction log with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons o tail ih =>
    have count : 64 ≤ charge o := le_max_left _ _
    have volume : 1+(NativeParentLedgerPools.inputOf o).length ≤ charge o := le_max_right _ _
    change 64*(tail.length+1) ≤ charge o + logCost charge tail ∧
      tail.length+1+((NativeParentLedgerPools.inputOf o).length + ClosedByteMachineRootBudget.inputWork tail) ≤
        charge o + logCost charge tail
    omega

private theorem node_query_count (w : World) (index level : ℕ) (leaf : Digest)
    (siblings : List Digest) :
    (run (nodes index level leaf siblings) w).run.2.length = siblings.length := by
  induction siblings generalizing level leaf with
  | nil => rfl
  | cons sibling tail ih =>
    change (_ :: (run (nodes index (level+1) _ tail) w).run.2).length = (sibling :: tail).length
    rw [List.length_cons, List.length_cons, ih]

/-- The concrete path performs at most the leaf query and one query for
each sibling, including paths that reject early. -/
theorem column_query_count (w : World) (height index : ℕ) (root : Digest) (column : Column) :
    (run (verify height index root column) w).run.2.length ≤ height + 1 := by
  cases parsed : decodePath height column.path.val with
  | none =>
    rw [NativeGoldColumnAuthentication.invalid_path height index root column w parsed]
    exact Nat.zero_le _
  | some pair =>
    obtain ⟨leaf, siblings⟩ := pair
    by_cases matched : InputIndexedOracle.sha512 w (leafInput column.values) = leaf
    · simp only [verify, parsed, verifyDecoded, run, ObservationReplay.run_bind, ObservationReplay.hash,
        WriterT.run_mk, List.singleton_append, matched, ite_true, OracleProgram.run_bind,
        CanonicalTranscriptSampler.run_pure, List.append_nil, List.length_cons]
      rw [node_query_count, List.Vector.toList_length]
    · simp only [verify, parsed, verifyDecoded, run, ObservationReplay.run_bind,
        ObservationReplay.hash, WriterT.run_mk, List.singleton_append, matched, ite_false]
      change 1 ≤ height + 1
      omega

private theorem node_cost (w : World) (index level : ℕ) (leaf : Digest) (siblings : List Digest) :
    logCost charge (run (nodes index level leaf siblings) w).run.2 = 129*siblings.length := by
  induction siblings generalizing level leaf with
  | nil => rfl
  | cons s tail ih =>
    let input := if index / 2^level % 2 = 0 then nodeInput leaf s else nodeInput s leaf
    have bytes : input.length = 128 := by unfold input; split <;> simp [nodeInput]
    change logCost charge (.hash input _ :: (run (nodes index (level+1) _ tail) w).run.2) = _
    change max 64 (1+input.length) + logCost charge _ = _
    rw [bytes,ih,List.length_cons]
    omega

theorem column_budget (w : World) (height index : ℕ) (root : Digest) (column : Column) :
    logCost charge (run (verify height index root column) w).run.2 ≤ 3*(columnCodec.encode column).length := by
  cases parsed : decodePath height column.path.val with
  | none =>
    simp only [verify,parsed,run,CanonicalTranscriptSampler.run_pure]
    exact Nat.zero_le _
  | some pair =>
    obtain ⟨leaf,siblings⟩ := pair
    have path := congrArg List.length (NativeGoldColumnAuthentication.decodePath_spec _ _ _ _ parsed)
    simp only [List.length_cons,List.Vector.toList_length] at path
    have domain : NativeFieldWire.columnDomain.length = 23 := by decide +kernel
    have leafSize : (leafInput column.values).length = 23 + (NativeLookupRequestWire.rowCodec.encode column.values).length := by
      simp only [leafInput,List.length_append,domain]
    rw [NativeGoldColumnAuthentication.column_encode,List.length_append,NativeRootMessage.encode_length]
    simp only [verify,parsed,verifyDecoded,run,ObservationReplay.run_bind,ObservationReplay.hash,WriterT.run_mk,
      List.singleton_append]
    change max 64 (1+(leafInput column.values).length) + logCost charge _ ≤ _
    rw [leafSize]
    by_cases matched : InputIndexedOracle.sha512 w (leafInput column.values) = leaf
    · simp only [matched,ite_true,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil,node_cost,List.Vector.toList_length]
      omega
    · simp only [matched,ite_false,run,CanonicalTranscriptSampler.run_pure]
      change max 64 _ + 0 ≤ _
      omega

private theorem pool_budget {M : Type} (w : World) (jobs : List Job) (workers : HashWorkerPool.Workers Input Digest jobs.length)
    (choose : HashWorkerPool.Workers Input Digest jobs.length → M → Program (Option (Fin jobs.length) × M))
    (quiet : ∀ ws m world, (run (choose ws m) world).run.2 = []) (fuel : ℕ) (mem : M)
    (each : ∀ i, logCost charge (run (NativeHashOracleBridge.compile (workers i)) w).run.2 ≤
      3*(columnCodec.encode (jobs.get i).column).length) :
    logCost charge (run (CausalHashWorkerPool.program choose fuel workers mem) w).run.2 ≤
      3 * ∑ i, (columnCodec.encode (jobs.get i).column).length := by
  rw [Finset.mul_sum]
  exact (scheduled_cost_le choose quiet charge w fuel workers mem).trans (Finset.sum_le_sum fun i _ => each i)

/-- A bound on the draining fuel that is uniform across all oracle worlds. -/
theorem single_pool_remaining_queries (w : World) (g : Geometry) (width : ℕ)
    (random structured test evaluation : List GoldWord) (root : Digest) (jobs : List Job) :
    CausalHashWorkerPool.poolRemainingQueries
      (NativeGoldColumnWorker.workers g width random structured test evaluation root jobs) w ≤
        jobs.length * (g.height + 1) := by
  unfold CausalHashWorkerPool.poolRemainingQueries
  calc
    _ ≤ ∑ _ : Fin jobs.length, (g.height + 1) := by
      apply Finset.sum_le_sum
      intro slot _
      rw [CausalHashWorkerPool.remainingQueries, ← NativeHashOracleBridge.run_compile]
      simp only [NativeGoldColumnWorker.workers, NativeGoldColumnWorker.worker_compile, OracleProgram.run_bind,
        ObservationReplay.run_bind, run, CanonicalTranscriptSampler.run_pure, List.append_nil]
      exact column_query_count w _ _ _ _
    _ = _ := by simp

/-- A prepared opening can finish its modeled workers with one fuel step
per leaf or sibling hash, independently of the oracle's responses. -/
theorem single_prepared_drain_completes {M : Type} (ctx : NativeGoldPcsExecution.Context)
    (world : World) (work : NativeGoldPcsWorkers.Prepared) (fuel : ℕ) (memory : M)
    (prepared : (run ctx.prefix world).run.1 = .prepared work)
    (enough : work.jobs.length * (work.geometry.height + 1) ≤ fuel) :
    ∃ completion : NativeGoldPcsAcceptance.Completion M work.jobs.length,
      (run (NativeGoldPcsProgram.program ctx (fun _ => CausalHashWorkerPool.drain) fuel memory) world).run.1 =
        .completed work completion ∧
      ∀ slot, ∃ verdict, completion.pool.workers slot = pure verdict := by
  let pool := (run (CausalHashWorkerPool.program CausalHashWorkerPool.drain fuel
    (NativeGoldPcsProgram.workers work) memory) world).run.1
  refine ⟨⟨pool, NativeGoldPcsAcceptance.finish ctx.parameters ctx.query ctx.opening ctx.claimed work pool⟩,
    ?_, ?_⟩
  · simp only [NativeGoldPcsProgram.program, OracleProgram.run_bind, ObservationReplay.run_bind,
      prepared, run, CanonicalTranscriptSampler.run_pure, pool]
  · exact CausalHashWorkerPool.drain_finishes fuel (NativeGoldPcsProgram.workers work) memory world
      ((single_pool_remaining_queries world work.geometry work.width work.random work.structured
        work.test work.evaluation work.root work.jobs).trans enough)

theorem single_pool_budget {M : Type} (w : World) (g : Geometry) (width : ℕ)
    (random structured test evaluation : List GoldWord) (root : Digest) (jobs : List Job)
    (choose : HashWorkerPool.Workers Input Digest jobs.length → M → Program (Option (Fin jobs.length) × M))
    (quiet : ∀ ws m world, (run (choose ws m) world).run.2 = []) (fuel : ℕ) (mem : M) :
    logCost charge (run (CausalHashWorkerPool.program choose fuel
      (NativeGoldColumnWorker.workers g width random structured test evaluation root jobs) mem) w).run.2 ≤
      3 * ∑ i, (columnCodec.encode (jobs.get i).column).length := by
  apply pool_budget w jobs _ choose quiet fuel mem
  intro i
  simp only [NativeGoldColumnWorker.workers,NativeGoldColumnWorker.worker_compile,OracleProgram.run_bind,
    ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact column_budget w _ _ _ _

theorem batch_pool_budget {M : Type} (w : World) (g : Geometry) (width : ℕ)
    (random test : List GoldWord) (groups : List NativeGoldBatchColumnWorker.Response) (root : Digest) (jobs : List Job)
    (choose : HashWorkerPool.Workers Input Digest jobs.length → M → Program (Option (Fin jobs.length) × M))
    (quiet : ∀ ws m world, (run (choose ws m) world).run.2 = []) (fuel : ℕ) (mem : M) :
    logCost charge (run (CausalHashWorkerPool.program choose fuel
      (NativeGoldBatchColumnWorker.workers g width random test groups root jobs) mem) w).run.2 ≤
      3 * ∑ i, (columnCodec.encode (jobs.get i).column).length := by
  apply pool_budget w jobs _ choose quiet fuel mem
  intro i
  simp only [NativeGoldBatchColumnWorker.workers,NativeGoldBatchColumnWorker.worker_compile,OracleProgram.run_bind,
    ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact column_budget w _ _ _ _

private theorem attached_bytes (indices : List ℕ) (columns : NativePrefixCodec.Vector Column) (jobs : List Job)
    (attached : NativeGoldPcsWorkers.attach indices columns.val = some jobs) :
    (∑ i, (columnCodec.encode (jobs.get i).column).length) ≤
      ((NativePrefixCodec.vector columnCodec).encode columns).length := by
  have items := (NativeGoldPcsWorkers.attach_spec _ _ _ attached).2
  have lengths : List.ofFn (fun i => (columnCodec.encode (jobs.get i).column).length) =
      columns.val.map (fun c => (columnCodec.encode c).length) := by
    rw [←items,List.map_map]
    conv_rhs => rw [←List.ofFn_get jobs,List.map_ofFn]
    rfl
  rw [←List.sum_ofFn,lengths]
  change _ ≤ (_ ++ columns.val.flatMap columnCodec.encode).length
  simp [List.length_flatMap]

theorem single_opening_budget {M : Type} (w : World) (ctx : NativeGoldPcsExecution.Context)
    (work : NativeGoldPcsWorkers.Prepared) (prepared : (run ctx.prefix w).run.1 = .prepared work)
    (choose : NativeGoldPcsProgram.Scheduler M)
    (quiet : ∀ p ws m world, (run (choose p ws m) world).run.2 = []) (fuel : ℕ) (mem : M) :
    logCost charge (run (CausalHashWorkerPool.program (choose work) fuel (NativeGoldPcsProgram.workers work) mem) w).run.2 ≤
      3*(NativeGoldPcsOpening.codec.encode ctx.opening).length := by
  have pool := single_pool_budget w work.geometry work.width work.random work.structured work.test work.evaluation
    work.root work.jobs (choose work) (quiet work) fuel mem
  apply pool.trans
  apply Nat.mul_le_mul_left
  obtain ⟨_,_,_,sample,_,_,_,jobs,_,attached,rfl⟩ :=
    NativeGoldPcsWorkers.prepared_origin _ _ _ _ _ _ _ _ w work prepared
  apply (attached_bytes sample.indices ctx.opening.columns jobs attached).trans
  change _ ≤ (_ ++ (_ ++ (NativePrefixCodec.vector columnCodec).encode ctx.opening.columns)).length
  simp only [List.length_append]
  omega

theorem batch_opening_budget {M : Type} (w : World) (ctx : NativeGoldBatchPcsProgram.Context)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) w).run.1 = .prepared work)
    (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (quiet : ∀ p ws m world, (run (choose p ws m) world).run.2 = []) (fuel : ℕ) (mem : M) :
    logCost charge (run (CausalHashWorkerPool.program (choose work) fuel (NativeGoldBatchPcsProgram.workers work) mem) w).run.2 ≤
      3*(NativeGoldBatchOpening.codec.encode ctx.opening).length := by
  have pool := batch_pool_budget w work.geometry work.width work.random work.test work.groups work.root work.jobs
    (choose work) (quiet work) fuel mem
  apply pool.trans
  apply Nat.mul_le_mul_left
  obtain ⟨_,_,_,_,sample,_,_,_,jobs,_,_,_,_,attached,rfl⟩ :=
    NativeGoldBatchPcsProgram.prepared_origin ctx w work prepared
  apply (attached_bytes sample.indices ctx.opening.columns jobs attached).trans
  change _ ≤ (_ ++ (_ ++ (NativePrefixCodec.vector columnCodec).encode ctx.opening.columns)).length
  simp only [List.length_append]
  omega

end
end FormalProof4FHE.HasteBoots.NativeGoldColumnWorkerCost
