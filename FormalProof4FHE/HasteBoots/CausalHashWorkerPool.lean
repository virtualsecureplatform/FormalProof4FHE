module

public import FormalProof4FHE.HasteBoots.HashWorkerPool
public import FormalProof4FHE.HasteBoots.NativeHashOracleBridge
public import FormalProof4FHE.HasteBoots.CanonicalTranscriptSampler
@[expose] public section

/-! Causal mixed-oracle scheduling of the original hash workers. Scheduler
prequeries and worker hashes share the native history and lazy caches.
Acceptance replays every original worker in the resulting common cache.
Fuel is an extensible analysis prefix. Physical work, fairness, termination
and native scheduler/compiler refinement remain separate obligations. -/
namespace FormalProof4FHE.HasteBoots.CausalHashWorkerPool
open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open HashWorkerPool (Workers Outcome)
open OracleProgram (Program bind run)
open OracleSpec OracleComp
noncomputable section

def tick (worker : OracleComp (Input →ₒ Digest) Bool) : Program (OracleComp (Input →ₒ Digest) Bool) :=
  OracleComp.casesOn worker (fun value => .pure (pure value))
    (fun input next => .hash input (fun digest => .pure (next digest)))

def program {Memory : Type} {count : ℕ}
    (choose : Workers Input Digest count → Memory → Program (Option (Fin count) × Memory)) :
    ℕ → Workers Input Digest count → Memory → Program (Outcome Input Digest Memory count)
  | 0,workers,memory => .pure ⟨workers,memory⟩
  | fuel+1,workers,memory =>
    if HashWorkerPool.allAccepted workers then .pure ⟨workers,memory⟩ else
      bind (choose workers memory) (fun selected => match selected.1 with
      | none => .pure ⟨workers,selected.2⟩
      | some index => bind (tick (workers index)) (fun remaining =>
          program choose fuel (Function.update workers index remaining) selected.2))

/-- A worker whose complete execution contains exactly one hash reaches
its final Boolean after one causal advance and emits that same hash. -/
theorem tick_of_single_hash (worker : OracleComp (Input →ₒ Digest) Bool) (world : World)
    (value : Bool) (input : Input) (digest : Input)
    (executed : (run (NativeHashOracleBridge.compile worker) world).run =
      (value, [.hash input digest])) :
    (run (tick worker) world).run = (pure value, [.hash input digest]) := by
  cases worker with
  | pure result =>
    simp only [NativeHashOracleBridge.compile, run, CanonicalTranscriptSampler.run_pure] at executed
    cases executed
  | queryBind key next =>
    have result := executed
    simp only [NativeHashOracleBridge.compile, run, ObservationReplay.hash,
      ObservationReplay.run_bind, WriterT.run_mk, List.singleton_append] at result
    cases continued : next (InputIndexedOracle.sha512 world key) with
    | pure returned =>
      simp only [continued, NativeHashOracleBridge.compile, run,
        CanonicalTranscriptSampler.run_pure] at result
      change (next (InputIndexedOracle.sha512 world key),
        [Observation.hash key (List.ofFn (InputIndexedOracle.sha512 world key))]) = _
      rw [continued]
      exact congrArg (fun result : Bool × List Observation =>
        ((pure result.1 : OracleComp (Input →ₒ Digest) Bool), result.2)) result
    | queryBind later more =>
      simp only [continued, NativeHashOracleBridge.compile, run, ObservationReplay.hash,
        ObservationReplay.run_bind, WriterT.run_mk, List.singleton_append] at result
      have impossible := congrArg Prod.snd result
      simp at impossible

/-- Each worker tick uses the Merkle hash interface. SHAKE outputs in the
pool's mixed history can only come from the scheduler. -/
theorem output_free {Memory : Type} {count : ℕ}
    (choose : Workers Input Digest count → Memory → Program (Option (Fin count) × Memory))
    (quiet : ∀ workers memory world input offset bytes,
      Observation.output input offset bytes ∉ (run (choose workers memory) world).run.2)
    (fuel : ℕ) (workers : Workers Input Digest count) (memory : Memory) (world : World)
    (input : Input) (offset : ℕ) (bytes : Input) :
    Observation.output input offset bytes ∉ (run (program choose fuel workers memory) world).run.2 := by
  induction fuel generalizing workers memory with
  | zero => change Observation.output input offset bytes ∉ []; simp
  | succ fuel ih =>
    by_cases complete : HashWorkerPool.allAccepted workers = true
    · simp only [program, complete, ite_true, run, CanonicalTranscriptSampler.run_pure, List.not_mem_nil, not_false_eq_true]
    · simp only [program, complete, Bool.false_eq_true, ite_false, OracleProgram.run_bind, ObservationReplay.run_bind]
      cases selected : (run (choose workers memory) world).run.1.1 with
      | none =>
        simp only [run, CanonicalTranscriptSampler.run_pure, List.append_nil]
        exact quiet workers memory world input offset bytes
      | some index =>
        simp only [OracleProgram.run_bind, ObservationReplay.run_bind, List.mem_append, not_or]
        refine ⟨quiet workers memory world input offset bytes, ?_, ih _ _⟩
        generalize workers index = worker
        cases worker with
        | pure value => change Observation.output input offset bytes ∉ []; simp
        | queryBind key continuation =>
          change Observation.output input offset bytes ∉ [.hash key (List.ofFn (InputIndexedOracle.sha512 world key))]
          simp

def Known (cache : (Input →ₒ Digest).QueryCache) (log : List Observation) : Prop :=
  ∀ input digest, Observation.hash input (List.ofFn digest) ∈ log → cache input = some digest

theorem known_sublist {cache : (Input →ₒ Digest).QueryCache} {before after : List Observation}
    (known : Known cache after) (sublist : before.Sublist after) : Known cache before :=
  fun input digest member => known input digest (sublist.subset member)

/-- One actual native hash fixes the same residual in any cache containing its observed answer. -/
theorem tick_replay (worker : OracleComp (Input →ₒ Digest) Bool) (world : World)
    (cache : (Input →ₒ Digest).QueryCache) (known : Known cache (run (tick worker) world).run.2) :
    simulateQ cache.toPartialImpl worker = simulateQ cache.toPartialImpl (run (tick worker) world).run.1 := by
  cases worker with
  | pure value => rfl
  | queryBind input next =>
    have cached : cache input = some (InputIndexedOracle.sha512 world input) := known input _ List.mem_cons_self
    change simulateQ cache.toPartialImpl ((liftM ((Input →ₒ Digest).query input) : OracleComp (Input →ₒ Digest) Digest) >>= next) = _
    rw [simulateQ_bind,simulateQ_spec_query,QueryCache.toPartialImpl_apply,cached]
    rfl

/-- Advancing a worker by one query preserves its eventual verdict in
the same world. -/
theorem tick_preserves_value (worker : OracleComp (Input →ₒ Digest) Bool) (world : World) :
    (simulateQ (NativeHashOracleBridge.implementation world) (run (tick worker) world).run.1).run.1 =
      (simulateQ (NativeHashOracleBridge.implementation world) worker).run.1 := by
  cases worker with
  | pure value => rfl
  | queryBind input next => rfl

/-- Number of hashes still requested by a residual worker in a fixed world. -/
def remainingQueries (worker : OracleComp (Input →ₒ Digest) Bool) (world : World) : ℕ :=
  (simulateQ (NativeHashOracleBridge.implementation world) worker).run.2.length

theorem remainingQueries_zero (worker : OracleComp (Input →ₒ Digest) Bool) (world : World) :
    remainingQueries worker world = 0 ↔ ∃ value, worker = pure value := by
  cases worker with
  | pure value =>
    exact ⟨fun _ => ⟨value, rfl⟩, fun _ => rfl⟩
  | queryBind input next =>
    constructor
    · intro empty
      change Nat.succ _ = 0 at empty
      exact (Nat.noConfusion empty)
    · rintro ⟨value, equal⟩
      cases equal

theorem remainingQueries_tick (worker : OracleComp (Input →ₒ Digest) Bool) (world : World)
    (pending : 0 < remainingQueries worker world) :
    remainingQueries (run (tick worker) world).run.1 world + 1 = remainingQueries worker world := by
  cases worker with
  | pure value => cases pending
  | queryBind input next => rfl

open scoped BigOperators in
/-- The sum of the remaining worker hash calls in a fixed world. -/
def poolRemainingQueries {count : ℕ} (workers : Workers Input Digest count) (world : World) : ℕ :=
  ∑ slot : Fin count, remainingQueries (workers slot) world

open scoped BigOperators in
private theorem poolRemainingQueries_tick {count : ℕ} (workers : Workers Input Digest count)
    (world : World) (index : Fin count) (pending : 0 < remainingQueries (workers index) world) :
    poolRemainingQueries (Function.update workers index (run (tick (workers index)) world).run.1)
      world + 1 = poolRemainingQueries workers world := by
  unfold poolRemainingQueries
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ index),
    ← Finset.sum_erase_add _ (fun slot => remainingQueries (workers slot) world) (Finset.mem_univ index)]
  rw [Function.update_self, Nat.add_assoc, remainingQueries_tick _ _ pending]
  congr 1
  apply Finset.sum_congr rfl
  intro slot inside
  rw [Function.update_of_ne (Finset.mem_erase.mp inside).1]

/-- Choose a residual that still needs a query, without consulting the
oracle. Stop once every worker has returned a Boolean result. -/
noncomputable def drain {Memory : Type} {count : ℕ} (workers : Workers Input Digest count)
    (memory : Memory) : Program (Option (Fin count) × Memory) := by
  classical
  exact if pending : ∃ index, ¬ ∃ value, workers index = pure value then
    .pure (some (Classical.choose pending), memory)
  else
    .pure (none, memory)

/-- Draining changes only the workers, so the next opening starts with
the same scheduler memory. -/
theorem drain_preserves_memory {Memory : Type} {count : ℕ}
    (fuel : ℕ) (workers : Workers Input Digest count) (memory : Memory) (world : World) :
    (run (program drain fuel workers memory) world).run.1.memory = memory := by
  classical
  induction fuel generalizing workers with
  | zero => rfl
  | succ fuel ih =>
    by_cases complete : HashWorkerPool.allAccepted workers = true
    · simp only [program, complete, ite_true, run, CanonicalTranscriptSampler.run_pure]
    · by_cases pending : ∃ index, ¬ ∃ value, workers index = pure value
      · simpa only [program, complete, Bool.false_eq_true, ite_false, OracleProgram.run_bind,
          ObservationReplay.run_bind, drain, dite_eq_left pending, run,
          CanonicalTranscriptSampler.run_pure] using
          ih (Function.update workers (Classical.choose pending)
            (run (tick (workers (Classical.choose pending))) world).run.1)
      · simp only [program, complete, Bool.false_eq_true, ite_false, OracleProgram.run_bind,
          ObservationReplay.run_bind, drain, dite_eq_right pending, run,
          CanonicalTranscriptSampler.run_pure]

/-- The oracle-free draining scheduler resolves all workers once its fuel
covers the remaining hash calls, including workers that reject. -/
theorem drain_finishes {Memory : Type} {count : ℕ}
    (fuel : ℕ) (workers : Workers Input Digest count) (memory : Memory) (world : World)
    (enough : poolRemainingQueries workers world ≤ fuel) (slot : Fin count) :
    ∃ verdict, (run (program drain fuel workers memory) world).run.1.workers slot = pure verdict := by
  classical
  induction fuel generalizing workers memory with
  | zero =>
    have bound : remainingQueries (workers slot) world ≤ poolRemainingQueries workers world := by
      unfold poolRemainingQueries
      exact Finset.single_le_sum (f := fun index => remainingQueries (workers index) world)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ slot)
    exact (remainingQueries_zero _ _).mp (Nat.le_zero.mp (bound.trans enough))
  | succ fuel ih =>
    by_cases complete : HashWorkerPool.allAccepted workers = true
    · simp only [program, complete, ite_true, OracleProgram.run, CanonicalTranscriptSampler.run_pure]
      exact ⟨true, HashWorkerPool.allAccepted_sound _ complete slot⟩
    · by_cases pending : ∃ index, ¬ ∃ value, workers index = pure value
      · let index := Classical.choose pending
        have positive : 0 < remainingQueries (workers index) world :=
          Nat.pos_of_ne_zero fun zero => Classical.choose_spec pending ((remainingQueries_zero _ _).mp zero)
        have decreased := poolRemainingQueries_tick workers world index positive
        have rest : poolRemainingQueries
            (Function.update workers index (run (tick (workers index)) world).run.1) world ≤ fuel := by
          omega
        simpa only [program, complete, Bool.false_eq_true, ite_false, OracleProgram.run_bind,
          ObservationReplay.run_bind, drain, dite_eq_left pending, OracleProgram.run,
          CanonicalTranscriptSampler.run_pure, index] using ih _ memory rest
      · have returned : ∃ value, workers slot = pure value := by
          by_contra absent
          exact pending ⟨slot, absent⟩
        simpa only [program, complete, Bool.false_eq_true, ite_false, OracleProgram.run_bind,
          ObservationReplay.run_bind, drain, dite_eq_right pending, OracleProgram.run,
          CanonicalTranscriptSampler.run_pure] using returned

/-- Interleaving worker ticks does not change any worker's eventual
verdict in the shared world. -/
theorem program_preserves_worker_value {Memory : Type} {count : ℕ}
    (choose : Workers Input Digest count → Memory → Program (Option (Fin count) × Memory))
    (fuel : ℕ) (workers : Workers Input Digest count) (memory : Memory) (world : World)
    (slot : Fin count) :
    (simulateQ (NativeHashOracleBridge.implementation world)
      ((run (program choose fuel workers memory) world).run.1.workers slot)).run.1 =
      (simulateQ (NativeHashOracleBridge.implementation world) (workers slot)).run.1 := by
  induction fuel generalizing workers memory with
  | zero => rfl
  | succ fuel ih =>
    by_cases complete : HashWorkerPool.allAccepted workers = true
    · simp only [program, complete, ite_true, OracleProgram.run, CanonicalTranscriptSampler.run_pure]
    · simp only [program, complete, Bool.false_eq_true, ite_false, OracleProgram.run_bind,
        ObservationReplay.run_bind]
      cases selected : (run (choose workers memory) world).run.1.1 with
      | none => simp only [OracleProgram.run, CanonicalTranscriptSampler.run_pure]
      | some index =>
        simp only [OracleProgram.run_bind, ObservationReplay.run_bind]
        rw [ih]
        by_cases same : slot = index
        · subst slot
          rw [Function.update_self, tick_preserves_value]
        · rw [Function.update_of_ne same]

/-- Scheduler prequeries and interleaved worker steps remain in one complete causal history. -/
theorem program_replays {Memory : Type} {count : ℕ}
    (choose : Workers Input Digest count → Memory → Program (Option (Fin count) × Memory))
    (fuel : ℕ) (workers : Workers Input Digest count) (memory : Memory) (world : World)
    (cache : (Input →ₒ Digest).QueryCache) (known : Known cache (run (program choose fuel workers memory) world).run.2) :
    ∀ index, simulateQ cache.toPartialImpl (workers index) =
      simulateQ cache.toPartialImpl ((run (program choose fuel workers memory) world).run.1.workers index) := by
  induction fuel generalizing workers memory with
  | zero => intro index; rfl
  | succ fuel ih =>
    by_cases complete : HashWorkerPool.allAccepted workers = true
    · intro index
      simp only [program,complete,ite_true,OracleProgram.run,CanonicalTranscriptSampler.run_pure]
    · simp only [program,complete,Bool.false_eq_true,ite_false,OracleProgram.run_bind,ObservationReplay.run_bind] at known ⊢
      cases selected : (run (choose workers memory) world).run.1.1 with
      | none =>
        intro index
        simp only [OracleProgram.run,CanonicalTranscriptSampler.run_pure]
      | some index =>
        simp only [selected,OracleProgram.run_bind,ObservationReplay.run_bind] at known ⊢
        have stepKnown : Known cache (run (tick (workers index)) world).run.2 :=
          known_sublist known ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))
        have laterKnown : Known cache (run (program choose fuel
            (Function.update workers index (run (tick (workers index)) world).run.1)
            (run (choose workers memory) world).run.1.2) world).run.2 :=
          known_sublist known ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _))
        have tail := ih _ _ laterKnown
        intro current
        rw [← tail current]
        by_cases same : current = index
        · subst current
          rw [Function.update_self]
          exact tick_replay _ world cache stepKnown
        · rw [Function.update_of_ne same]

theorem accepted_replays {Memory : Type} {count : ℕ}
    (choose : Workers Input Digest count → Memory → Program (Option (Fin count) × Memory))
    (fuel : ℕ) (workers : Workers Input Digest count) (memory : Memory) (world : World)
    (cache : (Input →ₒ Digest).QueryCache) (known : Known cache (run (program choose fuel workers memory) world).run.2)
    (accepted : HashWorkerPool.allAccepted (run (program choose fuel workers memory) world).run.1.workers = true)
    (index : Fin count) : simulateQ cache.toPartialImpl (workers index) = some true := by
  rw [program_replays choose fuel workers memory world cache known index,HashWorkerPool.allAccepted_sound _ accepted index]
  rfl

/-- The actual mixed log supplies every needed answer, even after later shared work. -/
theorem accepted_actual {Memory : Type} {count : ℕ}
    (choose : Workers Input Digest count → Memory → Program (Option (Fin count) × Memory))
    (fuel : ℕ) (workers : Workers Input Digest count) (memory : Memory) (world : World)
    (earlier later : List Observation) (past : ObservationReplay.Agrees world earlier) (future : ObservationReplay.Agrees world later)
    (accepted : HashWorkerPool.allAccepted (run (program choose fuel workers memory) world).run.1.workers = true)
    (index : Fin count) :
    simulateQ (JointHashCache.project (earlier ++ (run (program choose fuel workers memory) world).run.2 ++ later)).cache.toPartialImpl
      (workers index) = some true := by
  apply accepted_replays choose fuel workers memory world _ _ accepted index
  intro input digest member
  apply NativeHashOracleBridge.cache_known world _ _ input digest
    (List.mem_append_left _ (List.mem_append_right earlier member))
  exact (ObservationReplay.agrees_append world _ later).mpr
    ⟨(ObservationReplay.agrees_append world earlier _).mpr ⟨past,(OracleProgram.run_replay _).truthful world⟩,future⟩


/-- Increasing analysis fuel only extends the native history; cancellation does not restart work. -/
theorem log_prefix {Memory : Type} {count : ℕ}
    (choose : Workers Input Digest count → Memory → Program (Option (Fin count) × Memory))
    (first extra : ℕ) (workers : Workers Input Digest count) (memory : Memory) (world : World) :
    (run (program choose first workers memory) world).run.2.IsPrefix
      (run (program choose (first+extra) workers memory) world).run.2 := by
  induction first generalizing workers memory with
  | zero => exact List.nil_prefix
  | succ first ih =>
    by_cases complete : HashWorkerPool.allAccepted workers = true
    · simp only [Nat.succ_add,program,complete,ite_true,OracleProgram.run,CanonicalTranscriptSampler.run_pure]
      exact List.nil_prefix
    · simp only [Nat.succ_add,program,complete,Bool.false_eq_true,ite_false,OracleProgram.run_bind,ObservationReplay.run_bind]
      cases selected : (run (choose workers memory) world).run.1.1 with
      | none =>
        simp only [OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil]
        exact List.prefix_rfl
      | some index =>
        simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
        obtain ⟨suffix,extension⟩ := ih (Function.update workers index (run (tick (workers index)) world).run.1)
          (run (choose workers memory) world).run.1.2
        refine ⟨suffix,?_⟩
        simpa only [List.append_assoc] using congrArg
          (fun log => (run (choose workers memory) world).run.2 ++ (run (tick (workers index)) world).run.2 ++ log) extension

end
end FormalProof4FHE.HasteBoots.CausalHashWorkerPool
