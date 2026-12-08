module

public import FormalProof4FHE.HasteBoots.NativeGoldPcsWorkers
public import FormalProof4FHE.HasteBoots.CausalHashWorkerPool

@[expose] public section

/-! Typed Merkle positions/path lengths follow from the actual checked prefix,
independently of primitive-root correctness and the encoder's mathematics. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPcsPaths

open NativeGoldBlockCode (Tables Stored description)
open NativeBrakedownContext (Parameters)
open NativeGoldPcsWorkers (Prepared)
open NativeGoldPcsWire (Query)
open NativeGoldPcsOpening (Opening)
open NativeLookupRequestWire (Row)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (run)
open OracleSpec OracleComp

theorem prepared_paths (tables : Tables) (parameters : Parameters Stored) (transcript : Transcript)
    (root : Digest) (query : Query) (values : Row) (opening : Opening) (fuel : ℕ) (world : World) (work : Prepared)
    (success : (run (NativeGoldPcsWorkers.protocol tables parameters transcript root query values opening fuel) world).run.1 = .prepared work) :
    ∀ job ∈ work.jobs, job.index < 2^work.geometry.height ∧ job.column.path.val.length = work.geometry.height+1 := by
  obtain ⟨geometry,state,weights,sample,planRoot,test,evaluation,jobs,encoded,attached,rfl⟩ :=
    NativeGoldPcsWorkers.prepared_origin tables parameters transcript root query values opening fuel world work success
  have original := (NativeGoldPcsEncoding.encoded_origin tables parameters transcript root query values opening fuel world geometry state weights sample planRoot test evaluation encoded).1
  obtain ⟨next,prior,_,_,_⟩ := NativeGoldPcsColumns.columns_origin description parameters transcript root query values opening fuel world geometry state weights sample original
  obtain ⟨parametersRead,shape,_,_,_⟩ := NativeGoldPcsPrelude.sampling_origin description parameters transcript root query values opening fuel world geometry (.finished state next) prior
  have checked := (NativeGoldPcsOpening.check_iff geometry parameters.queries opening).mp shape
  have spec := NativeBrakedownParameters.build_spec description parameters geometry parametersRead
  have sizes := NativeBrakedownParameters.computed_sizes description parameters geometry parametersRead
  have height : geometry.height = NativeBrakedownParameters.height geometry.blocks := by
    rw [sizes.2.2.2.2.2.2.2.1,sizes.2.1]
  have positive : 0 < geometry.blocks := by
    rw [sizes.2.1]
    exact Nat.pos_of_ne_zero spec.code.2.2.2.1
  have cover : geometry.blocks ≤ 2^geometry.height := by
    rw [height]
    exact NativeBrakedownParameters.leaves_cover geometry.blocks positive
  obtain ⟨_,_,_,_,_,_,_,bounded,_⟩ := NativeGoldPcsColumnsShape.columns_shape description parameters transcript root query values opening fuel world geometry state weights sample original
  have paired := NativeGoldPcsWorkers.attach_spec sample.indices opening.columns.val jobs attached
  intro job member
  have indexMember : job.index ∈ sample.indices := by rw [← paired.1]; exact List.mem_map.mpr ⟨job,member,rfl⟩
  have columnMember : job.column ∈ opening.columns.val := by rw [← paired.2]; exact List.mem_map.mpr ⟨job,member,rfl⟩
  exact ⟨(bounded job.index indexMember).trans_le cover,(checked.columns job.column columnMember).2⟩

/-- A prepared opening supplies the register worker's shape, length and
path hypotheses for each sampled column. -/
theorem prepared_register_worker (tables : Tables) (parameters : Parameters Stored) (transcript : Transcript)
    (root : Digest) (query : Query) (values : Row) (opening : Opening) (fuel : ℕ) (world : World) (work : Prepared)
    (success : (run (NativeGoldPcsWorkers.protocol tables parameters transcript root query values opening fuel) world).run.1 = .prepared work)
    (constructorTables : Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok parameters.code)
    (job : NativeGoldColumnWorker.Job) (member : job ∈ work.jobs) :
    ∃ (leaf : Digest) (siblings : List.Vector Digest work.geometry.height),
      NativeGoldColumnAuthentication.decodePath work.geometry.height job.column.path.val = some (leaf, siblings) ∧
      NativeHashOracleBridge.compile
        (NativeGoldColumnWorker.worker work.geometry work.width work.random work.structured work.test work.evaluation
          work.root job.index job.column) =
      NativeHashOracleBridge.compile (do
        let accepted ← NativeGoldColumnAuthentication.registerAuthentication (BitVec.ofNat 64 job.index)
          work.root leaf job.column.values siblings.toList
        if accepted then pure (NativeGoldColumnChecks.openingRegisterCheck work.geometry work.width work.random
          work.structured work.test work.evaluation job.column.values.val job.index)
        else pure false) := by
  have shape := NativeGoldPcsWorkers.prepared_shape tables parameters transcript root query values opening fuel
    world work success constructorTables message block blowup constructed job member
  have pathLength := (prepared_paths tables parameters transcript root query values opening fuel world work success job member).2
  obtain ⟨geometry,state,weights,sample,planRoot,test,evaluation,jobs,encoded,_,rfl⟩ :=
    NativeGoldPcsWorkers.prepared_origin tables parameters transcript root query values opening fuel world work success
  have columns := (NativeGoldPcsEncoding.encoded_origin tables parameters transcript root query values opening fuel
    world geometry state weights sample planRoot test evaluation encoded).1
  obtain ⟨next, sampled, _, _, _⟩ := NativeGoldPcsColumns.columns_origin description parameters transcript
    root query values opening fuel world geometry state weights sample columns
  have built := (NativeGoldPcsPrelude.sampling_origin description parameters transcript root query values opening
    fuel world geometry (.finished state next) sampled).1
  have spec := NativeBrakedownParameters.build_spec description parameters geometry built
  have sizes := NativeBrakedownParameters.computed_sizes description parameters geometry built
  have widthPositive := Nat.pos_of_ne_zero spec.basic.1
  have blocksPositive : 0 < geometry.blocks := by
    rw [sizes.2.1]
    exact Nat.pos_of_ne_zero spec.code.2.2.2.1
  have blockPositive : 0 < geometry.blockWidth := by
    rw [sizes.2.2.1]
    exact Nat.pos_of_ne_zero spec.code.2.2.2.2
  have widthBound : parameters.width.val ≤ geometry.rows := by
    rw [sizes.2.2.2.1]
    have p : 0 < 2^parameters.leftVariables.val := by positivity
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right parameters.width.val (Nat.succ_le_of_lt p)
  have rowsPositive := widthPositive.trans_le widthBound
  have randomBound : geometry.rows * parameters.width.val < 2^64 := by
    rw [sizes.2.2.2.1]
    exact spec.allocations.2.2.2.2.1
  have encodedBound : geometry.rows * geometry.blocks * geometry.blockWidth < 2^64 := by
    rw [sizes.2.2.2.1, sizes.2.1, sizes.2.2.1]
    exact spec.allocations.2.2.2.1
  have strideBound : geometry.blocks * geometry.blockWidth < 2^64 := by
    rw [sizes.2.1, sizes.2.2.1]
    exact spec.code.2.1
  obtain ⟨stride, indexBound, randomSize, structuredSize, testSize, evaluationSize, valueSize⟩ := shape
  have registerIndex : (BitVec.ofNat 64 job.index).toNat = job.index := by
    have blocksBound : geometry.blocks ≤ geometry.blocks * geometry.blockWidth := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left geometry.blocks (Nat.succ_le_of_lt blockPositive)
    exact Nat.mod_eq_of_lt ((indexBound.trans_le blocksBound).trans strideBound)
  have randomFits : (NativeGoldPcsColumns.random state).length ≤ 2^64 := by
    change (NativeGoldPcsColumns.random state).length = _ at randomSize
    rw [randomSize, Nat.mul_comm]
    exact randomBound.le
  have testFits : test.length ≤ 2^64 := by
    change test.length = _ at testSize
    rw [testSize, sizes.2.2.2.2.1, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right geometry.blockWidth (Nat.mul_le_mul_right geometry.blocks widthBound)).trans encodedBound.le
  have valueFits : job.column.values.val.length ≤ 2^64 := by
    change job.column.values.val.length = _ at valueSize
    rw [valueSize]
    have rowsBound : geometry.rows ≤ geometry.rows * geometry.blocks := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left geometry.rows (Nat.succ_le_of_lt blocksPositive)
    exact (Nat.mul_le_mul_right geometry.blockWidth rowsBound).trans encodedBound.le
  have heightBound : geometry.height ≤ 64 :=
    Nat.le_of_lt ((Nat.lt_succ_self _).trans (NativeBrakedownParameters.path_shift description parameters geometry built))
  cases path : job.column.path.val with
  | nil =>
    simp only [path, List.length_nil] at pathLength
    omega
  | cons leaf rest =>
    have length : rest.length = geometry.height := by
      simpa only [path, List.length_cons, Nat.add_right_cancel_iff] using pathLength
    let siblings : List.Vector Digest geometry.height := ⟨rest, length⟩
    have decoded : NativeGoldColumnAuthentication.decodePath geometry.height job.column.path.val =
        some (leaf, siblings) := by
      simp only [NativeGoldColumnAuthentication.decodePath, path, dite_eq_left length, siblings]
    refine ⟨leaf, siblings, ?_, ?_⟩
    · simpa only [path] using decoded
    have columnsShape : NativeGoldColumnChecks.Shape geometry parameters.width.val
        (BitVec.ofNat 64 job.index).toNat (NativeGoldPcsColumns.random state) weights test evaluation
          job.column.values.val := by
      rw [registerIndex]
      exact ⟨stride, indexBound, randomSize, structuredSize, testSize, evaluationSize, valueSize⟩
    simpa only [registerIndex] using NativeGoldColumnWorker.worker_register_loads_compile geometry
      parameters.width.val (NativeGoldPcsColumns.random state) weights test evaluation root (BitVec.ofNat 64 job.index)
      job.column leaf siblings heightBound decoded columnsShape rowsPositive randomFits valueFits testFits

/-- Compilation preserves the full hash query tree, including all residual
workers that the scheduler may inspect after a hash response. -/
private theorem compile_injective {A : Type} :
    Function.Injective (@NativeHashOracleBridge.compile A) := by
  intro left right equal
  induction left using OracleComp.inductionOn generalizing right with
  | pure value =>
    cases right with
    | pure other =>
      change OracleProgram.Program.pure value = OracleProgram.Program.pure other at equal
      injection equal with same
      subst other
      rfl
    | queryBind input next =>
      cases equal
  | query_bind input next ih =>
    cases right with
    | pure value =>
      cases equal
    | queryBind other tail =>
      change OracleProgram.Program.hash input (fun digest => NativeHashOracleBridge.compile (next digest)) =
        OracleProgram.Program.hash other (fun digest => NativeHashOracleBridge.compile (tail digest)) at equal
      injection equal with key tails
      subst other
      have same : next = tail := funext (fun digest => ih digest (congrFun tails digest))
      subst tail
      rfl

/-- Decode each assigned path and then run the register authentication and
coordinate loops. Prepared paths always pass this decoding check. -/
def registerWorker (work : Prepared) (job : NativeGoldColumnWorker.Job) :
    OracleComp (InputIndexedOracle.Input →ₒ Digest) Bool :=
  match NativeGoldColumnAuthentication.decodePath work.geometry.height job.column.path.val with
  | none => pure false
  | some (leaf, siblings) => do
    let accepted ← NativeGoldColumnAuthentication.registerAuthentication (BitVec.ofNat 64 job.index)
      work.root leaf job.column.values siblings.toList
    if accepted then pure (NativeGoldColumnChecks.openingRegisterCheck work.geometry work.width work.random
      work.structured work.test work.evaluation job.column.values.val job.index)
    else pure false

noncomputable def registerWorkers (work : Prepared) :
    HashWorkerPool.Workers InputIndexedOracle.Input Digest work.jobs.length :=
  fun slot => registerWorker work (work.jobs.get slot)

/-- The entire prepared worker array can be passed to the scheduler with
identical residual computations for every sequence of hash answers. -/
theorem prepared_register_workers (tables : Tables) (parameters : Parameters Stored) (transcript : Transcript)
    (root : Digest) (query : Query) (values : Row) (opening : Opening) (fuel : ℕ) (world : World) (work : Prepared)
    (success : (run (NativeGoldPcsWorkers.protocol tables parameters transcript root query values opening fuel) world).run.1 = .prepared work)
    (constructorTables : Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok parameters.code) :
    registerWorkers work = NativeGoldColumnWorker.workers work.geometry work.width work.random work.structured
      work.test work.evaluation work.root work.jobs := by
  funext slot
  let job := work.jobs.get slot
  have member : job ∈ work.jobs := List.get_mem _ _
  obtain ⟨leaf, siblings, decoded, equal⟩ :=
    prepared_register_worker tables parameters transcript root query values opening fuel world work success
      constructorTables message block blowup constructed job member
  apply compile_injective
  simpa only [registerWorkers, NativeGoldColumnWorker.workers, registerWorker, decoded, job] using equal.symm

/-- Substituting the register workers leaves the entire causal pool
program unchanged, for arbitrary scheduler and analysis fuel. -/
theorem prepared_register_pool {Memory : Type} (tables : Tables) (parameters : Parameters Stored)
    (transcript : Transcript) (root : Digest) (query : Query) (values : Row) (opening : Opening)
    (fieldFuel : ℕ) (world : World) (work : Prepared)
    (success : (run (NativeGoldPcsWorkers.protocol tables parameters transcript root query values opening fieldFuel) world).run.1 =
      .prepared work)
    (constructorTables : Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok parameters.code)
    (choose : HashWorkerPool.Workers InputIndexedOracle.Input Digest work.jobs.length → Memory →
      OracleProgram.Program (Option (Fin work.jobs.length) × Memory))
    (workerFuel : ℕ) (memory : Memory) :
    CausalHashWorkerPool.program choose workerFuel (registerWorkers work) memory =
      CausalHashWorkerPool.program choose workerFuel
        (NativeGoldColumnWorker.workers work.geometry work.width work.random work.structured
          work.test work.evaluation work.root work.jobs) memory :=
  congrArg (fun workers => CausalHashWorkerPool.program choose workerFuel workers memory)
    (prepared_register_workers tables parameters transcript root query values opening fieldFuel world work success
      constructorTables message block blowup constructed)

end FormalProof4FHE.HasteBoots.NativeGoldPcsPaths
