module

public import FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram
public import FormalProof4FHE.HasteBoots.NativeGoldBlockCodeMeaning
public import FormalProof4FHE.HasteBoots.NativeGoldPcsPaths
@[expose] public section

/-! Computed batch responses are codewords of their original message lanes.
The constructor fixes symbol width and polynomial degree independently of the
number of random-test rows. Primitive-root correctness remains a backend premise;
no supplied encoded-response or encoder-correctness certificate is used. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldBatchResponseMeaning
open NativeGoldBatchPcsProgram (Context Prepared)
open NativeGoldBlockCode (Tables Stored encoding logSize description)
open NativeUsizeMessage (Usize)
open NativeFieldRepresentation (GoldWord goldValue)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def Lane (ctx : Context) (work : Prepared) (words : List GoldWord) (lane : ℕ) :=
  NativeGoldResponseMeaning.laneWord (encoding ctx.parameters.code work.planRoot) words lane

theorem lane_value (ctx : Context) (work : Prepared) (words : List GoldWord) (lane : ℕ)
    (symbol : Fin (2^(logSize ctx.parameters.code))) (component : Fin ctx.parameters.code.blockWidth.val) :
    Lane ctx work words lane symbol component = NativeGoldColumnChecks.view words
      (lane*(2^(logSize ctx.parameters.code)*ctx.parameters.code.blockWidth.val)+symbol.val*ctx.parameters.code.blockWidth.val+component.val) := by
  change goldValue (words[lane*(2^(logSize ctx.parameters.code)*ctx.parameters.code.blockWidth.val)+(finProdFinEquiv (symbol,component)).val]?.getD 0) = _
  rw [finProdFinEquiv_apply_val]
  unfold NativeGoldColumnChecks.view
  congr 3; ring

def Domain (ctx : Context) (primitive : IsPrimitiveRoot (goldValue ctx.parameters.code.domainRoot) (2^(logSize ctx.parameters.code+1))) :=
  NTTButterfly.domain (logSize ctx.parameters.code) (goldValue ctx.parameters.code.domainRoot) primitive

theorem prepared_geometry (ctx : Context) (world : World) (work : Prepared)
    (executed : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work) :
    NativeBrakedownParameters.build description ctx.parameters = some work.geometry := by
  obtain ⟨geometry,binding,state,weights,sample,planRoot,test,evaluations,jobs,prior,_,_,_,_,rfl⟩ := NativeGoldBatchPcsProgram.prepared_origin ctx world work executed
  obtain ⟨next,prelude,_,_,_⟩ := NativeGoldBatchColumns.columns_origin description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel world geometry binding state weights sample prior
  exact (NativeGoldBatchPrelude.sampling_origin description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel world geometry binding (.finished state next) prelude).1

theorem prepared_test (ctx : Context) (world : World) (work : Prepared)
    (executed : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (constructorTables : Tables) (message block blowup : Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok ctx.parameters.code)
    (primitive : IsPrimitiveRoot (goldValue ctx.parameters.code.domainRoot) (2^(logSize ctx.parameters.code+1))) :
    ∀ lane < work.width,
      Lane ctx work work.test lane = BlockEncoder.encode (Domain ctx primitive)
        (NativeGoldRowMeaning.coefficients (encoding ctx.parameters.code work.planRoot) ctx.parameters.code.messageBlocks.val
          ((ctx.opening.test.val.drop (lane*ctx.parameters.code.messageLength.val)).take ctx.parameters.code.messageLength.val)) ∧
      Lane ctx work work.test lane ∈ BlockCode.code (Domain ctx primitive) ctx.parameters.code.messageBlocks.val ctx.parameters.code.blockWidth.val := by
  obtain ⟨geometry,binding,state,weights,sample,planRoot,test,evaluations,jobs,_,_,encoded,_,_,rfl⟩ := NativeGoldBatchPcsProgram.prepared_origin ctx world work executed
  exact NativeGoldBlockCodeMeaning.response_lanes constructorTables message block blowup ctx.parameters.code constructed planRoot _ _ _ encoded primitive

/-- Every original response has its computed encoded vector at the same index;
all lanes are interpreted in the retained code's domain. -/
theorem prepared_evaluation (ctx : Context) (world : World) (work : Prepared)
    (executed : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (constructorTables : Tables) (message block blowup : Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok ctx.parameters.code)
    (primitive : IsPrimitiveRoot (goldValue ctx.parameters.code.domainRoot) (2^(logSize ctx.parameters.code+1)))
    (index : Fin work.evaluations.length) :
    ∃ original : NativeLookupRequestWire.Row, ctx.opening.evaluations.val[index.val]? = some original ∧
      ∀ lane < work.width,
        Lane ctx work (work.evaluations.get index) lane = BlockEncoder.encode (Domain ctx primitive)
          (NativeGoldRowMeaning.coefficients (encoding ctx.parameters.code work.planRoot) ctx.parameters.code.messageBlocks.val
            ((original.val.drop (lane*ctx.parameters.code.messageLength.val)).take ctx.parameters.code.messageLength.val)) ∧
        Lane ctx work (work.evaluations.get index) lane ∈ BlockCode.code (Domain ctx primitive) ctx.parameters.code.messageBlocks.val ctx.parameters.code.blockWidth.val := by
  obtain ⟨geometry,binding,state,weights,sample,planRoot,test,evaluations,jobs,_,_,_,encoded,_,rfl⟩ := NativeGoldBatchPcsProgram.prepared_origin ctx world work executed
  have paired := NativeGoldBatchPcsProgram.encodeAll_spec ctx.parameters planRoot ctx.opening.evaluations.val evaluations encoded
  have bound : index.val < ctx.opening.evaluations.val.length := by rw [paired.length_eq]; exact index.isLt
  refine ⟨ctx.opening.evaluations.val[index.val],List.getElem?_eq_getElem bound,?_⟩
  exact NativeGoldBlockCodeMeaning.response_lanes constructorTables message block blowup ctx.parameters.code constructed planRoot _ _ _
    (paired.get bound index.isLt) primitive

/-- The actual zip has the original response counts, so every checked group
has coded lanes; duplicate left-prefix groups need no extra authentication. -/
theorem prepared_groups (ctx : Context) (world : World) (work : Prepared)
    (executed : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (constructorTables : Tables) (message block blowup : Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok ctx.parameters.code)
    (primitive : IsPrimitiveRoot (goldValue ctx.parameters.code.domainRoot) (2^(logSize ctx.parameters.code+1))) :
    ∀ response ∈ work.groups, ∀ lane < work.width,
      Lane ctx work response.2 lane ∈ BlockCode.code (Domain ctx primitive) ctx.parameters.code.messageBlocks.val ctx.parameters.code.blockWidth.val := by
  intro response member lane bound
  have present : response.2 ∈ work.evaluations := List.of_mem_zip member |>.2
  obtain ⟨index,same⟩ := List.mem_iff_get.mp present
  obtain ⟨original,_,coded⟩ := prepared_evaluation ctx world work executed constructorTables message block blowup constructed primitive index
  rw [← same]
  exact (coded lane bound).2

theorem height_power (exponent : ℕ) : NativeBrakedownParameters.height (2^exponent) = exponent := by
  have upper := NativeBrakedownParameters.height_minimal (2^exponent) exponent (by rfl)
  have lower := NativeBrakedownParameters.leaves_cover (2^exponent) (by positivity)
  by_contra different
  have smaller : NativeBrakedownParameters.height (2^exponent) < exponent := by omega
  have strict := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) smaller
  omega

/-- Actual successful preparation and the retained constructor identify the
flat response address, symbol width and Merkle height with the polynomial code. -/
theorem prepared_layout (ctx : Context) (world : World) (work : Prepared)
    (executed : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (constructorTables : Tables) (message block blowup : Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok ctx.parameters.code) :
    work.geometry.blocks = 2^(logSize ctx.parameters.code) ∧
      work.geometry.blockWidth = ctx.parameters.code.blockWidth.val ∧
      work.geometry.stride = 2^(logSize ctx.parameters.code)*ctx.parameters.code.blockWidth.val ∧
      work.geometry.height = logSize ctx.parameters.code := by
  have sizes := NativeBrakedownParameters.computed_sizes description ctx.parameters work.geometry (prepared_geometry ctx world work executed)
  have blocks : work.geometry.blocks = 2^(logSize ctx.parameters.code) := sizes.2.1.trans (NativeGoldBlockCodeMeaning.constructor_log constructorTables message block blowup ctx.parameters.code constructed).2
  have width : work.geometry.blockWidth = ctx.parameters.code.blockWidth.val := sizes.2.2.1
  exact ⟨blocks,width,by rw [sizes.2.2.2.2.1,blocks,width],by rw [sizes.2.2.2.2.2.2.2.1,blocks,height_power]⟩

open OracleSpec OracleComp in
/-- Batch preparation supplies the register worker's path, common-buffer
shape and allocation bounds for each assigned column. -/
theorem prepared_register_worker (ctx : Context) (world : World) (work : Prepared)
    (executed : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (constructorTables : Tables) (message block blowup : Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok ctx.parameters.code)
    (job : NativeGoldColumnWorker.Job) (member : job ∈ work.jobs) :
    ∃ (leaf : NativeRootMessage.Digest) (siblings : List.Vector NativeRootMessage.Digest work.geometry.height),
      NativeGoldColumnAuthentication.decodePath work.geometry.height job.column.path.val = some (leaf, siblings) ∧
      NativeHashOracleBridge.compile (NativeGoldBatchColumnWorker.worker work.geometry work.width work.random
        work.test work.groups work.root job.index job.column) =
      NativeHashOracleBridge.compile (do
        let accepted ← NativeGoldColumnAuthentication.registerAuthentication (BitVec.ofNat 64 job.index)
          work.root leaf job.column.values siblings.toList
        if accepted then pure (NativeGoldBatchColumnWorker.registerCheck work.geometry work.width work.random
          work.test job.column.values.val work.groups job.index)
        else pure false) := by
  have stride := (prepared_layout ctx world work executed constructorTables message block blowup constructed).2.2.1
  obtain ⟨g,binding,state,weights,sample,planRoot,test,evaluations,jobs,prior,_,encoded,_,attached,rfl⟩ :=
    NativeGoldBatchPcsProgram.prepared_origin ctx world work executed
  obtain ⟨next,prelude,_,drawn,_⟩ := NativeGoldBatchColumns.columns_origin description ctx.parameters
    ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel world g binding state weights sample prior
  obtain ⟨built,_,openingChecked,_⟩ := NativeGoldBatchPrelude.sampling_origin description ctx.parameters
    ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel world g binding (.finished state next) prelude
  have spec := NativeBrakedownParameters.build_spec description ctx.parameters g built
  have sizes := NativeBrakedownParameters.computed_sizes description ctx.parameters g built
  obtain ⟨indices, columns⟩ := NativeGoldPcsWorkers.attach_spec _ _ _ attached
  have indexMember : job.index ∈ sample.indices := by
    rw [← indices]
    exact List.mem_map.mpr ⟨job, member, rfl⟩
  have columnMember : job.column ∈ ctx.opening.columns.val := by
    rw [← columns]
    exact List.mem_map.mpr ⟨job, member, rfl⟩
  have sampleShape := NativeIndexRequest.accepted_shape _ _ _ _ world sample drawn
  have indexBound : job.index < g.blocks := by
    rw [sizes.2.1]
    exact sampleShape.2.2.2.2.1 job.index ((NativeIndexRequest.mem_distinct sample.draws job.index).mp
      (sampleShape.2.1 ▸ indexMember))
  have checked := (NativeGoldBatchOpening.check_iff _ _ _ _).mp openingChecked
  obtain ⟨valueCount, pathCount⟩ := checked.columns job.column columnMember
  have randomSize := (NativeGoldBatchPrelude.finished_values description ctx.parameters ctx.parent ctx.root
    ctx.queries ctx.values ctx.opening ctx.fieldFuel world g binding state next prelude).1
  have testSize := (NativeGoldRowEncoding.encodeResponses_shape _ _ _ _ encoded).2.1
  let work : Prepared := ⟨g,binding,state,weights,sample,planRoot,test,evaluations,jobs,ctx.root,ctx.parameters.width.val⟩
  have randomCount : work.random.length = work.width*g.rows := by
    simpa only [Prepared.random, List.length_map, work, Nat.mul_comm] using randomSize
  have testCount : test.length = work.width*g.stride := by
    change g.stride = _ at stride
    rw [stride]
    exact testSize
  have colsCount : job.column.values.val.length = g.rows*g.blockWidth :=
    valueCount.trans sizes.2.2.2.2.2.1
  have widthBound : work.width ≤ g.rows := by
    rw [sizes.2.2.2.1]
    have p : 0 < 2^ctx.parameters.leftVariables.val := by positivity
    simpa only [work, Nat.one_mul] using Nat.mul_le_mul_right work.width (Nat.succ_le_of_lt p)
  have rowsPositive : 0 < g.rows := (Nat.pos_of_ne_zero spec.basic.1).trans_le widthBound
  have blocksPositive : 0 < g.blocks := by
    rw [sizes.2.1]
    exact Nat.pos_of_ne_zero spec.code.2.2.2.1
  have blockPositive : 0 < g.blockWidth := by
    rw [sizes.2.2.1]
    exact Nat.pos_of_ne_zero spec.code.2.2.2.2
  have encodedBound : g.rows*g.blocks*g.blockWidth < 2^64 := by
    rw [sizes.2.2.2.1, sizes.2.1, sizes.2.2.1]
    exact spec.allocations.2.2.2.1
  have strideBound : g.blocks*g.blockWidth < 2^64 := by
    rw [sizes.2.1, sizes.2.2.1]
    exact spec.code.2.1
  have registerIndex : (BitVec.ofNat 64 job.index).toNat = job.index := by
    have blocksBound : g.blocks ≤ g.blocks*g.blockWidth := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left g.blocks (Nat.succ_le_of_lt blockPositive)
    exact Nat.mod_eq_of_lt ((indexBound.trans_le blocksBound).trans strideBound)
  have randomFits : work.random.length ≤ 2^64 := by
    rw [randomCount, Nat.mul_comm, sizes.2.2.2.1]
    exact spec.allocations.2.2.2.2.1.le
  have testFits : test.length ≤ 2^64 := by
    rw [testCount, sizes.2.2.2.2.1, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right g.blockWidth (Nat.mul_le_mul_right g.blocks widthBound)).trans encodedBound.le
  have valueFits : job.column.values.val.length ≤ 2^64 := by
    rw [colsCount]
    have rowsBound : g.rows ≤ g.rows*g.blocks := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left g.rows (Nat.succ_le_of_lt blocksPositive)
    exact (Nat.mul_le_mul_right g.blockWidth rowsBound).trans encodedBound.le
  have heightBound : g.height ≤ 64 :=
    Nat.le_of_lt ((Nat.lt_succ_self _).trans (NativeBrakedownParameters.path_shift description ctx.parameters g built))
  have shape : NativeGoldColumnChecks.Shape g work.width (BitVec.ofNat 64 job.index).toNat
      work.random work.random test test job.column.values.val := by
    rw [registerIndex]
    exact ⟨sizes.2.2.2.2.1, indexBound, randomCount, randomCount, testCount, testCount, colsCount⟩
  cases path : job.column.path.val with
  | nil =>
    simp only [path, List.length_nil] at pathCount
    omega
  | cons leaf rest =>
    have length : rest.length = g.height := by
      simpa only [path, List.length_cons, Nat.add_right_cancel_iff] using pathCount
    let siblings : List.Vector NativeRootMessage.Digest g.height := ⟨rest, length⟩
    have decoded : NativeGoldColumnAuthentication.decodePath g.height job.column.path.val =
        some (leaf, siblings) := by
      simp only [NativeGoldColumnAuthentication.decodePath, path, dite_eq_left length, siblings]
    refine ⟨leaf, siblings, ?_, ?_⟩
    · simpa only [path] using decoded
    · simpa only [registerIndex] using NativeGoldBatchColumnWorker.worker_register_compile g work.width work.random
        test work.groups ctx.root (BitVec.ofNat 64 job.index) job.column leaf siblings heightBound decoded shape
        rowsPositive randomFits valueFits testFits

open OracleSpec OracleComp in
def registerWorker (work : Prepared) (job : NativeGoldColumnWorker.Job) :
    OracleComp (InputIndexedOracle.Input →ₒ NativeRootMessage.Digest) Bool :=
  match NativeGoldColumnAuthentication.decodePath work.geometry.height job.column.path.val with
  | none => pure false
  | some (leaf, siblings) => do
    let accepted ← NativeGoldColumnAuthentication.registerAuthentication (BitVec.ofNat 64 job.index)
      work.root leaf job.column.values siblings.toList
    if accepted then pure (NativeGoldBatchColumnWorker.registerCheck work.geometry work.width work.random
      work.test job.column.values.val work.groups job.index)
    else pure false

def registerWorkers (work : Prepared) :
    HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length :=
  fun slot => registerWorker work (work.jobs.get slot)

/-- Every scheduled batch slot retains its hash program and final verdict
when its loads and grouped responses use the register model. -/
theorem prepared_register_workers (ctx : Context) (world : World) (work : Prepared)
    (executed : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (constructorTables : Tables) (message block blowup : Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok ctx.parameters.code) :
    registerWorkers work = NativeGoldBatchPcsProgram.workers work := by
  funext slot
  let job := work.jobs.get slot
  have member : job ∈ work.jobs := List.get_mem _ _
  obtain ⟨leaf, siblings, decoded, equal⟩ :=
    prepared_register_worker ctx world work executed constructorTables message block blowup constructed job member
  apply NativeGoldPcsPaths.compile_injective
  simpa only [registerWorkers, registerWorker, NativeGoldBatchPcsProgram.workers,
    NativeGoldBatchColumnWorker.workers, decoded, job] using equal.symm

/-- Batch preparation and final grouped claim checks surround the same
causal scheduler, with the register workers installed at its input. -/
def registerProgram {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (fuel : ℕ) (memory : Memory) : OracleProgram.Program (NativeGoldBatchPcsProgram.Outcome Memory) :=
  OracleProgram.bind (NativeGoldBatchPcsProgram.prepareProgram ctx) (fun prepared => match prepared with
    | .prepared work =>
      OracleProgram.bind (CausalHashWorkerPool.program (choose work) fuel (registerWorkers work) memory)
        (fun pool => .pure (.completed work ⟨pool, NativeGoldBatchPcsProgram.status ctx work pool⟩))
    | prior => .pure (.prior prior))

/-- The batch register substitution preserves every verdict and the
complete mixed-oracle trace under the same scheduler and fuel. -/
theorem registerProgram_run {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (fuel : ℕ) (memory : Memory) (world : World) (constructorTables : Tables) (message block blowup : Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok ctx.parameters.code) :
    (run (registerProgram ctx choose fuel memory) world).run =
      (run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world).run := by
  simp only [registerProgram, NativeGoldBatchPcsProgram.program, OracleProgram.run_bind, ObservationReplay.run_bind]
  cases prepared : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 with
  | prepared work =>
    simp only [prepared_register_workers ctx world work prepared constructorTables message block blowup constructed]
  | _ => rfl

end
end FormalProof4FHE.HasteBoots.NativeGoldBatchResponseMeaning
