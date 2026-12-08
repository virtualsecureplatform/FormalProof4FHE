module

public import FormalProof4FHE.HasteBoots.NativeGoldColumnWorker
@[expose] public section

/-! Raw native batch column workers authenticate each original payload/path
once, then check the shared random test and every grouped structured response
in native lane/coordinate order. Replay uses the common raw hash cache.
Native Rayon/compiler refinement, physical cost and availability remain open. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldBatchColumnWorker
open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open NativeFieldRepresentation (GoldWord)
open NativeGoldColumnAuthentication (Column encoding decodePath)
open NativeBrakedownParameters (Geometry)
open NativeGoldColumnChecks (dot equal)
open OracleSpec OracleComp
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

abbrev Response := List GoldWord × List GoldWord

/-- Native test-first loop: one shared test, then every grouped response at the same coordinate. -/
def coordinate (geometry : Geometry) (random test values : List GoldWord) (groups : List Response)
    (index lane component : ℕ) : Bool :=
  let address := lane*geometry.stride+index*geometry.blockWidth+component
  equal (dot geometry.rows geometry.blockWidth random values lane component) (test[address]?.getD 0) &&
    groups.all (fun response => equal (dot geometry.rows geometry.blockWidth response.1 values lane component) (response.2[address]?.getD 0))

def check (geometry : Geometry) (width : ℕ) (random test values : List GoldWord) (groups : List Response) (index : ℕ) : Bool :=
  (List.range width).all (fun lane => (List.range geometry.blockWidth).all
    (fun component => coordinate geometry random test values groups index lane component))

/-- Use one register-addressed random comparison and then the grouped
response comparisons at the same encoded word offset. -/
def registerCoordinate (geometry : Geometry) (random test values : List GoldWord) (groups : List Response)
    (index lane component : ℕ) : Bool :=
  let address := (NativeGoldColumnChecks.openingOffsets geometry index lane component 0).2.2.toNat
  let compare := fun weights response =>
    decide (NativeGoldColumnChecks.compareRegister
      ⟨NativeGoldColumnChecks.openingRegisterDot geometry weights values index lane component⟩ =
      NativeGoldColumnChecks.compareRegister ⟨response[address]?.getD 0⟩)
  compare random test && groups.all (fun response => compare response.1 response.2)

def registerCheck (geometry : Geometry) (width : ℕ) (random test values : List GoldWord)
    (groups : List Response) (index : ℕ) : Bool :=
  (List.range width).all (fun lane => (List.range geometry.blockWidth).all
    (fun component => registerCoordinate geometry random test values groups index lane component))

theorem registerCoordinate_eq (geometry : Geometry) (width index : ℕ)
    (random test values : List GoldWord) (groups : List Response)
    (shape : NativeGoldColumnChecks.Shape geometry width index random random test test values)
    (rowsPositive : 0 < geometry.rows)
    (randomFits : random.length ≤ 2^64) (valueFits : values.length ≤ 2^64) (testFits : test.length ≤ 2^64)
    (lane : Fin width) (component : Fin geometry.blockWidth) :
    registerCoordinate geometry random test values groups index lane.val component.val =
      coordinate geometry random test values groups index lane.val component.val := by
  have address := (NativeGoldColumnChecks.openingOffsets_exact geometry width index random random test test values
    shape randomFits valueFits testFits lane component ⟨0, rowsPositive⟩).2.2
  have dotProduct (weights : List GoldWord) :=
    (NativeGoldColumnChecks.openingRegisterDot_eq geometry width index random random test test values weights
      shape randomFits valueFits testFits lane component).trans
      (NativeGoldColumnChecks.openingDot_eq geometry.rows geometry.blockWidth weights values lane.val component.val)
  simp only [registerCoordinate, coordinate, address, dotProduct, NativeGoldColumnChecks.compareRegister_eq_iff,
    equal]

theorem registerCheck_eq (geometry : Geometry) (width index : ℕ)
    (random test values : List GoldWord) (groups : List Response)
    (shape : NativeGoldColumnChecks.Shape geometry width index random random test test values)
    (rowsPositive : 0 < geometry.rows)
    (randomFits : random.length ≤ 2^64) (valueFits : values.length ≤ 2^64) (testFits : test.length ≤ 2^64) :
    registerCheck geometry width random test values groups index =
      check geometry width random test values groups index := by
  apply Bool.eq_iff_iff.mpr
  simp only [registerCheck, check, List.all_eq_true, List.mem_range]
  have same (lane component : ℕ) (l : lane < width) (c : component < geometry.blockWidth) :=
    registerCoordinate_eq geometry width index random test values groups shape rowsPositive
      randomFits valueFits testFits ⟨lane, l⟩ ⟨component, c⟩
  exact ⟨fun h l hl c hc => (same l c hl hc).symm.trans (h l hl c hc),
    fun h l hl c hc => (same l c hl hc).trans (h l hl c hc)⟩

theorem check_each (geometry : Geometry) (width : ℕ) (random test values : List GoldWord) (groups : List Response) (index : ℕ)
    (accepted : check geometry width random test values groups index = true) (response : Response) (member : response ∈ groups) :
    NativeGoldColumnChecks.check geometry width random response.1 test response.2 values index = true := by
  simp only [check,List.all_eq_true] at accepted
  simp only [NativeGoldColumnChecks.check,List.all_eq_true]
  intro lane laneMem component componentMem
  have one := Bool.and_eq_true_iff.mp (accepted lane laneMem component componentMem)
  exact Bool.and_eq_true_iff.mpr ⟨one.1,(List.all_eq_true.mp one.2) response member⟩

def worker (geometry : Geometry) (width : ℕ) (random test : List GoldWord) (groups : List Response)
    (root : Digest) (index : ℕ) (column : Column) : OracleComp (Input →ₒ Digest) Bool :=
  NativeGoldColumnWorker.authentication geometry.height index root column >>= fun accepted =>
    if accepted then pure (check geometry width random test column.values.val groups index) else pure false

/-- Exactly one raw authentication computation precedes the pure grouped coordinate loop. -/
theorem worker_compile (geometry : Geometry) (width : ℕ) (random test : List GoldWord) (groups : List Response)
    (root : Digest) (index : ℕ) (column : Column) :
    NativeHashOracleBridge.compile (worker geometry width random test groups root index column) =
      OracleProgram.bind (NativeGoldColumnAuthentication.verify geometry.height index root column)
        (fun accepted => .pure (if accepted then check geometry width random test column.values.val groups index else false)) := by
  rw [worker,NativeHashOracleBridge.compile_bind,NativeGoldColumnWorker.authentication_compile]
  congr 1
  funext accepted
  cases accepted <;> rfl

/-- One register-indexed authentication precedes the addressed batch
checks, with the same hash program and verdict as the batch worker. -/
theorem worker_register_compile (geometry : Geometry) (width : ℕ) (random test : List GoldWord)
    (groups : List Response) (root : Digest) (index : BitVec 64) (column : Column) (leaf : Digest)
    (siblings : List.Vector Digest geometry.height) (heightBound : geometry.height ≤ 64)
    (decoded : decodePath geometry.height column.path.val = some (leaf, siblings))
    (shape : NativeGoldColumnChecks.Shape geometry width index.toNat random random test test column.values.val)
    (rowsPositive : 0 < geometry.rows) (randomFits : random.length ≤ 2^64)
    (valueFits : column.values.val.length ≤ 2^64) (testFits : test.length ≤ 2^64) :
    NativeHashOracleBridge.compile (worker geometry width random test groups root index.toNat column) =
      NativeHashOracleBridge.compile (do
        let accepted ← NativeGoldColumnAuthentication.registerAuthentication index root leaf column.values siblings.toList
        if accepted then pure (registerCheck geometry width random test column.values.val groups index.toNat)
        else pure false) := by
  rw [worker_compile, NativeHashOracleBridge.compile_bind,
    NativeGoldColumnAuthentication.registerAuthentication_compile geometry.height index root leaf column siblings
      heightBound decoded]
  congr 1
  funext accepted
  cases accepted with
  | false => rfl
  | true =>
    simp only [ite_true, NativeHashOracleBridge.compile_pure, registerCheck_eq geometry width index.toNat random test
      column.values.val groups shape rowsPositive randomFits valueFits testFits]

theorem worker_accepts (geometry : Geometry) (width : ℕ) (random test : List GoldWord) (groups : List Response)
    (root : Digest) (index : ℕ) (column : Column) (cache : (Input →ₒ Digest).QueryCache)
    (accepted : simulateQ cache.toPartialImpl (worker geometry width random test groups root index column) = some true) :
    simulateQ cache.toPartialImpl (NativeGoldColumnWorker.authentication geometry.height index root column) = some true ∧
      check geometry width random test column.values.val groups index = true := by
  rw [worker,simulateQ_bind] at accepted
  obtain ⟨flag,read,rest⟩ := Option.bind_eq_some_iff.mp accepted
  cases flag with
  | false => simp only [Bool.false_eq_true,reduceIte,simulateQ_pure] at rest; contradiction
  | true => exact ⟨read,Option.some.inj rest⟩

/-- Accepted replay authenticates the original raw row once and checks every actual group. -/
theorem worker_raw_replay (geometry : Geometry) (width : ℕ) (random test : List GoldWord) (groups : List Response)
    (root : Digest) (index : ℕ) (column : Column) (cache : (Input →ₒ Digest).QueryCache)
    (accepted : simulateQ cache.toPartialImpl (worker geometry width random test groups root index column) = some true) :
    ∃ leaf siblings, decodePath geometry.height column.path.val = some (leaf,siblings) ∧
      column.path.val = leaf :: siblings.toList ∧
      simulateQ cache.toPartialImpl (NativeMerkleVerifier.verifyPayload encoding geometry.height index column.values leaf root siblings) = some true ∧
      check geometry width random test column.values.val groups index = true ∧
      ∀ response ∈ groups, NativeGoldColumnChecks.check geometry width random response.1 test response.2 column.values.val index = true := by
  have facts := worker_accepts geometry width random test groups root index column cache accepted
  cases parsed : decodePath geometry.height column.path.val with
  | none =>
    have impossible : (some false : Option Bool) = some true := by
      simpa only [NativeGoldColumnWorker.authentication,parsed,simulateQ_pure,Option.pure_def] using facts.1
    cases impossible
  | some pair =>
    obtain ⟨leaf,siblings⟩ := pair
    refine ⟨leaf,siblings,rfl,NativeGoldColumnAuthentication.decodePath_spec _ _ _ _ parsed,?_,facts.2,?_⟩
    · simpa only [NativeGoldColumnWorker.authentication,parsed] using facts.1
    · exact check_each geometry width random test column.values.val groups index facts.2

noncomputable section

def workers (geometry : Geometry) (width : ℕ) (random test : List GoldWord) (groups : List Response)
    (root : Digest) (jobs : List NativeGoldColumnWorker.Job) : HashWorkerPool.Workers Input Digest jobs.length :=
  fun index => worker geometry width random test groups root (jobs.get index).index (jobs.get index).column
end
end FormalProof4FHE.HasteBoots.NativeGoldBatchColumnWorker
