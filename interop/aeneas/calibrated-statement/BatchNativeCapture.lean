namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- Use the Rust error text when the extracted callback rejects. -/
def batchNativeCallbackItem : core.result.Result Unit statement.BatchCallbackRejection →
    core.result.Result Unit String
  | .Ok value => .Ok value
  | .Err error => .Err (batch_callback_rejection_message error)

/-- Rayon receives the original error label for every extracted rejection category. -/
theorem batch_native_callback_error_branch (error : statement.BatchCallbackRejection) :
    statement.rayon_control.result_branch (batchNativeCallbackItem (.Err error)) =
      ok (.Break (batch_callback_rejection_message error)) := by
  rfl

private theorem batch_native_item_success (item : core.result.Result Unit statement.BatchCallbackRejection) :
    batchNativeCallbackItem item = .Ok () ↔ item = .Ok () := by
  cases item <;> simp [batchNativeCallbackItem]

open FormalProof4FHE.HasteBoots in
private theorem prepared_batch_native_worker_result
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message blockSize blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message blockSize blowup = .ok ctx.parameters.code)
    (slot : Fin work.jobs.length) (random test values : Slice Std.U64)
    (structured responses : Slice (alloc.vec.Vec Std.U64))
    (width rows stride index block : Std.Usize)
    (widthAt : width.val = work.width) (rowsAt : rows.val = work.geometry.rows)
    (strideAt : stride.val = work.geometry.stride) (indexAt : index.val = (work.jobs.get slot).index)
    (blockAt : block.val = work.geometry.blockWidth) :
    let job := work.jobs.get slot
    let words := fun raw : List NativeFieldRepresentation.GoldWord =>
      raw.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
    let auth := (OracleProgram.run (NativeHashOracleBridge.compile
      (NativeGoldColumnWorker.authentication work.geometry.height job.index work.root job.column)) world).run.1
    random.val = words work.random →
    test.val = words work.test →
    values.val = words job.column.values.val →
    ((structured.val.zip responses.val).map fun group => (group.1.val, group.2.val)) =
      work.groups.map (fun group => (words group.1, words group.2)) →
    ∃ result, statement.batch_gold_vector_native_worker auth random test values structured responses
      width rows stride index block = ok result ∧
      (result = .Ok () ↔
        (if auth then (List.range work.width).allM (fun lane => (List.range work.geometry.blockWidth).allM
          (batchRawCoordinate work.geometry (words work.random) (words work.test)
            (words job.column.values.val) (work.groups.map (fun group => (words group.1, words group.2)))
            job.index lane)) else ok false) = ok true) := by
  dsimp only
  intro randomRead testRead valuesRead groupsRead
  let job := work.jobs.get slot
  let words := fun raw : List NativeFieldRepresentation.GoldWord =>
    raw.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
  obtain ⟨layout, bounded, randomSize, testSize, columnSize, groupSizes⟩ :=
    prepared_batch_worker_shape ctx world work prepared tables message blockSize blowup constructed job (List.get_mem _ _)
  let groups := work.groups.map (fun group => (words group.1, words group.2))
  have nativeGroups : ∀ group ∈ groups,
      group.1.length = width.val * rows.val ∧ group.2.length = width.val * stride.val := by
    intro group member
    obtain ⟨source, present, rfl⟩ := List.mem_map.mp member
    simpa only [words, List.length_map, widthAt, rowsAt, strideAt] using groupSizes source present
  let auth := (OracleProgram.run (NativeHashOracleBridge.compile
    (NativeGoldColumnWorker.authentication work.geometry.height job.index work.root job.column)) world).run.1
  obtain ⟨result, computed, checked⟩ := batch_gold_vector_native_worker_exact work.geometry random test values structured responses groups width rows
    stride index block auth rowsAt strideAt blockAt layout (indexAt.symm ▸ bounded)
    (by change random.val.length = _; rw [randomRead, widthAt, rowsAt, List.length_map]; exact randomSize)
    (by change test.val.length = _; rw [testRead, widthAt, strideAt, List.length_map]; exact testSize)
    (by change values.val.length = _; rw [valuesRead, rowsAt, blockAt, List.length_map]; exact columnSize)
    nativeGroups groupsRead
  rw [randomRead, testRead, valuesRead, widthAt, indexAt] at checked
  exact ⟨result, computed, checked⟩

open FormalProof4FHE.HasteBoots in
/-- An error-preserving worker return supplies the replay callback check with the pinned error label. -/
theorem prepared_batch_callback_of_vector_native_return
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message blockSize blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message blockSize blowup = .ok ctx.parameters.code)
    (slot : Fin work.jobs.length) (random test values : Slice Std.U64)
    (structured responses : Slice (alloc.vec.Vec Std.U64))
    (width rows stride index block : Std.Usize)
    (widthAt : width.val = work.width) (rowsAt : rows.val = work.geometry.rows)
    (strideAt : stride.val = work.geometry.stride) (indexAt : index.val = (work.jobs.get slot).index)
    (blockAt : block.val = work.geometry.blockWidth)
    (item : core.result.Result Unit statement.BatchCallbackRejection)
    (flow : statement.rayon_control.Flow String)
    (branched : statement.rayon_control.result_branch (batchNativeCallbackItem item) = ok flow) :
    let job := work.jobs.get slot
    let words := fun raw : List NativeFieldRepresentation.GoldWord =>
      raw.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
    let auth := (OracleProgram.run (NativeHashOracleBridge.compile
      (NativeGoldColumnWorker.authentication work.geometry.height job.index work.root job.column)) world).run.1
    random.val = words work.random →
    test.val = words work.test →
    values.val = words job.column.values.val →
    ((structured.val.zip responses.val).map fun group => (group.1.val, group.2.val)) =
      work.groups.map (fun group => (words group.1, words group.2)) →
    statement.batch_gold_vector_native_worker auth random test values structured responses
      width rows stride index block = ok item →
    PreparedBatchCallbackChecks world work job.index job.column flow := by
  dsimp only
  intro randomRead testRead valuesRead groupsRead returned
  obtain ⟨result, computed, checked⟩ :=
    prepared_batch_native_worker_result ctx world work prepared tables message blockSize blowup constructed
      slot random test values structured responses width rows stride index block widthAt rowsAt strideAt indexAt
      blockAt randomRead testRead valuesRead groupsRead
  have same : result = item := Result.ok.inj (computed.symm.trans returned)
  rw [same] at checked
  have label := rayon_callback_result_success (batchNativeCallbackItem item) flow branched
  exact label.trans ((batch_native_item_success item).trans checked)

open FormalProof4FHE.HasteBoots in
/-- The captured error-preserving return and its native Rayon branch for one prepared job. -/
structure PreparedBatchNativeReturn (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared) (slot : Fin work.jobs.length)
    (flow : statement.rayon_control.Flow String) extends PreparedBatchVectorOperands work slot where
  item : core.result.Result Unit statement.BatchCallbackRejection
  returned :
    let job := work.jobs.get slot
    let auth := (OracleProgram.run (NativeHashOracleBridge.compile
      (NativeGoldColumnWorker.authentication work.geometry.height job.index work.root job.column)) world).run.1
    statement.batch_gold_vector_native_worker auth random test values structured responses width rows stride index block =
      ok item
  branched : statement.rayon_control.result_branch (batchNativeCallbackItem item) = ok flow

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
private theorem prepared_batch_native_column_refines_worker {F : Type}
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (slot : Fin work.jobs.length) (operands : PreparedBatchVectorOperands work slot)
    (copy : core.marker.Copy NativeRootMessage.Digest)
    (cmp : core.cmp.PartialEq NativeRootMessage.Digest NativeRootMessage.Digest)
    (hash : core.ops.function.FnMut F (NativeRootMessage.Digest × NativeRootMessage.Digest)
      NativeRootMessage.Digest)
    (state : F) (leaf : NativeRootMessage.Digest) (siblings : List NativeRootMessage.Digest)
    (path : Slice NativeRootMessage.Digest)
    (contents : path.val = leaf :: siblings)
    (columnPath : (work.jobs.get slot).column.path.val = leaf :: siblings)
    (compares : ∀ digest, cmp.eq digest work.root = ok (digest == work.root))
    (leafCompares : ∀ digest, cmp.ne leaf digest = ok (decide (digest ≠ leaf)))
    (hashes : ∀ left right, hash.call_mut state (left, right) =
      ok (InputIndexedOracle.sha512 world (NativeGoldColumnAuthentication.nodeInput left right), state))
    (observedLeaf : NativeRootMessage.Digest)
    (leafHash : observedLeaf = InputIndexedOracle.sha512 world
      (columnDomainBytes ++ NativeLookupRequestWire.rowCodec.encode (work.jobs.get slot).column.values)) :
    let job := work.jobs.get slot
    let auth := (OracleProgram.run (NativeHashOracleBridge.compile
      (NativeGoldColumnWorker.authentication work.geometry.height job.index work.root job.column)) world).run.1
    statement.batch_gold_vector_native_column copy cmp hash observedLeaf work.root path state
      operands.random operands.test operands.values operands.structured operands.responses
      operands.width operands.rows operands.stride operands.index operands.block =
    statement.batch_gold_vector_native_worker auth operands.random operands.test operands.values
      operands.structured operands.responses operands.width operands.rows operands.stride operands.index operands.block := by
  obtain ⟨size, heightBound⟩ := prepared_batch_path_shape target ctx world work prepared slot
  have depth : siblings.length = work.geometry.height := by
    rw [columnPath, List.length_cons] at size
    omega
  have bounded : siblings.length ≤ System.Platform.numBits := depth.symm ▸ heightBound
  have checked := single_column_authentication_world_exact copy cmp hash operands.index leaf work.root
    (work.jobs.get slot).column siblings path state world contents columnPath bounded (by
      intro digest
      rw [compares]
      apply congrArg Result.ok
      exact congrArg
        (fun decision : DecidableEq NativeRootMessage.Digest =>
          @BEq.beq _ (@instBEqOfDecidableEq _ decision) digest work.root)
        (Subsingleton.elim _ _)) (by
      intro digest
      rw [leafCompares]
      apply congrArg Result.ok
      exact congrArg (fun decision : Decidable (digest ≠ leaf) => @decide _ decision)
        (Subsingleton.elim _ _)) hashes
  dsimp only at checked
  rw [opened_path_authentication _ _ _ _ bounded, depth, operands.indexAt, ← leafHash] at checked
  let job := work.jobs.get slot
  let auth := (OracleProgram.run (NativeHashOracleBridge.compile
    (NativeGoldColumnWorker.authentication work.geometry.height job.index work.root job.column)) world).run.1
  have authAt : statement.single_column_authenticated copy cmp hash observedLeaf work.root operands.index path state =
      ok auth := by
    dsimp only [auth]
    rw [NativeHashOracleBridge.run_compile]
    exact checked
  dsimp only
  rw [statement.batch_gold_vector_native_column, authAt, bind_tc_ok]

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- Compose the extracted authentication gate and coordinate worker into a native return witness. -/
theorem prepared_batch_native_return_from_authentication {F : Type}
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (slot : Fin work.jobs.length) (operands : PreparedBatchVectorOperands work slot)
    (copy : core.marker.Copy NativeRootMessage.Digest)
    (cmp : core.cmp.PartialEq NativeRootMessage.Digest NativeRootMessage.Digest)
    (hash : core.ops.function.FnMut F (NativeRootMessage.Digest × NativeRootMessage.Digest)
      NativeRootMessage.Digest)
    (state : F) (leaf : NativeRootMessage.Digest) (siblings : List NativeRootMessage.Digest)
    (path : Slice NativeRootMessage.Digest)
    (contents : path.val = leaf :: siblings)
    (columnPath : (work.jobs.get slot).column.path.val = leaf :: siblings)
    (compares : ∀ digest, cmp.eq digest work.root = ok (digest == work.root))
    (leafCompares : ∀ digest, cmp.ne leaf digest = ok (decide (digest ≠ leaf)))
    (hashes : ∀ left right, hash.call_mut state (left, right) =
      ok (InputIndexedOracle.sha512 world (NativeGoldColumnAuthentication.nodeInput left right), state))
    (observedLeaf : NativeRootMessage.Digest)
    (leafHash : observedLeaf = InputIndexedOracle.sha512 world
      (columnDomainBytes ++ NativeLookupRequestWire.rowCodec.encode (work.jobs.get slot).column.values))
    (item : core.result.Result Unit statement.BatchCallbackRejection)
    (flow : statement.rayon_control.Flow String)
    (returned : statement.batch_gold_vector_native_column copy cmp hash observedLeaf work.root path state
      operands.random operands.test operands.values operands.structured operands.responses
      operands.width operands.rows operands.stride operands.index operands.block = ok item)
    (branched : statement.rayon_control.result_branch (batchNativeCallbackItem item) = ok flow) :
    Nonempty (PreparedBatchNativeReturn world work slot flow) := by
  rw [prepared_batch_native_column_refines_worker target ctx world work prepared slot operands copy cmp hash state leaf siblings
      path contents columnPath compares leafCompares hashes observedLeaf leafHash] at returned
  exact ⟨{ toPreparedBatchVectorOperands := operands, item := item, returned := returned, branched := branched }⟩

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- The full extracted column callback returns on prepared inputs and supplies a Rayon return witness. -/
theorem prepared_batch_native_column_total {F : Type}
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message blockSize blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message blockSize blowup = .ok ctx.parameters.code)
    (slot : Fin work.jobs.length) (operands : PreparedBatchVectorOperands work slot)
    (copy : core.marker.Copy NativeRootMessage.Digest)
    (cmp : core.cmp.PartialEq NativeRootMessage.Digest NativeRootMessage.Digest)
    (hash : core.ops.function.FnMut F (NativeRootMessage.Digest × NativeRootMessage.Digest)
      NativeRootMessage.Digest)
    (state : F) (leaf : NativeRootMessage.Digest) (siblings : List NativeRootMessage.Digest)
    (path : Slice NativeRootMessage.Digest)
    (contents : path.val = leaf :: siblings)
    (columnPath : (work.jobs.get slot).column.path.val = leaf :: siblings)
    (compares : ∀ digest, cmp.eq digest work.root = ok (digest == work.root))
    (leafCompares : ∀ digest, cmp.ne leaf digest = ok (decide (digest ≠ leaf)))
    (hashes : ∀ left right, hash.call_mut state (left, right) =
      ok (InputIndexedOracle.sha512 world (NativeGoldColumnAuthentication.nodeInput left right), state))
    (observedLeaf : NativeRootMessage.Digest)
    (leafHash : observedLeaf = InputIndexedOracle.sha512 world
      (columnDomainBytes ++ NativeLookupRequestWire.rowCodec.encode (work.jobs.get slot).column.values)) :
    ∃ item flow, statement.batch_gold_vector_native_column copy cmp hash observedLeaf work.root path state
      operands.random operands.test operands.values operands.structured operands.responses
      operands.width operands.rows operands.stride operands.index operands.block = ok item ∧
      statement.rayon_control.result_branch (batchNativeCallbackItem item) = ok flow ∧
      Nonempty (PreparedBatchNativeReturn world work slot flow) := by
  obtain ⟨item, returned, _⟩ :=
    prepared_batch_native_worker_result ctx world work prepared tables message blockSize blowup constructed
      slot operands.random operands.test operands.values operands.structured operands.responses
      operands.width operands.rows operands.stride operands.index operands.block operands.widthAt operands.rowsAt
      operands.strideAt operands.indexAt operands.blockAt operands.randomRead operands.testRead operands.valuesRead
      operands.groupsRead
  let flow := match batchNativeCallbackItem item with
    | .Ok _ => statement.rayon_control.Flow.Continue ()
    | .Err reason => statement.rayon_control.Flow.Break reason
  have branched : statement.rayon_control.result_branch (batchNativeCallbackItem item) = ok flow := by
    cases item <;> rfl
  have executed := prepared_batch_native_column_refines_worker target ctx world work prepared slot operands copy cmp hash state leaf siblings
      path contents columnPath compares leafCompares hashes observedLeaf leafHash
  exact ⟨item, flow, executed.trans returned, branched,
    ⟨{ toPreparedBatchVectorOperands := operands, item := item, returned := returned, branched := branched }⟩⟩

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- The prepared callback returns with the extracted Rust digest comparator. -/
theorem prepared_batch_native_column_digest_total {F : Type}
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message blockSize blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message blockSize blowup = .ok ctx.parameters.code)
    (slot : Fin work.jobs.length) (operands : PreparedBatchVectorOperands work slot)
    (copy : core.marker.Copy NativeRootMessage.Digest)
    (hash : core.ops.function.FnMut F (NativeRootMessage.Digest × NativeRootMessage.Digest)
      NativeRootMessage.Digest)
    (state : F) (leaf : NativeRootMessage.Digest) (siblings : List NativeRootMessage.Digest)
    (path : Slice NativeRootMessage.Digest)
    (contents : path.val = leaf :: siblings)
    (columnPath : (work.jobs.get slot).column.path.val = leaf :: siblings)
    (hashes : ∀ left right, hash.call_mut state (left, right) =
      ok (InputIndexedOracle.sha512 world (NativeGoldColumnAuthentication.nodeInput left right), state))
    (observedLeaf : NativeRootMessage.Digest)
    (leafHash : observedLeaf = InputIndexedOracle.sha512 world
      (columnDomainBytes ++ NativeLookupRequestWire.rowCodec.encode (work.jobs.get slot).column.values)) :
    ∃ item flow, statement.batch_gold_vector_native_column copy nativeDigestComparison hash observedLeaf work.root path state
      operands.random operands.test operands.values operands.structured operands.responses
      operands.width operands.rows operands.stride operands.index operands.block = ok item ∧
      statement.rayon_control.result_branch (batchNativeCallbackItem item) = ok flow ∧
      Nonempty (PreparedBatchNativeReturn world work slot flow) := by
  exact prepared_batch_native_column_total target ctx world work prepared tables message blockSize blowup constructed
    slot operands copy nativeDigestComparison hash state leaf siblings path contents columnPath
    (fun digest => native_digest_comparison_eq digest work.root) (native_digest_comparison_ne leaf)
    hashes observedLeaf leafHash

open FormalProof4FHE.HasteBoots in
/-- Return the modeled streaming SHA-512 call result at the digest ABI. -/
def sha512UnixX86Updates (hasAvx2 : Bool) (chunks : List InputIndexedOracle.Input) :
    Result NativeRootMessage.Digest := do
  let digest ← sha512X86StreamDigest (sha512DispatchBlocks hasAvx2
    (sha512AsmBlocks (fun state block => ok (sha512AsmCompress state block)))) chunks
  ok (fun index => if inside : index.val < digest.length then digest[index.val] else 0)

open FormalProof4FHE.HasteBoots in
def sha512UnixX86Call (hasAvx2 : Bool) (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (input : InputIndexedOracle.Input) : Result NativeRootMessage.Digest :=
  sha512UnixX86Updates hasAvx2 (partition input)

open FormalProof4FHE.HasteBoots in
theorem sha512_unix_x86_call_exact (hasAvx2 : Bool)
    (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input) (input : InputIndexedOracle.Input) :
    sha512UnixX86Call hasAvx2 partition input = ok (sha512UnixX86Oracle hasAvx2 partition input) := by
  rw [sha512UnixX86Call, sha512UnixX86Updates, sha512_unix_x86_stream_digest_refines, bind_tc_ok]
  apply congrArg ok
  funext index
  simp only [sha512UnixX86Oracle, sha512_unix_x86_stream_digest_refines]

open FormalProof4FHE.HasteBoots in
theorem sha512_unix_x86_updates_exact (hasAvx2 : Bool)
    (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (chunks : List InputIndexedOracle.Input) :
    sha512UnixX86Updates hasAvx2 chunks = ok (sha512UnixX86Oracle hasAvx2 partition chunks.flatten) := by
  rw [sha512UnixX86Updates, sha512_unix_x86_stream_digest_refines, bind_tc_ok]
  apply congrArg ok
  funext index
  simp only [sha512UnixX86Oracle, sha512_unix_x86_stream_digest_refines, complete]

open FormalProof4FHE.HasteBoots in
/-- A Merkle node callback using the modeled native SHA-512 stream with fresh state for each node. -/
def batchNativeSha512Node (hasAvx2 : Bool) :
    core.ops.function.FnMut Unit (NativeRootMessage.Digest × NativeRootMessage.Digest) NativeRootMessage.Digest where
  FnOnceInst := ⟨fun _ (left, right) => sha512UnixX86Updates hasAvx2 [List.ofFn left, List.ofFn right]⟩
  call_mut := fun state (left, right) => do
    let digest ← sha512UnixX86Updates hasAvx2 [List.ofFn left, List.ofFn right]
    ok (digest, state)

open FormalProof4FHE.HasteBoots in
/-- The native leaf updates use the value slice itself, including its bincode length prefix. -/
def batchNativeLeafUpdates (values : Slice Std.U64) : List InputIndexedOracle.Input :=
  [columnDomainBytes, bindingStoredWord (BitVec.ofNat 64 values.val.length).toFin ++
    values.val.flatMap (fun word => bindingStoredWord (wireWord word))]

open FormalProof4FHE.HasteBoots in
theorem batch_native_leaf_updates_exact (values : Slice Std.U64) (row : NativeLookupRequestWire.Row)
    (read : values.val = row.val.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))) :
    (batchNativeLeafUpdates values).flatten =
      columnDomainBytes ++ NativeLookupRequestWire.rowCodec.encode row := by
  have words : values.val.map wireWord = row.val := by
    rw [read, List.map_map]
    simp [Function.comp_def, wireWord]
  have length : values.val.length = row.val.length := by
    simpa only [List.length_map] using congrArg List.length words
  have lengthWord : (BitVec.ofNat 64 row.val.length).toFin =
      (⟨row.val.length, row.property⟩ : NativeUsizeMessage.Usize) :=
    Fin.ext (Nat.mod_eq_of_lt row.property)
  have payload := congrArg (List.flatMap bindingStoredWord) words
  rw [List.flatMap_map] at payload
  rw [batchNativeLeafUpdates, List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil,
    length, lengthWord, payload]
  exact column_hash_input_of_payload row row rfl

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- Run the extracted column callback with the deployment SHA-512 model. -/
def batchNativeSha512Column
    (hasAvx2 : Bool)
    (work : NativeGoldBatchPcsProgram.Prepared) (slot : Fin work.jobs.length)
    (operands : PreparedBatchVectorOperands work slot) (copy : core.marker.Copy NativeRootMessage.Digest)
    (path : Slice NativeRootMessage.Digest) :
    Result (core.result.Result Unit statement.BatchCallbackRejection) := do
  let observedLeaf ← sha512UnixX86Updates hasAvx2 (batchNativeLeafUpdates operands.values)
  statement.batch_gold_vector_native_column copy nativeDigestComparison (batchNativeSha512Node hasAvx2)
    observedLeaf work.root path () operands.random operands.test operands.values operands.structured operands.responses
    operands.width operands.rows operands.stride operands.index operands.block

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- The callback returns in the concrete deployment world with the modeled SHA-512 stream. -/
theorem prepared_batch_native_column_sha512_total
    (target : System.Platform.numBits = 64)
    (hasAvx2 : Bool) (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : InputIndexedOracle.Input → Nat → InputIndexedOracle.Byte)
    (ctx : NativeGoldBatchPcsProgram.Context)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx)
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)).run.1 = .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message blockSize blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message blockSize blowup = .ok ctx.parameters.code)
    (slot : Fin work.jobs.length) (operands : PreparedBatchVectorOperands work slot)
    (copy : core.marker.Copy NativeRootMessage.Digest)
    (path : Slice NativeRootMessage.Digest)
    (contents : path.val = (work.jobs.get slot).column.path.val) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
    ∃ item flow, batchNativeSha512Column hasAvx2 work slot operands copy path = ok item ∧
      statement.rayon_control.result_branch (batchNativeCallbackItem item) = ok flow ∧
      Nonempty (PreparedBatchNativeReturn world work slot flow) := by
  dsimp only
  let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
  obtain ⟨size, _⟩ := prepared_batch_path_shape target ctx world work prepared slot
  cases columnPath : (work.jobs.get slot).column.path.val with
  | nil =>
    have emptySize : 0 = work.geometry.height + 1 := by
      simpa only [columnPath, List.length_nil] using size
    omega
  | cons leaf siblings =>
    have pathContents : path.val = leaf :: siblings := by
      simpa only [columnPath] using contents
    have hashes (left right : NativeRootMessage.Digest) :
        (batchNativeSha512Node hasAvx2).call_mut () (left, right) =
          ok (InputIndexedOracle.sha512 world (NativeGoldColumnAuthentication.nodeInput left right), ()) := by
      simp only [batchNativeSha512Node, sha512_unix_x86_updates_exact hasAvx2 partition complete,
        List.flatten_cons, List.flatten_nil, List.append_nil, bind_tc_ok]
      rfl
    let input := columnDomainBytes ++ NativeLookupRequestWire.rowCodec.encode (work.jobs.get slot).column.values
    obtain ⟨item, flow, returned, branched, witness⟩ :=
      prepared_batch_native_column_digest_total target ctx world work prepared tables message blockSize blowup constructed
        slot operands copy (batchNativeSha512Node hasAvx2) () leaf siblings path pathContents columnPath hashes
        (sha512UnixX86Oracle hasAvx2 partition input) rfl
    refine ⟨item, flow, ?_, branched, witness⟩
    simp only [batchNativeSha512Column, sha512_unix_x86_updates_exact hasAvx2 partition complete,
      batch_native_leaf_updates_exact _ _ operands.valuesRead, bind_tc_ok]
    exact returned

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- Matching the captured flow against the extracted callback gives a
return witness carrying the precise native rejection label. -/
theorem prepared_batch_native_return_of_sha512_flow
    (target : System.Platform.numBits = 64)
    (hasAvx2 : Bool) (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : InputIndexedOracle.Input → Nat → InputIndexedOracle.Byte)
    (ctx : NativeGoldBatchPcsProgram.Context)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx)
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)).run.1 = .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message blockSize blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message blockSize blowup = .ok ctx.parameters.code)
    (slot : Fin work.jobs.length) (operands : PreparedBatchVectorOperands work slot)
    (copy : core.marker.Copy NativeRootMessage.Digest) (path : Slice NativeRootMessage.Digest)
    (contents : path.val = (work.jobs.get slot).column.path.val)
    (flow : statement.rayon_control.Flow String)
    (captured : (do
      let item ← batchNativeSha512Column hasAvx2 work slot operands copy path
      statement.rayon_control.result_branch (batchNativeCallbackItem item)) = ok flow) :
    Nonempty (PreparedBatchNativeReturn
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)
      work slot flow) := by
  obtain ⟨item, computed, returned, branched, witness⟩ := prepared_batch_native_column_sha512_total
    target hasAvx2 partition complete squeeze ctx work prepared tables message blockSize blowup constructed
    slot operands copy path contents
  rw [returned, bind_tc_ok, branched] at captured
  exact (Result.ok.inj captured) ▸ witness

open FormalProof4FHE.HasteBoots in
/-- Coordinate arithmetic adds no oracle observations to a prepared batch worker's authentication log. -/
theorem prepared_batch_worker_authentication_log
    (work : NativeGoldBatchPcsProgram.Prepared) (slot : Fin work.jobs.length) (world : InputIndexedOracle.World) :
    let job := work.jobs.get slot
    (OracleProgram.run (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot)) world).run.2 =
      (OracleProgram.run (NativeGoldColumnAuthentication.verify work.geometry.height job.index work.root job.column)
        world).run.2 := by
  simp only [NativeGoldBatchPcsProgram.workers, NativeGoldBatchColumnWorker.workers,
    NativeGoldBatchColumnWorker.worker_compile, OracleProgram.run_bind, ObservationReplay.run_bind,
    OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

open FormalProof4FHE.HasteBoots in
/-- The final SHAKE request extends the completed field transcript with the
linear responses, index domain, and requested byte count. Its reply determines
the sorted worker worklist. -/
theorem prepared_batch_index_reply_worklist (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work) :
    ∃ prefixLog key reply,
      (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2 =
        prefixLog ++ [.start key, .output key 0 reply] ∧
      work.jobs.map NativeGoldColumnWorker.Job.index =
        NativeIndexRequest.distinct (NativeIndexRequest.ordered (ctx.parameters.code.blocks.val)
          ctx.parameters.queries.val reply) ∧
      reply = InputIndexedOracle.bytes world key 0 (ctx.parameters.queries.val * 8) ∧
      ∃ geometry binding fieldState fieldParent,
        (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description ctx.parameters
          ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
          .sampling geometry binding (.finished fieldState fieldParent) ∧
        key = (NativeIndexRequest.prepare (NativeGoldBatchOpening.bindResponses fieldParent ctx.opening)
          ctx.parameters.code.blocks).input ++ TranscriptFrame.encode
            ⟨2, NativeGoldBatchColumns.label, TranscriptFrame.littleEndian 8 (ctx.parameters.queries.val * 8)⟩ := by
  obtain ⟨geometry, binding, state, weights, sample, planRoot, test, evaluations, jobs,
    columns, _, _, _, attached, rfl⟩ := NativeGoldBatchPcsProgram.prepared_origin ctx world work prepared
  obtain ⟨next, prefixRun, structured, sampled, count⟩ :=
    NativeGoldBatchColumns.columns_origin NativeGoldBlockCode.description ctx.parameters ctx.parent ctx.root
      ctx.queries ctx.values ctx.opening ctx.fieldFuel world geometry binding state weights sample columns
  let parent := NativeGoldBatchOpening.bindResponses next ctx.opening
  let domain := NativeGoldBlockCode.description.row.blocks ctx.parameters.code
  let key := NativeTranscript.requestInput (NativeIndexRequest.prepare parent domain)
    NativeGoldBatchColumns.label (ctx.parameters.queries.val * 8)
  let reply := InputIndexedOracle.bytes world key 0 (ctx.parameters.queries.val * 8)
  have valid := NativeIndexRequest.accepted_check parent NativeGoldBatchColumns.label domain
    ctx.parameters.queries world sample sampled
  have request := NativeIndexRequest.run_request parent NativeGoldBatchColumns.label domain
    ctx.parameters.queries world valid
  let prefixLog := (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description
    ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.2
  refine ⟨prefixLog, key, reply, ?_, ?_, rfl, geometry, binding, state, next, prefixRun, rfl⟩
  · simp only [NativeGoldBatchPcsProgram.run_prepareProgram, NativeGoldBatchColumns.run_protocol, prefixRun,
      NativeGoldBatchColumns.continuePrelude, NativeGoldBatchColumns.run_afterField, structured]
    rw [request]
  · rw [(NativeGoldPcsWorkers.attach_spec sample.indices ctx.opening.columns.val jobs attached).1]
    rw [request] at sampled
    cases sampled
    rfl

open FormalProof4FHE.HasteBoots in
/-- The native transcript through the sampling request identifies the final
SHAKE start when the completed field transcript and framed suffix agree. -/
theorem prepared_batch_index_start_of_transcript (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (geometry : NativeBrakedownParameters.Geometry) (binding : NativeGoldBatchBinding.Bound)
    (fieldState : NativeFieldVector.State) (fieldParent : NativeTranscript.Transcript)
    (fieldRun : (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description ctx.parameters
      ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
      .sampling geometry binding (.finished fieldState fieldParent))
    (nativeKey : InputIndexedOracle.Input)
    (keyAt : nativeKey = (NativeIndexRequest.prepare (NativeGoldBatchOpening.bindResponses fieldParent ctx.opening)
      ctx.parameters.code.blocks).input ++ TranscriptFrame.encode
        ⟨2, NativeGoldBatchColumns.label, TranscriptFrame.littleEndian 8 (ctx.parameters.queries.val * 8)⟩) :
    (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2.dropLast.getLast? =
      some (.start nativeKey) := by
  obtain ⟨prefixLog, key, reply, history, _, _, actualGeometry, actualBinding, actualState,
    actualParent, completed, request⟩ := prepared_batch_index_reply_worklist ctx world work prepared
  have parentEq := (NativeFieldVector.Status.finished.inj
    (NativeGoldBatchPrelude.Outcome.sampling.inj (completed.symm.trans fieldRun)).2.2).2
  have keyEq : key = nativeKey := request.trans (parentEq.symm ▸ keyAt.symm)
  rw [history, show prefixLog ++ [.start key, .output key 0 reply] =
    (prefixLog ++ [.start key]) ++ [.output key 0 reply] by
      simp only [List.append_assoc, List.cons_append, List.nil_append]]
  rw [List.dropLast_concat, List.getLast?_append_of_ne_nil _ (by simp)]
  simp only [List.getLast?_singleton, keyEq]

open FormalProof4FHE.HasteBoots in
/-- The native row-code binding and three field-request frames determine the
exact SHAKE input for a completed batch prelude. -/
theorem prepared_batch_field_request_of_frames (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World)
    (geometry : NativeBrakedownParameters.Geometry) (binding : NativeGoldBatchBinding.Bound)
    (fieldState : NativeFieldVector.State) (fieldParent : NativeTranscript.Transcript)
    (fieldRun : (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description ctx.parameters
      ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
      .sampling geometry binding (.finished fieldState fieldParent))
    (digest : NativeRootMessage.Digest)
    (contextAt : (OracleProgram.run (NativeBrakedownContext.context NativeGoldBlockCode.description.row
      ctx.parameters) world).run.1 = some digest)
    (nativeParent suffix : InputIndexedOracle.Input) (parentAt : nativeParent = ctx.parent.input)
    (frames : TranscriptFrame.decodeAll suffix = some [
      ⟨1, NativeTranscript.utf8 "mw batched row-code v1",
        NativeGoldBatchBinding.payload digest ctx.root ctx.queries ctx.values⟩,
      ⟨1, NativeTranscript.utf8 "typed request kind", TypedFieldRequest.kindBytes .vector⟩,
      ⟨1, NativeTranscript.utf8 "field challenge kind", NativeTranscript.utf8 "prime vector"⟩,
      ⟨4, NativeGoldBatchPrelude.randomLabel, TranscriptFrame.littleEndian 16 NativeFields.goldilocksModulus ++
        TranscriptFrame.littleEndian 8 geometry.randomCount.val⟩]) :
    nativeParent ++ suffix = (NativePrimeRequest.phase NativeFields.goldilocksModulus binding.parent .vector
      NativeGoldBatchPrelude.randomLabel geometry.randomCount).pending.input := by
  obtain ⟨_, bound, _, _⟩ := NativeGoldBatchPrelude.sampling_origin NativeGoldBlockCode.description
    ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel world geometry binding
    (.finished fieldState fieldParent) fieldRun
  obtain ⟨_, actual, computed, boundAt, _⟩ := NativeGoldBatchBinding.bound_origin
    NativeGoldBlockCode.description.row ctx.parameters ctx.parent ctx.root ctx.queries ctx.values world binding bound
  have digestEq := Option.some.inj (computed.symm.trans contextAt)
  subst actual
  change nativeParent ++ suffix =
    (NativePrimeRequest.prepare binding.parent .vector).input ++ TranscriptFrame.encode
      ⟨4, NativeGoldBatchPrelude.randomLabel, TranscriptFrame.littleEndian 16 NativeFields.goldilocksModulus ++
        TranscriptFrame.littleEndian 8 geometry.randomCount.val⟩
  rw [parentAt, (TranscriptFrame.decodeAll_sound _ _ frames).2, NativePrimeRequest.prepare_input, boundAt]
  change _ = ((NativeGoldBatchBinding.appendBound ctx.parent digest ctx.root ctx.queries ctx.values).input ++ _) ++ _
  rw [NativeGoldBatchBinding.appendBound_input]
  simp only [TranscriptFrame.encodeMany, List.append_nil, List.append_assoc]

open FormalProof4FHE.HasteBoots in
/-- The model's completed batch field transcript ends in the receipt for
the exact bytes consumed by its field sampler. -/
theorem prepared_batch_field_receipt_input (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World)
    (geometry : NativeBrakedownParameters.Geometry) (binding : NativeGoldBatchBinding.Bound)
    (fieldState : NativeFieldVector.State) (fieldParent : NativeTranscript.Transcript)
    (fieldRun : (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description ctx.parameters
      ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
      .sampling geometry binding (.finished fieldState fieldParent)) :
    let started := NativePrimeRequest.phase NativeFields.goldilocksModulus binding.parent .vector
      NativeGoldBatchPrelude.randomLabel geometry.randomCount
    fieldState.phase.pending = started.pending ∧ fieldState.phase.label = started.label ∧
    fieldState.phase.consumed = InputIndexedOracle.bytes world started.pending.input 0 fieldState.phase.consumed.length ∧
    fieldParent.input = fieldState.phase.pending.input ++ TranscriptFrame.encode
      ⟨5, fieldState.phase.label, (NativeTranscript.receipt world fieldState.phase.consumed).run.1⟩ := by
  obtain ⟨_, _, _, sampled⟩ := NativeGoldBatchPrelude.sampling_origin NativeGoldBlockCode.description
    ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel world geometry binding
    (.finished fieldState fieldParent) fieldRun
  rw [NativeGoldBatchPrelude.sample, NativePrimeRequest.request_eq_collector, NativeFieldVector.run_request] at sampled
  simp only [NativeFieldVector.driveExecute, NativeFieldVector.finishExecute] at sampled
  split at sampled
  · obtain ⟨stateEq, parentEq⟩ := NativeFieldVector.Status.finished.inj sampled
    rw [← parentEq, ← stateEq]
    have header := NativeFieldVector.header_preserved NativeFields.goldilocksModulus ctx.fieldFuel
      (NativeFieldVector.initial (NativePrimeRequest.phase NativeFields.goldilocksModulus binding.parent
        .vector NativeGoldBatchPrelude.randomLabel geometry.randomCount) geometry.randomCount.val) world
    have coherent := NativeFieldVector.coherent NativeFields.goldilocksModulus ctx.fieldFuel
      (NativeFieldVector.initial (NativePrimeRequest.phase NativeFields.goldilocksModulus binding.parent
        .vector NativeGoldBatchPrelude.randomLabel geometry.randomCount) geometry.randomCount.val) world
      (NativeTranscript.begin_coherent world (NativePrimeRequest.prepare binding.parent .vector)
        NativeGoldBatchPrelude.randomLabel NativeFields.goldilocksModulus geometry.randomCount.val)
    rw [NativeTranscript.Coherent, header.1] at coherent
    exact ⟨header.1, header.2, coherent, rfl⟩
  · contradiction

open FormalProof4FHE.HasteBoots HasteBootsSamplerDiagnostic in
/-- The packed Goldilocks receipt writer produces the payload of the
completed batch field transcript from its ordered eight-byte draws. -/
theorem prepared_batch_packed_field_receipt
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (ctx : NativeGoldBatchPcsProgram.Context)
    (geometry : NativeBrakedownParameters.Geometry) (binding : NativeGoldBatchBinding.Bound)
    (fieldState : NativeFieldVector.State) (fieldParent : NativeTranscript.Transcript)
    (fits : fieldState.phase.consumed.length < 2 ^ 128) :
    let finalize := fun input => shake256ReferenceFinalize
      (input.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte)))
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description ctx.parameters
      ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
      .sampling geometry binding (.finished fieldState fieldParent) →
    ∃ receipt, goldilocksPackedReceipt [] fieldState.chunks = ok receipt ∧
      fieldParent.input = fieldState.phase.pending.input ++ TranscriptFrame.encode
        ⟨5, fieldState.phase.label, receipt⟩ := by
  intro finalize world fieldRun
  have completed := (prepared_batch_field_receipt_input ctx world geometry binding fieldState
    fieldParent fieldRun).2.2.2
  obtain ⟨_, _, _, sampled⟩ := NativeGoldBatchPrelude.sampling_origin NativeGoldBlockCode.description
    ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel world geometry binding
    (.finished fieldState fieldParent) fieldRun
  let p := NativeFields.goldilocksModulus
  have eight : CanonicalByteSampler.byteCount p = 8 := by decide +kernel
  have widths (fuel : Nat) (state : NativeFieldVector.State)
      (prior : ∀ chunk ∈ state.chunks, chunk.length = 8) :
      ∀ chunk ∈ (NativeFieldVector.execute p fuel state world).1.chunks, chunk.length = 8 := by
    induction fuel generalizing state with
    | zero => exact prior
    | succ fuel ih =>
      by_cases done : state.remaining = 0
      · simpa only [NativeFieldVector.execute, done, ite_true] using prior
      · simp only [NativeFieldVector.execute, done, ite_false]
        apply ih
        have drawn := CanonicalTranscriptSampler.chunks_width p 1 state.phase world
        cases accepted : (CanonicalTranscriptSampler.executePrefix p 1 state.phase world).1.accepted <;>
          simp only [NativeFieldVector.advance, accepted, List.mem_append] <;>
          exact fun chunk member => member.elim (prior chunk) (fun read => (drawn chunk read).trans eight)
  rw [NativeGoldBatchPrelude.sample, NativePrimeRequest.request_eq_collector, NativeFieldVector.run_request] at sampled
  simp only [NativeFieldVector.driveExecute, NativeFieldVector.finishExecute] at sampled
  split at sampled
  · have stateEq := (NativeFieldVector.Status.finished.inj sampled).1
    let initial := NativeFieldVector.initial (NativePrimeRequest.phase p binding.parent .vector
      NativeGoldBatchPrelude.randomLabel geometry.randomCount) geometry.randomCount.val
    have chunkWidths := widths ctx.fieldFuel initial (by simp [initial, NativeFieldVector.initial])
    have retained := NativeFieldVector.retains p ctx.fieldFuel [] initial world rfl
    change (NativeFieldVector.execute p ctx.fieldFuel initial world).1 = fieldState at stateEq
    rw [stateEq] at retained chunkWidths
    have consumed : fieldState.phase.consumed = [] ++ fieldState.chunks.flatten := retained
    have packed := goldilocks_packed_receipt_exact digest [] fieldState.chunks chunkWidths (by
      rw [← List.length_append, ← consumed]
      exact fits)
    rw [← consumed] at packed
    exact ⟨_, packed, completed⟩
  · contradiction

open FormalProof4FHE.HasteBoots in
/-- Two completed field executions from the same initialized reader have
the same values and final phase, even with different retry budgets. -/
theorem prepared_batch_field_of_completed_execution (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World)
    (geometry : NativeBrakedownParameters.Geometry) (binding : NativeGoldBatchBinding.Bound)
    (fieldState : NativeFieldVector.State) (fieldParent : NativeTranscript.Transcript)
    (fieldRun : (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description ctx.parameters
      ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
      .sampling geometry binding (.finished fieldState fieldParent))
    (fuel : Nat) (native : NativeFieldVector.State)
    (nativeRun : (NativeFieldVector.execute NativeFields.goldilocksModulus fuel
      (NativeFieldVector.initial (NativePrimeRequest.phase NativeFields.goldilocksModulus binding.parent .vector
        NativeGoldBatchPrelude.randomLabel geometry.randomCount) geometry.randomCount.val) world).1 = native)
    (done : native.remaining = 0) :
    native = fieldState := by
  obtain ⟨_, _, _, sampled⟩ := NativeGoldBatchPrelude.sampling_origin NativeGoldBlockCode.description
    ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel world geometry binding
    (.finished fieldState fieldParent) fieldRun
  let initial := NativeFieldVector.initial (NativePrimeRequest.phase NativeFields.goldilocksModulus binding.parent
    .vector NativeGoldBatchPrelude.randomLabel geometry.randomCount) geometry.randomCount.val
  let run (limit : Nat) := (NativeFieldVector.execute NativeFields.goldilocksModulus limit initial world).1
  have stable (first extra : Nat) (complete : (run first).remaining = 0) :
      run (first + extra) = run first := by
    have stopped := NativeFieldVector.execute_complete NativeFields.goldilocksModulus extra (run first) world complete
    simp only [run, NativeFieldVector.execute_add]
    rw [show NativeFieldVector.execute NativeFields.goldilocksModulus extra
      (NativeFieldVector.execute NativeFields.goldilocksModulus first initial world).1 world =
      (run first, []) from stopped]
  rw [NativeGoldBatchPrelude.sample, NativePrimeRequest.request_eq_collector, NativeFieldVector.run_request] at sampled
  change (NativeFieldVector.finishExecute world (run ctx.fieldFuel)).1 = _ at sampled
  unfold NativeFieldVector.finishExecute at sampled
  split at sampled
  next modelDone =>
    have modelEq := (NativeFieldVector.Status.finished.inj sampled).1
    have nativeDone : (run fuel).remaining = 0 := by
      rw [show run fuel = native from nativeRun]
      exact done
    have same : run fuel = run ctx.fieldFuel := by
      rcases Nat.le_total fuel ctx.fieldFuel with le | le
      · obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le le
        rw [eq, stable fuel extra nativeDone]
      · obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le le
        rw [eq, stable ctx.fieldFuel extra modelDone]
    exact nativeRun.symm.trans (same.trans modelEq)
  next => contradiction

open FormalProof4FHE.HasteBoots HasteBootsSamplerDiagnostic hasteboots_sampler in
/-- The extracted sampler's successful return supplies the batch prelude's
field values, final phase, and receipt over the native reader's byte trace. -/
theorem prepared_batch_field_of_native_sampler
    {finalize : InputIndexedOracle.Input → (Fin 25 → Std.U64)}
    {digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte}
    (ctx : NativeGoldBatchPcsProgram.Context)
    (geometry : NativeBrakedownParameters.Geometry) (binding : NativeGoldBatchBinding.Bound)
    (fieldState : NativeFieldVector.State) (fieldParent : NativeTranscript.Transcript)
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (pEq : sampler.p.val = NativeFields.goldilocksModulus)
    (mask : sampler.mask.val = CanonicalByteSampler.nativeMask NativeFields.goldilocksModulus)
    (width : sampler.bytes.val = CanonicalByteSampler.byteCount NativeFields.goldilocksModulus)
    (start final : NativeFieldPhase finalize digest) (values : List Std.U128)
    (phaseAt : start.buffered.phase = NativePrimeRequest.phase NativeFields.goldilocksModulus binding.parent
      .vector NativeGoldBatchPrelude.randomLabel geometry.randomCount)
    (padding : InputIndexedOracle.Input) (paddingSize : padding.length = 7)
    (cacheSize : start.reader.stored.length = 136) (cursorValid : start.reader.cursor < 136)
    (receiptFits : final.buffered.phase.consumed.length < 2 ^ 128) :
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    let small := (UScalar.le_equiv _ _).mp fits
    let serialize := fun state : NativeFieldPhase finalize digest =>
      shake256NativeLayout state.reader (shake256NativeCapacityBytes state.reader) padding
    (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description ctx.parameters
      ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
      .sampling geometry binding (.finished fieldState fieldParent) →
    sampleCoefficients sampler (nativeFieldCallback finalize digest sampler.bytes.val small)
      geometry.randomCount.val start = ok (values, final) →
    fieldState.values = values.map UScalar.val ∧ fieldState.phase = final.buffered.phase ∧
    ∃ (attempts : Nat) (raw : InputIndexedOracle.Input),
      shake256NativeMemoryReads (List.replicate attempts sampler.bytes.val) (serialize start) =
        some (raw, serialize final) ∧
      fieldParent.input = final.buffered.phase.pending.input ++ TranscriptFrame.encode
        ⟨5, final.buffered.phase.label,
          (CanonicalTranscriptSampler.rustFieldReceipt world start.buffered.phase.consumed [raw]).run.1⟩ := by
  intro world small serialize fieldRun success
  obtain ⟨fuels, attempts, raw, count, completed, reads, receipt⟩ :=
    native_field_coefficients_correspondence sampler fits NativeFields.goldilocksModulus
      pEq mask width geometry.randomCount.val start final values padding paddingSize cacheSize cursorValid
      receiptFits success
  rw [phaseAt] at completed
  let initial := NativeFieldVector.initial (NativePrimeRequest.phase NativeFields.goldilocksModulus binding.parent
    .vector NativeGoldBatchPrelude.randomLabel geometry.randomCount) geometry.randomCount.val
  obtain ⟨fuel, done, words, phase, _, _⟩ := completed_coefficients_vector NativeFields.goldilocksModulus
    world fuels initial (values.map UScalar.val) final.buffered.phase count.symm completed
  have stateEq := prepared_batch_field_of_completed_execution ctx world geometry binding fieldState
    fieldParent fieldRun fuel (NativeFieldVector.execute NativeFields.goldilocksModulus fuel initial world).1 rfl done
  rw [stateEq] at words phase
  refine ⟨words, phase, attempts, raw, reads, ?_⟩
  have finished := (prepared_batch_field_receipt_input ctx world geometry binding fieldState
    fieldParent fieldRun).2.2.2
  rw [phase, ← receipt] at finished
  exact finished

open FormalProof4FHE.HasteBoots NativeFieldRepresentation in
/-- Canonical words written by a row encoder are uniquely determined by the
negacyclic evaluation specification, including every bit of the raw output. -/
theorem batch_encode_row_of_canonical_evaluation (code : NativeGoldRowEncoding.Code)
    (messageBlocks : Nat) (input output : List GoldWord)
    (valid : NativeGoldRowEncoding.check code = true) (inputSize : input.length = code.messageLength)
    (outputSize : output.length = 2 ^ code.logSize * code.blockWidth)
    (canonical : ∀ word ∈ output, word.val < NativeFields.goldilocksModulus)
    (enough : messageBlocks ≤ 2 ^ code.logSize) (padding : input.length ≤ messageBlocks * code.blockWidth)
    (primitive : IsPrimitiveRoot (NativeGoldSolinas.value code.planRoot) (2 ^ (code.logSize + 1)))
    (evaluation : NativeGoldRowMeaning.word code output = BlockEncoder.encode
      (NTTButterfly.domain code.logSize (NativeGoldSolinas.value code.planRoot) primitive)
      (NativeGoldRowMeaning.coefficients code messageBlocks input)) :
    NativeGoldRowEncoding.encodeRow code input = some output := by
  obtain ⟨modeled, returned⟩ := NativeGoldRowEncoding.encodeRow_complete code input valid inputSize
  have shape := NativeGoldRowEncoding.encodeRow_shape code input modeled returned
  have modeledValue := NativeGoldRowMeaning.encodeRow_value code messageBlocks input modeled returned
    enough padding primitive
  have values := modeledValue.trans evaluation.symm
  have same : modeled = output := by
    apply List.ext_getElem (shape.2.2.1.trans outputSize.symm)
    intro address leftAt rightAt
    let slot : Fin (2 ^ code.logSize * code.blockWidth) := ⟨address, shape.2.2.1 ▸ leftAt⟩
    let coord := finProdFinEquiv.symm slot
    have atSlot := congrFun (congrFun values coord.1) coord.2
    change goldValue (modeled[(finProdFinEquiv coord).val]?.getD 0) =
      goldValue (output[(finProdFinEquiv coord).val]?.getD 0) at atSlot
    rw [show finProdFinEquiv coord = slot from Equiv.apply_symm_apply _ _] at atSlot
    apply goldValue_inj_of_canonical
    · exact shape.2.2.2 _ (List.getElem_mem leftAt)
    · exact canonical _ (List.getElem_mem rightAt)
    · simpa only [slot, List.getElem?_eq_getElem leftAt, List.getElem?_eq_getElem rightAt,
        Option.getD_some] using atSlot
  exact returned.trans (congrArg some same)

open FormalProof4FHE.HasteBoots NativeFieldRepresentation in
/-- The encoder's per-symbol evaluation list is the exact model row return,
with the same symbol-major coordinate layout as the native buffer. -/
theorem batch_encode_row_of_ntt_words (code : NativeGoldRowEncoding.Code)
    (input output : List GoldWord)
    (valid : NativeGoldRowEncoding.check code = true) (inputSize : input.length = code.messageLength)
    (padding : input.length ≤ 2 ^ code.logSize * code.blockWidth)
    (primitive : IsPrimitiveRoot (NativeGoldSolinas.value code.planRoot) (2 ^ (code.logSize + 1)))
    (words : output = List.ofFn (fun slot : Fin (2 ^ code.logSize * code.blockWidth) =>
      let coordinate := finProdFinEquiv.symm slot
      ConstructedGoldPbsSetupExists.word (NTTRowCheck.evaluation
        (NTTButterfly.nodes code.logSize (NativeGoldSolinas.value code.planRoot))
        (fun index => goldValue (input[index.val * code.blockWidth + coordinate.2.val]?.getD 0))
        coordinate.1))) :
    NativeGoldRowEncoding.encodeRow code input = some output := by
  have canonical : ∀ word ∈ output, word.val < NativeFields.goldilocksModulus := by
    intro word member
    rw [words] at member
    obtain ⟨slot, rfl⟩ := List.mem_ofFn.mp member
    exact ZMod.val_lt (n := NativeFields.goldilocksModulus) _
  have evaluation : NativeGoldRowMeaning.word code output = BlockEncoder.encode
      (NTTButterfly.domain code.logSize (NativeGoldSolinas.value code.planRoot) primitive)
      (NativeGoldRowMeaning.coefficients code (2 ^ code.logSize) input) := by
    subst output
    funext symbol lane
    simp only [NativeGoldRowMeaning.word, List.getElem?_ofFn, (finProdFinEquiv (symbol, lane)).isLt,
      dite_true, Option.getD_some, Fin.eta, Equiv.symm_apply_apply, ConstructedGoldPbsSetupExists.word_value]
    rfl
  exact batch_encode_row_of_canonical_evaluation code (2 ^ code.logSize) input output valid inputSize
    (by rw [words, List.length_ofFn]) canonical (Nat.le_refl _) padding primitive evaluation

open FormalProof4FHE.HasteBoots NativeFieldRepresentation in
private theorem batch_encode_row_of_native_words (height block : Nat) (storedRoot : GoldWord)
    (planRoot : NativeGoldSolinas.Word) (source output : List Std.U64)
    (room : source.length ≤ 2 ^ height * block)
    (planAt : NativeGoldSolinas.value planRoot = NativeNTTRoots.goldilocksRoot height)
    (bounded : height ≤ 31)
    (words : output.map wireWord = List.ofFn (fun slot : Fin (2 ^ height * block) =>
      let coordinate := finProdFinEquiv.symm slot
      ConstructedGoldPbsSetupExists.word (NTTRowCheck.evaluation
        (NTTButterfly.nodes height (NativeNTTRoots.goldilocksRoot height))
        (fun index => goldValue (wireWord (source[index.val * block + coordinate.2.val]?.getD 0#u64)))
        coordinate.1))) :
    let code : NativeGoldRowEncoding.Code := ⟨source.length, block, height, storedRoot, planRoot⟩
    NativeGoldRowEncoding.check code = true →
    NativeGoldRowEncoding.encodeRow code (source.map wireWord) = some (output.map wireWord) := by
  intro code valid
  have primitive : IsPrimitiveRoot (NativeGoldSolinas.value code.planRoot) (2 ^ (code.logSize + 1)) := by
    change IsPrimitiveRoot (NativeGoldSolinas.value planRoot) (2 ^ (height + 1))
    rw [planAt]
    exact NativeNTTRoots.goldilocksRoot_primitive height bounded
  have reads (address : Nat) : ((source.map wireWord)[address]?.getD 0 : GoldWord) =
      wireWord (source[address]?.getD 0#u64) := by
    rw [List.getElem?_map]
    cases source[address]? <;> rfl
  refine batch_encode_row_of_ntt_words code _ _ valid (List.length_map ..)
    (by simpa only [List.length_map] using room) primitive ?_
  simpa only [code, planAt, reads] using words

open FormalProof4FHE.HasteBoots NativeFieldRepresentation in
/-- The extracted calibrated row encoder returns the exact modeled row
for its checked plan and the original little-endian field words. -/
theorem batch_extracted_encode_row_exact (domain : CalibratedNttSize) (eight : Bool)
    (n : Std.Usize) (it : statement.row_chunks.Chunks Std.U64) (copy : core.marker.Copy Std.U64)
    (scratch row : Slice Std.U64) (storedRoot : GoldWord)
    (size : n.val = 2 ^ domain.log)
    (room : it.v.length ≤ 2 ^ domain.log * it.chunk_size.val)
    (initial : scratch.val = List.replicate (2 ^ domain.log) (0#u64))
    (extent : row.length = 2 ^ domain.log * it.chunk_size.val) :
    let code : NativeGoldRowEncoding.Code :=
      ⟨it.v.length, it.chunk_size.val, domain.log, storedRoot, domain.root⟩
    NativeGoldRowEncoding.check code = true →
    ∃ (lanes : List Std.Usize) (out : Slice Std.U64),
      lanes.map UScalar.val = List.range it.chunk_size.val ∧
      encodeFlatLanes (fun lane => encodeFlatLane domain eight n lane it copy scratch) lanes row = ok out ∧
      out.length = row.length ∧
      NativeGoldRowEncoding.encodeRow code (it.v.val.map wireWord) = some (out.val.map wireWord) := by
  intro code valid
  obtain ⟨lanes, out, order, returned, length, words⟩ :=
    encode_flat_row_words domain eight n it copy scratch row size room initial extent
  refine ⟨lanes, out, order, returned, length, ?_⟩
  exact batch_encode_row_of_native_words domain.log it.chunk_size.val storedRoot domain.root it.v.val out.val
    room domain.root_value (by cases domain <;> decide) words valid

open FormalProof4FHE.HasteBoots NativeFieldRepresentation in
/-- A recorded return from the extracted encoder over the native lane list
supplies the modeled encoder result for that exact output buffer. -/
theorem batch_extracted_encode_row_return (domain : CalibratedNttSize) (eight : Bool)
    (n : Std.Usize) (it : statement.row_chunks.Chunks Std.U64) (copy : core.marker.Copy Std.U64)
    (scratch row out : Slice Std.U64) (storedRoot : GoldWord)
    (size : n.val = 2 ^ domain.log)
    (room : it.v.length ≤ 2 ^ domain.log * it.chunk_size.val)
    (initial : scratch.val = List.replicate (2 ^ domain.log) (0#u64))
    (extent : row.length = 2 ^ domain.log * it.chunk_size.val)
    (returned : encodeFlatLanes (fun lane => encodeFlatLane domain eight n lane it copy scratch)
      (encoderLanes it.chunk_size) row = ok out) :
    let code : NativeGoldRowEncoding.Code :=
      ⟨it.v.length, it.chunk_size.val, domain.log, storedRoot, domain.root⟩
    NativeGoldRowEncoding.check code = true →
    out.length = row.length ∧
      NativeGoldRowEncoding.encodeRow code (it.v.val.map wireWord) = some (out.val.map wireWord) := by
  intro code valid
  obtain ⟨lanes, modeled, order, ran, length, encoded⟩ :=
    batch_extracted_encode_row_exact domain eight n it copy scratch row storedRoot size room initial extent valid
  have injective : Function.Injective (fun lane : Std.Usize => lane.val) :=
    fun _ _ eq => UScalar.eq_of_val_eq eq
  have sameLanes : lanes = encoderLanes it.chunk_size :=
    (List.map_injective_iff.mpr injective) (order.trans (encoder_lanes_indices it.chunk_size).symm)
  rw [sameLanes] at ran
  have sameOutput := Result.ok.inj (ran.symm.trans returned)
  exact ⟨sameOutput ▸ length, sameOutput ▸ encoded⟩

open FormalProof4FHE.HasteBoots in
/-- The disjoint lane slices written by the native response encoder
reconstruct the complete modeled output in lane order. -/
theorem batch_encode_responses_of_lane_writes (code : NativeGoldRowEncoding.Code)
    (width : Nat) (input output : List NativeFieldRepresentation.GoldWord)
    (inputSize : input.length = width * code.messageLength)
    (outputSize : output.length = width * (2 ^ code.logSize * code.blockWidth))
    (lanes : ∀ lane : Fin width,
      NativeGoldRowEncoding.encodeRow code ((input.drop (lane.val * code.messageLength)).take code.messageLength) =
        some ((output.drop (lane.val * (2 ^ code.logSize * code.blockWidth))).take
          (2 ^ code.logSize * code.blockWidth))) :
    NativeGoldRowEncoding.encodeResponses code width input = some output := by
  let stride := 2 ^ code.logSize * code.blockWidth
  have pair (count : Nat) (src dst : List NativeFieldRepresentation.GoldWord)
      (extent : dst.length = count * stride)
      (writes : ∀ lane : Fin count,
        NativeGoldRowEncoding.encodeRow code ((src.drop (lane.val * code.messageLength)).take code.messageLength) =
          some ((dst.drop (lane.val * stride)).take stride)) :
      NativeGoldRowEncoding.rows code count src = some dst := by
    induction count generalizing src dst with
    | zero =>
      have empty : dst = [] := List.length_eq_zero_iff.mp (by simpa using extent)
      subst dst
      rfl
    | succ count ih =>
      have first : NativeGoldRowEncoding.encodeRow code (src.take code.messageLength) =
          some (dst.take stride) := by
        simpa only [Fin.val_zero, Nat.zero_mul, List.drop_zero] using writes 0
      have tailExtent : (dst.drop stride).length = count * stride := by
        rw [List.length_drop, extent, Nat.succ_mul]
        omega
      have tailWrites (lane : Fin count) :
          NativeGoldRowEncoding.encodeRow code
            (((src.drop code.messageLength).drop (lane.val * code.messageLength)).take code.messageLength) =
          some (((dst.drop stride).drop (lane.val * stride)).take stride) := by
        simpa only [List.drop_drop, Fin.val_succ, Nat.succ_mul, Nat.add_comm] using writes lane.succ
      have tail := ih (src.drop code.messageLength) (dst.drop stride) tailExtent tailWrites
      simp only [NativeGoldRowEncoding.rows, first, Option.bind_some, tail, Option.map_some,
        List.take_append_drop]
  rw [NativeGoldRowEncoding.encodeResponses, ite_eq_left inputSize]
  exact pair width input output outputSize lanes

open FormalProof4FHE.HasteBoots in
/-- Apply the lane-write reconstruction directly to the Rust input and
output slices, preserving the chunk boundaries through word conversion. -/
theorem batch_encode_responses_of_native_lane_writes (code : NativeGoldRowEncoding.Code)
    (width : Nat) (input output : Slice Std.U64)
    (inputSize : input.val.length = width * code.messageLength)
    (outputSize : output.val.length = width * (2 ^ code.logSize * code.blockWidth))
    (lanes : ∀ lane : Fin width,
      NativeGoldRowEncoding.encodeRow code
        (((input.val.drop (lane.val * code.messageLength)).take code.messageLength).map wireWord) =
      some (((output.val.drop (lane.val * (2 ^ code.logSize * code.blockWidth))).take
        (2 ^ code.logSize * code.blockWidth)).map wireWord)) :
    NativeGoldRowEncoding.encodeResponses code width (input.val.map wireWord) =
      some (output.val.map wireWord) := by
  apply batch_encode_responses_of_lane_writes code width
    (input.val.map wireWord) (output.val.map wireWord)
    (by simpa only [List.length_map] using inputSize)
    (by simpa only [List.length_map] using outputSize)
  intro lane
  simpa only [List.map_take, List.map_drop] using lanes lane

open FormalProof4FHE.HasteBoots in
/-- Recorded calibrated row calls on every source and target lane establish
the whole raw response return expected by batch preparation. -/
theorem batch_encode_responses_of_extracted_rows
    (code : NativeGoldRowEncoding.Code) (width : Nat)
    (domain : CalibratedNttSize) (eight : Bool) (n : Std.Usize) (copy : core.marker.Copy Std.U64)
    (input output : Slice Std.U64) (valid : NativeGoldRowEncoding.check code = true)
    (logAt : code.logSize = domain.log) (rootAt : code.planRoot = domain.root)
    (size : n.val = 2 ^ domain.log)
    (inputSize : input.val.length = width * code.messageLength)
    (outputSize : output.val.length = width * (2 ^ code.logSize * code.blockWidth))
    (calls : ∀ lane : Fin width,
      ∃ (it : statement.row_chunks.Chunks Std.U64) (scratch row result : Slice Std.U64),
        it.chunk_size.val = code.blockWidth ∧
        it.v.val = (input.val.drop (lane.val * code.messageLength)).take code.messageLength ∧
        result.val = (output.val.drop (lane.val * (2 ^ code.logSize * code.blockWidth))).take
          (2 ^ code.logSize * code.blockWidth) ∧
        scratch.val = List.replicate (2 ^ domain.log) (0#u64) ∧
        row.length = 2 ^ domain.log * it.chunk_size.val ∧
        encodeFlatLanes (fun coordinate => encodeFlatLane domain eight n coordinate it copy scratch)
          (encoderLanes it.chunk_size) row = ok result) :
    NativeGoldRowEncoding.encodeResponses code width (input.val.map wireWord) =
      some (output.val.map wireWord) := by
  apply batch_encode_responses_of_native_lane_writes code width input output inputSize outputSize
  intro lane
  obtain ⟨it, scratch, row, result, blockAt, inputAt, resultAt, initial, extent, returned⟩ := calls lane
  have inputLength : it.v.length = code.messageLength := by
    change it.v.val.length = _
    rw [inputAt, List.length_take, List.length_drop, inputSize, Nat.min_eq_left]
    have fits := Nat.mul_le_mul_right code.messageLength (Nat.succ_le_of_lt lane.isLt)
    rw [Nat.succ_mul] at fits
    omega
  have room : it.v.length ≤ 2 ^ domain.log * it.chunk_size.val := by
    rw [inputLength, blockAt, ← logAt]
    exact (NativeGoldRowEncoding.check_iff code).mp valid |>.2.2.2.2.2.1
  have codeEq : (⟨it.v.length, it.chunk_size.val, domain.log, code.domainRoot, domain.root⟩ :
      NativeGoldRowEncoding.Code) = code := by
    cases code
    simp only [NativeGoldRowEncoding.Code.mk.injEq]
    exact ⟨inputLength, blockAt, logAt.symm, True.intro, rootAt.symm⟩
  have rowRun := batch_extracted_encode_row_return domain eight n it copy scratch row result code.domainRoot
    size room initial extent returned (codeEq.symm ▸ valid)
  rw [← inputAt, ← resultAt]
  exact codeEq ▸ rowRun.2

/-- A complete chunk in an aligned segment is the same chunk of the
original producer, with the segment offset added to its index. -/
theorem encoder_segment_chunk {T : Type} (input : List T) (stride base count slot : Nat)
    (inside : slot < count) :
    (((input.drop (base * stride)).take (count * stride)).drop (slot * stride)).take stride =
      (input.drop ((base + slot) * stride)).take stride := by
  have room := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt inside)
  rw [Nat.succ_mul] at room
  have enough : stride ≤ count * stride - slot * stride := by omega
  rw [List.drop_take, List.take_take, Nat.min_eq_left enough, List.drop_drop, Nat.add_mul]

/-- The local slot of a split response producer pairs the same source
and destination chunks as the original Rayon zip. -/
theorem batch_response_zip_segment {T : Type} (source target : List T)
    (cols stride base count : Nat) (slot : Fin count) :
    let targets := List.ofFn fun i : Fin count =>
      ((((target.drop (base * stride)).take (count * stride)).drop (i.val * stride)).take stride)
    let sources := List.ofFn fun i : Fin count =>
      ((((source.drop (base * cols)).take (count * cols)).drop (i.val * cols)).take cols)
    (targets.zip sources)[slot.val]? =
      some ((target.drop ((base + slot.val) * stride)).take stride,
        (source.drop ((base + slot.val) * cols)).take cols) := by
  intro targets sources
  apply List.getElem?_zip_eq_some.mpr
  constructor
  · simpa only [targets, List.getElem?_ofFn, dite_eq_left slot.isLt, Option.some.injEq] using
      encoder_segment_chunk target stride base count slot.val slot.isLt
  · simpa only [sources, List.getElem?_ofFn, dite_eq_left slot.isLt, Option.some.injEq] using
      encoder_segment_chunk source cols base count slot.val slot.isLt

/-- A fixed-width row in a concatenation has the same slice boundaries
used by the native batch response buffers. -/
theorem encoder_flat_range_slice {T : Type} (words : Nat → List T) (count stride : Nat)
    (uniform : ∀ i < count, (words i).length = stride) (lane : Fin count) :
    ((((List.range count).flatMap words).drop (lane.val * stride)).take stride) =
      words lane.val := by
  induction count generalizing words with
  | zero => exact Fin.elim0 lane
  | succ count ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have first := uniform 0 (by omega)
    refine Fin.cases ?_ (fun i => ?_) lane
    · simp [← first]
    · simp only [Fin.val_succ, Nat.succ_mul]
      have past : (words 0).length ≤ i.val * stride + stride := by omega
      rw [List.drop_append, List.drop_eq_nil_of_le past, List.nil_append, first, Nat.add_sub_cancel]
      simpa only [Function.comp_apply, Nat.succ_eq_add_one] using
        ih (fun j => words (j + 1)) (fun j bound => uniform (j + 1) (by omega)) i

open FormalProof4FHE.HasteBoots in
/-- Every split tree of the batch response encoder preserves the modeled
lane order when its callbacks execute the extracted row encoder on the
corresponding source chunks. -/
theorem batch_encode_responses_of_scheduled_rows
    (code : NativeGoldRowEncoding.Code) (width : Nat)
    (domain : CalibratedNttSize) (eight : Bool) (n stride : Std.Usize)
    (copy : core.marker.Copy Std.U64) (input buffer : Slice Std.U64)
    (tree : EncoderRowTree width) (encode : Nat → Slice Std.U64 → Result (Slice Std.U64))
    (valid : NativeGoldRowEncoding.check code = true)
    (logAt : code.logSize = domain.log) (rootAt : code.planRoot = domain.root)
    (size : n.val = 2 ^ domain.log) (fits : width ≤ Usize.max)
    (strideAt : stride.val = 2 ^ code.logSize * code.blockWidth) (positive : 0 < stride.val)
    (inputSize : input.val.length = width * code.messageLength)
    (extent : buffer.length = width * stride.val)
    (words : Nat → List Std.U64)
    (calls : ∀ (lane : Fin width) (row : Slice Std.U64), row.length = stride.val →
      ∃ (it : statement.row_chunks.Chunks Std.U64) (scratch result : Slice Std.U64),
        it.chunk_size.val = code.blockWidth ∧
        it.v.val = (input.val.drop (lane.val * code.messageLength)).take code.messageLength ∧
        scratch.val = List.replicate (2 ^ domain.log) (0#u64) ∧
        encodeFlatLanes (fun coordinate => encodeFlatLane domain eight n coordinate it copy scratch)
          (encoderLanes it.chunk_size) row = ok result ∧
        encode lane.val row = ok result ∧ result.length = row.length ∧ result.val = words lane.val) :
    ∃ output, tree.run stride (encodeRowLeaf stride encode) 0#usize buffer = ok output ∧
      output.length = buffer.length ∧
      NativeGoldRowEncoding.encodeResponses code width (input.val.map wireWord) =
        some (output.val.map wireWord) := by
  obtain ⟨output, returned, length, flat⟩ :=
    encoder_row_tree_callbacks_exact stride positive encode words tree 0#usize buffer extent
      (by simpa using fits) (by
        intro i _ hi row len
        have index : i < width := by simpa using hi
        obtain ⟨_, _, result, _, _, _, _, ran, preserved, data⟩ := calls ⟨i, index⟩ row len
        exact ⟨result, ran, preserved, data⟩)
  have room : stride.val ≤ Usize.max := by scalar_tac
  let row : Slice Std.U64 := ⟨List.replicate stride.val (0#u64), by simpa using room⟩
  have rowLength : row.length = stride.val := List.length_replicate
  have uniform : ∀ i < width, (words i).length = stride.val := by
    intro i bound
    obtain ⟨_, _, result, _, _, _, _, _, preserved, data⟩ := calls ⟨i, bound⟩ row rowLength
    rw [← data]
    exact preserved.trans rowLength
  have flattened : output.val = (List.range width).flatMap words := by simpa using flat
  refine ⟨output, returned, length, ?_⟩
  apply batch_encode_responses_of_extracted_rows code width domain eight n copy input output
    valid logAt rootAt size inputSize
  · rw [← strideAt]
    exact length.trans extent
  · intro lane
    obtain ⟨it, scratch, result, blockAt, inputAt, initial, ran, _, _, data⟩ :=
      calls lane row rowLength
    refine ⟨it, scratch, row, result, blockAt, inputAt, ?_, initial, ?_, ran⟩
    · rw [data, ← strideAt, flattened, encoder_flat_range_slice words width stride.val uniform lane]
    · rw [rowLength, strideAt, logAt, blockAt]

open FormalProof4FHE.HasteBoots NativeFieldRepresentation in
/-- Raw noncanonical zeros take the transform branch, just as in Rust. -/
def batchResponseZero (input : List Std.U64) : Bool :=
  input.all (fun word => decide
    ((wireWord word).val < NativeFields.goldilocksModulus ∧ goldCanonical (wireWord word) = 0))

open FormalProof4FHE.HasteBoots NativeFieldRepresentation in
theorem batch_response_zero_exact (input : List Std.U64) :
    batchResponseZero input = NativeGoldRowEncoding.rawZero (input.map wireWord) := by
  apply Bool.eq_iff_iff.mpr
  simp only [batchResponseZero, NativeGoldRowEncoding.rawZero, List.all_map,
    Function.comp_apply, List.all_eq_true, decide_eq_true_eq, ← NativeGoldRowEncoding.raw_zero_iff]

private def batchZeroRow (row : Slice Std.U64) : Slice Std.U64 :=
  ⟨List.replicate row.length (0#u64), by simpa using row.property⟩

/-- The response callback builds its row iterator from the source chunk
at the same absolute index as the output row. -/
def batchResponseCallback (domain : CalibratedNttSize) (eight : Bool)
    (n block : Std.Usize) (cols : Nat) (input scratch : Slice Std.U64)
    (copy : core.marker.Copy Std.U64) (i : Nat) (row : Slice Std.U64) : Result (Slice Std.U64) :=
  let chunk := (input.val.drop (i * cols)).take cols
  let source : Slice Std.U64 := ⟨chunk, by
    dsimp [chunk]
    rw [List.length_take, List.length_drop]
    exact (Nat.min_le_right ..).trans ((Nat.sub_le ..).trans input.property)⟩
  let it : statement.row_chunks.Chunks Std.U64 := ⟨source, block⟩
  if batchResponseZero chunk then
    ok (batchZeroRow row)
  else
    encodeFlatLanes (fun coordinate => encodeFlatLane domain eight n coordinate it copy scratch)
      (encoderLanes block) row

open FormalProof4FHE.HasteBoots NativeFieldRepresentation in
/-- For checked geometry, the response callback supplies every row
witness needed by the encoder tree, including the exact raw words. -/
theorem batch_response_callback_tree_exact
    (code : NativeGoldRowEncoding.Code) (width : Nat)
    (domain : CalibratedNttSize) (eight : Bool) (n block stride : Std.Usize)
    (copy : core.marker.Copy Std.U64) (input scratch buffer : Slice Std.U64)
    (tree : EncoderRowTree width) (valid : NativeGoldRowEncoding.check code = true)
    (logAt : code.logSize = domain.log) (rootAt : code.planRoot = domain.root)
    (blockAt : block.val = code.blockWidth) (size : n.val = 2 ^ domain.log)
    (fits : width ≤ Usize.max) (strideAt : stride.val = 2 ^ code.logSize * code.blockWidth)
    (inputSize : input.val.length = width * code.messageLength)
    (extent : buffer.length = width * stride.val)
    (initial : scratch.val = List.replicate (2 ^ domain.log) (0#u64)) :
    ∃ output, tree.run stride (encodeRowLeaf stride
        (batchResponseCallback domain eight n block code.messageLength input scratch copy)) 0#usize buffer =
        ok output ∧ output.length = buffer.length ∧
      NativeGoldRowEncoding.encodeResponses code width (input.val.map wireWord) =
        some (output.val.map wireWord) := by
  have checked := (NativeGoldRowEncoding.check_iff code).mp valid
  have positive : 0 < stride.val := by
    rw [strideAt]
    exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pos_of_ne_zero checked.2.2.2.1)
  let raw := fun word : GoldWord => (⟨BitVec.ofFin word⟩ : Std.U64)
  let words := fun i => ((NativeGoldRowEncoding.encodeRow code
    (((input.val.drop (i * code.messageLength)).take code.messageLength).map wireWord)).getD []).map raw
  apply batch_encode_responses_of_scheduled_rows code width domain eight n stride copy input buffer
    tree _ valid logAt rootAt size fits strideAt positive inputSize extent words
  intro lane row rowLength
  let chunk := (input.val.drop (lane.val * code.messageLength)).take code.messageLength
  let source : Slice Std.U64 := ⟨chunk, by
    dsimp [chunk]
    rw [List.length_take, List.length_drop]
    exact (Nat.min_le_right ..).trans ((Nat.sub_le ..).trans input.property)⟩
  let it : statement.row_chunks.Chunks Std.U64 := ⟨source, block⟩
  have chunkLength : it.v.length = code.messageLength := by
    change chunk.length = _
    dsimp [chunk]
    rw [List.length_take, List.length_drop, inputSize, Nat.min_eq_left]
    have enough := Nat.mul_le_mul_right code.messageLength (Nat.succ_le_of_lt lane.isLt)
    rw [Nat.succ_mul] at enough
    omega
  have room : it.v.length ≤ 2 ^ domain.log * it.chunk_size.val := by
    change it.v.length ≤ 2 ^ domain.log * block.val
    rw [chunkLength, ← logAt, blockAt]
    exact checked.2.2.2.2.2.1
  have rowExtent : row.length = 2 ^ domain.log * it.chunk_size.val := by
    change row.length = 2 ^ domain.log * block.val
    rw [rowLength, strideAt, logAt, blockAt]
  have codeAt : (⟨it.v.length, it.chunk_size.val, domain.log, code.domainRoot, domain.root⟩ :
      NativeGoldRowEncoding.Code) = code := by
    cases code
    simp only [NativeGoldRowEncoding.Code.mk.injEq]
    exact ⟨chunkLength, blockAt, logAt.symm, True.intro, rootAt.symm⟩
  obtain ⟨lanes, result, order, ran, preserved, encoded⟩ :=
    batch_extracted_encode_row_exact domain eight n it copy scratch row code.domainRoot
      size room initial rowExtent (codeAt.symm ▸ valid)
  rw [codeAt] at encoded
  have injective : Function.Injective (fun lane : Std.Usize => lane.val) :=
    fun _ _ eq => UScalar.eq_of_val_eq eq
  have sameLanes : lanes = encoderLanes it.chunk_size :=
    (List.map_injective_iff.mpr injective) (order.trans (encoder_lanes_indices it.chunk_size).symm)
  rw [sameLanes] at ran
  refine ⟨it, scratch, result, blockAt, rfl, initial, ran, ?_, preserved, ?_⟩
  · change (if batchResponseZero chunk then
        ok (batchZeroRow row)
      else encodeFlatLanes (fun coordinate => encodeFlatLane domain eight n coordinate it copy scratch)
        (encoderLanes it.chunk_size) row) = ok result
    rw [batch_response_zero_exact]
    by_cases zero : NativeGoldRowEncoding.rawZero (chunk.map wireWord) = true
    · rw [ite_eq_left zero]
      change NativeGoldRowEncoding.encodeRow code (chunk.map wireWord) = _ at encoded
      have inputLength : (chunk.map wireWord).length = code.messageLength := by
        simpa only [List.length_map] using chunkLength
      have zeroWords : result.val.map wireWord = List.replicate row.length 0 := by
        simp only [NativeGoldRowEncoding.encodeRow, valid, inputLength, decide_true, Bool.and_self,
          ite_eq_left zero] at encoded
        rw [rowLength, strideAt]
        exact (Option.some.inj encoded).symm
      have invert := congrArg (List.map raw) zeroWords
      simp only [List.map_map, List.map_replicate] at invert
      change result.val.map id = List.replicate row.length (0#u64) at invert
      rw [List.map_id] at invert
      exact congrArg ok (Subtype.ext invert.symm)
    · rw [ite_eq_right zero]
      exact ran
  · change NativeGoldRowEncoding.encodeRow code (chunk.map wireWord) = _ at encoded
    change result.val = ((NativeGoldRowEncoding.encodeRow code (chunk.map wireWord)).getD []).map raw
    rw [encoded, Option.getD_some, List.map_map]
    exact (List.map_id result.val).symm

open FormalProof4FHE.HasteBoots in
/-- Matching the encoder's raw returns to the rows in the decoded opening
supplies the test and response reads required by the native worker proof. -/
theorem prepared_batch_response_reads_of_encoder
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (testBuffer : Slice Std.U64) (responseBuffers : Slice (alloc.vec.Vec Std.U64))
    (testEncoded : NativeGoldRowEncoding.encodeResponses
      (NativeGoldBlockCode.encoding ctx.parameters.code work.planRoot) ctx.parameters.width.val ctx.opening.test.val =
      some (testBuffer.val.map wireWord))
    (responsesEncoded : List.Forall₂ (fun row (buffer : alloc.vec.Vec Std.U64) =>
      NativeGoldRowEncoding.encodeResponses (NativeGoldBlockCode.encoding ctx.parameters.code work.planRoot)
        ctx.parameters.width.val row.val = some (buffer.val.map wireWord))
      ctx.opening.evaluations.val responseBuffers.val) :
    testBuffer.val = work.test.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64)) ∧
    responseBuffers.val.map (fun row => row.val) =
      work.evaluations.map (fun row => row.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))) := by
  obtain ⟨geometry, binding, state, weights, sample, planRoot, test, evaluations, jobs,
    _, _, modeledTest, modeledResponses, _, rfl⟩ := NativeGoldBatchPcsProgram.prepared_origin ctx world work prepared
  let raw := fun word : NativeFieldRepresentation.GoldWord => (⟨BitVec.ofFin word⟩ : Std.U64)
  have invert (buffer : List Std.U64) (words : List NativeFieldRepresentation.GoldWord)
      (same : buffer.map wireWord = words) : buffer = words.map raw := by
    rw [← same, List.map_map]
    exact (List.map_id buffer).symm
  refine ⟨invert _ _ (Option.some.inj (testEncoded.symm.trans modeledTest)), ?_⟩
  have receive := NativeGoldBatchPcsProgram.encodeAll_spec _ _ _ _ modeledResponses
  let encode := fun row : NativeLookupRequestWire.Row => NativeGoldRowEncoding.encodeResponses
    (NativeGoldBlockCode.encoding ctx.parameters.code planRoot) ctx.parameters.width.val row.val
  have sameRows {rows : List NativeLookupRequestWire.Row}
      {buffers : List (alloc.vec.Vec Std.U64)} {words : List (List NativeFieldRepresentation.GoldWord)}
      (native : List.Forall₂ (fun row (buffer : alloc.vec.Vec Std.U64) =>
        encode row = some (buffer.val.map wireWord)) rows buffers)
      (model : List.Forall₂ (fun row output => encode row = some output) rows words) :
      buffers.map (fun buffer => buffer.val) = words.map (List.map raw) := by
    induction native generalizing words with
    | nil => cases model; rfl
    | cons first rest ih =>
      cases model with
      | cons firstModel restModel =>
        exact congrArg₂ List.cons (invert _ _ (Option.some.inj (first.symm.trans firstModel))) (ih restModel)
  exact sameRows responsesEncoded receive

open FormalProof4FHE.HasteBoots in
/-- Successful row-encoder drives on the decoded test and evaluations
supply the raw operands consumed by every prepared batch worker. -/
theorem prepared_batch_response_reads_of_scheduled_encoders
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (domain : CalibratedNttSize) (eight : Bool) (n block stride : Std.Usize)
    (copy : core.marker.Copy Std.U64) (scratch : Slice Std.U64)
    (testBuffer : Slice Std.U64) (responseBuffers : Slice (alloc.vec.Vec Std.U64))
    (size : n.val = 2 ^ domain.log) (fits : ctx.parameters.width.val ≤ Usize.max)
    (initial : scratch.val = List.replicate (2 ^ domain.log) (0#u64)) :
    let code := NativeGoldBlockCode.encoding ctx.parameters.code work.planRoot
    let width := ctx.parameters.width.val
    let runs := fun (row : NativeLookupRequestWire.Row) (destination : List Std.U64) =>
      ∃ (input buffer result : Slice Std.U64) (tree : EncoderRowTree width),
        input.val.map wireWord = row.val ∧ input.length = width * code.messageLength ∧
        buffer.length = width * stride.val ∧ result.val = destination ∧
        tree.run stride (encodeRowLeaf stride
          (batchResponseCallback domain eight n block code.messageLength input scratch copy))
          0#usize buffer = ok result
    NativeGoldRowEncoding.check code = true →
    code.logSize = domain.log → code.planRoot = domain.root →
    block.val = code.blockWidth → stride.val = 2 ^ code.logSize * code.blockWidth →
    runs ctx.opening.test testBuffer.val →
    List.Forall₂ (fun row (dest : alloc.vec.Vec Std.U64) => runs row dest.val)
      ctx.opening.evaluations.val responseBuffers.val →
    testBuffer.val = work.test.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64)) ∧
    responseBuffers.val.map (fun row => row.val) =
      work.evaluations.map (fun row => row.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))) := by
  intro code width runs valid logAt rootAt blockAt strideAt testRun evaluationRuns
  have encodeRun (row : NativeLookupRequestWire.Row) (destination : List Std.U64)
      (observed : runs row destination) :
      NativeGoldRowEncoding.encodeResponses code width row.val = some (destination.map wireWord) := by
    obtain ⟨input, buffer, result, tree, inputAt, inputSize, extent, resultAt, ran⟩ := observed
    obtain ⟨modeled, run, _, encoded⟩ := batch_response_callback_tree_exact code width domain eight
      n block stride copy input scratch buffer tree valid logAt rootAt blockAt size fits strideAt
      inputSize extent initial
    have same : modeled = result := Result.ok.inj (run.symm.trans ran)
    rw [inputAt, same, resultAt] at encoded
    exact encoded
  exact prepared_batch_response_reads_of_encoder ctx world work prepared testBuffer responseBuffers
    (encodeRun _ _ testRun) (evaluationRuns.imp (fun _ _ ran => encodeRun _ _ ran))

/-- Each leaf writes its results in source order. Adjacent child regions
are joined in physical buffer order. -/
def EncoderRowTree.collect {A B : Type} (encode : A → Result B) {count : Nat}
    (tree : EncoderRowTree count) (inputs : List A) : Result (List B) :=
  match tree with
  | .leaf _ => inputs.mapM encode
  | .split index _ left right => do
    let first ← left.collect encode (inputs.take index.val)
    let rest ← right.collect encode (inputs.drop index.val)
    ok (first ++ rest)

private theorem collect_mapM_append {A B : Type} (encode : A → Result B)
    (left right : List A) :
    (left ++ right).mapM encode = (do
      let first ← left.mapM encode
      let rest ← right.mapM encode
      ok (first ++ rest)) := by
  induction left with
  | nil =>
    rw [List.nil_append]
    change _ = (do
      let rest ← right.mapM encode
      ok rest)
    cases right.mapM encode <;> rfl
  | cons head tail ih =>
    rw [List.cons_append, List.mapM_cons, List.mapM_cons, ih]
    cases encode head <;> cases tail.mapM encode <;> cases right.mapM encode <;> rfl

/-- Splitting indexed collection at any boundary leaves the final
evaluation vector in the original producer order. -/
theorem encoder_collect_exact {A B : Type} (encode : A → Result B) {count : Nat}
    (tree : EncoderRowTree count) (inputs : List A) :
    tree.collect encode inputs = inputs.mapM encode := by
  induction tree generalizing inputs with
  | leaf => rfl
  | split index atLeft left right ihLeft ihRight =>
    rw [EncoderRowTree.collect, ihLeft, ihRight, ← collect_mapM_append,
      List.take_append_drop]

/-- The test is encoded first. The evaluation collection retains its
indexed input order, with a separate split tree for each evaluation. -/
def batchResponseDrive (width : Nat) (cols : Nat)
    (domain : CalibratedNttSize) (eight : Bool) (n block stride : Std.Usize)
    (copy : core.marker.Copy Std.U64) (scratch : Slice Std.U64)
    (capacity : width * stride.val ≤ Usize.max)
    (test : Slice Std.U64 × EncoderRowTree width)
    (evaluations : List (Slice Std.U64 × EncoderRowTree width))
    (collect : EncoderRowTree evaluations.length) :
    Result (Slice Std.U64 × List (Slice Std.U64)) := do
  let buffer : Slice Std.U64 := ⟨List.replicate (width * stride.val) (0#u64), by simpa using capacity⟩
  let encode := fun (job : Slice Std.U64 × EncoderRowTree width) => job.2.run stride
    (encodeRowLeaf stride (batchResponseCallback domain eight n block cols job.1 scratch copy))
    0#usize buffer
  let encodedTest ← encode test
  let encodedValues ← collect.collect encode evaluations
  ok (encodedTest, encodedValues)

open FormalProof4FHE.HasteBoots NativeFieldRepresentation in
/-- An ordered batch drive on decoded operands returns exactly the
test and evaluation words from model preparation. -/
theorem prepared_batch_response_drive_exact
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (domain : CalibratedNttSize) (eight : Bool) (n block stride : Std.Usize)
    (copy : core.marker.Copy Std.U64) (scratch : Slice Std.U64)
    (size : n.val = 2 ^ domain.log) (fits : ctx.parameters.width.val ≤ Usize.max)
    (initial : scratch.val = List.replicate (2 ^ domain.log) (0#u64))
    (capacity : ctx.parameters.width.val * stride.val ≤ Usize.max)
    (test : Slice Std.U64 × EncoderRowTree ctx.parameters.width.val)
    (evaluations : List (Slice Std.U64 × EncoderRowTree ctx.parameters.width.val))
    (collect : EncoderRowTree evaluations.length)
    (testAt : test.1.val.map wireWord = ctx.opening.test.val)
    (evaluationsAt : evaluations.map (fun job => job.1.val.map wireWord) =
      ctx.opening.evaluations.val.map (fun row => row.val)) :
    let code := NativeGoldBlockCode.encoding ctx.parameters.code work.planRoot
    NativeGoldRowEncoding.check code = true →
    code.logSize = domain.log → code.planRoot = domain.root →
    block.val = code.blockWidth → stride.val = 2 ^ code.logSize * code.blockWidth →
    ∃ testOut valuesOut, batchResponseDrive ctx.parameters.width.val code.messageLength domain eight
        n block stride copy scratch capacity test evaluations collect = ok (testOut, valuesOut) ∧
      testOut.val.map wireWord = work.test ∧
      valuesOut.map (fun row => row.val.map wireWord) = work.evaluations := by
  obtain ⟨geometry, binding, state, weights, sample, planRoot, modeledTest, modeledValues, jobs,
    _, _, testRun, valueRuns, _, rfl⟩ := NativeGoldBatchPcsProgram.prepared_origin ctx world work prepared
  intro code valid logAt rootAt blockAt strideAt
  let width := ctx.parameters.width.val
  let buffer : Slice Std.U64 := ⟨List.replicate (width * stride.val) (0#u64), by simpa [width] using capacity⟩
  let encode := fun (job : Slice Std.U64 × EncoderRowTree width) => job.2.run stride
    (encodeRowLeaf stride (batchResponseCallback domain eight n block code.messageLength job.1 scratch copy))
    0#usize buffer
  have one (job : Slice Std.U64 × EncoderRowTree width) (expected : List GoldWord)
      (modeled : NativeGoldRowEncoding.encodeResponses code width (job.1.val.map wireWord) = some expected) :
      ∃ out, encode job = ok out ∧ out.val.map wireWord = expected := by
    have inputSize := (NativeGoldRowEncoding.encodeResponses_shape _ _ _ _ modeled).1
    obtain ⟨out, ran, _, encoded⟩ := batch_response_callback_tree_exact code width domain eight
      n block stride copy job.1 scratch buffer job.2 valid logAt rootAt blockAt size fits strideAt
      (by simpa only [List.length_map] using inputSize) List.length_replicate initial
    exact ⟨out, ran, Option.some.inj (encoded.symm.trans modeled)⟩
  have all (inputs : List (Slice Std.U64 × EncoderRowTree width))
      (rows : List NativeLookupRequestWire.Row) (expected : List (List GoldWord))
      (decoded : inputs.map (fun job => job.1.val.map wireWord) = rows.map (fun row => row.val))
      (modeled : List.Forall₂ (fun row words => NativeGoldRowEncoding.encodeResponses code width row.val =
        some words) rows expected) :
      ∃ outputs, inputs.mapM encode = ok outputs ∧
        outputs.map (fun row => row.val.map wireWord) = expected := by
    induction modeled generalizing inputs with
    | nil =>
      cases inputs with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons head tail => simp at decoded
    | cons first rest ih =>
      cases inputs with
      | nil => simp at decoded
      | cons head tail =>
        simp only [List.map_cons, List.cons.injEq] at decoded
        obtain ⟨out, ran, words⟩ := one head _ (decoded.1.symm ▸ first)
        obtain ⟨remaining, ranTail, wordsTail⟩ := ih tail decoded.2
        exact ⟨out :: remaining, by
          simp only [List.mapM_cons, ran, ranTail, bind_tc_ok]
          rfl,
          by simp only [List.map_cons, words, wordsTail]⟩
  obtain ⟨testOut, ranTest, wordsTest⟩ := one test modeledTest (testAt.symm ▸ testRun)
  obtain ⟨valuesOut, ranValues, wordsValues⟩ := all evaluations _ _ evaluationsAt
    (NativeGoldBatchPcsProgram.encodeAll_spec _ _ _ _ valueRuns)
  refine ⟨testOut, valuesOut, ?_, wordsTest, wordsValues⟩
  change (do
    let encodedTest ← encode test
    let encodedValues ← collect.collect encode evaluations
    ok (encodedTest, encodedValues)) = _
  simp only [encoder_collect_exact, ranTest, ranValues, bind_tc_ok]

/-- Rust returns the count error before evaluating the encoder continuation. -/
def batchResponseAfterCount {T : Type} (indices columns : Std.Usize)
    (encode : Unit → Result T) : Result (core.result.Result T String) := do
  let mismatch ← statement.batch_column_count_mismatch indices columns
  if mismatch then
    ok (.Err "incorrect distinct column count")
  else
    let result ← encode ()
    ok (.Ok result)

open FormalProof4FHE.HasteBoots in
theorem batch_response_count_rejects (ctx : NativeGoldBatchPcsProgram.Context)
    (sample : NativeIndexRequest.Result) (indices columns : Std.Usize)
    (indicesAt : indices.val = sample.indices.length)
    (columnsAt : columns.val = ctx.opening.columns.val.length)
    (mismatch : sample.indices.length ≠ ctx.opening.columns.val.length)
    {T : Type} (encode : Unit → Result T) :
    batchResponseAfterCount indices columns encode = ok (.Err "incorrect distinct column count") := by
  have rejected : decide (sample.indices.length ≠ ctx.opening.columns.val.length) = true :=
    decide_eq_true mismatch
  simp only [batchResponseAfterCount, batch_column_count_mismatch_exact, indicesAt, columnsAt,
    bind_tc_ok, ite_eq_left rejected]

open FormalProof4FHE.HasteBoots in
/-- A count taken from the checked worklist and the decoded opening
reaches the encoder drive and returns the prepared worker operands. -/
theorem prepared_batch_response_after_count_exact
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (indices columns : Std.Usize) (indicesAt : indices.val = work.jobs.length)
    (columnsAt : columns.val = ctx.opening.columns.val.length)
    (domain : CalibratedNttSize) (eight : Bool) (n block stride : Std.Usize)
    (copy : core.marker.Copy Std.U64) (scratch : Slice Std.U64)
    (size : n.val = 2 ^ domain.log) (fits : ctx.parameters.width.val ≤ Usize.max)
    (initial : scratch.val = List.replicate (2 ^ domain.log) (0#u64))
    (capacity : ctx.parameters.width.val * stride.val ≤ Usize.max)
    (test : Slice Std.U64 × EncoderRowTree ctx.parameters.width.val)
    (evaluations : List (Slice Std.U64 × EncoderRowTree ctx.parameters.width.val))
    (collect : EncoderRowTree evaluations.length)
    (testAt : test.1.val.map wireWord = ctx.opening.test.val)
    (evaluationsAt : evaluations.map (fun job => job.1.val.map wireWord) =
      ctx.opening.evaluations.val.map (fun row => row.val)) :
    let code := NativeGoldBlockCode.encoding ctx.parameters.code work.planRoot
    NativeGoldRowEncoding.check code = true →
    code.logSize = domain.log → code.planRoot = domain.root →
    block.val = code.blockWidth → stride.val = 2 ^ code.logSize * code.blockWidth →
    ∃ testOut valuesOut, batchResponseAfterCount indices columns (fun () =>
        batchResponseDrive ctx.parameters.width.val code.messageLength domain eight
          n block stride copy scratch capacity test evaluations collect) = ok (.Ok (testOut, valuesOut)) ∧
      testOut.val.map wireWord = work.test ∧
      valuesOut.map (fun row => row.val.map wireWord) = work.evaluations := by
  intro code valid logAt rootAt blockAt strideAt
  obtain ⟨testOut, valuesOut, ran, testWords, valueWords⟩ :=
    prepared_batch_response_drive_exact ctx world work prepared domain eight n block stride copy
      scratch size fits initial capacity test evaluations collect testAt evaluationsAt
      valid logAt rootAt blockAt strideAt
  have count : work.jobs.length = ctx.opening.columns.val.length := by
    obtain ⟨_, _, _, _, sample, _, _, _, jobs, _, _, _, _, attached, same⟩ :=
      NativeGoldBatchPcsProgram.prepared_origin ctx world work prepared
    have columnList := (NativeGoldPcsWorkers.attach_spec sample.indices _ jobs attached).2
    simpa only [same, List.length_map] using congrArg List.length columnList
  change batchResponseDrive ctx.parameters.width.val code.messageLength domain eight
    n block stride copy scratch capacity test evaluations collect = ok (testOut, valuesOut) at ran
  refine ⟨testOut, valuesOut, ?_, testWords, valueWords⟩
  simp only [batchResponseAfterCount, batch_column_count_mismatch_exact, indicesAt, columnsAt,
    count, ne_self_iff_false, decide_false, bind_tc_ok, Bool.false_eq_true, ite_false, ran]

open FormalProof4FHE.HasteBoots NativeFieldRepresentation in
/-- Build the worker's raw operands directly from the batch drive's
response buffers and the other native reads for this column. -/
def preparedBatchOperandsOfEncoded
    (work : NativeGoldBatchPcsProgram.Prepared) (slot : Fin work.jobs.length)
    (random test values : Slice Std.U64) (structured : Slice (alloc.vec.Vec Std.U64))
    (evaluations : List (Slice Std.U64)) (fits : evaluations.length ≤ Usize.max)
    (width rows stride index block : Std.Usize)
    (widthAt : width.val = work.width) (rowsAt : rows.val = work.geometry.rows)
    (strideAt : stride.val = work.geometry.stride) (indexAt : index.val = (work.jobs.get slot).index)
    (blockAt : block.val = work.geometry.blockWidth)
    (randomAt : random.val.map wireWord = work.random)
    (testAt : test.val.map wireWord = work.test)
    (valuesAt : values.val.map wireWord = (work.jobs.get slot).column.values.val)
    (structuredAt : structured.val.map (fun row => row.val.map wireWord) = work.weights)
    (evaluationsAt : evaluations.map (fun row => row.val.map wireWord) = work.evaluations) :
    PreparedBatchVectorOperands work slot := by
  let raw := fun word : GoldWord => (⟨BitVec.ofFin word⟩ : Std.U64)
  have invert (input : List Std.U64) (words : List GoldWord)
      (read : input.map wireWord = words) : input = words.map raw := by
    rw [← read, List.map_map]
    exact (List.map_id input).symm
  have invertRows {T : Type} (inputs : List T) (read : T → List Std.U64)
      (words : List (List GoldWord))
      (encoded : inputs.map (fun row => (read row).map wireWord) = words) :
      inputs.map read = words.map (List.map raw) := by
    rw [← encoded, List.map_map]
    apply List.map_congr_left
    intro row _
    exact invert (read row) _ rfl
  let buffers := evaluations.map (fun row => (⟨row.val, row.property⟩ : alloc.vec.Vec Std.U64))
  let responses : Slice (alloc.vec.Vec Std.U64) := ⟨buffers, by
    change buffers.length ≤ Usize.max
    rw [show buffers.length = evaluations.length from List.length_map _]
    exact fits⟩
  exact ⟨random, test, values, structured, responses, width, rows, stride, index, block,
    widthAt, rowsAt, strideAt, indexAt, blockAt, invert _ _ randomAt, invert _ _ testAt,
    invert _ _ valuesAt, invertRows structured.val (fun row => row.val) _ structuredAt,
    by
      change buffers.map (fun row => row.val) = _
      rw [show buffers.map (fun row => row.val) = evaluations.map (fun row => row.val) from
        List.map_map ..]
      exact invertRows evaluations (fun row => row.val) _ evaluationsAt⟩

open FormalProof4FHE.HasteBoots in
/-- The extracted column callback can run directly on the buffers returned
by response encoding, with its original authentication and rejection flow. -/
theorem prepared_batch_sha512_callback_of_encoded
    (target : System.Platform.numBits = 64)
    (hasAvx2 : Bool) (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : InputIndexedOracle.Input → Nat → InputIndexedOracle.Byte)
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx)
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)).run.1 =
      .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message blockSize blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message blockSize blowup = .ok ctx.parameters.code)
    (slot : Fin work.jobs.length)
    (random test values : Slice Std.U64) (structured : Slice (alloc.vec.Vec Std.U64))
    (evaluations : List (Slice Std.U64)) (fits : evaluations.length ≤ Usize.max)
    (width rows stride index block : Std.Usize)
    (widthAt : width.val = work.width) (rowsAt : rows.val = work.geometry.rows)
    (strideAt : stride.val = work.geometry.stride) (indexAt : index.val = (work.jobs.get slot).index)
    (blockAt : block.val = work.geometry.blockWidth)
    (randomAt : random.val.map wireWord = work.random)
    (testAt : test.val.map wireWord = work.test)
    (valuesAt : values.val.map wireWord = (work.jobs.get slot).column.values.val)
    (structuredAt : structured.val.map (fun row => row.val.map wireWord) = work.weights)
    (evaluationsAt : evaluations.map (fun row => row.val.map wireWord) = work.evaluations)
    (copy : core.marker.Copy NativeRootMessage.Digest)
    (path : Slice NativeRootMessage.Digest)
    (contents : path.val = (work.jobs.get slot).column.path.val) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
    let operands := preparedBatchOperandsOfEncoded work slot random test values structured evaluations fits
      width rows stride index block widthAt rowsAt strideAt indexAt blockAt randomAt testAt valuesAt
      structuredAt evaluationsAt
    ∃ item flow, batchNativeSha512Column hasAvx2 work slot operands copy path = ok item ∧
      statement.rayon_control.result_branch (batchNativeCallbackItem item) = ok flow ∧
      Nonempty (PreparedBatchNativeReturn world work slot flow) ∧
      (flow = .Continue () ↔
        (OracleProgram.run (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot))
          world).run.1 = true) := by
  dsimp only
  let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
  obtain ⟨item, flow, returned, branched, ⟨native⟩⟩ :=
    prepared_batch_native_column_sha512_total target hasAvx2 partition complete squeeze ctx work prepared
      tables message blockSize blowup constructed slot _ copy path contents
  refine ⟨item, flow, returned, branched, ⟨native⟩, ?_⟩
  apply prepared_batch_callback_value ctx world work prepared tables message blockSize blowup constructed
    slot flow
  exact prepared_batch_callback_of_vector_native_return ctx world work prepared tables message blockSize
    blowup constructed slot native.random native.test native.values native.structured native.responses
    native.width native.rows native.stride native.index native.block
    native.widthAt native.rowsAt native.strideAt native.indexAt native.blockAt native.item flow native.branched
    native.randomRead native.testRead native.valuesRead native.toPreparedBatchVectorOperands.groupsRead native.returned

open FormalProof4FHE.HasteBoots in
/-- The operands read from one paired column and index, independent of
the test and evaluation buffers shared by all callbacks. -/
structure PreparedBatchColumnRead (work : NativeGoldBatchPcsProgram.Prepared)
    (slot : Fin work.jobs.length) where
  values : Slice Std.U64
  index : Std.Usize
  path : Slice NativeRootMessage.Digest
  valuesAt : values.val.map wireWord = (work.jobs.get slot).column.values.val
  indexAt : index.val = (work.jobs.get slot).index
  pathAt : path.val = (work.jobs.get slot).column.path.val

open FormalProof4FHE.HasteBoots in
/-- The same extracted SHA-512 callback runs at every slot, reading its
column and index and the buffers returned by the response encoder. -/
def preparedBatchSha512Callbacks
    (hasAvx2 : Bool) (work : NativeGoldBatchPcsProgram.Prepared)
    (columns : ∀ slot : Fin work.jobs.length, PreparedBatchColumnRead work slot)
    (random test : Slice Std.U64) (structured : Slice (alloc.vec.Vec Std.U64))
    (evaluations : List (Slice Std.U64)) (fits : evaluations.length ≤ Usize.max)
    (width rows stride block : Std.Usize)
    (widthAt : width.val = work.width) (rowsAt : rows.val = work.geometry.rows)
    (strideAt : stride.val = work.geometry.stride) (blockAt : block.val = work.geometry.blockWidth)
    (randomAt : random.val.map wireWord = work.random)
    (testAt : test.val.map wireWord = work.test)
    (structuredAt : structured.val.map (fun row => row.val.map wireWord) = work.weights)
    (evaluationsAt : evaluations.map (fun row => row.val.map wireWord) = work.evaluations)
    (copy : core.marker.Copy NativeRootMessage.Digest) (slot : Fin work.jobs.length) :
    Result (statement.rayon_control.Flow String) := do
  let column := columns slot
  let operands := preparedBatchOperandsOfEncoded work slot random test column.values structured
    evaluations fits width rows stride column.index block widthAt rowsAt strideAt column.indexAt
    blockAt randomAt testAt column.valuesAt structuredAt evaluationsAt
  let item ← batchNativeSha512Column hasAvx2 work slot operands copy column.path
  statement.rayon_control.result_branch (batchNativeCallbackItem item)

open FormalProof4FHE.HasteBoots in
/-- Every extracted callback in the batch returns and agrees with its
modeled worker in the same concrete hash world. -/
theorem prepared_batch_sha512_callbacks_exact
    (target : System.Platform.numBits = 64)
    (hasAvx2 : Bool) (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : InputIndexedOracle.Input → Nat → InputIndexedOracle.Byte)
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx)
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)).run.1 =
      .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message blockSize blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message blockSize blowup = .ok ctx.parameters.code)
    (columns : ∀ slot : Fin work.jobs.length, PreparedBatchColumnRead work slot)
    (random test : Slice Std.U64) (structured : Slice (alloc.vec.Vec Std.U64))
    (evaluations : List (Slice Std.U64)) (fits : evaluations.length ≤ Usize.max)
    (width rows stride block : Std.Usize)
    (widthAt : width.val = work.width) (rowsAt : rows.val = work.geometry.rows)
    (strideAt : stride.val = work.geometry.stride) (blockAt : block.val = work.geometry.blockWidth)
    (randomAt : random.val.map wireWord = work.random)
    (testAt : test.val.map wireWord = work.test)
    (structuredAt : structured.val.map (fun row => row.val.map wireWord) = work.weights)
    (evaluationsAt : evaluations.map (fun row => row.val.map wireWord) = work.evaluations)
    (copy : core.marker.Copy NativeRootMessage.Digest) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
    let callback := preparedBatchSha512Callbacks hasAvx2 work columns random test structured evaluations
      fits width rows stride block widthAt rowsAt strideAt blockAt randomAt testAt structuredAt evaluationsAt copy
    ∀ slot, (∃ flow, callback slot = ok flow) ∧
      (callback slot = ok (.Continue ()) ↔
        (OracleProgram.run (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot))
          world).run.1 = true) := by
  intro world callback slot
  let column := columns slot
  obtain ⟨item, ⟨flow, checked⟩⟩ :=
    prepared_batch_sha512_callback_of_encoded target hasAvx2 partition complete squeeze ctx work prepared
      tables message blockSize blowup constructed slot random test column.values structured evaluations fits
      width rows stride column.index block widthAt rowsAt strideAt column.indexAt blockAt
      randomAt testAt column.valuesAt structuredAt evaluationsAt copy column.path column.pathAt
  have callbackAt : callback slot = ok flow := by
    change (do
      let item ← batchNativeSha512Column hasAvx2 work slot _ copy column.path
      statement.rayon_control.result_branch (batchNativeCallbackItem item)) = ok flow
    rw [checked.1, bind_tc_ok, checked.2.1]
  refine ⟨⟨flow, callbackAt⟩, ?_⟩
  rw [callbackAt, Result.ok.injEq]
  exact checked.2.2.2

open FormalProof4FHE.HasteBoots HasteBootsSamplerDiagnostic hasteboots_sampler in
/-- The native coefficient buffer supplies the random words used by every
prepared batch worker, in the sampler's original order. -/
theorem prepared_batch_random_of_native_sampler
    {finalize : InputIndexedOracle.Input → (Fin 25 → Std.U64)}
    {digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte}
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared)
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (pEq : sampler.p.val = NativeFields.goldilocksModulus)
    (mask : sampler.mask.val = CanonicalByteSampler.nativeMask NativeFields.goldilocksModulus)
    (width : sampler.bytes.val = CanonicalByteSampler.byteCount NativeFields.goldilocksModulus)
    (start final : NativeFieldPhase finalize digest) (values : List Std.U128)
    (phaseAt : start.buffered.phase = NativePrimeRequest.phase NativeFields.goldilocksModulus work.binding.parent
      .vector NativeGoldBatchPrelude.randomLabel work.geometry.randomCount)
    (padding : InputIndexedOracle.Input) (paddingSize : padding.length = 7)
    (cacheSize : start.reader.stored.length = 136) (cursorValid : start.reader.cursor < 136)
    (receiptFits : final.buffered.phase.consumed.length < 2 ^ 128) :
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    let small := (UScalar.le_equiv _ _).mp fits
    (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work →
    sampleCoefficients sampler (nativeFieldCallback finalize digest sampler.bytes.val small)
      work.geometry.randomCount.val start = ok (values, final) →
    work.random.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64)) =
      values.map (fun word => (⟨BitVec.ofNat 64 word.val⟩ : Std.U64)) := by
  intro world small prepared success
  obtain ⟨geometry, binding, state, weights, sample, planRoot, test, evaluations, jobs,
    columns, _, _, _, _, rfl⟩ := NativeGoldBatchPcsProgram.prepared_origin ctx world work prepared
  obtain ⟨fieldParent, prelude, _, _, _⟩ := NativeGoldBatchColumns.columns_origin NativeGoldBlockCode.description
    ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel world geometry binding
    state weights sample columns
  have sampled := prepared_batch_field_of_native_sampler ctx geometry binding state fieldParent sampler fits
    pEq mask width start final values phaseAt padding paddingSize cacheSize cursorValid receiptFits prelude success
  change (state.values.map NativePrimeRequest.goldWord).map _ = _
  simp only [sampled.1, List.map_map]
  rfl

open FormalProof4FHE.HasteBoots in
/-- A native field snapshot agrees with the model when the original request,
the length of its consumed SHAKE prefix, and the emitted receipt agree. -/
theorem prepared_batch_field_input_of_capture (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World)
    (geometry : NativeBrakedownParameters.Geometry) (binding : NativeGoldBatchBinding.Bound)
    (fieldState : NativeFieldVector.State) (fieldParent : NativeTranscript.Transcript)
    (fieldRun : (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description ctx.parameters
      ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
      .sampling geometry binding (.finished fieldState fieldParent))
    (request nativeField : InputIndexedOracle.Input) (consumed : Nat)
    (requestAt : request = (NativePrimeRequest.phase NativeFields.goldilocksModulus binding.parent .vector
      NativeGoldBatchPrelude.randomLabel geometry.randomCount).pending.input)
    (countAt : consumed = fieldState.phase.consumed.length)
    (receiptAt : nativeField = request ++ TranscriptFrame.encode
      ⟨5, NativeGoldBatchPrelude.randomLabel,
        (NativeTranscript.receipt world (InputIndexedOracle.bytes world request 0 consumed)).run.1⟩) :
    nativeField = fieldParent.input := by
  obtain ⟨pending, label, bytes, completed⟩ :=
    prepared_batch_field_receipt_input ctx world geometry binding fieldState fieldParent fieldRun
  rw [receiptAt, completed, bytes, countAt, requestAt, pending, label]
  rfl

open FormalProof4FHE.HasteBoots in
/-- Decoding the native suffix after the completed field phase identifies the
SHAKE start from the response, index domain, and byte-count frames. -/
theorem prepared_batch_index_start_of_frames (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (geometry : NativeBrakedownParameters.Geometry) (binding : NativeGoldBatchBinding.Bound)
    (fieldState : NativeFieldVector.State) (fieldParent : NativeTranscript.Transcript)
    (fieldRun : (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description ctx.parameters
      ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
      .sampling geometry binding (.finished fieldState fieldParent))
    (nativeField suffix : InputIndexedOracle.Input) (fieldAt : nativeField = fieldParent.input)
    (frames : TranscriptFrame.decodeAll suffix = some [
      ⟨1, NativeTranscript.utf8 "mw batch linear responses",
        NativeLookupRequestWire.rowCodec.encode ctx.opening.test ++
          (NativePrefixCodec.vector NativeLookupRequestWire.rowCodec).encode ctx.opening.evaluations⟩,
      ⟨1, NativeTranscript.utf8 "index domain", TranscriptFrame.littleEndian 8 ctx.parameters.code.blocks.val⟩,
      ⟨2, NativeGoldBatchColumns.label, TranscriptFrame.littleEndian 8 (ctx.parameters.queries.val * 8)⟩]) :
    (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2.dropLast.getLast? =
      some (.start (nativeField ++ suffix)) := by
  apply prepared_batch_index_start_of_transcript ctx world work prepared geometry binding fieldState fieldParent fieldRun
  rw [fieldAt, (TranscriptFrame.decodeAll_sound _ _ frames).2, NativeIndexRequest.prepare_input,
    NativeGoldBatchOpening.bindResponses_input]
  simp only [TranscriptFrame.encodeMany, List.append_nil, List.append_assoc]

open FormalProof4FHE.HasteBoots in
/-- Once the captured SHAKE input is identified in the preparation log,
its response in the selected oracle world determines the final output. -/
theorem prepared_batch_index_output_of_start (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (key reply : InputIndexedOracle.Input)
    (startAt : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2.dropLast.getLast? =
      some (.start key))
    (replyAt : InputIndexedOracle.bytes world key 0 (ctx.parameters.queries.val * 8) = reply) :
    (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2.getLast? =
      some (.output key 0 reply) := by
  obtain ⟨prefixLog, expectedKey, expectedReply, history, _, squeeze, _⟩ :=
    prepared_batch_index_reply_worklist ctx world work prepared
  have split : prefixLog ++ [.start expectedKey, .output expectedKey 0 expectedReply] =
      (prefixLog ++ [.start expectedKey]) ++ [.output expectedKey 0 expectedReply] := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [history, split, List.dropLast_concat, List.getLast?_append_of_ne_nil _ (by simp)] at startAt
  have keyEq := NativeTranscript.Observation.start.inj (Option.some.inj startAt)
  rw [history, List.getLast?_append_of_ne_nil _ (by simp)]
  simp only [List.getLast?_cons_cons, List.getLast?_singleton]
  rw [squeeze, keyEq, replyAt]

open FormalProof4FHE.HasteBoots in
/-- The observed index reply determines the sampled list before either
outcome of the distinct-column guard. -/
theorem batch_draw_indices_of_captured_reply (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (next : NativeTranscript.Transcript) (sample : NativeIndexRequest.Result)
    (key reply : InputIndexedOracle.Input) (nativeIndices : List Nat)
    (drawn : (OracleProgram.run (NativeIndexRequest.request (NativeGoldBatchOpening.bindResponses next ctx.opening)
      NativeGoldBatchColumns.label ctx.parameters.code.blocks ctx.parameters.queries) world).run.1 = some sample)
    (observed : (OracleProgram.run (NativeIndexRequest.request (NativeGoldBatchOpening.bindResponses next ctx.opening)
      NativeGoldBatchColumns.label ctx.parameters.code.blocks ctx.parameters.queries) world).run.2.getLast? =
      some (.output key 0 reply))
    (decoded : NativeIndexRequest.distinct (NativeIndexRequest.ordered ctx.parameters.code.blocks.val
      ctx.parameters.queries.val reply) = nativeIndices) :
    sample.indices = nativeIndices := by
  have valid := NativeIndexRequest.accepted_check _ _ _ _ _ _ drawn
  have executed := NativeIndexRequest.run_request (NativeGoldBatchOpening.bindResponses next ctx.opening)
    NativeGoldBatchColumns.label ctx.parameters.code.blocks ctx.parameters.queries world valid
  rw [executed] at drawn observed
  have replyEq := (NativeTranscript.Observation.output.inj (Option.some.inj observed)).2.2
  have indicesEq := congrArg NativeIndexRequest.Result.indices (Option.some.inj drawn)
  exact indicesEq.symm.trans (replyEq ▸ decoded)

open FormalProof4FHE.HasteBoots in
/-- The native count guard agrees with the model even on an opening whose
column count differs from the list decoded from the observed draw. -/
theorem batch_count_guard_of_captured_reply (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (next : NativeTranscript.Transcript) (sample : NativeIndexRequest.Result)
    (key reply : InputIndexedOracle.Input) (nativeIndices : List Nat)
    (drawn : (OracleProgram.run (NativeIndexRequest.request (NativeGoldBatchOpening.bindResponses next ctx.opening)
      NativeGoldBatchColumns.label ctx.parameters.code.blocks ctx.parameters.queries) world).run.1 = some sample)
    (observed : (OracleProgram.run (NativeIndexRequest.request (NativeGoldBatchOpening.bindResponses next ctx.opening)
      NativeGoldBatchColumns.label ctx.parameters.code.blocks ctx.parameters.queries) world).run.2.getLast? =
      some (.output key 0 reply))
    (decoded : NativeIndexRequest.distinct (NativeIndexRequest.ordered ctx.parameters.code.blocks.val
      ctx.parameters.queries.val reply) = nativeIndices)
    (indices columns : Std.Usize) (indicesAt : indices.val = nativeIndices.length)
    (columnsAt : columns.val = ctx.opening.columns.val.length) :
    statement.batch_column_count_mismatch indices columns =
      ok (decide (sample.indices.length ≠ ctx.opening.columns.val.length)) := by
  have indicesEq := batch_draw_indices_of_captured_reply ctx world next sample key reply nativeIndices
    drawn observed decoded
  rw [batch_column_count_mismatch_exact, indicesAt, columnsAt, indicesEq]

open FormalProof4FHE.HasteBoots in
/-- The response-bound native SHAKE request determines the count comparison
directly, including when the verifier rejects the opening's column count. -/
theorem batch_count_guard_of_native_request (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (next : NativeTranscript.Transcript) (sample : NativeIndexRequest.Result)
    (key reply : InputIndexedOracle.Input) (nativeIndices : List Nat)
    (drawn : (OracleProgram.run (NativeIndexRequest.request (NativeGoldBatchOpening.bindResponses next ctx.opening)
      NativeGoldBatchColumns.label ctx.parameters.code.blocks ctx.parameters.queries) world).run.1 = some sample)
    (keyAt : key = NativeTranscript.requestInput
      (NativeIndexRequest.prepare (NativeGoldBatchOpening.bindResponses next ctx.opening) ctx.parameters.code.blocks)
      NativeGoldBatchColumns.label (ctx.parameters.queries.val * 8))
    (replyAt : InputIndexedOracle.bytes world key 0 (ctx.parameters.queries.val * 8) = reply)
    (decoded : NativeIndexRequest.distinct (NativeIndexRequest.ordered ctx.parameters.code.blocks.val
      ctx.parameters.queries.val reply) = nativeIndices)
    (indices columns : Std.Usize) (indicesAt : indices.val = nativeIndices.length)
    (columnsAt : columns.val = ctx.opening.columns.val.length) :
    statement.batch_column_count_mismatch indices columns =
      ok (decide (sample.indices.length ≠ ctx.opening.columns.val.length)) := by
  let parent := NativeGoldBatchOpening.bindResponses next ctx.opening
  have valid := NativeIndexRequest.accepted_check parent NativeGoldBatchColumns.label
    ctx.parameters.code.blocks ctx.parameters.queries world sample drawn
  have executed := NativeIndexRequest.run_request parent NativeGoldBatchColumns.label
    ctx.parameters.code.blocks ctx.parameters.queries world valid
  apply batch_count_guard_of_captured_reply ctx world next sample key reply nativeIndices drawn _ decoded
    indices columns indicesAt columnsAt
  rw [executed]
  rw [← keyAt, replyAt]
  rfl

open FormalProof4FHE.HasteBoots in
/-- A captured final index reply and its checked decoding identify every
prepared job in producer order. -/
theorem prepared_batch_worklist_of_captured_reply (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (key reply : InputIndexedOracle.Input) (nativeIndices : List Nat)
    (observed : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2.getLast? =
      some (.output key 0 reply))
    (decoded : NativeIndexRequest.distinct (NativeIndexRequest.ordered ctx.parameters.code.blocks.val
      ctx.parameters.queries.val reply) = nativeIndices) :
    work.jobs.map NativeGoldColumnWorker.Job.index = nativeIndices := by
  obtain ⟨prefixLog, expectedKey, expectedReply, history, worklist, _, _⟩ :=
    prepared_batch_index_reply_worklist ctx world work prepared
  rw [history, List.getLast?_append_of_ne_nil _ (by simp)] at observed
  have replyEq := (NativeTranscript.Observation.output.inj (Option.some.inj observed)).2.2
  exact worklist.trans (replyEq ▸ decoded)

open FormalProof4FHE.HasteBoots in
/-- The sampled word loaded by the native zip producer is the index of its prepared job. -/
theorem captured_batch_job_index (work : NativeGoldBatchPcsProgram.Prepared) (nativeIndices : List Nat)
    (worklist : work.jobs.map NativeGoldColumnWorker.Job.index = nativeIndices)
    (slot : Fin work.jobs.length) (nativeIndex : Std.Usize)
    (loaded : nativeIndices[slot.val]? = some nativeIndex.val) :
    nativeIndex.val = (work.jobs.get slot).index := by
  rw [← worklist, List.getElem?_map, List.getElem?_eq_getElem slot.isLt] at loaded
  exact (Option.some.inj loaded).symm

open FormalProof4FHE.HasteBoots in
/-- A checked producer read from the captured SHAKE reply identifies the
sampled index and proof column at the corresponding prepared job. -/
theorem prepared_batch_zip_of_captured_reply (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (key reply : InputIndexedOracle.Input) (nativeIndices : List Nat)
    (observed : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2.getLast? =
      some (.output key 0 reply))
    (decoded : NativeIndexRequest.distinct (NativeIndexRequest.ordered ctx.parameters.code.blocks.val
      ctx.parameters.queries.val reply) = nativeIndices)
    (columnOffset indexOffset : Nat) (slot : Fin work.jobs.length)
    (checked : rayonZipSlotOfOffsets columnOffset indexOffset = some slot.val)
    (nativeIndex : Std.Usize) (loaded : nativeIndices[slot.val]? = some nativeIndex.val) :
    columnOffset = 48 * slot.val ∧ indexOffset = 8 * slot.val ∧
      nativeIndex.val = (work.jobs.get slot).index ∧
      work.sample.indices[slot.val]? = some nativeIndex.val ∧
      ctx.opening.columns.val[slot.val]? = some (work.jobs.get slot).column := by
  have worklist := prepared_batch_worklist_of_captured_reply ctx world work prepared key reply nativeIndices
    observed decoded
  have indexEq := captured_batch_job_index work nativeIndices worklist slot nativeIndex loaded
  obtain ⟨columnAt, indexAt, sampleAt, columnRead⟩ :=
    prepared_batch_zip_offsets ctx world work prepared columnOffset indexOffset slot checked
  exact ⟨columnAt, indexAt, indexEq, by rw [indexEq]; exact sampleAt, columnRead⟩

open FormalProof4FHE.HasteBoots in
/-- A native slice length is a valid wire-vector length on the checked
64-bit target. -/
private theorem batch_slice_wire_bound {T : Type} (target : System.Platform.numBits = 64)
    (buffer : Slice T) : buffer.val.length < 2 ^ 64 := by
  have cap := Usize.max_succ_eq_pow
  rw [target] at cap
  have bounded := buffer.property
  omega

open FormalProof4FHE.HasteBoots in
/-- Interpret the exact native test, evaluation, and column buffers as the
batch opening serialized by the verifier. -/
def batchOpeningOfNativeArrays (target : System.Platform.numBits = 64)
    (test : Slice Std.U64) (evaluations : Slice (Slice Std.U64))
    (columns : Slice (Slice Std.U64 × Slice NativeRootMessage.Digest)) : NativeGoldBatchOpening.Opening :=
  let row := fun input : Slice Std.U64 =>
    (⟨input.val.map wireWord, by
      rw [List.length_map]
      exact batch_slice_wire_bound target input⟩ : NativeLookupRequestWire.Row)
  let column := fun input : Slice Std.U64 × Slice NativeRootMessage.Digest =>
    (⟨row input.1, ⟨input.2.val, batch_slice_wire_bound target input.2⟩⟩ : NativeGoldColumnAuthentication.Column)
  ⟨row test,
    ⟨evaluations.val.map row, by rw [List.length_map]; exact batch_slice_wire_bound target evaluations⟩,
    ⟨columns.val.map column, by rw [List.length_map]; exact batch_slice_wire_bound target columns⟩⟩

open FormalProof4FHE.HasteBoots in
/-- The response rows of the live opening, viewed as slices of raw words. -/
def wireBatchEvaluationView
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512) :
    Slice (Slice Std.U64) :=
  ⟨(alloc.vec.Vec.deref opening.evaluations).val.map alloc.vec.Vec.deref, by
    simpa only [List.length_map] using (alloc.vec.Vec.deref opening.evaluations).property⟩

open FormalProof4FHE.HasteBoots in
/-- The live column values and path digests in the representation used by
the batch worker proof. -/
def wireBatchColumnView
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512) :
    Slice (Slice Std.U64 × Slice NativeRootMessage.Digest) :=
  ⟨(alloc.vec.Vec.deref opening.columns).val.map (fun col =>
    (alloc.vec.Vec.deref col.values,
      ⟨(alloc.vec.Vec.deref col.path).val.map profileDigest, by
        simpa only [List.length_map] using (alloc.vec.Vec.deref col.path).property⟩)), by
      simpa only [List.length_map] using (alloc.vec.Vec.deref opening.columns).property⟩

open FormalProof4FHE.HasteBoots in
/-- Both the direct wire checker and the worker-array interpretation see
the same stored values and path order in an opening. -/
theorem wireBatchOpeningModel_arrays (target : System.Platform.numBits = 64)
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512) :
    batchOpeningOfNativeArrays target (alloc.vec.Vec.deref opening.test)
      (wireBatchEvaluationView opening) (wireBatchColumnView opening) =
      wireBatchOpeningModel target opening := by
  simp only [batchOpeningOfNativeArrays, wireBatchOpeningModel, wireOpeningModel,
    wireBatchEvaluationView, wireBatchColumnView, goldWireTable, List.map_map]
  rfl

open FormalProof4FHE.HasteBoots in
/-- The native column view supplies the exact operand equality required
by the prepared worker proof. -/
theorem wireBatchColumnView_at (target : System.Platform.numBits = 64)
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512) :
    (wireBatchColumnView opening).val.map (fun col => (col.1.val.map wireWord, col.2.val)) =
      (wireBatchOpeningModel target opening).columns.val.map
        (fun col => (col.values.val, col.path.val)) := by
  rw [← wireBatchOpeningModel_arrays]
  simp only [batchOpeningOfNativeArrays, List.map_map]
  rfl

open FormalProof4FHE.HasteBoots in
/-- For an indexed Rust NTT child, the verifier packet contains both batch
openings reconstructed from its native response and column views. -/
theorem calibrated_packet_live_ntt_opening_arrays {M : Type} (target : System.Platform.numBits = 64)
    (initial : M) (statementFile proofFile : Slice Std.U8)
    (profile : Array Std.U8 64#usize) (version : Std.U32) (layout : Std.Usize × Std.Usize × Std.Usize)
    (packet : ConstructedGoldPbsExternalSetup.Packet M)
    (children : Slice (statement.WireNttProof statement.native_field.Goldilocks
      (statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)))
    (scanned : statement.proof proofFile profile version = ok (some layout))
    (decoded : ConstructedGoldPbsExternalPacketCodec.decodeFiles initial
      (statementFile.val.map wireByte) (proofFile.val.map wireByte) = some packet)
    (checked : statement.check_ntt_opening_status proofFile layout.2.1 layout.2.2 children = ok (.Ok ()))
    (slot : Fin children.val.length) :
    let live := children.val.get slot
    let arrays := fun (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512) =>
      batchOpeningOfNativeArrays target (alloc.vec.Vec.deref opening.test)
      (wireBatchEvaluationView opening) (wireBatchColumnView opening)
    (packet.proof.payload.ntt.val[slot.val]?).map
      (fun child => (child.coefficientOpening, child.evaluationOpening)) =
      some (arrays live.coefficient_opening, arrays live.evaluation_opening) := by
  intro live arrays
  have vectorAt := calibrated_packet_live_ntt target initial statementFile proofFile profile version layout
    packet children scanned decoded checked
  rw [vectorAt]
  change ((children.val.map (wireNttChildModel target))[slot.val]?).map _ = _
  simp only [List.getElem?_map, List.getElem?_eq_getElem slot.isLt, Option.map_some,
    arrays, wireBatchOpeningModel_arrays]
  rfl

open FormalProof4FHE.HasteBoots in
/-- Agreement on the serialized opening prefix identifies all the native
arrays at once, including the raw field words and Merkle path order. -/
theorem batch_opening_arrays_of_wire_prefix (target : System.Platform.numBits = 64)
    (test : Slice Std.U64) (evaluations : Slice (Slice Std.U64))
    (columns : Slice (Slice Std.U64 × Slice NativeRootMessage.Digest))
    (opening : NativeGoldBatchOpening.Opening)
    (wire suffix rest : InputIndexedOracle.Input)
    (serialized : (NativeGoldBatchOpening.openingChunks
      (batchOpeningOfNativeArrays target test evaluations columns)).flatten ++ suffix = wire)
    (decoded : NativeGoldBatchOpening.codec.read wire = some (opening, rest)) :
    test.val.map wireWord = opening.test.val ∧
      evaluations.val.map (fun row => row.val.map wireWord) = opening.evaluations.val.map (fun row => row.val) ∧
      columns.val.map (fun col => (col.1.val.map wireWord, col.2.val)) =
        opening.columns.val.map (fun col => (col.values.val, col.path.val)) ∧
      suffix = rest := by
  rw [NativeGoldBatchOpening.opening_serialized_chunks] at serialized
  rw [← serialized, NativeGoldBatchOpening.codec.read_encode] at decoded
  obtain ⟨same, tail⟩ := Prod.mk.inj (Option.some.inj decoded)
  subst opening
  refine ⟨rfl, ?_, ?_, tail⟩
  · rw [batchOpeningOfNativeArrays, List.map_map]
    rfl
  · rw [batchOpeningOfNativeArrays, List.map_map]
    rfl

open FormalProof4FHE.HasteBoots in
/-- A successful native writer comparison on the opening's byte range
provides the prefix agreement and preserves the next field's byte offset. -/
theorem batch_opening_arrays_of_serialized_range (target : System.Platform.numBits = 64)
    (test : Slice Std.U64) (evaluations : Slice (Slice Std.U64))
    (columns : Slice (Slice Std.U64 × Slice NativeRootMessage.Digest))
    (opening : NativeGoldBatchOpening.Opening) (input : Slice Std.U8)
    (start stop : Std.Usize) (chunks : List (Slice Std.U8)) (rest : InputIndexedOracle.Input)
    (serialized : chunks.flatMap (fun c => c.val.map wireByte) =
      (NativeGoldBatchOpening.openingChunks (batchOpeningOfNativeArrays target test evaluations columns)).flatten)
    (matched : matchChunks input start chunks = ok (some stop))
    (decoded : NativeGoldBatchOpening.codec.read ((input.val.drop start.val).map wireByte) =
      some (opening, rest)) :
    test.val.map wireWord = opening.test.val ∧
      evaluations.val.map (fun row => row.val.map wireWord) = opening.evaluations.val.map (fun row => row.val) ∧
      columns.val.map (fun col => (col.1.val.map wireWord, col.2.val)) =
        opening.columns.val.map (fun col => (col.values.val, col.path.val)) ∧
      (input.val.drop stop.val).map wireByte = rest := by
  have frame := chunksFrame input start stop chunks matched
  change (input.val.drop start.val).map wireByte =
    chunks.flatMap (fun c => c.val.map wireByte) ++ (input.val.drop stop.val).map wireByte at frame
  rw [serialized] at frame
  exact batch_opening_arrays_of_wire_prefix target test evaluations columns opening _ _ rest frame.symm decoded

open FormalProof4FHE.HasteBoots in
/-- Recover a batch opening from its range in a successful whole-file
writer comparison. The surrounding writes determine both cursors. -/
theorem batch_opening_arrays_of_file_writes (target : System.Platform.numBits = 64)
    (test : Slice Std.U64) (evaluations : Slice (Slice Std.U64))
    (columns : Slice (Slice Std.U64 × Slice NativeRootMessage.Digest))
    (opening : NativeGoldBatchOpening.Opening) (input : Slice Std.U8) (stop : Std.Usize)
    (before chunks after : List (Slice Std.U8)) (rest : InputIndexedOracle.Input)
    (serialized : chunks.flatMap (fun c => c.val.map wireByte) =
      (NativeGoldBatchOpening.openingChunks (batchOpeningOfNativeArrays target test evaluations columns)).flatten)
    (matched : matchChunks input 0#usize (before ++ (chunks ++ after)) = ok (some stop))
    (decoded : NativeGoldBatchOpening.codec.read
      ((input.val.drop (before.flatMap (fun c => c.val.map wireByte)).length).map wireByte) =
      some (opening, rest)) :
    test.val.map wireWord = opening.test.val ∧
      evaluations.val.map (fun row => row.val.map wireWord) = opening.evaluations.val.map (fun row => row.val) ∧
      columns.val.map (fun col => (col.1.val.map wireWord, col.2.val)) =
        opening.columns.val.map (fun col => (col.values.val, col.path.val)) ∧
      (input.val.drop ((before.flatMap (fun c => c.val.map wireByte)).length +
        (chunks.flatMap (fun c => c.val.map wireByte)).length)).map wireByte = rest := by
  obtain ⟨start, _, remaining, startAt⟩ :=
    matchChunks_success_split input 0#usize stop before (chunks ++ after) matched
  have startByte : start.val = (before.flatMap (fun c => c.val.map wireByte)).length := by
    simpa only [show (0#usize : Std.Usize).val = 0 from rfl, Nat.zero_add] using startAt
  obtain ⟨next, openingRun, _, nextAt⟩ :=
    matchChunks_success_split input start stop chunks after remaining
  have opened := batch_opening_arrays_of_serialized_range target test evaluations columns opening input
    start next chunks rest serialized openingRun (by simpa only [startByte] using decoded)
  simpa only [nextAt, startByte] using opened

open FormalProof4FHE.HasteBoots ConstructedGoldPbsExternalPacketCodec in
/-- Bytes before an NTT child in the classical header, including the
vector length and any earlier children. -/
def headerNttChildPrefix (header : Header) (slot : Fin header.payload.ntt.val.length) :
    InputIndexedOracle.Input :=
  NativeByteCodec.digest.encode header.profileId ++
    NativeGoldPbsSetupWire.bitsCodec.encode header.protocolVersion ++
    NativeGoldPbsSetupWire.sourceCodec.encode header.payload.sources ++
    relationCodec.encode header.payload.hadamard ++
    NativePrefixCodec.usize.encode ⟨header.payload.ntt.val.length, header.payload.ntt.property⟩ ++
    (header.payload.ntt.val.take slot.val).flatMap NativeGoldNttRelationWire.proofCodec.encode

open FormalProof4FHE.HasteBoots ConstructedGoldPbsExternalPacketCodec in
/-- The classical proof serializer fixes the byte range of the selected
NTT child independently of how a native writer divides its writes. -/
theorem header_ntt_child_wire_frame (proof : Proof) (slot : Fin proof.1.payload.ntt.val.length) :
    proofCodec.encode proof =
      headerNttChildPrefix proof.1 slot ++
      NativeGoldNttRelationWire.proofCodec.encode (proof.1.payload.ntt.val.get slot) ++
      ((proof.1.payload.ntt.val.drop (slot.val + 1)).flatMap NativeGoldNttRelationWire.proofCodec.encode ++
        (NativePrefixCodec.vector radixCodec).encode proof.1.payload.decomposition ++
        NativeGoldAccumulatorWire.proofCodec.encode proof.2.1 ++
        monomialCodec.encode proof.2.2.1 ++ switchingCodec.encode proof.2.2.2) := by
  have children : proof.1.payload.ntt.val =
      proof.1.payload.ntt.val.take slot.val ++
        proof.1.payload.ntt.val.get slot :: proof.1.payload.ntt.val.drop (slot.val + 1) := by
    conv_lhs => rw [← List.take_append_drop slot.val proof.1.payload.ntt.val]
    rw [List.drop_eq_getElem_cons slot.isLt]
    rfl
  have childBytes := congrArg (List.flatMap NativeGoldNttRelationWire.proofCodec.encode) children
  rw [List.flatMap_append, List.flatMap_cons] at childBytes
  change
    ((NativeByteCodec.digest.encode proof.1.profileId ++
      (NativeGoldPbsSetupWire.bitsCodec.encode proof.1.protocolVersion ++
        (NativeGoldPbsSetupWire.sourceCodec.encode proof.1.payload.sources ++
          (relationCodec.encode proof.1.payload.hadamard ++
            ((NativePrefixCodec.usize.encode ⟨proof.1.payload.ntt.val.length, proof.1.payload.ntt.property⟩ ++
                proof.1.payload.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode) ++
              (NativePrefixCodec.vector radixCodec).encode proof.1.payload.decomposition))))) ++
      (NativeGoldAccumulatorWire.proofCodec.encode proof.2.1 ++
        (monomialCodec.encode proof.2.2.1 ++ switchingCodec.encode proof.2.2.2))) = _
  rw [childBytes]
  simp only [headerNttChildPrefix, List.append_assoc]

open FormalProof4FHE.HasteBoots ConstructedGoldPbsExternalPacketCodec in
/-- Locate both batch openings of the selected header NTT child using
the typed proof bytes confirmed by the native whole-file comparison. -/
theorem header_ntt_opening_prefix_reads
    (proof : Proof) (slot : Fin proof.1.payload.ntt.val.length)
    (input : Slice Std.U8) (chunks : List (Slice Std.U8)) (stop : Std.Usize)
    (serialized : chunks.flatMap (fun c => c.val.map wireByte) = proofCodec.encode proof)
    (writes : matchChunks input 0#usize chunks = ok (some stop))
    (complete : statement.matched_file input stop = ok true) :
    let child := proof.1.payload.ntt.val.get slot
    let tables := NativeLookupRequestWire.tableCodec.encode child.coefficients ++
      NativeLookupRequestWire.tableCodec.encode child.evaluations
    let offset := (headerNttChildPrefix proof.1 slot).length + tables.length
    let nextOffset := offset + (NativeGoldBatchOpening.codec.encode child.coefficientOpening).length
    let wire := input.val.map wireByte
    NativeGoldBatchOpening.codec.read (wire.drop offset) =
      some (child.coefficientOpening, wire.drop nextOffset) ∧
    NativeGoldBatchOpening.codec.read (wire.drop nextOffset) =
      some (child.evaluationOpening,
        wire.drop (nextOffset + (NativeGoldBatchOpening.codec.encode child.evaluationOpening).length)) := by
  intro child tables offset nextOffset wire
  have inputAt : wire = proofCodec.encode proof :=
    (serialized_file input chunks stop writes complete).symm.trans serialized
  let suffix := (proof.1.payload.ntt.val.drop (slot.val + 1)).flatMap NativeGoldNttRelationWire.proofCodec.encode ++
    (NativePrefixCodec.vector radixCodec).encode proof.1.payload.decomposition ++
    NativeGoldAccumulatorWire.proofCodec.encode proof.2.1 ++
    monomialCodec.encode proof.2.2.1 ++ switchingCodec.encode proof.2.2.2
  have childFrame : NativeGoldNttRelationWire.proofCodec.encode child =
      tables ++ (NativeGoldBatchOpening.codec.encode child.coefficientOpening ++
        NativeGoldBatchOpening.codec.encode child.evaluationOpening) := by
    simp only [tables, List.append_assoc]
    rfl
  have frame : wire = (headerNttChildPrefix proof.1 slot ++ tables) ++
      (NativeGoldBatchOpening.codec.encode child.coefficientOpening ++
        (NativeGoldBatchOpening.codec.encode child.evaluationOpening ++ suffix)) := by
    have framed := header_ntt_child_wire_frame proof slot
    change proofCodec.encode proof = headerNttChildPrefix proof.1 slot ++
      NativeGoldNttRelationWire.proofCodec.encode child ++ suffix at framed
    rw [inputAt, framed, childFrame]
    simp only [List.append_assoc]
  have afterTables : wire.drop offset =
      NativeGoldBatchOpening.codec.encode child.coefficientOpening ++
        (NativeGoldBatchOpening.codec.encode child.evaluationOpening ++ suffix) := by
    change wire.drop ((headerNttChildPrefix proof.1 slot).length + tables.length) = _
    rw [← List.length_append, frame, List.drop_append_length]
  have afterCoefficient : wire.drop nextOffset =
      NativeGoldBatchOpening.codec.encode child.evaluationOpening ++ suffix := by
    change wire.drop (offset + (NativeGoldBatchOpening.codec.encode child.coefficientOpening).length) = _
    rw [← List.drop_drop, afterTables, List.drop_append_length]
  have afterEvaluation : wire.drop
      (nextOffset + (NativeGoldBatchOpening.codec.encode child.evaluationOpening).length) = suffix := by
    rw [← List.drop_drop, afterCoefficient, List.drop_append_length]
  rw [afterTables, afterCoefficient, afterEvaluation,
    NativeGoldBatchOpening.codec.read_encode, NativeGoldBatchOpening.codec.read_encode]
  exact ⟨rfl, rfl⟩

open FormalProof4FHE.HasteBoots in
/-- Compare the live native arrays' opening encoding with a prefix of the
proof bytes at the selected cursor. The writer need not stop at that cursor. -/
def checkBatchOpeningArrayPrefix (target : System.Platform.numBits = 64)
    (test : Slice Std.U64) (evaluations : Slice (Slice Std.U64))
    (columns : Slice (Slice Std.U64 × Slice NativeRootMessage.Digest))
    (wire : InputIndexedOracle.Input) : Bool :=
  let bytes := (NativeGoldBatchOpening.openingChunks
    (batchOpeningOfNativeArrays target test evaluations columns)).flatten
  decide (wire.take bytes.length = bytes)

open FormalProof4FHE.HasteBoots in
theorem checkBatchOpeningArrayPrefix_sound (target : System.Platform.numBits = 64)
    (test : Slice Std.U64) (evaluations : Slice (Slice Std.U64))
    (columns : Slice (Slice Std.U64 × Slice NativeRootMessage.Digest))
    (wire rest : InputIndexedOracle.Input) (opening : NativeGoldBatchOpening.Opening)
    (checked : checkBatchOpeningArrayPrefix target test evaluations columns wire = true)
    (decoded : NativeGoldBatchOpening.codec.read wire = some (opening, rest)) :
    batchOpeningOfNativeArrays target test evaluations columns = opening := by
  let native := batchOpeningOfNativeArrays target test evaluations columns
  let bytes := (NativeGoldBatchOpening.openingChunks native).flatten
  have prefixAt : wire.take bytes.length = bytes := of_decide_eq_true checked
  have frame := List.take_append_drop bytes.length wire
  rw [prefixAt, show bytes = NativeGoldBatchOpening.codec.encode native from
    NativeGoldBatchOpening.opening_serialized_chunks native] at frame
  rw [← frame, NativeGoldBatchOpening.codec.read_encode] at decoded
  exact (Prod.mk.inj (Option.some.inj decoded)).1

open FormalProof4FHE.HasteBoots ConstructedGoldPbsExternalPacketCodec in
/-- Check the live coefficient and evaluation operands at the offsets
fixed by the matched classical proof, without grouping writer chunks. -/
theorem header_ntt_live_openings_of_prefix_checks
    (target : System.Platform.numBits = 64)
    (proof : Proof) (slot : Fin proof.1.payload.ntt.val.length)
    (input : Slice Std.U8) (chunks : List (Slice Std.U8)) (stop : Std.Usize)
    (serialized : chunks.flatMap (fun c => c.val.map wireByte) = proofCodec.encode proof)
    (writes : matchChunks input 0#usize chunks = ok (some stop))
    (complete : statement.matched_file input stop = ok true)
    (testCo testEv : Slice Std.U64) (evalCo evalEv : Slice (Slice Std.U64))
    (columnsCo columnsEv : Slice (Slice Std.U64 × Slice NativeRootMessage.Digest)) :
    let child := proof.1.payload.ntt.val.get slot
    let tables := NativeLookupRequestWire.tableCodec.encode child.coefficients ++
      NativeLookupRequestWire.tableCodec.encode child.evaluations
    let offset := (headerNttChildPrefix proof.1 slot).length + tables.length
    let next := offset + (NativeGoldBatchOpening.codec.encode child.coefficientOpening).length
    let wire := input.val.map wireByte
    checkBatchOpeningArrayPrefix target testCo evalCo columnsCo (wire.drop offset) = true →
    checkBatchOpeningArrayPrefix target testEv evalEv columnsEv (wire.drop next) = true →
    batchOpeningOfNativeArrays target testCo evalCo columnsCo = child.coefficientOpening ∧
      batchOpeningOfNativeArrays target testEv evalEv columnsEv = child.evaluationOpening := by
  intro child tables offset next wire co ev
  have reads := header_ntt_opening_prefix_reads proof slot input chunks stop serialized writes complete
  exact ⟨checkBatchOpeningArrayPrefix_sound target testCo evalCo columnsCo _ _ _ co reads.1,
    checkBatchOpeningArrayPrefix_sound target testEv evalEv columnsEv _ _ _ ev reads.2⟩

open FormalProof4FHE.HasteBoots in
/-- The extracted streaming comparison implements the opening prefix
check for any grouping of the native serializer's writes. -/
theorem batch_opening_prefix_streaming_iff (target : System.Platform.numBits = 64)
    (test : Slice Std.U64) (evaluations : Slice (Slice Std.U64))
    (columns : Slice (Slice Std.U64 × Slice NativeRootMessage.Digest))
    (input : Slice Std.U8) (start : Std.Usize) (chunks : List (Slice Std.U8))
    (bound : start.val ≤ input.val.length)
    (serialized : chunks.flatMap (fun c => c.val.map wireByte) =
      (NativeGoldBatchOpening.openingChunks (batchOpeningOfNativeArrays target test evaluations columns)).flatten) :
    (∃ next, matchChunks input start chunks = ok (some next)) ↔
      checkBatchOpeningArrayPrefix target test evaluations columns ((input.val.drop start.val).map wireByte) =
        true := by
  let bytes := chunks.flatMap (fun c => c.val.map wireByte)
  let wire := (input.val.drop start.val).map wireByte
  have check : checkBatchOpeningArrayPrefix target test evaluations columns wire = true ↔
      wire.take bytes.length = bytes := by
    unfold checkBatchOpeningArrayPrefix
    rw [← serialized, decide_eq_true_eq]
  constructor
  · rintro ⟨next, matched⟩
    have frame := chunksFrame input start next chunks matched
    change wire = bytes ++ (input.val.drop next.val).map wireByte at frame
    apply check.mpr
    rw [frame, List.take_append_length]
  · intro checked
    have frame := List.take_append_drop bytes.length wire
    rw [check.mp checked] at frame
    obtain ⟨next, matched, _, _⟩ := matchChunks_complete input start chunks
      (wire.drop bytes.length) bound frame.symm
    exact ⟨next, matched⟩

open FormalProof4FHE.HasteBoots ConstructedGoldPbsExternalPacketCodec in
/-- Successful streaming comparisons of the two live opening encodings
recover the decoded openings of the selected classical NTT child. -/
theorem header_ntt_live_openings_of_streaming_checks
    (target : System.Platform.numBits = 64)
    (proof : Proof) (slot : Fin proof.1.payload.ntt.val.length)
    (input : Slice Std.U8) (whole : List (Slice Std.U8)) (stop : Std.Usize)
    (serialized : whole.flatMap (fun c => c.val.map wireByte) = proofCodec.encode proof)
    (writes : matchChunks input 0#usize whole = ok (some stop))
    (complete : statement.matched_file input stop = ok true)
    (testCo testEv : Slice Std.U64) (evalCo evalEv : Slice (Slice Std.U64))
    (columnsCo columnsEv : Slice (Slice Std.U64 × Slice NativeRootMessage.Digest))
    (beforeCo afterCo beforeEv afterEv : Std.Usize)
    (chunksCo chunksEv : List (Slice Std.U8))
    (serializedCo : chunksCo.flatMap (fun c => c.val.map wireByte) =
      (NativeGoldBatchOpening.openingChunks (batchOpeningOfNativeArrays target testCo evalCo columnsCo)).flatten)
    (serializedEv : chunksEv.flatMap (fun c => c.val.map wireByte) =
      (NativeGoldBatchOpening.openingChunks (batchOpeningOfNativeArrays target testEv evalEv columnsEv)).flatten)
    (matchedCo : matchChunks input beforeCo chunksCo = ok (some afterCo))
    (matchedEv : matchChunks input beforeEv chunksEv = ok (some afterEv))
    (boundCo : beforeCo.val ≤ input.val.length) (boundEv : beforeEv.val ≤ input.val.length) :
    let child := proof.1.payload.ntt.val.get slot
    let tables := NativeLookupRequestWire.tableCodec.encode child.coefficients ++
      NativeLookupRequestWire.tableCodec.encode child.evaluations
    let offset := (headerNttChildPrefix proof.1 slot).length + tables.length
    beforeCo.val = offset →
    beforeEv.val = offset + (NativeGoldBatchOpening.codec.encode child.coefficientOpening).length →
    batchOpeningOfNativeArrays target testCo evalCo columnsCo = child.coefficientOpening ∧
      batchOpeningOfNativeArrays target testEv evalEv columnsEv = child.evaluationOpening := by
  intro child tables offset coAt evAt
  have co := (batch_opening_prefix_streaming_iff target testCo evalCo columnsCo input beforeCo chunksCo
    boundCo serializedCo).mp ⟨afterCo, matchedCo⟩
  have ev := (batch_opening_prefix_streaming_iff target testEv evalEv columnsEv input beforeEv chunksEv
    boundEv serializedEv).mp ⟨afterEv, matchedEv⟩
  rw [coAt, List.map_drop] at co
  rw [evAt, List.map_drop] at ev
  exact header_ntt_live_openings_of_prefix_checks target proof slot input whole stop serialized writes
    complete testCo testEv evalCo evalEv columnsCo columnsEv co ev

open FormalProof4FHE.HasteBoots in
/-- The NTT child's two folded tables and two opening ranges occur in
the order of the typed NTT decoder. One successful whole-file match
identifies both sets of native opening arrays and the following suffix. -/
theorem ntt_opening_arrays_of_file_writes
    (target : System.Platform.numBits = 64)
    (input : Slice Std.U8) (stop : Std.Usize)
    (before coefficientTable evaluationTable coefficientBatch evaluationBatch after : List (Slice Std.U8))
    (testCo testEv : Slice Std.U64) (evalCo evalEv : Slice (Slice Std.U64))
    (columnsCo columnsEv : Slice (Slice Std.U64 × Slice NativeRootMessage.Digest))
    (proof : NativeGoldNttRelationWire.Proof) (rest : InputIndexedOracle.Input) :
    let bytes := fun writes : List (Slice Std.U8) => writes.flatMap (fun chunk => chunk.val.map wireByte)
    let coefficient := batchOpeningOfNativeArrays target testCo evalCo columnsCo
    let evaluation := batchOpeningOfNativeArrays target testEv evalEv columnsEv
    let child := coefficientTable ++ (evaluationTable ++ (coefficientBatch ++ evaluationBatch))
    bytes coefficientTable = NativeLookupRequestWire.tableCodec.encode proof.coefficients →
    bytes evaluationTable = NativeLookupRequestWire.tableCodec.encode proof.evaluations →
    bytes coefficientBatch = (NativeGoldBatchOpening.openingChunks coefficient).flatten →
    bytes evaluationBatch = (NativeGoldBatchOpening.openingChunks evaluation).flatten →
    matchChunks input 0#usize (before ++ (child ++ after)) = ok (some stop) →
    NativeGoldNttRelationWire.proofCodec.read ((input.val.drop (bytes before).length).map wireByte) =
      some (proof, rest) →
    coefficient = proof.coefficientOpening ∧ evaluation = proof.evaluationOpening ∧
      (input.val.drop ((bytes before).length + (bytes child).length)).map wireByte = rest := by
  intro bytes coefficient evaluation child coTable evTable coBatch evBatch matched decoded
  obtain ⟨start, _, remaining, startAt⟩ :=
    matchChunks_success_split input 0#usize stop before (child ++ after) matched
  have startByte : start.val = (bytes before).length := by
    simpa only [bytes, show (0#usize : Std.Usize).val = 0 from rfl, Nat.zero_add] using startAt
  obtain ⟨next, childRun, _, nextAt⟩ := matchChunks_success_split input start stop child after remaining
  let native : NativeGoldNttRelationWire.Proof := ⟨proof.coefficients, proof.evaluations, coefficient, evaluation⟩
  have serialized : bytes child = NativeGoldNttRelationWire.proofCodec.encode native := by
    rw [← NativeGoldNttRelationWire.proof_serialized_chunks]
    change bytes (coefficientTable ++ (evaluationTable ++ (coefficientBatch ++ evaluationBatch))) = _
    simp only [bytes, List.flatMap_append] at coTable evTable coBatch evBatch ⊢
    rw [coTable, evTable, coBatch, evBatch]
    simp only [NativeGoldNttRelationWire.proofChunks, native, List.flatten_append,
      NativeLookupRequestWire.table_word_chunks_encode, List.append_assoc]
  have frame := chunksFrame input start next child childRun
  change (input.val.drop start.val).map wireByte =
    bytes child ++ (input.val.drop next.val).map wireByte at frame
  rw [← startByte, frame, serialized, NativeGoldNttRelationWire.proofCodec.read_encode] at decoded
  obtain ⟨same, tail⟩ := Prod.mk.inj (Option.some.inj decoded)
  exact ⟨congrArg NativeGoldNttRelationWire.Proof.coefficientOpening same,
    congrArg NativeGoldNttRelationWire.Proof.evaluationOpening same,
    by simpa only [nextAt, startByte, bytes] using tail⟩

open FormalProof4FHE.HasteBoots in
/-- Read the two native producer arrays at the prepared job's absolute
position. The column arrays retain the decoder's values and path words. -/
def preparedBatchColumnReadOfWorklist
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (indices : alloc.vec.Vec Std.Usize)
    (columns : Slice (Slice Std.U64 × Slice NativeRootMessage.Digest))
    (indicesAt : indices.val.map UScalar.val = work.jobs.map NativeGoldColumnWorker.Job.index)
    (columnsAt : columns.val.map (fun col => (col.1.val.map wireWord, col.2.val)) =
      ctx.opening.columns.val.map (fun col => (col.values.val, col.path.val)))
    (slot : Fin work.jobs.length) : PreparedBatchColumnRead work slot := by
  have length : indices.val.length = work.jobs.length := by
    simpa only [List.length_map] using congrArg List.length indicesAt
  have indexBound : slot.val < indices.val.length := length.symm ▸ slot.isLt
  have indexRead : indices.val[slot.val].val = (work.jobs.get slot).index := by
    change indices.val[slot.val].val = work.jobs[slot.val].index
    have read := congrArg (fun words : List Nat => words[slot.val]?) indicesAt
    simpa only [List.getElem?_map, List.getElem?_eq_getElem indexBound,
      List.getElem?_eq_getElem slot.isLt, Option.map_some, Option.some.injEq] using read
  have colAt := (prepared_batch_zip_slot ctx world work prepared slot).2
  have decoded : (columns.val.map (fun col => (col.1.val.map wireWord, col.2.val)))[slot.val]? =
      some ((work.jobs.get slot).column.values.val, (work.jobs.get slot).column.path.val) := by
    rw [columnsAt, List.getElem?_map, colAt]
    rfl
  have columnBound : slot.val < columns.val.length := by
    simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp decoded).1
  rw [List.getElem?_map, List.getElem?_eq_getElem columnBound, Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at decoded
  exact ⟨columns.val[slot.val].1, indices.val[slot.val], columns.val[slot.val].2,
    decoded.1, indexRead, decoded.2⟩

open FormalProof4FHE.HasteBoots in
/-- A checked SHAKE worklist and the decoded columns supply every
per-slot read needed by the extracted SHA-512 callbacks. -/
def preparedBatchColumnReadsOfCapturedReply
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (key reply : InputIndexedOracle.Input) (indices : alloc.vec.Vec Std.Usize)
    (observed : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2.getLast? =
      some (.output key 0 reply))
    (decoded : NativeIndexRequest.distinct (NativeIndexRequest.ordered ctx.parameters.code.blocks.val
      ctx.parameters.queries.val reply) = indices.val.map UScalar.val)
    (columns : Slice (Slice Std.U64 × Slice NativeRootMessage.Digest))
    (columnsAt : columns.val.map (fun col => (col.1.val.map wireWord, col.2.val)) =
      ctx.opening.columns.val.map (fun col => (col.values.val, col.path.val))) :
    ∀ slot : Fin work.jobs.length, PreparedBatchColumnRead work slot :=
  preparedBatchColumnReadOfWorklist ctx world work prepared indices columns
    (prepared_batch_worklist_of_captured_reply ctx world work prepared key reply
      (indices.val.map UScalar.val) observed decoded).symm columnsAt

open FormalProof4FHE.HasteBoots in
/-- The live opening and captured sampler reply determine every worker's
column, index, and authenticated path. -/
def preparedBatchColumnReadsOfLiveOpening
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (openingAt : ctx.opening = wireBatchOpeningModel target opening)
    (key reply : InputIndexedOracle.Input) (indices : alloc.vec.Vec Std.Usize)
    (observed : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2.getLast? =
      some (.output key 0 reply))
    (decoded : NativeIndexRequest.distinct (NativeIndexRequest.ordered ctx.parameters.code.blocks.val
      ctx.parameters.queries.val reply) = indices.val.map UScalar.val) :
    ∀ slot : Fin work.jobs.length, PreparedBatchColumnRead work slot :=
  preparedBatchColumnReadsOfCapturedReply ctx world work prepared key reply indices observed decoded
    (wireBatchColumnView opening) (by rw [openingAt]; exact wireBatchColumnView_at target opening)

open FormalProof4FHE.HasteBoots in
/-- The ordered drive reads the test and evaluation rows directly from the
live opening, and returns the exact encoded buffers used by preparation. -/
theorem prepared_batch_response_drive_of_live_opening
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (openingAt : ctx.opening = wireBatchOpeningModel target opening)
    (domain : CalibratedNttSize) (eight : Bool) (n block stride : Std.Usize)
    (copy : core.marker.Copy Std.U64) (scratch : Slice Std.U64)
    (size : n.val = 2 ^ domain.log) (fits : ctx.parameters.width.val ≤ Usize.max)
    (initial : scratch.val = List.replicate (2 ^ domain.log) (0#u64))
    (capacity : ctx.parameters.width.val * stride.val ≤ Usize.max)
    (testTree : EncoderRowTree ctx.parameters.width.val)
    (trees : List (EncoderRowTree ctx.parameters.width.val))
    (treesAt : trees.length = (wireBatchEvaluationView opening).val.length)
    (collect : EncoderRowTree (((wireBatchEvaluationView opening).val.zip trees).length)) :
    let code := NativeGoldBlockCode.encoding ctx.parameters.code work.planRoot
    NativeGoldRowEncoding.check code = true →
    code.logSize = domain.log →
    code.planRoot = domain.root →
    block.val = code.blockWidth →
    stride.val = 2 ^ code.logSize * code.blockWidth →
    ∃ testOut valuesOut,
      batchResponseDrive ctx.parameters.width.val code.messageLength domain eight
        n block stride copy scratch capacity (alloc.vec.Vec.deref opening.test, testTree)
        ((wireBatchEvaluationView opening).val.zip trees) collect = ok (testOut, valuesOut) ∧
      testOut.val.map wireWord = work.test ∧
      valuesOut.map (fun row => row.val.map wireWord) = work.evaluations := by
  have testAt : (alloc.vec.Vec.deref opening.test).val.map wireWord = ctx.opening.test.val :=
    congrArg (fun (value : NativeGoldBatchOpening.Opening) => value.test.val) openingAt.symm
  have evaluationsAt :
      ((wireBatchEvaluationView opening).val.zip trees).map (fun job => job.1.val.map wireWord) =
        ctx.opening.evaluations.val.map (fun row => row.val) := by
    change ((wireBatchEvaluationView opening).val.zip trees).map
      ((fun row : Slice Std.U64 => row.val.map wireWord) ∘ Prod.fst) = _
    rw [← List.map_map, List.map_fst_zip treesAt.ge, openingAt]
    simp only [wireBatchEvaluationView, wireBatchOpeningModel, wireOpeningModel, goldWireTable, List.map_map]; rfl
  exact prepared_batch_response_drive_exact ctx world work prepared domain eight n block stride copy scratch
    size fits initial capacity _ _ collect testAt evaluationsAt

open FormalProof4FHE.HasteBoots in
/-- A folder-local callback in the native zip reads the exact column,
index, and path retained in the prepared operands. -/
theorem prepared_batch_column_read_zip_segment
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (indices : alloc.vec.Vec Std.Usize)
    (columns : Slice (Slice Std.U64 × Slice NativeRootMessage.Digest))
    (indicesAt : indices.val.map UScalar.val = work.jobs.map NativeGoldColumnWorker.Job.index)
    (columnsAt : columns.val.map (fun col => (col.1.val.map wireWord, col.2.val)) =
      ctx.opening.columns.val.map (fun col => (col.values.val, col.path.val)))
    (offset count localSlot : Nat) (inside : localSlot < count)
    (slot : Fin work.jobs.length) (slotAt : slot.val = offset + localSlot) :
    let read := preparedBatchColumnReadOfWorklist ctx world work prepared indices columns
      indicesAt columnsAt slot
    (((columns.val.drop offset).take count).zip ((indices.val.drop offset).take count))[localSlot]? =
      some ((read.values, read.path), read.index) := by
  intro read
  rw [rayon_zip_segment_slot _ _ offset count localSlot inside, ← slotAt]
  apply List.getElem?_zip_eq_some.mpr
  have indexLength : indices.val.length = work.jobs.length := by
    simpa only [List.length_map] using congrArg List.length indicesAt
  have columnLength : columns.val.length = ctx.opening.columns.val.length := by
    simpa only [List.length_map] using congrArg List.length columnsAt
  have colAt := (prepared_batch_zip_slot ctx world work prepared slot).2
  have columnBound : slot.val < columns.val.length :=
    columnLength.symm ▸ (List.getElem?_eq_some_iff.mp colAt).1
  have indexBound : slot.val < indices.val.length := indexLength.symm ▸ slot.isLt
  constructor
  · rw [List.getElem?_eq_getElem columnBound]
    rfl
  · rw [List.getElem?_eq_getElem indexBound]
    rfl

open FormalProof4FHE.HasteBoots in
/-- Consume the challenge in order without repeatedly dropping an increasing
prefix of the original reply. -/
def decodeCapturedIndexDraws (domain : Nat) : Nat → InputIndexedOracle.Input → List Nat
  | 0, _ => []
  | count + 1, bytes =>
    NativeIndexRequest.word domain (bytes.take 8) :: decodeCapturedIndexDraws domain count (bytes.drop 8)

open FormalProof4FHE.HasteBoots in
theorem decode_captured_index_draws_exact (domain count : Nat) (bytes : InputIndexedOracle.Input) :
    NativeIndexRequest.ordered domain count bytes = decodeCapturedIndexDraws domain count bytes := by
  induction count generalizing bytes with
  | zero => rfl
  | succ count ih =>
    rw [decodeCapturedIndexDraws, ← ih]
    simp only [NativeIndexRequest.ordered, List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def, Nat.mul_zero, List.drop_zero, List.drop_drop]
    congr 1
    apply List.map_congr_left
    intro index _
    rw [Nat.mul_succ, Nat.add_comm]

open FormalProof4FHE.HasteBoots in
/-- An ascending worklist is certified by exact membership in the original
draws, without re-running an insertion sort inside the kernel. -/
theorem captured_batch_worklist_exact (draws indices : List Nat)
    (ascending : indices.IsChain (· < ·))
    (covers : draws.all indices.contains = true)
    (supported : indices.all draws.contains = true) :
    NativeIndexRequest.distinct draws = indices := by
  have strict := List.isChain_iff_pairwise.mp ascending
  have unique : indices.Nodup := strict.imp Nat.ne_of_lt
  have perm := (List.perm_ext_iff_of_nodup (NativeIndexRequest.distinct_nodup draws) unique).mpr
    (fun index => by
      rw [NativeIndexRequest.mem_distinct]
      exact ⟨fun drawn => List.contains_iff_mem.mp (List.all_eq_true.mp covers index drawn),
        fun selected => List.contains_iff_mem.mp (List.all_eq_true.mp supported index selected)⟩)
  exact List.Perm.eq_of_pairwise' (NativeIndexRequest.distinct_sorted draws) (strict.imp Nat.le_of_lt) perm

/-- Check a native worklist independently of the implementation that
sorted and deduplicated the sampled draws. -/
def checkNativeBatchWorklist (draws indices : List Nat) : Bool :=
  decide (indices.IsChain (· < ·)) && draws.all indices.contains && indices.all draws.contains

open FormalProof4FHE.HasteBoots in
theorem checkNativeBatchWorklist_exact (draws indices : List Nat) :
    checkNativeBatchWorklist draws indices = true ↔ NativeIndexRequest.distinct draws = indices := by
  constructor
  · intro checked
    rw [checkNativeBatchWorklist, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at checked
    exact captured_batch_worklist_exact _ _ checked.1.1 checked.1.2 checked.2
  · rintro rfl
    have strict {values : List Nat} (sorted : values.Pairwise (· ≤ ·)) (unique : values.Nodup) :
        values.Pairwise (· < ·) := by
      induction values with
      | nil => exact .nil
      | cons head tail ih =>
        rw [List.pairwise_cons] at sorted ⊢
        rw [List.nodup_cons] at unique
        exact ⟨fun word member => Nat.lt_of_le_of_ne (sorted.1 word member)
          (fun eq => unique.1 (eq ▸ member)), ih sorted.2 unique.2⟩
    simp only [checkNativeBatchWorklist, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.contains_iff_mem, NativeIndexRequest.mem_distinct]
    exact ⟨⟨List.isChain_iff_pairwise.mpr (strict (NativeIndexRequest.distinct_sorted draws)
      (NativeIndexRequest.distinct_nodup draws)), fun _ member => member⟩, fun _ member => member⟩

open FormalProof4FHE.HasteBoots in
/-- The checked worklist supplies the native distinct-count decision from
the response-bound draw, regardless of the sort implementation. -/
theorem batch_count_guard_of_checked_worklist (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (next : NativeTranscript.Transcript)
    (reply : InputIndexedOracle.Input) (nativeDraws : List Nat) (indices : alloc.vec.Vec Std.Usize)
    (columns : Std.Usize) (columnsAt : columns.val = ctx.opening.columns.val.length)
    (valid : NativeIndexRequest.check ctx.parameters.code.blocks ctx.parameters.queries = true)
    (replyAt : InputIndexedOracle.bytes world (NativeTranscript.requestInput
      (NativeIndexRequest.prepare (NativeGoldBatchOpening.bindResponses next ctx.opening) ctx.parameters.code.blocks)
      NativeGoldBatchColumns.label (ctx.parameters.queries.val * 8)) 0 (ctx.parameters.queries.val * 8) = reply)
    (drawsAt : nativeDraws = NativeIndexRequest.ordered ctx.parameters.code.blocks.val
      ctx.parameters.queries.val reply)
    (checked : checkNativeBatchWorklist nativeDraws (indices.val.map UScalar.val) = true) :
    ∃ sample,
      (OracleProgram.run (NativeIndexRequest.request (NativeGoldBatchOpening.bindResponses next ctx.opening)
        NativeGoldBatchColumns.label ctx.parameters.code.blocks ctx.parameters.queries) world).run.1 = some sample ∧
      sample.indices = indices.val.map UScalar.val ∧
      statement.batch_column_count_mismatch indices.len columns =
        ok (decide (sample.indices.length ≠ ctx.opening.columns.val.length)) := by
  have executed := NativeIndexRequest.run_request (NativeGoldBatchOpening.bindResponses next ctx.opening)
    NativeGoldBatchColumns.label ctx.parameters.code.blocks ctx.parameters.queries world valid
  have indicesAt := (checkNativeBatchWorklist_exact _ _).mp checked
  rw [drawsAt] at indicesAt
  rw [executed, replyAt]
  refine ⟨_, rfl, indicesAt, ?_⟩
  rw [batch_column_count_mismatch_exact, columnsAt, alloc.vec.Vec.len_val, indicesAt, List.length_map]

open FormalProof4FHE.HasteBoots in
theorem checked_batch_worker_observations (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (authenticated : NativeGoldBatchPcsProgram.checkAuthenticationCapture world work events = true)
    (slot : Fin work.jobs.length) :
    let execution := (OracleProgram.run (NativeHashOracleBridge.compile
      (NativeGoldBatchPcsProgram.workers work slot)) world).run
    execution = (execution.1,
      (events.filterMap (fun event => if event.1 = slot then some event.2 else none)) ++
        NativeGoldBatchPcsProgram.remainingAuthentication world work events slot) := by
  exact Prod.ext rfl ((prepared_batch_worker_authentication_log work slot world).trans
    ((NativeGoldColumnAuthentication.verify_observations world _ _ _ _).trans
      (NativeGoldBatchPcsProgram.checkAuthenticationCapture_sound world work events authenticated slot)))

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- The checked batch hash capture produces the exact completed state consumed by
the relation-opening receipt chain, including the updated opening schedule. -/
theorem checked_batch_authentication_opening_state
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (authenticated : NativeGoldBatchPcsProgram.checkAuthenticationCapture world work events = true)
    (extra : Nat) (memory : RecordedOpeningSchedules)
    (pending : memory (recordedBatchOpeningScheduleKey work) = events.map (fun event => event.1.val)) :
    ∃ final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length,
      let pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest
          RecordedOpeningSchedules work.jobs.length :=
        ⟨final, Function.update memory (recordedBatchOpeningScheduleKey work) []⟩
      RecordedBatchHashTrace world (NativeGoldBatchPcsProgram.workers work)
        (events.map Prod.fst) (events.map Prod.snd) final ∧
      (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx recordedBatchOpeningScheduler
        (extra + events.length) memory) world).run =
        (.completed work ⟨pool, NativeGoldBatchPcsProgram.status ctx work pool⟩,
          (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2 ++
            events.map Prod.snd) := by
  let value := fun slot =>
    (OracleProgram.run (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot)) world).run.1
  obtain ⟨final, trace, _⟩ := recorded_interleaved_hash_prefixes world
    (NativeGoldBatchPcsProgram.workers work) events value
    (NativeGoldBatchPcsProgram.remainingAuthentication world work events)
    (checked_batch_worker_observations world work events authenticated)
  have queued : memory (recordedBatchOpeningScheduleKey work) = (events.map Prod.fst).map Fin.val := by
    simpa only [List.map_map, Function.comp_def] using pending
  refine ⟨final, trace, ?_⟩
  simpa only [List.length_map] using recorded_batch_opening_program_exact ctx world work prepared trace extra memory queued

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- The recorded batch advances the NTT receipt chain precisely when the
completed opening accepts with the prepared transcript. -/
theorem checked_batch_authentication_advance
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (authenticated : NativeGoldBatchPcsProgram.checkAuthenticationCapture world work events = true)
    (extra : Nat) (before : NativeGoldNttRelationOpenings.Progress RecordedOpeningSchedules)
    (call : NativeGoldNttRelationOpenings.Call)
    (pending : before.memory (recordedBatchOpeningScheduleKey work) = events.map (fun event => event.1.val)) :
    let outcome := (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx recordedBatchOpeningScheduler
      (extra + events.length) before.memory) world).run.1
    (NativeGoldNttRelationOpenings.advance before call outcome).isSome = true ↔
      match outcome with
      | .completed _ completion => completion.status = .accepted work.sample.transcript
      | .prior _ => False := by
  dsimp only
  obtain ⟨final, _, executed⟩ := checked_batch_authentication_opening_state ctx world work prepared
    events authenticated extra before.memory pending
  rw [executed]
  let pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest
      RecordedOpeningSchedules work.jobs.length :=
    ⟨final, Function.update before.memory (recordedBatchOpeningScheduleKey work) []⟩
  change (NativeGoldNttRelationOpenings.advance before call (.completed work
    ⟨pool, NativeGoldBatchPcsProgram.status ctx work pool⟩)).isSome = true ↔
      NativeGoldBatchPcsProgram.status ctx work pool = .accepted work.sample.transcript
  cases status : NativeGoldBatchPcsProgram.status ctx work pool with
  | accepted parent =>
    have fixed := ((NativeGoldBatchPcsProgram.status_accepted ctx work pool parent).mp status).2.2
    simp [NativeGoldNttRelationOpenings.advance, fixed]
  | columns | suspended | claim _ =>
    simp [NativeGoldNttRelationOpenings.advance]

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- Insert a checked native batch hash capture into the NTT opening receipt trace. -/
theorem checked_batch_authentication_ntt_opening_step
    (tables : NativeGoldBlockCode.Tables) (query : NativePrefixCodec.Vector NativeGoldPcsWire.Query)
    (fieldFuel workerFuel index : Nat) (world : InputIndexedOracle.World)
    (item : NativeGoldNttRelationOpenings.Item) (rest : List NativeGoldNttRelationOpenings.Item)
    (before : NativeGoldNttRelationOpenings.Progress RecordedOpeningSchedules)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (authenticated : NativeGoldBatchPcsProgram.checkAuthenticationCapture world work events = true)
    (enough : events.length ≤ workerFuel)
    (pending : before.memory (recordedBatchOpeningScheduleKey work) = events.map (fun event => event.1.val)) :
    let call : NativeGoldNttRelationOpenings.Call := ⟨index, item.1.1, query, item.1.2, item.2⟩
    let opening := call.context tables fieldFuel before.parent
    (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram opening) world).run.1 = .prepared work →
    ∃ final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length,
      let pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest
          RecordedOpeningSchedules work.jobs.length :=
        ⟨final, Function.update before.memory (recordedBatchOpeningScheduleKey work) []⟩
      let outcome : NativeGoldBatchPcsProgram.Outcome RecordedOpeningSchedules :=
        .completed work ⟨pool, NativeGoldBatchPcsProgram.status opening work pool⟩
      let observations := (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram opening) world).run.2 ++
        events.map Prod.snd
      match NativeGoldNttRelationOpenings.advance before call outcome with
      | none => NativeGoldNttRelationOpenings.Trace tables query fieldFuel recordedBatchOpeningScheduler workerFuel world
          index (item :: rest) before (.stopped before call outcome) observations
      | some after => ∀ result later,
          NativeGoldNttRelationOpenings.Trace tables query fieldFuel recordedBatchOpeningScheduler workerFuel world
            (index + 1) rest after result later →
          NativeGoldNttRelationOpenings.Trace tables query fieldFuel recordedBatchOpeningScheduler workerFuel world
            index (item :: rest) before result (observations ++ later) := by
  dsimp only
  intro prepared
  obtain ⟨final, trace, _⟩ := checked_batch_authentication_opening_state _ world work prepared
    events authenticated (workerFuel - events.length) before.memory pending
  have enoughSlots : (events.map Prod.fst).length ≤ workerFuel := by
    simpa only [List.length_map] using enough
  have queued : before.memory (recordedBatchOpeningScheduleKey work) = (events.map Prod.fst).map Fin.val := by
    simpa only [List.map_map, Function.comp_def] using pending
  exact ⟨final, recorded_ntt_batch_opening_step tables query fieldFuel workerFuel index world
    item rest before work trace enoughSlots queued prepared⟩

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- Execute the NTT opening loop from a checked capture. A successful opening
supplies the updated parent, memory, and receipt to the remaining openings. -/
theorem checked_batch_authentication_ntt_loop
    (tables : NativeGoldBlockCode.Tables) (query : NativePrefixCodec.Vector NativeGoldPcsWire.Query)
    (fieldFuel workerFuel index : Nat) (world : InputIndexedOracle.World)
    (item : NativeGoldNttRelationOpenings.Item) (rest : List NativeGoldNttRelationOpenings.Item)
    (before : NativeGoldNttRelationOpenings.Progress RecordedOpeningSchedules)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (authenticated : NativeGoldBatchPcsProgram.checkAuthenticationCapture world work events = true)
    (enough : events.length ≤ workerFuel)
    (pending : before.memory (recordedBatchOpeningScheduleKey work) = events.map (fun event => event.1.val)) :
    let call : NativeGoldNttRelationOpenings.Call := ⟨index, item.1.1, query, item.1.2, item.2⟩
    let opening := call.context tables fieldFuel before.parent
    (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram opening) world).run.1 = .prepared work →
    ∃ final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length,
      let pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest
          RecordedOpeningSchedules work.jobs.length :=
        ⟨final, Function.update before.memory (recordedBatchOpeningScheduleKey work) []⟩
      let outcome : NativeGoldBatchPcsProgram.Outcome RecordedOpeningSchedules :=
        .completed work ⟨pool, NativeGoldBatchPcsProgram.status opening work pool⟩
      let observed := (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram opening) world).run.2 ++
        events.map Prod.snd
      (OracleProgram.run (NativeGoldNttRelationOpenings.loop tables query fieldFuel recordedBatchOpeningScheduler
        workerFuel index (item :: rest) before) world).run =
        match NativeGoldNttRelationOpenings.advance before call outcome with
        | none => (.stopped before call outcome, observed)
        | some after =>
          let tail := (OracleProgram.run (NativeGoldNttRelationOpenings.loop tables query fieldFuel
            recordedBatchOpeningScheduler workerFuel (index + 1) rest after) world).run
          (tail.1, observed ++ tail.2) := by
  dsimp only
  intro prepared
  obtain ⟨final, _, executed⟩ := checked_batch_authentication_opening_state _ world work prepared
    events authenticated (workerFuel - events.length) before.memory pending
  rw [Nat.sub_add_cancel enough] at executed
  refine ⟨final, ?_⟩
  simp only [NativeGoldNttRelationOpenings.loop, OracleProgram.run_bind, ObservationReplay.run_bind, executed]
  split <;> rename_i advanced <;>
    simp only [advanced, OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- The checked last batch closes the NTT receipt trace. Its observation log
contains preparation followed by exactly the captured authentication calls. -/
theorem checked_batch_authentication_ntt_last_opening
    (tables : NativeGoldBlockCode.Tables) (query : NativePrefixCodec.Vector NativeGoldPcsWire.Query)
    (fieldFuel workerFuel index : Nat) (world : InputIndexedOracle.World)
    (item : NativeGoldNttRelationOpenings.Item)
    (before : NativeGoldNttRelationOpenings.Progress RecordedOpeningSchedules)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (authenticated : NativeGoldBatchPcsProgram.checkAuthenticationCapture world work events = true)
    (enough : events.length ≤ workerFuel)
    (pending : before.memory (recordedBatchOpeningScheduleKey work) = events.map (fun event => event.1.val)) :
    let call : NativeGoldNttRelationOpenings.Call := ⟨index, item.1.1, query, item.1.2, item.2⟩
    let opening := call.context tables fieldFuel before.parent
    (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram opening) world).run.1 = .prepared work →
    ∃ result : NativeGoldNttRelationOpenings.Result RecordedOpeningSchedules,
      NativeGoldNttRelationOpenings.Trace tables query fieldFuel recordedBatchOpeningScheduler workerFuel world
        index [item] before result
        ((OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram opening) world).run.2 ++
          events.map Prod.snd) := by
  dsimp only
  intro prepared
  obtain ⟨_, trace⟩ := checked_batch_authentication_ntt_opening_step tables query fieldFuel workerFuel
    index world item [] before work events authenticated enough pending prepared
  dsimp only at trace
  split at trace
  next =>
    exact ⟨_, trace⟩
  next after advanced =>
    refine ⟨.done after, ?_⟩
    simpa only [List.append_nil] using trace (.done after) [] (.done (index + 1) after)

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- Checked coefficient and evaluation captures determine the NTT result
and preserve the ordered log across the transcript and memory handoff. -/
theorem checked_batch_authentication_ntt_relation_program
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldNttRelationSampling.Prepared) (memory : RecordedOpeningSchedules)
    (sampled : (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work)
    (batch : NativeGoldBatchPcsProgram.Prepared)
    (events : List (Fin batch.jobs.length × NativeTranscript.Observation))
    (authenticated : NativeGoldBatchPcsProgram.checkAuthenticationCapture world batch events = true)
    (enough : events.length ≤ ctx.workerFuel)
    (pending : memory (recordedBatchOpeningScheduleKey batch) = events.map (fun event => event.1.val)) :
    let before : NativeGoldNttRelationOpenings.Progress RecordedOpeningSchedules :=
      ⟨work.compression.parent, memory, []⟩
    let call : NativeGoldNttRelationOpenings.Call :=
      ⟨0, ctx.coefficients, work.obligations.queries, work.obligations.coefficients, ctx.proof.coefficientOpening⟩
    let evaluationItem : NativeGoldNttRelationOpenings.Item :=
      ((ctx.evaluations, work.obligations.evaluations), ctx.proof.evaluationOpening)
    let opening := call.context ctx.tables ctx.fieldFuel before.parent
    (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram opening) world).run.1 = .prepared batch →
    ∃ final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest batch.jobs.length,
      let pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest
          RecordedOpeningSchedules batch.jobs.length :=
        ⟨final, Function.update memory (recordedBatchOpeningScheduleKey batch) []⟩
      let outcome : NativeGoldBatchPcsProgram.Outcome RecordedOpeningSchedules :=
        .completed batch ⟨pool, NativeGoldBatchPcsProgram.status opening batch pool⟩
      let firstLog := (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram opening) world).run.2 ++
        events.map Prod.snd
      let sampleLog := (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.2
      match NativeGoldNttRelationOpenings.advance before call outcome with
      | none =>
        (OracleProgram.run (NativeGoldNttRelationProgram.program ctx recordedBatchOpeningScheduler memory) world).run =
          (.verification work (.stopped before call outcome), sampleLog ++ firstLog)
      | some after =>
        let evaluationCall : NativeGoldNttRelationOpenings.Call :=
          ⟨1, evaluationItem.1.1, work.obligations.queries, evaluationItem.1.2, evaluationItem.2⟩
        let evaluationOpening := evaluationCall.context ctx.tables ctx.fieldFuel after.parent
        ∀ (evaluation : NativeGoldBatchPcsProgram.Prepared)
          (evaluationEvents : List (Fin evaluation.jobs.length × NativeTranscript.Observation)),
          (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram evaluationOpening) world).run.1 =
            .prepared evaluation →
          NativeGoldBatchPcsProgram.checkAuthenticationCapture world evaluation evaluationEvents = true →
          evaluationEvents.length ≤ ctx.workerFuel →
          after.memory (recordedBatchOpeningScheduleKey evaluation) = evaluationEvents.map (fun event => event.1.val) →
          ∃ result, (OracleProgram.run (NativeGoldNttRelationProgram.program ctx
            recordedBatchOpeningScheduler memory) world).run =
              (.verification work result, sampleLog ++ (firstLog ++
                ((OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram evaluationOpening) world).run.2 ++
                  evaluationEvents.map Prod.snd))) := by
  dsimp only
  intro prepared
  obtain ⟨final, trace⟩ := checked_batch_authentication_ntt_opening_step ctx.tables
    work.obligations.queries ctx.fieldFuel ctx.workerFuel 0 world
    ((ctx.coefficients, work.obligations.coefficients), ctx.proof.coefficientOpening)
    [((ctx.evaluations, work.obligations.evaluations), ctx.proof.evaluationOpening)]
    ⟨work.compression.parent, memory, []⟩ batch events authenticated enough pending prepared
  refine ⟨final, ?_⟩
  split
  next stopped =>
    simp only [stopped] at trace
    exact recorded_ntt_relation_program_exact ctx world work memory sampled _ _ trace
  next after advanced =>
    simp only [advanced] at trace
    intro evaluation evaluationEvents evaluationPrepared evaluationChecked evaluationFuel evaluationPending
    obtain ⟨result, tail⟩ := checked_batch_authentication_ntt_last_opening ctx.tables
      work.obligations.queries ctx.fieldFuel ctx.workerFuel 1 world
      ((ctx.evaluations, work.obligations.evaluations), ctx.proof.evaluationOpening)
      after evaluation evaluationEvents evaluationChecked evaluationFuel evaluationPending evaluationPrepared
    exact ⟨result, recorded_ntt_relation_program_exact ctx world work memory sampled result _ (trace result _ tail)⟩

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- Replay the batch verdict and interleaved hash history from error-preserving callback returns. -/
theorem replayCapturedRayon_batch_native_returns
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared) [NeZero work.jobs.length]
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (workers : Nat) (capture : List (List Bool × RayonCapturedEvent String))
    (result : core.result.Result Unit String) (flag : Bool) (drive : RayonDrive Nat String)
    (checked : replayCapturedRayonDrive workers work.jobs.length capture = some (result, flag, drive))
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (value : Fin work.jobs.length → Bool) (remaining : Fin work.jobs.length → List NativeTranscript.Observation)
    (observed : ∀ slot, (OracleProgram.run
      (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot)) world).run =
        (value slot, (events.filterMap (fun event => if event.1 = slot then some event.2 else none)) ++ remaining slot))
    (callbacks : ∀ (slot : Fin work.jobs.length) flow, (slot.val, flow) ∈ drive.completed →
      remaining slot = [] ∧
      ∃ columnOffset indexOffset, rayonZipSlotOfOffsets columnOffset indexOffset = some slot.val ∧
        Nonempty (PreparedBatchNativeReturn world work slot flow))
    (extra : Nat) (memory : RecordedOpeningSchedules)
    (pending : memory (recordedBatchOpeningScheduleKey work) = events.map (fun event => event.1.val))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val)) :
    let execution := (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx
      recordedBatchOpeningScheduler (extra + events.length) memory) world).run
    ((match result with
      | .Ok _ => batchClaimLoop (preparedBatchComparison target ctx work c width cols)
          (List.finRange work.binding.queries.val.length)
      | .Err _ => ok false) = ok true ↔
      (match execution.1 with
       | .completed _ completion => completion.status = .accepted work.sample.transcript
       | .prior _ => False)) ∧
    execution.2 = (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2 ++
      events.map Prod.snd := by
  have refines : ∀ (slot : Fin work.jobs.length) flow, (slot.val, flow) ∈ drive.completed →
      remaining slot = [] ∧
      ∃ columnOffset indexOffset sampledIndex column,
        rayonZipSlotOfOffsets columnOffset indexOffset = some slot.val ∧
        work.sample.indices[slot.val]? = some sampledIndex ∧
        ctx.opening.columns.val[slot.val]? = some column ∧
        PreparedBatchCallbackChecks world work sampledIndex column flow := by
    intro slot flow member
    obtain ⟨exhausted, columnOffset, indexOffset, paired, ⟨native⟩⟩ := callbacks slot flow member
    obtain ⟨_, _, indexRead, columnRead⟩ := prepared_batch_zip_offsets ctx world work prepared
      columnOffset indexOffset slot paired
    refine ⟨exhausted, columnOffset, indexOffset, _, _, paired, indexRead, columnRead, ?_⟩
    exact prepared_batch_callback_of_vector_native_return ctx world work prepared tables message block blowup
      constructed slot native.random native.test native.values native.structured native.responses
      native.width native.rows native.stride native.index native.block native.widthAt native.rowsAt
      native.strideAt native.indexAt native.blockAt native.item
      flow native.branched native.randomRead native.testRead native.valuesRead native.toPreparedBatchVectorOperands.groupsRead native.returned
  have replayed := replayCapturedRayon_batch_extracted_callbacks target ctx world work prepared workers capture result
    flag drive checked tables message block blowup constructed events value remaining observed
    refines extra memory pending c width cols w right
  cases result <;> exact replayed

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- Replay the batch from error-preserving returns and the captured authentication logs. -/
theorem replayCapturedRayon_batch_native_authentication_logs
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared) [NeZero work.jobs.length]
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (workers : Nat) (capture : List (List Bool × RayonCapturedEvent String))
    (result : core.result.Result Unit String) (flag : Bool) (drive : RayonDrive Nat String)
    (checked : replayCapturedRayonDrive workers work.jobs.length capture = some (result, flag, drive))
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (authenticated : NativeGoldBatchPcsProgram.checkAuthenticationCapture world work events = true)
    (callbacks : ∀ (slot : Fin work.jobs.length) flow, (slot.val, flow) ∈ drive.completed →
      NativeGoldBatchPcsProgram.remainingAuthentication world work events slot = [] ∧
      ∃ columnOffset indexOffset, rayonZipSlotOfOffsets columnOffset indexOffset = some slot.val ∧
        Nonempty (PreparedBatchNativeReturn world work slot flow))
    (extra : Nat) (memory : RecordedOpeningSchedules)
    (pending : memory (recordedBatchOpeningScheduleKey work) = events.map (fun event => event.1.val))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val)) :
    let execution := (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx
      recordedBatchOpeningScheduler (extra + events.length) memory) world).run
    ((match result with
      | .Ok _ => batchClaimLoop (preparedBatchComparison target ctx work c width cols)
          (List.finRange work.binding.queries.val.length)
      | .Err _ => ok false) = ok true ↔
      (match execution.1 with
       | .completed _ completion => completion.status = .accepted work.sample.transcript
       | .prior _ => False)) ∧
    execution.2 = (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2 ++
      events.map Prod.snd := by
  let value := fun slot =>
    (OracleProgram.run (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot)) world).run.1
  let remaining := NativeGoldBatchPcsProgram.remainingAuthentication world work events
  have observed (slot : Fin work.jobs.length) :
      (OracleProgram.run (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot)) world).run =
        (value slot, (events.filterMap (fun event => if event.1 = slot then some event.2 else none)) ++ remaining slot) :=
    checked_batch_worker_observations world work events authenticated slot
  have replayed := replayCapturedRayon_batch_native_returns target ctx world work prepared workers capture result
    flag drive checked tables message block blowup constructed events value remaining observed
    callbacks extra memory pending c width cols w right
  cases result <;> exact replayed

open FormalProof4FHE.HasteBoots in
/-- Every completed callback must be in range and have consumed its full authentication trace. -/
def checkCompletedBatchAuthentication (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (drive : RayonDrive Nat String) : Bool :=
  drive.completed.all fun event =>
    if valid : event.1 < work.jobs.length then
      decide (NativeGoldBatchPcsProgram.remainingAuthentication world work events ⟨event.1, valid⟩ = [])
    else false

open FormalProof4FHE.HasteBoots in
theorem checkCompletedBatchAuthentication_sound (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (drive : RayonDrive Nat String) (checked : checkCompletedBatchAuthentication world work events drive = true)
    (slot : Fin work.jobs.length) (flow : statement.rayon_control.Flow String)
    (completed : (slot.val, flow) ∈ drive.completed) :
    NativeGoldBatchPcsProgram.remainingAuthentication world work events slot = [] := by
  unfold checkCompletedBatchAuthentication at checked
  simpa only [dite_eq_left slot.isLt, Fin.eta, decide_eq_true_eq] using
    List.all_eq_true.mp checked (slot.val, flow) completed

/-- A native claim callback returns the verifier's mismatch error and stops
the extracted sequential loop before any later claim is read. -/
def batchNativeClaimCallback {E : Type} {count : Nat} (compare : Fin count → Result Bool)
    (mismatch : E) : core.ops.function.FnMut Unit Std.Usize (core.result.Result Unit E) :=
  let check := fun index : Std.Usize => do
    if bound : index.val < count then
      let bad ← compare ⟨index.val, bound⟩
      ok (if bad then .Err mismatch else .Ok ())
    else ok (.Err mismatch)
  { FnOnceInst := ⟨fun _ => check⟩
    call_mut := fun state index => do
      let result ← check index
      ok (result, state) }

def batchNativeResultAccepted {E : Type} (result : Result (core.result.Result Unit E)) :
    Result Bool := do
  let returned ← result
  ok (match returned with | .Ok _ => true | .Err _ => false)

theorem batch_native_result_accepts {E : Type} (result : Result (core.result.Result Unit E)) :
    batchNativeResultAccepted result = ok true ↔ result = ok (.Ok ()) := by
  cases result with
  | fail _ | div => simp [batchNativeResultAccepted]
  | ok result =>
    cases result with
    | Ok value => cases value; simp [batchNativeResultAccepted]
    | Err _ => simp [batchNativeResultAccepted]

private def batchNativeClaimReturn {E : Type} (mismatch : E) (compared : Result Bool) :
    Result (core.result.Result Unit E) := do
  let accepted ← compared
  ok (if accepted then .Ok () else .Err mismatch)

private theorem batch_native_claim_range_exact {E : Type} {count : Nat}
    (compare : Fin count → Result Bool) (mismatch : E) (indices : List (Fin count))
    (start : Std.Usize)
    (ordered : indices.map Fin.val = List.range' start.val indices.length)
    (fits : start.val + indices.length ≤ Std.Usize.max) :
    runClassicalChildCalls (batchNativeClaimCallback compare mismatch) indices.length start () =
      batchNativeClaimReturn mismatch (batchClaimLoop compare indices) := by
  induction indices generalizing start with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at ordered
    obtain ⟨firstAt, restAt⟩ := ordered
    have bound : start.val < count := firstAt ▸ first.isLt
    have indexAt : (⟨start.val, bound⟩ : Fin count) = first := Fin.ext firstAt.symm
    simp only [List.length_cons] at fits
    have nextFits : start.val + (1#usize : Std.Usize).val ≤ Std.Usize.max := by scalar_tac
    obtain ⟨next, added, nextValue⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := start) (y := 1#usize) nextFits)
    have tailFits : next.val + rest.length ≤ Std.Usize.max := by scalar_tac
    have tailOrder : rest.map Fin.val = List.range' next.val rest.length := by
      simpa only [nextValue, show (1#usize : Std.Usize).val = 1 from rfl] using restAt
    simp only [List.length_cons, runClassicalChildCalls, batchClaimLoop, batchNativeClaimCallback,
      dite_eq_left bound, indexAt]
    cases compare first with
    | fail _ | div => rfl
    | ok bad =>
      cases bad with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false, bind_tc_ok, added]
        exact ih next tailOrder tailFits

/-- The extracted Rust loop checks exactly the original claims in order. -/
theorem batch_native_claim_loop_exact {E : Type} {count : Nat}
    (compare : Fin count → Result Bool) (mismatch : E) (nativeCount : Std.Usize)
    (countAt : nativeCount.val = count) :
    statement.classical_child_calls (batchNativeClaimCallback compare mismatch) () nativeCount =
      batchNativeClaimReturn mismatch (batchClaimLoop compare (List.finRange count)) := by
  have ordered : (List.finRange count).map Fin.val = List.range' (0#usize : Std.Usize).val
      (List.finRange count).length := by
    change (List.finRange count).map Fin.val = List.range' 0 (List.finRange count).length
    rw [List.length_finRange, ← List.range_eq_range']
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  have lengthAt := countAt.trans (List.length_finRange (n := count)).symm
  have bounded : nativeCount.val ≤ Std.Usize.max := by scalar_tac
  rw [classical_child_calls_exact, lengthAt]
  exact batch_native_claim_range_exact compare mismatch (List.finRange count) 0#usize ordered
    (by simpa only [show (0#usize : Std.Usize).val = 0 from rfl, Nat.zero_add, List.length_finRange, ← countAt]
      using bounded)

/-- Preserve the Rayon error, or run the ordered original-claim loop on success. -/
def batchNativeFinish {E : Type} {count : Nat} (workers : core.result.Result Unit E)
    (compare : Fin count → Result Bool) (mismatch : E) (nativeCount : Std.Usize) :
    Result (core.result.Result Unit E) :=
  match workers with
  | .Err error => ok (.Err error)
  | .Ok _ => statement.classical_child_calls (batchNativeClaimCallback compare mismatch) () nativeCount

private theorem batch_native_finish_exact {E : Type} {count : Nat}
    (workers : core.result.Result Unit E) (compare : Fin count → Result Bool) (mismatch : E)
    (nativeCount : Std.Usize) (countAt : nativeCount.val = count) :
    batchNativeResultAccepted (batchNativeFinish workers compare mismatch nativeCount) =
      match workers with
      | .Ok _ => batchClaimLoop compare (List.finRange count)
      | .Err _ => ok false := by
  cases workers with
  | Err _ => rfl
  | Ok _ =>
    rw [batchNativeFinish, batch_native_claim_loop_exact compare mismatch nativeCount countAt]
    cases batchClaimLoop compare (List.finRange count) with
    | fail _ | div => rfl
    | ok accepted => cases accepted <;> rfl

/-- The extracted finish returns the Rayon error or the exact original-claim result. -/
theorem batch_native_finish_return_exact {E : Type} {count : Nat}
    (workers : core.result.Result Unit E) (compare : Fin count → Result Bool) (mismatch : E)
    (nativeCount : Std.Usize) (countAt : nativeCount.val = count)
    (accepted : Bool) (claims : batchClaimLoop compare (List.finRange count) = ok accepted) :
    batchNativeFinish workers compare mismatch nativeCount =
      ok (match workers with
      | .Err error => .Err error
      | .Ok _ => if accepted then .Ok () else .Err mismatch) := by
  cases workers with
  | Err _ => rfl
  | Ok _ =>
    rw [batchNativeFinish, batch_native_claim_loop_exact compare mismatch nativeCount countAt, claims]
    rfl

/-- A total claim comparison loop supplies a Rust return on either Rayon branch. -/
theorem batch_native_finish_total {E : Type} {count : Nat}
    (workers : core.result.Result Unit E) (compare : Fin count → Result Bool) (mismatch : E)
    (nativeCount : Std.Usize) (countAt : nativeCount.val = count)
    (accepted : Bool) (claims : batchClaimLoop compare (List.finRange count) = ok accepted) :
    ∃ returned, batchNativeFinish workers compare mismatch nativeCount = ok returned := by
  exact ⟨_, batch_native_finish_return_exact workers compare mismatch nativeCount countAt accepted claims⟩

/-- Only an accepted count and a completed response drive reach the
native column workers and the ordered original-claim loop. -/
def batchNativeFinishAfterResponses {count : Nat}
    (responses : Result (core.result.Result (Slice Std.U64 × List (Slice Std.U64)) String))
    (workers : Slice Std.U64 → List (Slice Std.U64) → Result (core.result.Result Unit String))
    (compare : Fin count → Result Bool) (nativeCount : Std.Usize) :
    Result (core.result.Result Unit String) := do
  match ← responses with
  | .Err error => ok (.Err error)
  | .Ok (test, evaluations) =>
    let result ← workers test evaluations
    batchNativeFinish result compare "incorrect batch opening value" nativeCount

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- Compose the native worker reduction and extracted claim loop with the
guarded encoder return, preserving the model's acceptance verdict. -/
theorem prepared_batch_encoded_suffix_verdict {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest M work.jobs.length)
    (drive : RayonDrive (Fin work.jobs.length) String)
    (flag : Bool) (run : RayonRun (List.finRange work.jobs.length) flag drive)
    (finished : drive.finished flag)
    (refines : ∀ slot flow, (slot, flow) ∈ drive.completed →
      (flow = .Continue () ↔ pool.workers slot = pure true))
    (responses : Result (core.result.Result (Slice Std.U64 × List (Slice Std.U64)) String))
    (callback : Slice Std.U64 → List (Slice Std.U64) → Fin work.jobs.length →
      Result (statement.rayon_control.Flow String))
    (test : Slice Std.U64) (evaluations : List (Slice Std.U64))
    (encoded : responses = ok (.Ok (test, evaluations)))
    (returns : ∀ slot flow, (slot, flow) ∈ drive.completed →
      callback test evaluations slot = ok flow)
    (copy : core.marker.Copy Std.U64) (width cols nativeCount : Std.Usize)
    (widthAt : width.val = ctx.parameters.width.val)
    (colsAt : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (countAt : nativeCount.val = work.binding.queries.val.length) :
    batchNativeFinishAfterResponses responses (fun testRows valueRows => do
      match ← drive.runCallbacks (callback testRows valueRows) with
      | .Continue _ => ok (.Ok ())
      | .Break error => ok (.Err error))
      (preparedBatchComparison target ctx work copy width cols) nativeCount = ok (.Ok ()) ↔
      NativeGoldBatchPcsProgram.status ctx work pool = .accepted work.sample.transcript := by
  have agreement := rayon_batch_suffix_verdict target ctx world work prepared pool drive flag run
    finished refines copy width cols widthAt colsAt
  rw [← agreement, ← batch_native_result_accepts]
  simp only [batchNativeFinishAfterResponses, encoded, bind_tc_ok, rayon_run_callbacks_exact drive _ returns]
  cases outcome : drive.reduction.run with
  | fail _ | div => rfl
  | ok flow =>
    cases flow with
    | Break error => rfl
    | Continue value =>
      cases value
      simp only [bind_tc_ok]
      rw [batch_native_finish_exact _ _ _ _ countAt]

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- Replay captured Rayon flows directly against the extracted callback in the deployment hash world. -/
theorem replayCapturedRayon_batch_sha512_flows
    (target : System.Platform.numBits = 64)
    (hasAvx2 : Bool) (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : InputIndexedOracle.Input → Nat → InputIndexedOracle.Byte)
    (ctx : NativeGoldBatchPcsProgram.Context)
    (work : NativeGoldBatchPcsProgram.Prepared) [NeZero work.jobs.length]
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx)
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)).run.1 = .prepared work)
    (workers : Nat) (capture : List (List Bool × RayonCapturedEvent String))
    (result : core.result.Result Unit String) (flag : Bool) (drive : RayonDrive Nat String)
    (checked : replayCapturedRayonDrive workers work.jobs.length capture = some (result, flag, drive))
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (authenticated : NativeGoldBatchPcsProgram.checkAuthenticationCapture
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze) work events = true)
    (exhausted : checkCompletedBatchAuthentication
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)
      work events drive = true)
    (copy : core.marker.Copy NativeRootMessage.Digest)
    (callbacks : ∀ (slot : Fin work.jobs.length) flow, (slot.val, flow) ∈ drive.completed →
      ∃ columnOffset indexOffset, rayonZipSlotOfOffsets columnOffset indexOffset = some slot.val ∧
        ∃ (operands : PreparedBatchVectorOperands work slot) (path : Slice NativeRootMessage.Digest),
          path.val = (work.jobs.get slot).column.path.val ∧
          (do
            let item ← batchNativeSha512Column hasAvx2 work slot operands copy path
            statement.rayon_control.result_branch (batchNativeCallbackItem item)) = ok flow)
    (extra : Nat) (before : NativeGoldNttRelationOpenings.Progress RecordedOpeningSchedules)
    (call : NativeGoldNttRelationOpenings.Call)
    (pending : before.memory (recordedBatchOpeningScheduleKey work) = events.map (fun event => event.1.val))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val))
    (nativeCount : Std.Usize) (countAt : nativeCount.val = work.binding.queries.val.length)
    (claimsTotal : ∃ accepted,
      batchClaimLoop (preparedBatchComparison target ctx work c width cols)
        (List.finRange work.binding.queries.val.length) = ok accepted) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
    let execution := (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx
      recordedBatchOpeningScheduler (extra + events.length) before.memory) world).run
    ∃ returned, batchNativeFinish result (preparedBatchComparison target ctx work c width cols)
      "incorrect batch opening value" nativeCount = ok returned ∧
      (returned = .Ok () ↔ (NativeGoldNttRelationOpenings.advance before call execution.1).isSome = true) ∧
      execution.2 = (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2 ++
        events.map Prod.snd := by
  dsimp only
  obtain ⟨accepted, claims⟩ := claimsTotal
  obtain ⟨returned, finished⟩ := batch_native_finish_total result
    (preparedBatchComparison target ctx work c width cols) "incorrect batch opening value"
    nativeCount countAt accepted claims
  refine ⟨returned, finished, ?_⟩
  have returnVerdict : returned = .Ok () ↔
      batchNativeFinish result (preparedBatchComparison target ctx work c width cols)
        "incorrect batch opening value" nativeCount = ok (.Ok ()) := by
    rw [finished, Result.ok.injEq]
  have advances := checked_batch_authentication_advance ctx _ work prepared events authenticated extra before call pending
  dsimp only at advances
  rw [returnVerdict, ← batch_native_result_accepts, batch_native_finish_exact _ _ _ _ countAt, advances]
  suffices callbackAgreement : ∀ (slot : Fin work.jobs.length) flow, (slot.val, flow) ∈ drive.completed →
      NativeGoldBatchPcsProgram.remainingAuthentication
        (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)
        work events slot = [] ∧
      ∃ columnOffset indexOffset, rayonZipSlotOfOffsets columnOffset indexOffset = some slot.val ∧
        Nonempty (PreparedBatchNativeReturn
          (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)
          work slot flow) by
    have replayed := replayCapturedRayon_batch_native_authentication_logs target ctx _ work prepared workers capture
      result flag drive checked tables message block blowup constructed events authenticated
      callbackAgreement extra before.memory pending c width cols w right
    cases result <;> exact replayed
  intro slot flow completed
  obtain ⟨columnOffset, indexOffset, paired, operands, path, contents, returned⟩ :=
    callbacks slot flow completed
  exact ⟨checkCompletedBatchAuthentication_sound _ work events drive exhausted slot flow completed,
    columnOffset, indexOffset, paired,
    prepared_batch_native_return_of_sha512_flow target hasAvx2 partition complete squeeze ctx work prepared
      tables message block blowup constructed slot operands copy path contents flow returned⟩

open FormalProof4FHE.HasteBoots NativeGoldPbsNttLoop in
/-- Exact child execution and a successful state handoff give the callback
agreement required by the extracted guarded NTT stage loop. -/
theorem ntt_child_callback_agreement_of_return {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (tables : NativeGoldBlockCode.Tables) (shape : NativeGoldNttRelationWire.Shape)
    (fieldFuel : Nat) (choose : NativeGoldBatchPcsProgram.Scheduler M) (workerFuel : Nat)
    (world : InputIndexedOracle.World) (represents : F → List Item → Progress M → Prop)
    (checks : ∀ word native (item : Item) rest before, represents native (item :: rest) before →
      let child : Call := ⟨word.val, item.1.1, item.1.2, item.2⟩
      let ctx := child.context tables shape fieldFuel workerFuel before.parent
      ∃ outcome log returned updated,
        (OracleProgram.run (NativeGoldNttRelationProgram.program ctx choose before.memory) world).run =
          (outcome, log) ∧
        call.call_mut native word = ok (returned, updated) ∧
        (returned = .Ok () ↔ (advance before child outcome).isSome = true) ∧
        (∀ after, advance before child outcome = some after → represents updated rest after)) :
    NttChildCallbackAgreement call tables shape fieldFuel choose workerFuel world represents := by
  intro word native item rest before related
  obtain ⟨outcome, log, returned, updated, executed, called, verdict, handoff⟩ :=
    checks word native item rest before related
  dsimp only at executed verdict handoff ⊢
  rw [executed]
  split
  next failed =>
    cases returned with
    | Ok value => cases value; exact False.elim (by simpa [failed] using verdict.mp rfl)
    | Err error => exact ⟨error, updated, called⟩
  next after advanced =>
    have accepted := verdict.mpr (by simp [advanced])
    exact ⟨updated, accepted ▸ called, handoff after advanced⟩

end HasteBootsExtractedStatement
