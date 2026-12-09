namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- Read the live column and index from the same Rayon segment, and apply the
extracted SHA-512 callback to those operands and the encoded response rows. -/
theorem production_batch_worklist_sha512_callbacks_exact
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
    (indices : alloc.vec.Vec Std.Usize)
    (columns : Slice (Slice Std.U64 × Slice NativeRootMessage.Digest))
    (indicesAt : indices.val.map UScalar.val = work.jobs.map NativeGoldColumnWorker.Job.index)
    (columnsAt : columns.val.map (fun col => (col.1.val.map wireWord, col.2.val)) =
      ctx.opening.columns.val.map (fun col => (col.values.val, col.path.val)))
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
    let read := preparedBatchColumnReadOfWorklist ctx world work prepared indices columns indicesAt columnsAt
    let callback := preparedBatchSha512Callbacks hasAvx2 work read random test structured evaluations
      fits width rows stride block widthAt rowsAt strideAt blockAt randomAt testAt structuredAt evaluationsAt copy
    (∀ (offset count localSlot : Nat) (slot : Fin work.jobs.length),
      localSlot < count → slot.val = offset + localSlot →
      (((columns.val.drop offset).take count).zip ((indices.val.drop offset).take count))[localSlot]? =
        some (((read slot).values, (read slot).path), (read slot).index)) ∧
    ∀ slot, (∃ flow, callback slot = ok flow) ∧
      (callback slot = ok (.Continue ()) ↔
        (OracleProgram.run (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot))
          world).run.1 = true) := by
  intro world read callback
  constructor
  · intro offset count localSlot slot inside slotAt
    exact prepared_batch_column_read_zip_segment ctx world work prepared indices columns
      indicesAt columnsAt offset count localSlot inside slot slotAt
  · exact prepared_batch_sha512_callbacks_exact target hasAvx2 partition complete squeeze ctx work prepared
      tables message blockSize blowup constructed read random test structured evaluations fits
      width rows stride block widthAt rowsAt strideAt blockAt randomAt testAt structuredAt evaluationsAt copy

end HasteBootsExtractedStatement
