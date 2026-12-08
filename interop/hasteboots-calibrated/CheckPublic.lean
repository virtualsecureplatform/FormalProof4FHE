import FormalProof4FHE.HasteBoots.ConstructedGoldPbsPublicSetupDecoder
import FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundleExists
import FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction
import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSplitInput
import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume
import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialZeroCost
import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductZeroCost

open FormalProof4FHE.HasteBoots
open InputIndexedOracle (Input)
open NativeGoldPbsSetupWire (statementCodec)

private def readInput (file : System.FilePath) : IO Input := do
  return (← IO.FS.readBinFile file).data.toList.map (fun b => b.toFin)

private def canonical {A : Type} (codec : NativePrefixCodec.Codec A) (bytes : Input) (label : String) : IO A := do
  let some (value, []) := codec.read bytes | throw (IO.userError s!"invalid or trailing {label} bytes")
  unless codec.encode value == bytes do throw (IO.userError s!"noncanonical {label}")
  return value

private def readerCaptureCodec :=
  let bytes := NativeByteCodec.bytes
  NativePrefixCodec.vector (NativePrefixCodec.product NativePrefixCodec.usize
    (NativePrefixCodec.product bytes (NativePrefixCodec.vector bytes)))

private def checkReaders (file : System.FilePath) (first : Input) (parent : NativeTranscript.Transcript)
    (shape : NativeGoldPackedShape.Shape) (proof : NativeGoldPackedZeroWire.Instance) : IO (NativeGoldSingleZeroVerifier.Machine × Nat × Nat × Nat) := do
  let capture ← canonical readerCaptureCodec (← readInput file) "native SHAKE readers"
  let mut readers : Array (Input × Array InputIndexedOracle.Byte) := #[]
  let mut expected : Array NativeTranscript.Observation := #[]
  for (shared,suffix,chunks) in capture.val do
    unless shared.val ≤ first.length do throw (IO.userError "invalid shared SHAKE input prefix")
    let key := first.take shared.val ++ suffix.val
    expected := expected.push (.start key)
    let mut outputs : Array InputIndexedOracle.Byte := #[]
    for bytes in chunks.val do
      expected := expected.push (.output key outputs.size bytes.val)
      outputs := outputs ++ bytes.val.toArray
    readers := readers.push (key,outputs)
  let mut byLength : Std.HashMap Nat (List (Input × Array InputIndexedOracle.Byte)) := {}
  for r in readers do
    let size := r.1.length
    byLength := byLength.insert size (r :: byLength.getD size [])
  let world : InputIndexedOracle.World := fun coordinate => match coordinate with
    | .inl (key,offset) =>
      (((byLength.getD key.length []).find? (fun r => r.1 == key)).bind (fun r => r.2[offset]?)).getD 0
    | .inr _ => 0
  let initial := NativeGoldSingleZeroVerifier.initial parent shape proof
  let (final,actual) := NativeGoldSingleZeroVerifier.execute shape proof (2*expected.size+32) initial world
  unless actual == expected.toList do throw (IO.userError "native and modeled SHAKE observations differ")
  return (final,expected.size,readers.size,ConstructedGoldPbsExternalVerifier.observationWork actual)

private def checkOpeningReaders (file : System.FilePath) (parent bound : NativeTranscript.Transcript)
    (opening : NativeGoldPcsOpening.Opening) : IO (List Nat) := do
  let capture ← canonical readerCaptureCodec (← readInput file) "native opening readers"
  let [field, receipt, index] := capture.val
    | throw (IO.userError "expected field, receipt and atomic column readers")
  let reader := fun (shared, suffix, chunks) =>
    (parent.input.take shared.val ++ suffix.val, chunks.val.map Subtype.val)
  unless capture.val.all (fun r => r.1.val ≤ parent.input.length) do
    throw (IO.userError "invalid opening reader prefix")
  let (fieldInput, fieldChunks) := reader field
  let (receiptInput, receiptChunks) := reader receipt
  let (indexInput, indexChunks) := reader index
  let label := NativeGoldPcsPrelude.randomLabel
  let prime := NativeFields.goldilocksModulus
  let randomCount : NativeUsizeMessage.Usize := 8192
  let phase := NativePrimeRequest.phase prime bound .vector label randomCount
  unless fieldInput == phase.pending.input do
    throw (IO.userError "native opening field request differs from modeled binding")
  let fieldOutput := (fieldChunks.flatMap id).toArray
  let receiptOutput := (receiptChunks.flatMap id).toArray
  let indexOutput := (indexChunks.flatMap id).toArray
  -- The exact input keys and ordered reads are compared below. Match lengths
  -- here to avoid comparing the full shared transcript on every output byte.
  unless fieldInput.length != receiptInput.length && fieldInput.length != indexInput.length &&
      receiptInput.length != indexInput.length do
    throw (IO.userError "opening reader lengths overlap")
  let world : InputIndexedOracle.World := fun
    | .inl (key, offset) =>
      (if key.length == fieldInput.length then fieldOutput[offset]?
       else if key.length == receiptInput.length then receiptOutput[offset]?
       else if key.length == indexInput.length then indexOutput[offset]? else none).getD 0
    | .inr _ => 0
  let (sample, observations) := NativeFieldVector.execute prime fieldChunks.length
    (NativeFieldVector.initial phase randomCount.val) world
  let expectedField := (fieldChunks.foldl (fun (offset, records) bytes =>
    (offset + bytes.length, .output fieldInput offset bytes :: records)) (0, [])).2.reverse
  unless sample.remaining == 0 && observations == expectedField do
    throw (IO.userError "native and modeled opening field reads differ")
  let (afterField, receiptTrace) := (NativeTranscript.finishField world sample.phase).run
  unless receiptOutput.size == 64 && receiptTrace ==
      [.start receiptInput, .output receiptInput 0 receiptOutput.toList] && receiptChunks.length == 1 do
    throw (IO.userError "native and modeled opening receipt differ")
  let linear := NativeGoldPcsWire.bindResponses afterField opening.test opening.evaluation
  let domain : NativeUsizeMessage.Usize := ⟨NativeBrakedownCalibration.domain .goldilocks .source, by decide⟩
  let count : NativeUsizeMessage.Usize := 544
  let (result, indexTrace) := (OracleProgram.run
    (NativeIndexRequest.request linear (NativeTranscript.utf8 "mw atomic column block v5") domain count) world).run
  unless indexOutput.size == 8 * count.val && indexChunks.length == 1 &&
      indexTrace == [.start indexInput, .output indexInput 0 indexOutput.toList] do
    throw (IO.userError "native and modeled atomic column reads differ")
  let some result := result | throw (IO.userError "invalid modeled atomic column request")
  unless result.indices.length ≠ opening.columns.val.length do
    throw (IO.userError "modeled column count would accept the malformed opening")
  IO.println s!"HB_OPENING_READERS {sample.values.length} {fieldChunks.length} {count.val} {result.indices.length} {opening.columns.val.length}"
  return result.indices

private def workerCaptureCodec :=
  open NativePrefixCodec in
  product usize (product NativeByteCodec.digest
    (vector (product usize (vector (product usize (product NativeByteCodec.bytes NativeByteCodec.digest))))))

private def checkOpeningWorkers (file : System.FilePath) (opening : NativeGoldPcsOpening.Opening)
    (root : NativeRootMessage.Digest) (indices : List Nat) : IO Unit := do
  let (count, claimed, runs) ← canonical workerCaptureCodec (← readInput file) "opening worker trace"
  unless count.val == indices.length && runs.val.map (fun run => run.1.val) == [1, 4] do
    throw (IO.userError "unexpected opening worker counts")
  let some template := opening.columns.val.head? | throw (IO.userError "missing column template")
  let some leaf := template.path.val.head? | throw (IO.userError "missing claimed column leaf")
  unless List.ofFn claimed == List.ofFn leaf do
    throw (IO.userError "captured leaf differs from the decoded opening path")
  for (threads, events) in runs.val do
    let slots := events.val.map (fun event => event.1.val)
    unless !slots.isEmpty && slots.eraseDups == slots && (threads.val != 1 || slots == [0]) do
      throw (IO.userError "invalid recorded worker schedule")
    for (slot, input, digest) in events.val do
      let some index := indices[slot.val]? | throw (IO.userError "worker slot out of range")
      let row ← canonical NativeLookupRequestWire.rowCodec
        (input.val.drop NativeFieldWire.columnDomain.length) "worker column row"
      unless NativeGoldColumnAuthentication.leafInput row == input.val &&
          row.val.head? == some slot && row.val.drop 1 == template.values.val.drop 1 do
        throw (IO.userError "worker input differs from its modeled column")
      let world : InputIndexedOracle.World := fun
        | .inr (key, offset) => if key == input.val then digest offset else 0
        | .inl _ => 0
      let height := NativeBrakedownCalibration.height .goldilocks .source
      let authenticated := NativeGoldColumnAuthentication.verify height index root ⟨row, template.path⟩
      let (accepted, observations) := (OracleProgram.run authenticated world).run
      unless !accepted && observations == [.hash input.val (List.ofFn digest)] do
        throw (IO.userError "modeled worker did not reject after the expected leaf hash")
    IO.println s!"HB_OPENING_WORKERS {threads.val} {slots.length}"


private def checkFirstChallenge (dir : System.FilePath) (profile : NativeGoldProfileWire.Profile)
    (id : NativeRootMessage.Digest) (setup : NativeGoldPbsSetupWire.Setup)
    (statement : NativeGoldPbsSetupWire.Statement) (completed : Bool) : IO Unit := do
  let proofBytes ← readInput (dir / (if completed then "opening-proof.bin" else "challenge-proof.bin"))
  let proof := (← canonical ConstructedGoldPbsExternalPacketCodec.proofCodec proofBytes "challenge proof").1
  let roles ← canonical NativeGoldPbsSetupWire.rootsCodec (← readInput (dir / "role-contexts.bin")) "role contexts"
  unless List.ofFn proof.profileId == List.ofFn id && proof.protocolVersion.val == 12 do
    throw (IO.userError "challenge proof belongs to a different profile or version")
  if hr : roles.val.length = 4 then
    let role (i : Fin 4) := roles.val[i.val]'(by rw [hr]; exact i.isLt)
    unless List.ofFn (role 0) == List.ofFn setup.br.context && List.ofFn (role 2) == List.ofFn setup.ks.context do
      throw (IO.userError "challenge role digests differ from public keys")
    let contexts := ConstructedGoldPbsExternalSetup.rootVector (fun i : Fin 17 =>
      role (ClassicalGoldRoleBundle.roleIndex (NativeGoldPbsParameters.stages i))) (by decide)
    let parent := NativeGoldProfileParent.parent profile id
    let challenge ← readInput (dir / "first-challenge.bin")
    unless challenge.take parent.input.length == parent.input do
      throw (IO.userError "native profile transcript differs before parent binding")
    let some (frame,rest) := TranscriptFrame.decode (challenge.drop parent.input.length) |
      throw (IO.userError "missing native parent binding frame")
    unless frame.kind.val == 1 && frame.label == NativeGoldPbsInnerBinding.label do
      throw (IO.userError "unexpected native parent binding frame")
    let expectedPayload := NativeGoldPbsInnerBinding.payload (setup,contexts,statement,proof.payload.sources)
    unless frame.message == expectedPayload do
      throw (IO.userError "native parent binding payload differs from setup, role contexts, statement or proof sources")
    let some (relation,_) := TranscriptFrame.decode rest |
      throw (IO.userError "missing relation frame after native parent binding")
    unless relation.kind.val == 1 && relation.label == NativeTranscript.utf8 "HasteBoots canonical packed relation v2" do
      throw (IO.userError "native parent binding did not end at the relation frame")
    let bound := NativeGoldPbsInnerBinding.append parent setup statement proof.payload.sources contexts
    let evaluations := proof.payload.sources.evaluations.val
    let roots := setup.br.roots.val
    if checks : evaluations.length = 17 ∧ roots.length = 16 then
      let sources := NativeGoldPbsHadamardSources.ordered 16
        (fun i => (role 0,evaluations[i.val]'(by rw [checks.1]; exact i.isLt)))
        (fun i => (role 0,roots[i.val]'(by rw [checks.2]; exact i.isLt)))
      let keys : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source :=
        ⟨sources,by rw [NativeGoldPbsHadamardSources.ordered_length]; decide⟩
      let some shape := NativeGoldPbsHadamardShape.build 19 4 16 | throw (IO.userError "invalid Hadamard shape")
      let before := NativeGoldRelationPreflight.bindSources bound shape keys
      let .ok (ready,_) := NativeGoldSingleZeroWire.begin before shape proof.payload.hadamard.zero |
        throw (IO.userError "failed to initialize first zerocheck")
      let phase := NativePrimeRequest.phase NativeFields.goldilocksModulus ready .vector NativeGoldPackedZeroVerifier.equalityLabel 72
      unless phase.pending.input == challenge do
        throw (IO.userError "native and modeled first SHAKE inputs differ")
      if completed then
        let native ← readInput (dir / "opening-parent.bin")
        let (final,observations,readers,volume) ← checkReaders (dir / "opening-zerocheck.bin") native before shape proof.payload.hadamard.zero
        let .finished [claim] := final.inner.control | throw (IO.userError "zerocheck did not return a single subclaim")
        let some opening := NativeGoldRelationTerminal.terminal final.inner.state.transcript shape claim proof.payload.hadamard.values |
          throw (IO.userError "terminal values rejected")
        unless opening.input == native do throw (IO.userError "native and modeled opening parents differ")
        let packetSize := (statementCodec.encode statement).length + proofBytes.length
        unless native.length ≤ 46*packetSize+23665 do throw (IO.userError "opening parent exceeded its proved bound")
        IO.println s!"HB_OPENING_PARENT {packetSize} {native.length} {observations} {readers} {volume}"
        let captured := dir / "opening-readers.bin"
        if ← captured.pathExists then
          let some firstOpening := proof.payload.hadamard.openings.val.head?
            | throw (IO.userError "missing first opening proof")
          let some firstRoot := evaluations.head?
            | throw (IO.userError "missing first Hadamard evaluation commitment")
          let some firstValue := proof.payload.hadamard.values.val.head?
            | throw (IO.userError "missing first Hadamard terminal value")
          let some query := NativeGoldPcsWire.fromPairs claim.query
            | throw (IO.userError "Hadamard subclaim query did not fit the native wire format")
          let firstBound := NativeGoldPcsBinding.appendBound opening (role 0) firstRoot query firstValue
          let indices ← checkOpeningReaders captured opening firstBound firstOpening
          let workers := dir / "opening-workers.bin"
          if ← workers.pathExists then
            checkOpeningWorkers workers firstOpening firstRoot indices
      else
        IO.println s!"Lean matched all {phase.pending.input.length} bytes of the native first challenge."
        let (final,observations,readers,volume) ← checkReaders (dir / "zerocheck-readers.bin") phase.pending.input before shape proof.payload.hadamard.zero
        let .failed _ := final.inner.control | throw (IO.userError "modeled Hadamard zerocheck did not reject")
        IO.println s!"Lean matched all {observations} SHAKE observations across {readers} readers through zerocheck rejection."
        IO.println s!"Modeled zerocheck oracle work: {volume}."
    else throw (IO.userError "unexpected Hadamard source counts")
  else throw (IO.userError "unexpected number of role contexts")

private def readSetup (file : System.FilePath) : IO ConstructedGoldPbsExternalSetup.Roots := do
  let bytes ← readInput file
  let some roots := ConstructedGoldPbsExternalSetup.decodePublicSetup bytes
    | throw (IO.userError "public setup differs from the calibrated deployment format")
  return roots

def main (args : List String) : IO Unit := do
  if let ["--check-setup", path] := args then
    let _ ← readSetup path
    return
  let [path] := args | throw (IO.userError "expected a vector directory")
  let dir : System.FilePath := path
  let descriptor ← readInput (dir / "descriptor.bin")
  let expected := NativeGoldProfileConstruction.description ClassicalGoldRoleBundleExists.calibrated
  unless descriptor == NativeGoldProfileWire.profileCodec.encode expected do
    throw (IO.userError "descriptor differs from the Lean 544-query profile")
  let .ok plans := ClassicalGoldDescriptor.prepare expected.specification | throw (IO.userError "invalid calibrated role plans")
  for i in List.finRange 4 do
    let header := (plans.at i).header
    let requested := (2^header.leftVariables.val * header.width.val) * header.width.val
    IO.println s!"HB_OPENING_ALLOWANCE {requested} {ConstructedGoldPbsExternalRetryRisk.attempts requested}"
  let roots ← readSetup (dir / "setup.bin")
  let id := roots.id
  let setup := ConstructedGoldPbsExternalSetup.publicSetup roots
  let transformRole := (plans.at 0).header
  let some (_,digits) := NativeGoldPbsValidation.decomposition setup.config | throw (IO.userError "invalid decomposition geometry")
  let linearSources := 2 * digits.val + 2
  let some accumulator := NativeGoldAccumulatorWire.construct setup.config.n setup.config.lwe
    | throw (IO.userError "invalid accumulator geometry")
  let rowVariables := NativeGoldAccumulatorWire.rowVariables accumulator
  IO.println s!"HB_ACCUMULATOR_LAYOUT {accumulator.polynomialSize.val} {accumulator.rounds.val} {accumulator.paddedRounds.val} {rowVariables} {transformRole.numVariables.val} {transformRole.width.val}"
  let finalRole := (plans.at 2).header
  let some switchDigits := NativeGoldKeySwitchWire.digits setup.ks.config | throw (IO.userError "invalid key switch radix")
  let finalPolys := 2^finalRole.numVariables.val * finalRole.width.val / setup.ks.config.n.val
  let finalMatrix := 2^finalRole.leftVariables.val * finalRole.width.val * finalRole.width.val
  IO.println s!"HB_SWITCH_INPUT_LAYOUT {switchDigits.val} {switchDigits.val+1} {finalRole.numVariables.val} {finalRole.width.val} {finalMatrix} {finalPolys}"
  let keyProduct := ConstructedGoldPbsExternalKeySwitchProductZeroCost.calibratedProductShape
  unless keyProduct.numVariables == finalRole.numVariables && keyProduct.width == finalRole.width &&
      keyProduct.numFactors.val == 2*switchDigits.val+1 do
    throw (IO.userError "key product dimensions differ from the public key-switch shape")
  let some keyDegrees := NativeGoldPackedZeroPreflight.metadata keyProduct | throw (IO.userError "invalid key product degrees")
  IO.println s!"HB_KEY_PRODUCT_LAYOUT {keyProduct.numVariables.val} {keyProduct.width.val} {keyProduct.numFactors.val} {keyProduct.terms.val.length} {keyDegrees.degree} {keyDegrees.tailDegree}"
  let some finalConfig := NativeGoldKeySwitchWire.decomposition setup.ks.config | throw (IO.userError "invalid final radix config")
  let some finalRelations := NativeGoldRadixConstruction.relations finalConfig | throw (IO.userError "invalid final linear relations")
  let some finalRequests := NativeGoldRadixConstruction.requests finalConfig | throw (IO.userError "invalid final lookup requests")
  let borrows := switchDigits.val+1
  let registry := switchDigits.val+borrows
  IO.println s!"HB_KEY_LINEAR_LAYOUT {switchDigits.val} {borrows} {registry+1} {registry} {finalRelations.val.length} {finalRequests.val.length} {finalConfig.logicalLength.val} {finalRole.numVariables.val} {finalRole.width.val}"
  let helper := (plans.at 3).header
  let rows := 2 * NativeGoldPbsDigits.radix finalConfig.bits
  unless finalRequests.val.all (fun request => request.config.table.val.length == rows && request.sourceSlots.val.length == 3) do
    throw (IO.userError "invalid final comparison tables")
  let helperMatrix := 2^helper.leftVariables.val * helper.width.val * helper.width.val
  IO.println s!"HB_KEY_BODY_LAYOUT {finalRequests.val.length} {rows} {registry} {helper.numVariables.val} {helperMatrix} {finalConfig.repetitions.val}"
  let product := ConstructedGoldPbsExternalMonomialZeroCost.calibratedProductShape
  unless product.numVariables == transformRole.numVariables && product.width == transformRole.width do
    throw (IO.userError "public role dimensions differ from the calibrated monomial product")
  let some metadata := NativeGoldPackedZeroPreflight.metadata product | throw (IO.userError "invalid monomial product shape")
  IO.println s!"HB_MONOMIAL_LAYOUT {product.numVariables.val} {product.width.val} {product.numFactors.val} {product.terms.val.length} {metadata.degree} {metadata.tailDegree}"
  IO.println s!"HB_RADIX_LAYOUT {digits.val} {transformRole.width.val} {transformRole.numVariables.val} {linearSources} {ConstructedGoldPbsExternalRetryRisk.attempts transformRole.width.val}"
  let polyCount := 2^transformRole.numVariables.val * transformRole.width.val / setup.config.n.val
  if fits : polyCount < 2^64 then
    let shape : NativeGoldNttRelationWire.Shape := ⟨setup.config.n,transformRole.width,⟨polyCount,fits⟩⟩
    let rows := shape.width.val * NativeGoldNttRelationWire.rowVariables shape
    let rounds := NativeGoldNttRelationWire.coefficientVariables shape
    let matrix := 2^transformRole.leftVariables.val * shape.width.val * shape.width.val
    IO.println s!"HB_NTT_BATCH {matrix} {ConstructedGoldPbsExternalRetryRisk.attempts matrix}"
    IO.println s!"HB_NTT_LAYOUT {rows} {shape.width.val} {rounds} {ConstructedGoldPbsExternalRetryRisk.attempts rows} {ConstructedGoldPbsExternalRetryRisk.attempts shape.width.val}"
  else throw (IO.userError "transform dimensions exceed the native word size")
  let statementBytes ← readInput (dir / "statement.bin")
  let statement ← canonical statementCodec statementBytes "statement"
  unless [statement.leftA,statement.rightA,statement.outputA].all (fun v => v.val.length == 728) do
    throw (IO.userError "unexpected ciphertext dimension")
  let sample := dir / "wire-sample.bin"
  unless ← sample.pathExists do
    IO.println "Lean matched the calibrated descriptor and round-tripped the public setup and statement."
    return
  let proofBytes ← readInput sample
  let request := statementCodec.encode statement ++ proofBytes
  let parse := ConstructedGoldPbsExternalPacketCodec.decodeFiles ()
  unless (parse (statementBytes ++ proofBytes.take 1) (proofBytes.drop 1)).isNone &&
      (parse statementBytes.dropLast (statementBytes.getLast?.toList ++ proofBytes)).isNone do
    throw (IO.userError "accepted a shifted statement/proof boundary")
  let some p := parse statementBytes proofBytes |
    throw (IO.userError "failed to decode the compact Rust proof")
  let h := p.proof.payload
  unless p.statement == statement && (List.ofFn p.proof.profileId).all (· == 0x5a) &&
      p.proof.protocolVersion.val == 12 && h.sources.finalAccumulator.val == [251,65536] &&
      NativeLookupRequestWire.Table.values h.hadamard.zero.first == [[17]] && NativeLookupRequestWire.Table.values h.hadamard.values == [[31]] &&
      h.ntt.val.map (·.coefficients.values) == [[[43]]] &&
      h.decomposition.val.map (·.comparisons.multiplicities.groups.values) == [[[53]]] &&
      p.accumulator.values.val.map (·.values) == [[[67]]] && p.monomial.values.values == [[79]] &&
      p.switching.inputOpening.test.val == [83] && p.switching.decomposition.comparisons.sources.values == [[97]] &&
      p.switching.extraction.value.val.map Fin.val == [2^64-1] do
    throw (IO.userError "compact Rust proof fields differ")
  let overlong := statementCodec.encode statement ++ proofBytes.take 64 ++ [251,12,0] ++ proofBytes.drop 65
  unless (ConstructedGoldPbsExternalPacketCodec.decode () overlong).isNone &&
      (ConstructedGoldPbsExternalPacketCodec.decode () request.dropLast).isNone &&
      (ConstructedGoldPbsExternalPacketCodec.decode () (request ++ [0])).isNone do
    throw (IO.userError "accepted a truncated or trailing request")
  IO.println "Lean matched the public fixture, decoded the compact Rust proof and rejected all three framing mutations."
  checkFirstChallenge dir expected id setup statement false
  checkFirstChallenge dir expected id setup statement true
