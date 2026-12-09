namespace HasteBootsExtractedStatement
open FormalProof4FHE.HasteBoots
open Aeneas Aeneas.Std Result

private theorem sequential_byte_reads (count : Nat) (input : InputIndexedOracle.Input) :
    NativePrefixCodec.readCount NativeByteCodec.byte count input =
      if count ≤ input.length then some (input.take count,input.drop count) else none := by
  induction count generalizing input with
  | zero => simp [NativePrefixCodec.readCount]
  | succ count ih =>
    cases input with
    | nil => simp [NativePrefixCodec.readCount,NativeByteCodec.byte]
    | cons byte rest =>
      change (NativePrefixCodec.readCount NativeByteCodec.byte count rest).map
        (fun p => (byte :: p.1,p.2)) = _
      rw [ih]
      simp only [List.length_cons,Nat.succ_le_succ_iff,List.take_succ_cons,List.drop_succ_cons]
      split <;> rfl

private theorem sequential_byte_halves (n m : Nat) (input : InputIndexedOracle.Input) :
    (do let (left,rest) ← NativePrefixCodec.readCount NativeByteCodec.byte n input
        let (right,tail) ← NativePrefixCodec.readCount NativeByteCodec.byte m rest
        pure (left ++ right,tail)) =
      NativePrefixCodec.readCount NativeByteCodec.byte (n+m) input := by
  simp only [sequential_byte_reads]
  by_cases first : n ≤ input.length
  · by_cases enough : m ≤ (input.drop n).length
    · have room : m ≤ input.length - n := by simpa only [List.length_drop] using enough
      have total : n+m ≤ input.length := by omega
      simp [first,room,total,List.take_add,List.drop_drop]
    · have room : ¬ m ≤ input.length - n := by simpa only [List.length_drop] using enough
      have total : ¬ n+m ≤ input.length := by omega
      simp [first,room,total]
  · have total : ¬ n+m ≤ input.length := by omega
    simp [first,total]

/-- The audited Digest512 visitor reads two arrays of 32 raw bytes and
concatenates them in order. This is the fixed digest codec on every input,
including short inputs. -/
theorem typed_digest_deserialization (input : InputIndexedOracle.Input) :
    (do let (left,rest) ← NativePrefixCodec.readCount NativeByteCodec.byte 32 input
        let (right,tail) ← NativePrefixCodec.readCount NativeByteCodec.byte 32 rest
        pure (left ++ right,tail)) =
      (NativeByteCodec.digest.read input).map (fun (digest,tail) => (List.ofFn digest,tail)) := by
  rw [sequential_byte_halves,sequential_byte_reads]
  by_cases fits : 64 ≤ input.length
  · have width : (input.take 64).length = 64 := by simp [fits]
    simp only [NativeByteCodec.digest,NativeByteCodec.fixed,width,dite_true,Option.map_some,ite_eq_left fits]
    congr 2
    apply List.ext_getElem
    · simp [width]
    · intro j _ _
      simp only [List.getElem_ofFn]
  · simp [NativeByteCodec.digest,NativeByteCodec.fixed,fits]

/-- The native u32 decoder accepts only the one-, three-, and five-byte
varint forms. The structural bits codec also admits an eight-byte payload
when its decoded value fits, so retain the native discriminant check. -/
def typedVersionRead (input : InputIndexedOracle.Input) :
    Option (NativeGoldPbsDigits.Bits × InputIndexedOracle.Input) :=
  if (input.headD 0).val < 253 then NativeGoldPbsSetupWire.bitsCodec.read input else none

theorem typed_version_canonical (version : NativeGoldPbsDigits.Bits)
    (suffix : InputIndexedOracle.Input) :
    typedVersionRead (NativeGoldPbsSetupWire.bitsCodec.encode version ++ suffix) =
      some (version,suffix) := by
  have tag : ((NativeGoldPbsSetupWire.bitsCodec.encode version ++ suffix).headD 0).val < 253 := by
    change ((NativeUsizeMessage.encode (NativeGoldPbsSetupWire.bitsWord version) ++ suffix).headD 0).val < 253
    unfold NativeUsizeMessage.encode
    have fits := version.isLt
    change version.val < 2^32 at fits
    simp only [NativeGoldPbsSetupWire.bitsWord, Fin.val_mk]
    by_cases small : version.val < 251
    · simpa [small] using (show version.val < 253 by omega)
    · by_cases medium : version.val < 65536
      · simp [small,medium]
      · simp [small,medium]
  rw [typedVersionRead,ite_eq_left tag,NativeGoldPbsSetupWire.bitsCodec.read_encode]

/-- The audited typed readers recover the profile digest and version in wire
order and leave exactly the rest of the proof unread on canonical headers. -/
theorem typed_proof_header_canonical (digest : NativeRootMessage.Digest)
    (version : NativeGoldPbsDigits.Bits) (suffix : InputIndexedOracle.Input) :
    (do let input := NativeByteCodec.digest.encode digest ++
           (NativeGoldPbsSetupWire.bitsCodec.encode version ++ suffix)
        let (bytes,rest) ← (do
          let (left,middle) ← NativePrefixCodec.readCount NativeByteCodec.byte 32 input
          let (right,tail) ← NativePrefixCodec.readCount NativeByteCodec.byte 32 middle
          pure (left ++ right, tail))
        let (decoded,tail) ← typedVersionRead rest
        pure ((bytes,decoded),tail)) = some ((List.ofFn digest,version),suffix) := by
  simp only [typed_digest_deserialization,NativeByteCodec.digest_prefix,Option.map_some]
  change (do let (decoded,tail) ← typedVersionRead
                  (NativeGoldPbsSetupWire.bitsCodec.encode version ++ suffix)
             pure ((List.ofFn digest,decoded),tail)) = _
  rw [typed_version_canonical]
  rfl

/-- Serde's sequence visitor reads one element for each slot provided by
bincode. The state is the unread suffix of the slice. -/
private def typedElements {A : Type}
    (read : InputIndexedOracle.Input → Option (A × InputIndexedOracle.Input)) :
    Nat → InputIndexedOracle.Input → Option (List A × InputIndexedOracle.Input)
  | 0, input => some ([],input)
  | n + 1, input => do
    let (value,rest) ← read input
    let (values,tail) ← typedElements read n rest
    pure (value :: values,tail)

private theorem typedElements_canonical {A B : Type} (codec : NativePrefixCodec.Codec A)
    (represent : A → B)
    (read : InputIndexedOracle.Input → Option (B × InputIndexedOracle.Input))
    (element : ∀ value suffix, read (codec.encode value ++ suffix) = some (represent value,suffix))
    (values : List A) (suffix : InputIndexedOracle.Input) :
    typedElements read values.length (values.flatMap codec.encode ++ suffix) =
      some (values.map represent,suffix) := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,typedElements,element]
    change (do let (items,tail) ← typedElements read values.length (values.flatMap codec.encode ++ suffix)
               pure (represent value :: items,tail)) = _
    rw [ih]
    rfl

private def typedSequence {A : Type}
    (read : InputIndexedOracle.Input → Option (A × InputIndexedOracle.Input))
    (input : InputIndexedOracle.Input) : Option (List A × InputIndexedOracle.Input) := do
  let (count,rest) ← NativePrefixCodec.usize.read input
  typedElements read count.val rest

/-- Successful typed vector decoding preserves the audited prefix count. -/
theorem typedSequence_count_prefix64 {A : Type}
    (read : InputIndexedOracle.Input → Option (A × InputIndexedOracle.Input))
    (input suffix : InputIndexedOracle.Input) (values : List A)
    (decoded : typedSequence read input = some (values, suffix)) :
    ∃ rest, NativeIntegerPrefix.readCountPrefix64 input = some (values.length, rest) := by
  have lengthOfElements (count : Nat) (bytes tail : InputIndexedOracle.Input) (items : List A)
      (result : typedElements read count bytes = some (items, tail)) : items.length = count := by
    induction count generalizing bytes tail items with
    | zero =>
      have equal := Option.some.inj result
      have empty : ([] : List A) = items := congrArg Prod.fst equal
      rw [← empty]
      rfl
    | succ count ih =>
      cases itemRead : read bytes with
      | none => simp [typedElements, itemRead] at result
      | some next =>
        obtain ⟨item, remaining⟩ := next
        cases decodedTail : typedElements read count remaining with
        | none => simp [typedElements, itemRead, decodedTail] at result
        | some decodedTailResult =>
          obtain ⟨rest, final⟩ := decodedTailResult
          have equal : (item :: rest, final) = (items, tail) := by
            simpa [typedElements, itemRead, decodedTail] using result
          have itemsEq : item :: rest = items := congrArg Prod.fst equal
          rw [← itemsEq, List.length_cons, ih remaining final rest decodedTail]
  unfold typedSequence at decoded
  rw [NativePrefixCodec.usize_read_eq_count_prefix64] at decoded
  cases parsedCount : NativeIntegerPrefix.readCountPrefix64 input with
  | none => simp [parsedCount] at decoded
  | some parsed =>
    obtain ⟨count, rest⟩ := parsed
    by_cases fits : count < 2^64
    · have result : typedElements read count rest = some (values, suffix) := by
        simpa only [parsedCount, Option.bind_some, dite_eq_left fits, Bind.bind] using decoded
      exact ⟨rest, by rw [lengthOfElements count rest suffix values result]⟩
    · simp [parsedCount, show ¬count < 18446744073709551616 from fits] at decoded

private theorem typedSequence_canonical {A B : Type} (codec : NativePrefixCodec.Codec A)
    (represent : A → B)
    (read : InputIndexedOracle.Input → Option (B × InputIndexedOracle.Input))
    (element : ∀ value suffix, read (codec.encode value ++ suffix) = some (represent value,suffix))
    (values : NativePrefixCodec.Vector A) (suffix : InputIndexedOracle.Input) :
    typedSequence read ((NativePrefixCodec.vector codec).encode values ++ suffix) =
      some (values.val.map represent,suffix) := by
  change typedSequence read
    ((NativePrefixCodec.usize.encode ⟨values.val.length,values.property⟩ ++
      values.val.flatMap codec.encode) ++ suffix) = _
  rw [List.append_assoc,typedSequence,NativePrefixCodec.usize.read_encode]
  exact typedElements_canonical codec represent read element values.val suffix

private def typedDigestRead (input : InputIndexedOracle.Input) :
    Option (List InputIndexedOracle.Byte × InputIndexedOracle.Input) := do
  let (left,rest) ← NativePrefixCodec.readCount NativeByteCodec.byte 32 input
  let (right,tail) ← NativePrefixCodec.readCount NativeByteCodec.byte 32 rest
  pure (left ++ right,tail)

/-- Each canonical commitment vector yields the typed digest bytes in order
and leaves the next field at exactly the modeled cursor. -/
theorem typed_commitments_canonical (roots : NativePrefixCodec.Vector NativeRootMessage.Digest)
    (suffix : InputIndexedOracle.Input) :
    typedSequence typedDigestRead (NativeGoldPbsSetupWire.rootsCodec.encode roots ++ suffix) =
      some (roots.val.map List.ofFn,suffix) := by
  have element (value : NativeRootMessage.Digest) (tail : InputIndexedOracle.Input) :
      typedDigestRead (NativeByteCodec.digest.encode value ++ tail) =
        some (List.ofFn value,tail) := by
    unfold typedDigestRead
    rw [typed_digest_deserialization,NativeByteCodec.digest_prefix]
    rfl
  exact typedSequence_canonical NativeByteCodec.digest List.ofFn typedDigestRead element roots suffix

private def typedSources (input : InputIndexedOracle.Input) := do
  let (coefficients,rest) ← typedSequence typedDigestRead input
  let (evaluations,rest) ← typedSequence typedDigestRead rest
  let (inputs,rest) ← typedSequence typedDigestRead rest
  let (accumulators,rest) ← typedSequence typedDigestRead rest
  let (finalAccumulator,rest) ← typedSequence NativePrefixCodec.usize.read rest
  pure ((coefficients,evaluations,inputs,accumulators,finalAccumulator),rest)

private def sourceFields (sources : NativeGoldPbsSetupWire.Sources) :=
  (sources.coefficients.val.map List.ofFn,sources.evaluations.val.map List.ofFn,
    sources.inputs.val.map List.ofFn,sources.accumulators.val.map List.ofFn,
    sources.finalAccumulator.val)

/-- The four commitment vectors and final accumulator words are read in
struct-field order, up to the start of the Hadamard proof. -/
theorem typed_proof_sources_canonical (sources : NativeGoldPbsSetupWire.Sources)
    (suffix : InputIndexedOracle.Input) :
    typedSources (NativeGoldPbsSetupWire.sourceCodec.encode sources ++ suffix) =
      some (sourceFields sources,suffix) := by
  have words (tail : InputIndexedOracle.Input) :
      typedSequence NativePrefixCodec.usize.read
        (NativeGoldPbsSetupWire.wordsCodec.encode sources.finalAccumulator ++ tail) =
          some (sources.finalAccumulator.val,tail) := by
    simpa only [List.map_id,NativeGoldPbsSetupWire.wordsCodec] using
      typedSequence_canonical NativePrefixCodec.usize id NativePrefixCodec.usize.read
        NativePrefixCodec.usize.read_encode sources.finalAccumulator tail
  have wire : NativeGoldPbsSetupWire.sourceCodec.encode sources =
      NativeGoldPbsSetupWire.rootsCodec.encode sources.coefficients ++
      (NativeGoldPbsSetupWire.rootsCodec.encode sources.evaluations ++
      (NativeGoldPbsSetupWire.rootsCodec.encode sources.inputs ++
      (NativeGoldPbsSetupWire.rootsCodec.encode sources.accumulators ++
        NativeGoldPbsSetupWire.wordsCodec.encode sources.finalAccumulator))) := rfl
  simp only [wire,List.append_assoc,typedSources,typed_commitments_canonical,Bind.bind,Option.bind,words]
  rfl

private abbrev TypedRead (A : Type) :=
  InputIndexedOracle.Input → Option (A × InputIndexedOracle.Input)

private def typedPair {A B : Type} (first : TypedRead A) (second : TypedRead B) :
    TypedRead (A × B) := fun input => do
  let (a,rest) ← first input
  let (b,tail) ← second rest
  pure ((a,b),tail)

private theorem typedPair_canonical {A B C D : Type}
    (left : NativePrefixCodec.Codec A) (right : NativePrefixCodec.Codec B)
    (reprLeft : A → C) (reprRight : B → D) (first : TypedRead C) (second : TypedRead D)
    (readLeft : ∀ a tail, first (left.encode a ++ tail) = some (reprLeft a,tail))
    (readRight : ∀ b tail, second (right.encode b ++ tail) = some (reprRight b,tail))
    (a : A) (b : B) (suffix : InputIndexedOracle.Input) :
    typedPair first second ((left.encode a ++ right.encode b) ++ suffix) =
      some ((reprLeft a,reprRight b),suffix) := by
  simp only [List.append_assoc,typedPair,readLeft,Bind.bind,Option.bind,readRight]
  rfl

private abbrev typedRow := typedSequence NativePrefixCodec.usize.read
private abbrev typedRows := typedSequence typedRow

private theorem typedRow_canonical (row : NativeGoldPackedZeroWire.Row) (suffix : InputIndexedOracle.Input) :
    typedRow (NativeGoldPackedZeroWire.rowCodec.encode row ++ suffix) = some (row.val,suffix) := by
  simpa only [NativeGoldPackedZeroWire.rowCodec,List.map_id] using
    typedSequence_canonical NativePrefixCodec.usize id NativePrefixCodec.usize.read
      NativePrefixCodec.usize.read_encode row suffix

private theorem typedRows_canonical (rows : NativeGoldPackedZeroWire.First) (suffix : InputIndexedOracle.Input) :
    typedRows (NativeGoldPackedZeroWire.firstCodec.encode rows ++ suffix) =
      some (rows.val.map Subtype.val,suffix) :=
  typedSequence_canonical NativeGoldPackedZeroWire.rowCodec Subtype.val typedRow
    typedRow_canonical rows suffix

/-- The nested Goldilocks vectors in the Hadamard zero-check recover the raw
words in their original order and leave the terminal-value vectors unread. -/
theorem typed_hadamard_zero_canonical (zero : NativeGoldPackedZeroWire.Instance)
    (suffix : InputIndexedOracle.Input) :
    typedPair typedRows typedRows (NativeGoldPackedZeroWire.instanceCodec.encode zero ++ suffix) =
      some ((zero.first.val.map Subtype.val,zero.rest.val.map Subtype.val),suffix) := by
  rw [NativeGoldPackedZeroWire.instance_encode]
  exact typedPair_canonical NativeGoldPackedZeroWire.firstCodec NativeGoldPackedZeroWire.firstCodec
    (fun rows => rows.val.map Subtype.val) (fun rows => rows.val.map Subtype.val)
    typedRows typedRows typedRows_canonical typedRows_canonical zero.first zero.rest suffix

private abbrev typedColumn := typedPair typedRow (typedSequence typedDigestRead)

private def columnFields (column : NativeGoldColumnAuthentication.Column) :=
  (column.values.val,column.path.val.map List.ofFn)

private theorem typedColumn_canonical (column : NativeGoldColumnAuthentication.Column)
    (suffix : InputIndexedOracle.Input) :
    typedColumn (NativeGoldColumnAuthentication.columnCodec.encode column ++ suffix) =
      some (columnFields column,suffix) := by
  change typedColumn ((NativeGoldPackedZeroWire.rowCodec.encode column.values ++
    NativeGoldPbsSetupWire.rootsCodec.encode column.path) ++ suffix) = _
  exact typedPair_canonical NativeGoldPackedZeroWire.rowCodec NativeGoldPbsSetupWire.rootsCodec
    Subtype.val (fun roots => roots.val.map List.ofFn) typedRow (typedSequence typedDigestRead)
    typedRow_canonical typed_commitments_canonical column.values column.path suffix

private abbrev typedColumns := typedSequence typedColumn

private theorem typedColumns_canonical (columns : NativePrefixCodec.Vector NativeGoldColumnAuthentication.Column)
    (suffix : InputIndexedOracle.Input) :
    typedColumns ((NativePrefixCodec.vector NativeGoldColumnAuthentication.columnCodec).encode columns ++ suffix) =
      some (columns.val.map columnFields,suffix) :=
  typedSequence_canonical NativeGoldColumnAuthentication.columnCodec columnFields
    typedColumn typedColumn_canonical columns suffix

private abbrev typedOpening := typedPair typedRow (typedPair typedRow typedColumns)

private def openingFields (opening : NativeGoldPcsOpening.Opening) :=
  (opening.test.val,opening.evaluation.val,opening.columns.val.map columnFields)

private theorem typedOpening_canonical (opening : NativeGoldPcsOpening.Opening)
    (suffix : InputIndexedOracle.Input) :
    typedOpening (NativeGoldPcsOpening.codec.encode opening ++ suffix) =
      some (openingFields opening,suffix) := by
  rw [NativeGoldPcsOpening.encode]
  change typedOpening ((NativeGoldPackedZeroWire.rowCodec.encode opening.test ++
    (NativeGoldPackedZeroWire.rowCodec.encode opening.evaluation ++
      (NativePrefixCodec.vector NativeGoldColumnAuthentication.columnCodec).encode opening.columns)) ++ suffix) = _
  simp only [List.append_assoc,typedOpening,typedPair,typedRow_canonical,typedColumns_canonical,Bind.bind,Option.bind]
  rfl

/-- The typed Hadamard reader recovers the zero-check, terminal values and
ordered openings, preserving each raw field word and path digest. -/
theorem typed_hadamard_canonical (proof : NativeGoldRelationVerification.Proof)
    (suffix : InputIndexedOracle.Input) :
    typedPair (typedPair typedRows typedRows) (typedPair typedRows (typedSequence typedOpening))
      (ConstructedGoldPbsExternalPacketCodec.relationCodec.encode proof ++ suffix) =
      some (((proof.zero.first.val.map Subtype.val,proof.zero.rest.val.map Subtype.val),
        proof.values.val.map Subtype.val,proof.openings.val.map openingFields),suffix) := by
  have body := typedPair_canonical NativeGoldPackedZeroWire.firstCodec
    (NativePrefixCodec.vector NativeGoldPcsOpening.codec)
    (fun rows => rows.val.map Subtype.val) (fun openings => openings.val.map openingFields)
    typedRows (typedSequence typedOpening) typedRows_canonical
    (typedSequence_canonical NativeGoldPcsOpening.codec openingFields typedOpening typedOpening_canonical)
    proof.values proof.openings suffix
  rw [List.append_assoc] at body
  change typedPair (typedPair typedRows typedRows) (typedPair typedRows (typedSequence typedOpening))
    ((NativeGoldPackedZeroWire.instanceCodec.encode proof.zero ++
      (NativeGoldPackedZeroWire.firstCodec.encode proof.values ++
        (NativePrefixCodec.vector NativeGoldPcsOpening.codec).encode proof.openings)) ++ suffix) = _
  rw [List.append_assoc,typedPair,typed_hadamard_zero_canonical]
  simp only [List.append_assoc,Bind.bind,Option.bind,body]
  rfl

private abbrev typedBatchOpening := typedPair typedRow (typedPair typedRows typedColumns)

private def batchOpeningFields (opening : NativeGoldBatchOpening.Opening) :=
  (opening.test.val,opening.evaluations.val.map Subtype.val,opening.columns.val.map columnFields)

private theorem typedBatchOpening_canonical (opening : NativeGoldBatchOpening.Opening)
    (suffix : InputIndexedOracle.Input) :
    typedBatchOpening (NativeGoldBatchOpening.codec.encode opening ++ suffix) =
      some (batchOpeningFields opening,suffix) := by
  change typedBatchOpening ((NativeGoldPackedZeroWire.rowCodec.encode opening.test ++
    (NativeGoldPackedZeroWire.firstCodec.encode opening.evaluations ++
      (NativePrefixCodec.vector NativeGoldColumnAuthentication.columnCodec).encode opening.columns)) ++ suffix) = _
  simp only [List.append_assoc,typedBatchOpening,typedPair,typedRow_canonical,typedRows_canonical,
    typedColumns_canonical,Bind.bind,Option.bind]
  rfl

private def typedNtt (input : InputIndexedOracle.Input) := do
  let (coefficients,rest) ← typedRows input
  let (evaluations,rest) ← typedRows rest
  let (coefficientOpening,rest) ← typedBatchOpening rest
  let (evaluationOpening,rest) ← typedBatchOpening rest
  pure ((coefficients,evaluations,coefficientOpening,evaluationOpening),rest)

private def nttFields (proof : NativeGoldNttRelationWire.Proof) :=
  (proof.coefficients.val.map Subtype.val,proof.evaluations.val.map Subtype.val,
    batchOpeningFields proof.coefficientOpening,batchOpeningFields proof.evaluationOpening)

private theorem typedNtt_canonical (proof : NativeGoldNttRelationWire.Proof)
    (suffix : InputIndexedOracle.Input) :
    typedNtt (NativeGoldNttRelationWire.proofCodec.encode proof ++ suffix) =
      some (nttFields proof,suffix) := by
  change typedNtt ((NativeGoldPackedZeroWire.firstCodec.encode proof.coefficients ++
    (NativeGoldPackedZeroWire.firstCodec.encode proof.evaluations ++
      (NativeGoldBatchOpening.codec.encode proof.coefficientOpening ++
        NativeGoldBatchOpening.codec.encode proof.evaluationOpening))) ++ suffix) = _
  simp only [List.append_assoc,typedNtt,typedRows_canonical,typedBatchOpening_canonical,Bind.bind,Option.bind]
  rfl

/-- A canonical NTT child vector recovers every folded row and both batch
openings per child, leaving the decomposition vector unread. -/
theorem typed_ntt_children_canonical (proofs : NativePrefixCodec.Vector NativeGoldNttRelationWire.Proof)
    (suffix : InputIndexedOracle.Input) :
    typedSequence typedNtt ((NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec).encode proofs ++ suffix) =
      some (proofs.val.map nttFields,suffix) :=
  typedSequence_canonical NativeGoldNttRelationWire.proofCodec nttFields typedNtt typedNtt_canonical proofs suffix

/-- The typed extension visitor succeeds when all three coordinate slots
were present and its final sequence probe reports no fourth slot. -/
private def typedExtension (input : InputIndexedOracle.Input) := do
  let (words,rest) ← typedRow input
  if words.length = 3 then some (words,rest) else none

theorem typed_extension_canonical (value : NativeFieldWire.GoldExtension) (suffix : InputIndexedOracle.Input) :
    typedExtension (NativeScalarBatchWire.goldCodec.encode value ++ suffix) =
      some (List.ofFn value,suffix) := by
  have size : (List.ofFn value).length < 2^64 := by simp
  change typedExtension
    (NativeGoldPackedZeroWire.rowCodec.encode ⟨List.ofFn value,size⟩ ++ suffix) = _
  rw [typedExtension,typedRow_canonical]
  simp [Bind.bind,Option.bind]

private abbrev typedScalarMessage := typedSequence typedExtension
private abbrev typedScalarInstance := typedSequence typedScalarMessage

private def scalarMessageFields (message : NativeScalarBatchWire.Message) :=
  message.evaluations.val.map List.ofFn

private theorem typedScalarMessage_canonical (message : NativeScalarBatchWire.Message)
    (suffix : InputIndexedOracle.Input) :
    typedScalarMessage (NativeScalarBatchWire.messageCodec.encode message ++ suffix) =
      some (scalarMessageFields message,suffix) :=
  typedSequence_canonical NativeScalarBatchWire.goldCodec List.ofFn
    typedExtension typed_extension_canonical message.evaluations suffix

private theorem typedScalarInstance_canonical (instanceProof : NativeScalarBatchPreflight.Instance)
    (suffix : InputIndexedOracle.Input) :
    typedScalarInstance (ScalarProofFraming.instanceCodec.encode instanceProof ++ suffix) =
      some (instanceProof.val.map scalarMessageFields,suffix) :=
  typedSequence_canonical NativeScalarBatchWire.messageCodec scalarMessageFields
    typedScalarMessage typedScalarMessage_canonical instanceProof suffix

/-- The scalar batch preserves instance, round, evaluation and coordinate
order, leaving the lookup source values unread. -/
theorem typed_scalar_batch_canonical (proof : NativeScalarBatchPreflight.Proof)
    (suffix : InputIndexedOracle.Input) :
    typedSequence typedScalarInstance (ScalarProofFraming.proofCodec.encode proof ++ suffix) =
      some (proof.val.map (fun instanceProof => instanceProof.val.map scalarMessageFields),suffix) :=
  typedSequence_canonical ScalarProofFraming.instanceCodec (fun instanceProof => instanceProof.val.map scalarMessageFields)
    typedScalarInstance typedScalarInstance_canonical proof suffix

private abbrev typedOpenings := typedSequence typedOpening
private abbrev typedBatchOpenings := typedSequence typedBatchOpening
private abbrev typedExtensions := typedSequence typedExtension

private theorem typedOpenings_canonical (values : NativePrefixCodec.Vector NativeGoldPcsOpening.Opening)
    (suffix : InputIndexedOracle.Input) :
    typedOpenings ((NativePrefixCodec.vector NativeGoldPcsOpening.codec).encode values ++ suffix) =
      some (values.val.map openingFields,suffix) :=
  typedSequence_canonical NativeGoldPcsOpening.codec openingFields typedOpening typedOpening_canonical values suffix

private theorem typedBatchOpenings_canonical (values : NativePrefixCodec.Vector NativeGoldBatchOpening.Opening)
    (suffix : InputIndexedOracle.Input) :
    typedBatchOpenings ((NativePrefixCodec.vector NativeGoldBatchOpening.codec).encode values ++ suffix) =
      some (values.val.map batchOpeningFields,suffix) :=
  typedSequence_canonical NativeGoldBatchOpening.codec batchOpeningFields typedBatchOpening typedBatchOpening_canonical values suffix

private theorem typedExtensions_canonical (values : NativePrefixCodec.Vector NativeFieldWire.GoldExtension)
    (suffix : InputIndexedOracle.Input) :
    typedExtensions ((NativePrefixCodec.vector NativeScalarBatchWire.goldCodec).encode values ++ suffix) =
      some (values.val.map List.ofFn,suffix) :=
  typedSequence_canonical NativeScalarBatchWire.goldCodec List.ofFn typedExtension typed_extension_canonical values suffix

private def typedLookup (input : InputIndexedOracle.Input) := do
  let (multiplicities,rest) ← typedRows input
  let (roots,rest) ← typedSequence typedDigestRead rest
  let (algebra,rest) ← typedSequence typedScalarInstance rest
  let (sources,rest) ← typedRows rest
  let (helpers,rest) ← typedExtensions rest
  let (sourceOpenings,rest) ← typedBatchOpenings rest
  let (helperOpenings,rest) ← typedOpenings rest
  pure ((multiplicities,roots,algebra,sources,helpers,sourceOpenings,helperOpenings),rest)

private def lookupFields (proof : SharedProofByteCodec.Proof) :=
  (proof.multiplicities.groups.val.map Subtype.val,proof.roots.val.map List.ofFn,
    proof.algebra.val.map (fun instanceProof => instanceProof.val.map scalarMessageFields),
    proof.sources.val.map Subtype.val,proof.helpers.val.map List.ofFn,
    proof.sourceOpening.val.map batchOpeningFields,proof.helperOpenings.val.map openingFields)

/-- The typed shared lookup packet preserves all seven fields and consumes
the canonical proof prefix through the final helper opening. -/
theorem typed_shared_lookup_canonical (proof : SharedProofByteCodec.Proof)
    (suffix : InputIndexedOracle.Input) :
    typedLookup (SharedProofByteCodec.codec.encode proof ++ suffix) =
      some (lookupFields proof,suffix) := by
  rw [SharedProofByteCodec.encode]
  change typedLookup ((NativeGoldPackedZeroWire.firstCodec.encode proof.multiplicities.groups ++
    (NativeGoldPbsSetupWire.rootsCodec.encode proof.roots ++
      (ScalarProofFraming.proofCodec.encode proof.algebra ++
        (NativeGoldPackedZeroWire.firstCodec.encode proof.sources ++
          ((NativePrefixCodec.vector NativeScalarBatchWire.goldCodec).encode proof.helpers ++
            ((NativePrefixCodec.vector NativeGoldBatchOpening.codec).encode proof.sourceOpening ++
              (NativePrefixCodec.vector NativeGoldPcsOpening.codec).encode proof.helperOpenings)))))) ++ suffix) = _
  simp only [List.append_assoc,typedLookup,typedRows_canonical,typed_commitments_canonical,
    typed_scalar_batch_canonical,typedExtensions_canonical,typedBatchOpenings_canonical,
    typedOpenings_canonical,Bind.bind,Option.bind]
  rfl

private abbrev typedLinear := typedPair typedRows typedOpenings

private def linearFields (proof : NativeGoldLinearWire.Proof) :=
  (proof.values.val.map Subtype.val,proof.openings.val.map openingFields)

private theorem typedLinear_canonical (proof : NativeGoldLinearWire.Proof) (suffix : InputIndexedOracle.Input) :
    typedLinear (NativeGoldLinearWire.proofCodec.encode proof ++ suffix) =
      some (linearFields proof,suffix) := by
  change typedLinear ((NativeGoldPackedZeroWire.firstCodec.encode proof.values ++
    (NativePrefixCodec.vector NativeGoldPcsOpening.codec).encode proof.openings) ++ suffix) = _
  exact typedPair_canonical NativeGoldPackedZeroWire.firstCodec
    (NativePrefixCodec.vector NativeGoldPcsOpening.codec) (fun rows => rows.val.map Subtype.val)
    (fun openings => openings.val.map openingFields) typedRows typedOpenings typedRows_canonical
    typedOpenings_canonical proof.values proof.openings suffix

private def typedRadix (input : InputIndexedOracle.Input) := do
  let (borrowRoots,rest) ← typedSequence typedDigestRead input
  let (linear,rest) ← typedLinear rest
  let (comparisons,rest) ← typedLookup rest
  pure ((borrowRoots,linear,comparisons),rest)

private def radixFields (proof : NativeGoldRadixProgram.Proof) :=
  (proof.borrowRoots.val.map List.ofFn,linearFields proof.linear,lookupFields proof.comparisons)

private theorem typedRadix_canonical (proof : NativeGoldRadixProgram.Proof) (suffix : InputIndexedOracle.Input) :
    typedRadix (ConstructedGoldPbsExternalPacketCodec.radixCodec.encode proof ++ suffix) =
      some (radixFields proof,suffix) := by
  change typedRadix ((NativeGoldPbsSetupWire.rootsCodec.encode proof.borrowRoots ++
    (NativeGoldLinearWire.proofCodec.encode proof.linear ++
      SharedProofByteCodec.codec.encode proof.comparisons)) ++ suffix) = _
  simp only [List.append_assoc,typedRadix,typed_commitments_canonical,typedLinear_canonical,
    typed_shared_lookup_canonical,Bind.bind,Option.bind]
  rfl

/-- Canonical decomposition children decode in order through the end of the
last shared comparison, leaving the accumulator proof unread. -/
theorem typed_decomposition_children_canonical
    (proofs : NativePrefixCodec.Vector NativeGoldRadixProgram.Proof) (suffix : InputIndexedOracle.Input) :
    typedSequence typedRadix ((NativePrefixCodec.vector ConstructedGoldPbsExternalPacketCodec.radixCodec).encode proofs ++ suffix) =
      some (proofs.val.map radixFields,suffix) :=
  typedSequence_canonical ConstructedGoldPbsExternalPacketCodec.radixCodec radixFields
    typedRadix typedRadix_canonical proofs suffix

private abbrev typedTables := typedSequence typedRows

private theorem typedTables_canonical
    (tables : NativePrefixCodec.Vector NativeLookupRequestWire.Table) (suffix : InputIndexedOracle.Input) :
    typedTables ((NativePrefixCodec.vector NativeLookupRequestWire.tableCodec).encode tables ++ suffix) =
      some (tables.val.map (fun table => table.val.map Subtype.val),suffix) := by
  change typedTables ((NativePrefixCodec.vector NativeGoldPackedZeroWire.firstCodec).encode tables ++ suffix) = _
  exact typedSequence_canonical NativeGoldPackedZeroWire.firstCodec (fun table => table.val.map Subtype.val)
    typedRows typedRows_canonical tables suffix

/-- The accumulator proof preserves per-source and per-query order in its
terminal values and grouped opening packets. -/
theorem typed_accumulator_canonical (proof : NativeGoldAccumulatorWire.Proof)
    (suffix : InputIndexedOracle.Input) :
    typedPair typedTables typedBatchOpenings
      (NativeGoldAccumulatorWire.proofCodec.encode proof ++ suffix) =
      some ((proof.values.val.map (fun table => table.val.map Subtype.val),
        proof.openings.val.map batchOpeningFields),suffix) := by
  change typedPair typedTables typedBatchOpenings
    (((NativePrefixCodec.vector NativeLookupRequestWire.tableCodec).encode proof.values ++
      (NativePrefixCodec.vector NativeGoldBatchOpening.codec).encode proof.openings) ++ suffix) = _
  exact typedPair_canonical (NativePrefixCodec.vector NativeLookupRequestWire.tableCodec)
    (NativePrefixCodec.vector NativeGoldBatchOpening.codec) (fun tables => tables.val.map (fun table => table.val.map Subtype.val))
    (fun openings => openings.val.map batchOpeningFields) typedTables typedBatchOpenings
    typedTables_canonical typedBatchOpenings_canonical proof.values proof.openings suffix

private theorem typedDigestRead_canonical (digest : NativeRootMessage.Digest)
    (suffix : InputIndexedOracle.Input) :
    typedDigestRead (NativeByteCodec.digest.encode digest ++ suffix) = some (List.ofFn digest,suffix) := by
  rw [typedDigestRead,typed_digest_deserialization,NativeByteCodec.digest_prefix]
  rfl

private def typedMonomial (input : InputIndexedOracle.Input) := do
  let (evaluations,rest) ← typedSequence typedDigestRead input
  let (ntt,rest) ← typedSequence typedNtt rest
  let (product,rest) ← typedPair typedRows typedRows rest
  let (values,rest) ← typedRows rest
  let (openings,rest) ← typedOpenings rest
  pure ((evaluations,ntt,product,values,openings),rest)

private def monomialFields (proof : NativeGoldMonomialWire.Proof) :=
  (proof.evaluations.val.map List.ofFn,proof.ntt.val.map nttFields,
    (proof.product.first.val.map Subtype.val,proof.product.rest.val.map Subtype.val),
    proof.values.val.map Subtype.val,proof.openings.val.map openingFields)

theorem typed_monomial_canonical (proof : NativeGoldMonomialWire.Proof)
    (suffix : InputIndexedOracle.Input) :
    typedMonomial (ConstructedGoldPbsExternalPacketCodec.monomialCodec.encode proof ++ suffix) =
      some (monomialFields proof,suffix) := by
  change typedMonomial ((NativeGoldPbsSetupWire.rootsCodec.encode proof.evaluations ++
    ((NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec).encode proof.ntt ++
      (NativeGoldPackedZeroWire.instanceCodec.encode proof.product ++
        (NativeGoldPackedZeroWire.firstCodec.encode proof.values ++
          (NativePrefixCodec.vector NativeGoldPcsOpening.codec).encode proof.openings)))) ++ suffix) = _
  simp only [List.append_assoc,typedMonomial,typed_commitments_canonical,typed_ntt_children_canonical,
    typed_hadamard_zero_canonical,typedRows_canonical,typedOpenings_canonical,Bind.bind,Option.bind]
  rfl

private def typedExtraction (input : InputIndexedOracle.Input) := do
  let (zero,rest) ← typedPair typedRows typedRows input
  let (value,rest) ← typedRow rest
  let (opening,rest) ← typedOpening rest
  pure ((zero,value,opening),rest)

private def extractionFields (proof : NativeGoldKeySwitchWire.Extraction) :=
  ((proof.zero.first.val.map Subtype.val,proof.zero.rest.val.map Subtype.val),
    proof.value.val,openingFields proof.opening)

private theorem typedExtraction_canonical (proof : NativeGoldKeySwitchWire.Extraction)
    (suffix : InputIndexedOracle.Input) :
    typedExtraction (ConstructedGoldPbsExternalPacketCodec.extractionCodec.encode proof ++ suffix) =
      some (extractionFields proof,suffix) := by
  change typedExtraction ((NativeGoldPackedZeroWire.instanceCodec.encode proof.zero ++
    (NativeGoldPackedZeroWire.rowCodec.encode proof.value ++
      NativeGoldPcsOpening.codec.encode proof.opening)) ++ suffix) = _
  simp only [List.append_assoc,typedExtraction,typed_hadamard_zero_canonical,typedRow_canonical,
    typedOpening_canonical,Bind.bind,Option.bind]
  rfl

private def relationFields (proof : NativeGoldRelationVerification.Proof) :=
  ((proof.zero.first.val.map Subtype.val,proof.zero.rest.val.map Subtype.val),
    proof.values.val.map Subtype.val,proof.openings.val.map openingFields)

private def typedSwitching (input : InputIndexedOracle.Input) := do
  let (coefficients,rest) ← typedSequence typedDigestRead input
  let (evaluations,rest) ← typedSequence typedDigestRead rest
  let (inputRoot,rest) ← typedDigestRead rest
  let (inputOpening,rest) ← typedOpening rest
  let (ntt,rest) ← typedSequence typedNtt rest
  let (product,rest) ← typedPair (typedPair typedRows typedRows) (typedPair typedRows typedOpenings) rest
  let (decomposition,rest) ← typedRadix rest
  let (extraction,rest) ← typedExtraction rest
  pure ((coefficients,evaluations,inputRoot,inputOpening,ntt,product,decomposition,extraction),rest)

private def switchingFields (proof : NativeGoldKeySwitchWire.Proof) :=
  (proof.coefficients.val.map List.ofFn,proof.evaluations.val.map List.ofFn,
    List.ofFn proof.input,openingFields proof.inputOpening,proof.ntt.val.map nttFields,
    relationFields proof.product,radixFields proof.decomposition,extractionFields proof.extraction)

theorem typed_switching_canonical (proof : NativeGoldKeySwitchWire.Proof)
    (suffix : InputIndexedOracle.Input) :
    typedSwitching (ConstructedGoldPbsExternalPacketCodec.switchingCodec.encode proof ++ suffix) =
      some (switchingFields proof,suffix) := by
  change typedSwitching ((NativeGoldPbsSetupWire.rootsCodec.encode proof.coefficients ++
    (NativeGoldPbsSetupWire.rootsCodec.encode proof.evaluations ++
      (NativeByteCodec.digest.encode proof.input ++
        (NativeGoldPcsOpening.codec.encode proof.inputOpening ++
          ((NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec).encode proof.ntt ++
            (ConstructedGoldPbsExternalPacketCodec.relationCodec.encode proof.product ++
              (ConstructedGoldPbsExternalPacketCodec.radixCodec.encode proof.decomposition ++
                ConstructedGoldPbsExternalPacketCodec.extractionCodec.encode proof.extraction))))))) ++ suffix) = _
  simp only [List.append_assoc,typedSwitching,typed_commitments_canonical,typedDigestRead_canonical,
    typedOpening_canonical,typed_ntt_children_canonical,typed_hadamard_canonical,typedRadix_canonical,
    typedExtraction_canonical,Bind.bind,Option.bind]
  rfl

private def typedHeader (input : InputIndexedOracle.Input) := do
  let (profile,rest) ← typedDigestRead input
  let (version,rest) ← typedVersionRead rest
  let (sources,rest) ← typedSources rest
  let (hadamard,rest) ← typedPair (typedPair typedRows typedRows) (typedPair typedRows typedOpenings) rest
  let (ntt,rest) ← typedSequence typedNtt rest
  let (decomposition,rest) ← typedSequence typedRadix rest
  pure ((profile,version,sources,hadamard,ntt,decomposition),rest)

private def headerFields (header : ConstructedGoldPbsExternalPacketCodec.Header) :=
  (List.ofFn header.profileId,header.protocolVersion,sourceFields header.payload.sources,
    relationFields header.payload.hadamard,header.payload.ntt.val.map nttFields,
    header.payload.decomposition.val.map radixFields)

private theorem typedHeader_canonical (header : ConstructedGoldPbsExternalPacketCodec.Header)
    (suffix : InputIndexedOracle.Input) :
    typedHeader (ConstructedGoldPbsExternalPacketCodec.headerCodec.encode header ++ suffix) =
      some (headerFields header,suffix) := by
  change typedHeader ((NativeByteCodec.digest.encode header.profileId ++
    (NativeGoldPbsSetupWire.bitsCodec.encode header.protocolVersion ++
      (NativeGoldPbsSetupWire.sourceCodec.encode header.payload.sources ++
        (ConstructedGoldPbsExternalPacketCodec.relationCodec.encode header.payload.hadamard ++
          ((NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec).encode header.payload.ntt ++
            (NativePrefixCodec.vector ConstructedGoldPbsExternalPacketCodec.radixCodec).encode header.payload.decomposition))))) ++ suffix) = _
  simp only [List.append_assoc,typedHeader,typedDigestRead_canonical,typed_version_canonical,
    typed_proof_sources_canonical,typed_hadamard_canonical,typed_ntt_children_canonical,
    typed_decomposition_children_canonical,Bind.bind,Option.bind]
  rfl

private def typedProof (input : InputIndexedOracle.Input) := do
  let (header,rest) ← typedHeader input
  let (accumulator,rest) ← typedPair typedTables typedBatchOpenings rest
  let (monomial,rest) ← typedMonomial rest
  let (switching,rest) ← typedSwitching rest
  pure ((header,accumulator,monomial,switching),rest)

private def proofFields (proof : ConstructedGoldPbsExternalPacketCodec.Proof) :=
  (headerFields proof.1,
    (proof.2.1.values.val.map (fun table => table.val.map Subtype.val),
      proof.2.1.openings.val.map batchOpeningFields),
    monomialFields proof.2.2.1,switchingFields proof.2.2.2)

/-- The composed typed-reader model recovers every field of a canonical
proof and leaves exactly the caller's suffix unread. -/
theorem typed_complete_proof_canonical (proof : ConstructedGoldPbsExternalPacketCodec.Proof)
    (suffix : InputIndexedOracle.Input) :
    typedProof (ConstructedGoldPbsExternalPacketCodec.proofCodec.encode proof ++ suffix) =
      some (proofFields proof,suffix) := by
  change typedProof ((ConstructedGoldPbsExternalPacketCodec.headerCodec.encode proof.1 ++
    (NativeGoldAccumulatorWire.proofCodec.encode proof.2.1 ++
      (ConstructedGoldPbsExternalPacketCodec.monomialCodec.encode proof.2.2.1 ++
        ConstructedGoldPbsExternalPacketCodec.switchingCodec.encode proof.2.2.2))) ++ suffix) = _
  simp only [List.append_assoc,typedProof,typedHeader_canonical,typed_accumulator_canonical,
    typed_monomial_canonical,typed_switching_canonical,Bind.bind,Option.bind]
  rfl

/-- Scanner success supplies a canonical encoding for the complete typed
reader model and fixes its profile and protocol fields. -/
theorem scanned_typed_proof (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (layout : Std.Usize × Std.Usize × Std.Usize)
    (scanned : statement.proof input profile version = ok (some layout)) :
    ∃ proof : ConstructedGoldPbsExternalPacketCodec.Proof,
      proof.1.profileId = profileDigest profile ∧ proof.1.protocolVersion = version.bv.toFin ∧
      typedProof (input.val.map wireByte) = some (proofFields proof,[]) := by
  obtain ⟨proof,id,ver,decoded⟩ := calibrated_proof_decode input profile version layout scanned
  have canonical := (NativeExactCodec.read_iff _ _ _).mp decoded
  refine ⟨proof,id,ver,?_⟩
  rw [← canonical]
  simpa only [List.append_nil] using typed_complete_proof_canonical proof []

/-- The extracted parent child-count decision is determined by the two
vector headers in the same proof bytes accepted by the scanner. -/
theorem scanned_typed_parent_child_gate (target : System.Platform.numBits = 64)
    (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (layout : Std.Usize × Std.Usize × Std.Usize)
    (scanned : statement.proof input profile version = ok (some layout)) :
    ∃ (proof : ConstructedGoldPbsExternalPacketCodec.Proof) (nc rc : Std.U64) (np rp : Std.Usize),
      typedProof (input.val.map wireByte) = some (proofFields proof, []) ∧
      statement.word input layout.2.1 = ok (some (nc, np)) ∧
      statement.word input layout.2.2 = ok (some (rc, rp)) ∧
      NativeIntegerPrefix.readCountPrefix64 ((input.val.drop layout.2.1.val).map wireByte) =
        some (proof.1.payload.ntt.val.length, (input.val.drop np.val).map wireByte) ∧
      NativeIntegerPrefix.readCountPrefix64 ((input.val.drop layout.2.2.val).map wireByte) =
        some (proof.1.payload.decomposition.val.length, (input.val.drop rp.val).map wireByte) ∧
      parentChildGate target proof.1.payload = ok (decide (nc.val ≠ 17 ∨ rc.val ≠ 2)) := by
  obtain ⟨proof, _, _, _, ⟨nc, np, rc, rp, nttWord, radixWord, nttCount, radixCount⟩, decoded⟩ :=
    calibrated_proof_counts input profile version layout scanned
  have canonical := (NativeExactCodec.read_iff _ _ _).mp decoded
  refine ⟨proof, nc, rc, np, rp, ?_, nttWord, radixWord, ?_, ?_, ?_⟩
  · rw [← canonical]
    simpa only [List.append_nil] using typed_complete_proof_canonical proof []
  · rw [word_prefixes input _ _ _ nttWord, NativeIntegerPrefix.readCountPrefix64_encode, nttCount]
    rfl
  · rw [word_prefixes input _ _ _ radixWord, NativeIntegerPrefix.readCountPrefix64_encode, radixCount]
    rfl
  · rw [parent_child_gate_value, nttCount, radixCount]

/-- Match the typed fields on both files to the same packet used by the
modeled deployment. The proof reader reaches the exact end of the file. -/
theorem typed_request_packet {M : Type} (initial : M) (s b : Slice Std.U8)
    (profile : Array Std.U8 64#usize) (version : Std.U32)
    (parsed : Array (Array Std.U64 728#usize × Std.U64) 3#usize)
    (layout : Std.Usize × Std.Usize × Std.Usize)
    (statementScan : statement.statement s = ok (some parsed))
    (proofScan : statement.proof b profile version = ok (some layout)) :
    ∃ l r o, ∃ packet : ConstructedGoldPbsExternalSetup.Packet M,
      parsed = Array.make 3#usize [l,r,o] ∧ packet.statement = statementOf l r o ∧
      ConstructedGoldPbsExternalPacketCodec.decodeFiles initial (s.val.map wireByte) (b.val.map wireByte) = some packet ∧
      typedProof (b.val.map wireByte) = some (proofFields
        (packet.proof,packet.accumulator,packet.monomial,packet.switching),[]) ∧
      packet.proof.profileId = profileDigest profile ∧
      packet.proof.protocolVersion = version.bv.toFin := by
  obtain ⟨l,r,o,packet,fields,st,id,ver,_,decoded,_⟩ :=
    calibrated_request_decode initial s b profile version parsed layout statementScan proofScan
  have canonical := (ConstructedGoldPbsExternalPacketCodec.decodeFiles_sound _ _ _ _ decoded).2.1
  refine ⟨l,r,o,packet,fields,st,decoded,?_,id,ver⟩
  rw [← canonical]
  simpa only [List.append_nil] using
    typed_complete_proof_canonical (packet.proof,packet.accumulator,packet.monomial,packet.switching) []

/-- Counts read from the typed proof agree with the decoded packet. -/
theorem native_parent_child_lengths_of_typed_proof {N R : Type}
    (bytes : InputIndexedOracle.Input) (proof : ConstructedGoldPbsExternalPacketCodec.Proof)
    (children : statement.ChildCounts N R)
    (typed : typedProof bytes = some (proofFields proof, []))
    (readCounts : (typedProof bytes).map (fun fields =>
      let ((_, _, _, _, ntt, decomposition), _, _, _) := fields.1
      (ntt.length, decomposition.length)) =
        some (children.ntt.val.length, children.decomposition.val.length)) :
    children.ntt.val.length = proof.1.payload.ntt.val.length ∧
    children.decomposition.val.length = proof.1.payload.decomposition.val.length := by
  rw [typed] at readCounts
  have lengths : ((proof.1.payload.ntt.val.map nttFields).length,
      (proof.1.payload.decomposition.val.map radixFields).length) =
        (children.ntt.val.length, children.decomposition.val.length) :=
    Option.some.inj readCounts
  have ntt : proof.1.payload.ntt.val.length = children.ntt.val.length := by
    simpa only [List.length_map] using congrArg Prod.fst lengths
  have decomposition : proof.1.payload.decomposition.val.length =
      children.decomposition.val.length := by
    simpa only [List.length_map] using congrArg Prod.snd lengths
  exact ⟨ntt.symm, decomposition.symm⟩

/-- The extracted parent guard returns the modeled decision for the
payload whose child counts were read from the typed proof. -/
theorem native_parent_child_gate_of_typed_proof {N R : Type}
    (target : System.Platform.numBits = 64)
    (bytes : InputIndexedOracle.Input) (proof : ConstructedGoldPbsExternalPacketCodec.Proof)
    (children : statement.ChildCounts N R)
    (typed : typedProof bytes = some (proofFields proof, []))
    (readCounts : (typedProof bytes).map (fun fields =>
      let ((_, _, _, _, ntt, decomposition), _, _, _) := fields.1
      (ntt.length, decomposition.length)) =
        some (children.ntt.val.length, children.decomposition.val.length)) :
    statement.wrong_child_counts children 8#usize = parentChildGate target proof.1.payload := by
  obtain ⟨ntt, decomposition⟩ := native_parent_child_lengths_of_typed_proof bytes proof children typed readCounts
  rw [parent_child_counts_value, parent_child_gate_value, ntt, decomposition]

/-- A rejected native child count on the typed payload terminates the
modeled Hadamard entry at binding, preserving its transcript prefix. -/
theorem native_typed_parent_child_rejection {N R M : Type}
    (target : System.Platform.numBits = 64)
    (bytes : InputIndexedOracle.Input) (proof : ConstructedGoldPbsExternalPacketCodec.Proof)
    (children : statement.ChildCounts N R)
    (typed : typedProof bytes = some (proofFields proof, []))
    (readCounts : (typedProof bytes).map (fun fields =>
      let ((_, _, _, _, ntt, decomposition), _, _, _) := fields.1
      (ntt.length, decomposition.length)) =
        some (children.ntt.val.length, children.decomposition.val.length))
    (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (setup : NativeGoldPbsSetupWire.Setup) (st : NativeGoldPbsSetupWire.Statement)
    (execution : NativeGoldPbsHadamardEntry.Execution) (choose : NativeGoldPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (binding : NativeGoldPbsInnerBinding.Output)
    (bound : (OracleProgram.run
      (calibratedParentBinding target role setup st proof.1.payload.sources execution.parent) world).run.1 =
        some binding)
    (rejected : statement.wrong_child_counts children 8#usize = ok true) :
    (OracleProgram.run
      (calibratedHadamardEntry target role setup st proof.1.payload execution choose memory) world).run =
      (.childrenRejected binding, (OracleProgram.run
        (calibratedParentBinding target role setup st proof.1.payload.sources execution.parent) world).run.2) := by
  apply (calibrated_hadamard_count_rejections target role setup st proof.1.payload execution
    choose memory world).2 binding bound
  exact (native_parent_child_gate_of_typed_proof target bytes proof children typed readCounts).symm.trans rejected

/-- A typed child-count failure after successful validation and source
checks retains exactly the validation log and the ordered binding hashes. -/
theorem native_typed_child_rejection_observations {N R M : Type}
    (target : System.Platform.numBits = 64)
    (bytes : InputIndexedOracle.Input) (proof : ConstructedGoldPbsExternalPacketCodec.Proof)
    (children : statement.ChildCounts N R)
    (typed : typedProof bytes = some (proofFields proof, []))
    (readCounts : (typedProof bytes).map (fun fields =>
      let ((_, _, _, _, ntt, decomposition), _, _, _) := fields.1
      (ntt.length, decomposition.length)) =
        some (children.ntt.val.length, children.decomposition.val.length))
    (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (setup : NativeGoldPbsSetupWire.Setup) (st : NativeGoldPbsSetupWire.Statement)
    (execution : NativeGoldPbsHadamardEntry.Execution) (choose : NativeGoldPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World)
    (cfg : setup.config = ⟨1024,728,8,5,1,1⟩)
    (valid : (OracleProgram.run (NativeGoldPbsValidation.validate (parentRoles role) setup) world).run.1 = true)
    (counts : NativeGoldPbsInnerBinding.counts setup proof.1.payload.sources 8 = true)
    (rejected : statement.wrong_child_counts children 8#usize = ok true) :
    let trace := (OracleProgram.run
      (calibratedHadamardEntry target role setup st proof.1.payload execution choose memory) world).run.2
    let roles := parentRoles role
    trace = (NativeGoldPbsParameters.main roles ++ [roles 5, roles 16] ++
      NativeGoldPbsParameters.finalSources roles ++
      [roles 2, roles 5, roles 13, roles 16, roles 2, roles 13] ++ List.ofFn roles).map
        (NativeGoldPbsValidation.contextObservation world) ∧ trace.length = 39 := by
  dsimp only
  have binding := binding_context_execution (parentRoles role) setup st proof.1.payload.sources
    execution.parent world valid cfg counts
  dsimp only at binding
  have actual := calibrated_parent_binding_exact target role setup st proof.1.payload.sources execution.parent cfg
  have bound := congrArg Prod.fst binding
  rw [← actual] at bound
  have ran := native_typed_parent_child_rejection target bytes proof children typed readCounts
    role setup st execution choose memory world _ bound rejected
  have traceEq := congrArg Prod.snd ran
  rw [actual, binding] at traceEq
  rw [traceEq, NativeGoldPbsValidation.validate_success_observations _ _ _ valid]
  simp only [List.map_append, List.length_append, List.length_map, List.length_ofFn,
    NativeGoldPbsParameters.main, NativeGoldPbsParameters.finalSources, List.length_cons,
    List.length_nil, List.append_assoc]
  exact ⟨rfl, trivial⟩

open NativeGoldClassicalPbsEntry in
/-- After parent construction, an invalid typed child count retains both
validation passes and the binding context hashes. -/
theorem calibrated_classical_typed_child_rejection_count {N R M : Type}
    (target : System.Platform.numBits = 64) (bytes : InputIndexedOracle.Input)
    (proof : ConstructedGoldPbsExternalPacketCodec.Proof) (children : statement.ChildCounts N R)
    (typed : typedProof bytes = some (proofFields proof, []))
    (readCounts : (typedProof bytes).map (fun fields =>
      let ((_, _, _, _, ntt, decomposition), _, _, _) := fields.1
      (ntt.length, decomposition.length)) =
        some (children.ntt.val.length, children.decomposition.val.length))
    (bundle : ClassicalGoldRoleBundle.Bundle) (setup : Expected) (st : NativeGoldPbsSetupWire.Statement)
    (runtime : Runtime) (parent : NativeTranscript.Transcript)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (cfg : setup.inner.config = ⟨1024,728,8,5,1,1⟩) (version : proof.1.protocolVersion = 12)
    (valid : (OracleProgram.run (NativeGoldPbsValidation.validate
      (NativeGoldPbsParameters.retained bundle) setup.inner) world).run.1 = true)
    (prepared : (NativeGoldPbsPublicInputs.build setup.inner.config st).isSome = true)
    (counts : NativeGoldPbsInnerBinding.counts setup.inner proof.1.payload.sources 8 = true)
    (rejected : statement.wrong_child_counts children 8#usize = ok true) :
    (OracleProgram.run
      (calibratedClassicalAfterParent target bundle setup st proof.1 runtime parent choose memory)
      world).run.2.length = 61 := by
  have trace := native_typed_child_rejection_observations target bytes proof children typed readCounts
    (constructedRole bundle) setup.inner st (execution runtime parent) choose memory world cfg valid counts rejected
  dsimp only at trace
  have geometry : NativeGoldPbsValidation.decomposition setup.inner.config = some (2097152,8) := by
    rw [cfg]
    decide +kernel
  obtain ⟨inputs, inputsAt⟩ := Option.isSome_iff_exists.mp prepared
  have accepted : nativeClassicalVersionRejected proof.1.protocolVersion = false := by
    simp [native_classical_version_exact, version]
  simp only [calibratedClassicalAfterParent, accepted, Bool.false_eq_true, ite_false,
    calibrated_validate_exact _ _ cfg,
    OracleProgram.run_bind, ObservationReplay.run_bind, valid, Bool.not_true,
    native_decomposition_exact _ cfg, geometry, calibrated_public_inputs_exact _ _ cfg, inputsAt,
    OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil, List.length_append,
    NativeGoldPbsValidation.validate_success_observation_count _ _ _ valid, trace.2]

open NativeGoldClassicalPbsEntry in
/-- The classical wrapper records two profile hashes before the modeled
context hashes of a typed child-count rejection. -/
theorem calibrated_entry_typed_child_rejection_count {N R M : Type}
    (target : System.Platform.numBits = 64) (bytes : InputIndexedOracle.Input)
    (proof : ConstructedGoldPbsExternalPacketCodec.Proof) (children : statement.ChildCounts N R)
    (typed : typedProof bytes = some (proofFields proof, []))
    (readCounts : (typedProof bytes).map (fun fields =>
      let ((_, _, _, _, ntt, decomposition), _, _, _) := fields.1
      (ntt.length, decomposition.length)) =
        some (children.ntt.val.length, children.decomposition.val.length))
    (bundle : ClassicalGoldRoleBundle.Bundle) (setup : Expected) (st : NativeGoldPbsSetupWire.Statement)
    (runtime : Runtime) (profile : NativeGoldProfileWire.Profile)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (cfg : setup.inner.config = ⟨1024,728,8,5,1,1⟩) (version : proof.1.protocolVersion = 12)
    (valid : (OracleProgram.run (NativeGoldPbsValidation.validate
      (NativeGoldPbsParameters.retained bundle) setup.inner) world).run.1 = true)
    (prepared : (NativeGoldPbsPublicInputs.build setup.inner.config st).isSome = true)
    (counts : NativeGoldPbsInnerBinding.counts setup.inner proof.1.payload.sources 8 = true)
    (rejected : statement.wrong_child_counts children 8#usize = ok true)
    (field : nativeProfileFieldValid profile = true)
    (matched : nativeClassicalProfileRejected
      (InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile))
      setup.profileId proof.1.profileId = false) :
    (OracleProgram.run (calibratedClassicalEntry target profile bundle setup st proof.1
      runtime choose memory) world).run.2.length = 63 := by
  rw [calibrated_classical_parent_handoff target profile bundle setup st proof.1 runtime
    choose memory world field matched]
  dsimp only [List.length_cons]
  rw [calibrated_classical_typed_child_rejection_count target bytes proof children typed readCounts
    bundle setup st runtime _ choose memory world cfg version valid prepared counts rejected]

/-- Once the native count check passes on the typed payload, a successful
context comparison supplies the ordered bootstrap-key roots for the modeled
relation verifier. -/
theorem native_typed_parent_relation_handoff {N R M : Type}
    (target : System.Platform.numBits = 64)
    (bytes : InputIndexedOracle.Input) (proof : ConstructedGoldPbsExternalPacketCodec.Proof)
    (children : statement.ChildCounts N R)
    (typed : typedProof bytes = some (proofFields proof, []))
    (readCounts : (typedProof bytes).map (fun fields =>
      let ((_, _, _, _, ntt, decomposition), _, _, _) := fields.1
      (ntt.length, decomposition.length)) =
        some (children.ntt.val.length, children.decomposition.val.length))
    (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (setup : NativeGoldPbsSetupWire.Setup) (st : NativeGoldPbsSetupWire.Statement)
    (execution : NativeGoldPbsHadamardEntry.Execution) (choose : NativeGoldPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (binding : NativeGoldPbsInnerBinding.Output)
    (bound : (OracleProgram.run
      (calibratedParentBinding target role setup st proof.1.payload.sources execution.parent) world).run.1 =
        some binding)
    (passed : statement.wrong_child_counts children 8#usize = ok false)
    (digest : NativeRootMessage.Digest) (log : List NativeTranscript.Observation)
    (computed : (OracleProgram.run (singleContextProgram singleCodeDescription.row ((parentRoles role) 2))
      world).run = (some digest, log))
    (matched : nativeBootstrapKeyContextRejected digest setup.br.context = false) :
    let pp := parentRoles role
    let keys := NativeGoldPbsParameters.publicSources (pp 2) setup.br.roots
    ∀ built, NativeGoldPbsHadamardContext.construct
      (NativeGoldPbsHadamardEntry.input pp setup proof.1.payload.sources nativeSourceLength)
      (NativeGoldPbsHadamardEntry.runtime execution binding proof.1.payload) = some built →
    let relation := (OracleProgram.run (NativeGoldRelationVerification.program built.context choose memory) world).run
    (OracleProgram.run
      (calibratedHadamardEntry target role setup st proof.1.payload execution choose memory) world).run =
      (.entered binding keys built relation.1, (OracleProgram.run
        (calibratedParentBinding target role setup st proof.1.payload.sources execution.parent) world).run.2 ++
          (log ++ relation.2)) := by
  dsimp only
  intro built constructed
  have keysRun := (native_bootstrap_key_context_accepted ((parentRoles role) 2) setup.br.context digest
    setup.br.roots world log computed matched).1
  have countGate := native_parent_child_gate_of_typed_proof target bytes proof children typed readCounts
  have handedOff := calibrated_hadamard_relation_handoff target role setup st proof.1.payload execution
    choose memory world binding bound (countGate.symm.trans passed)
    (NativeGoldPbsParameters.publicSources ((parentRoles role) 2) setup.br.roots)
    (congrArg Prod.fst keysRun) built constructed
  simpa only [keysRun] using handedOff

/-- The private-source guard agrees with the modeled guard when its
two operands are the vectors recovered from the typed proof. -/
theorem native_key_switch_counts_of_typed_proof
    (bytes : InputIndexedOracle.Input) (proof : ConstructedGoldPbsExternalPacketCodec.Proof)
    (input : NativeGoldKeySwitchWire.Input) (sameProof : input.proof = proof.2.2.2)
    (co ev : Slice InputIndexedOracle.Input)
    (typed : typedProof bytes = some (proofFields proof, []))
    (coRead : (typedProof bytes).map (fun fields => fields.1.2.2.2.1) = some co.val)
    (evRead : (typedProof bytes).map (fun fields => fields.1.2.2.2.2.1) = some ev.val) :
    statement.wrong_key_switch_counts co ev 13#usize = ok false ↔
      NativeGoldKeySwitchWire.privateCounts input 13 = true := by
  rw [typed] at coRead evRead
  have coefficients : proof.2.2.2.coefficients.val.map List.ofFn = co.val := Option.some.inj coRead
  have evaluations : proof.2.2.2.evaluations.val.map List.ofFn = ev.val := Option.some.inj evRead
  apply native_key_switch_binding_counts_match
  · rw [sameProof, ← coefficients, List.length_map]
  · rw [sameProof, ← evaluations, List.length_map]

/-- The key-switch NTT guard compares the number of children obtained
from the typed proof with the modeled count for those same children. -/
theorem native_key_switch_ntt_count_of_typed_proof {T : Type}
    (bytes : InputIndexedOracle.Input) (proof : ConstructedGoldPbsExternalPacketCodec.Proof)
    (input : NativeGoldKeySwitchWire.Input) (sameProof : input.proof = proof.2.2.2)
    (children : Aeneas.Std.alloc.vec.Vec T)
    (typed : typedProof bytes = some (proofFields proof, []))
    (readCount : (typedProof bytes).map (fun fields =>
      let (_, _, _, (_, _, _, _, ntt, _, _, _)) := fields.1
      ntt.length) = some children.val.length) :
    statement.wrong_key_switch_ntt_count children 13#usize = ok false ↔
      NativeGoldKeySwitchWire.nttCounts input 13 = true := by
  rw [typed] at readCount
  have lengthSeen : (proof.2.2.2.ntt.val.map nttFields).length = children.val.length :=
    Option.some.inj readCount
  apply native_key_switch_ntt_count_match
  rw [sameProof, ← lengthSeen, List.length_map]

/-- The extracted final call takes the indexed root and forwards the
query, claimed value, and opening in the order used by the Rust verifier. -/
theorem key_switch_output_operands_exact {C Q V O : Type}
    (coefficients : Aeneas.Std.alloc.vec.Vec C) (digits : Std.Usize)
    (query : Q) (value : V) (opening : O) :
    statement.key_switch_output_operands coefficients digits query value opening = (do
      let root ← statement.key_switch_output_root coefficients digits
      ok (root, query, value, opening)) := by
  rfl

/-- Error conversion preserves the final opening's success verdict. -/
theorem key_switch_output_verify_acceptance {C Q V O E R F G : Type}
    (verify : core.ops.function.FnMut F (C × Q × V × O) (core.result.Result Unit E))
    (convert : core.ops.function.FnMut G E R)
    (coefficients : Aeneas.Std.alloc.vec.Vec C) (digits : Std.Usize)
    (query : Q) (value : V) (opening : O) (root : C) (verifier : F) (converter : G)
    (selected : statement.key_switch_output_operands coefficients digits query value opening =
      ok (root, query, value, opening)) :
    statement.key_switch_output_verify verify convert coefficients digits query value opening verifier converter =
      ok (.Ok ()) ↔
    (do
      let (result, _) ← verify.call_mut verifier (root, query, value, opening)
      ok (match result with | .Ok () => true | .Err _ => false)) = ok true := by
  simp only [statement.key_switch_output_verify, selected, bind_tc_ok]
  cases callback : verify.call_mut verifier (root, query, value, opening) with
  | fail error => simp
  | div => simp
  | ok result =>
    obtain ⟨status, updated⟩ := result
    cases status with
    | Ok success => cases success; simp
    | Err error => cases converted : convert.call_mut converter error <;> simp [converted]

/-- A native coefficient vector matching the typed proof reader supplies
the same final output commitment as the modeled key-switch receipt. -/
theorem native_key_switch_output_root_of_typed_proof
    (bytes : InputIndexedOracle.Input) (proof : ConstructedGoldPbsExternalPacketCodec.Proof)
    (coefficients : Aeneas.Std.alloc.vec.Vec InputIndexedOracle.Input)
    (root : NativeRootMessage.Digest)
    (typed : typedProof bytes = some (proofFields proof, []))
    (stored : (typedProof bytes).map (fun fields => fields.1.2.2.2.1) = some coefficients.val)
    (selected : proof.2.2.2.coefficients.val[13]? = some root) :
    statement.key_switch_output_root coefficients 13#usize = ok (List.ofFn root) := by
  rw [typed] at stored
  have words : proof.2.2.2.coefficients.val.map List.ofFn = coefficients.val := Option.some.inj stored
  apply native_key_switch_output_slot
  simp only [← words, List.getElem?_map, selected, Option.map_some]

theorem native_key_switch_output_operands_of_typed_proof {Q V O : Type}
    (bytes : InputIndexedOracle.Input) (proof : ConstructedGoldPbsExternalPacketCodec.Proof)
    (coefficients : Aeneas.Std.alloc.vec.Vec InputIndexedOracle.Input)
    (root : NativeRootMessage.Digest) (query : Q) (value : V) (opening : O)
    (typed : typedProof bytes = some (proofFields proof, []))
    (stored : (typedProof bytes).map (fun fields => fields.1.2.2.2.1) = some coefficients.val)
    (selected : proof.2.2.2.coefficients.val[13]? = some root) :
    statement.key_switch_output_operands coefficients 13#usize query value opening =
      ok (List.ofFn root, query, value, opening) := by
  simp only [key_switch_output_operands_exact,
    native_key_switch_output_root_of_typed_proof bytes proof coefficients root typed stored selected, bind_tc_ok]

/-- Reduce verdict correspondence on joined requests to correspondence on
the typed packet after successful scans. This includes the malformed-request
branches handled by the extracted splitter and scanners. -/
theorem calibrated_typed_dispatch_response_eq {M : Type}
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : ConstructedGoldPbsExternalSetup.Key) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (initial : M) (input : Slice Std.U8) (world : InputIndexedOracle.World)
    (profile : Array Std.U8 64#usize) (pinned : roots.id = profileDigest profile)
    (core : Slice Std.U8 → Slice Std.U8 → Bool)
    (coreEq : ∀ s b l r o (packet : ConstructedGoldPbsExternalSetup.Packet M),
      statement.statement s = ok (some (Array.make 3#usize [l,r,o])) →
      packet.statement = statementOf l r o →
      ConstructedGoldPbsExternalPacketCodec.decodeFiles initial (s.val.map wireByte) (b.val.map wireByte) = some packet →
      typedProof (b.val.map wireByte) = some (proofFields
        (packet.proof,packet.accumulator,packet.monomial,packet.switching),[]) →
      packet.proof.profileId = roots.id →
      packet.proof.protocolVersion = 12 →
      core s b = ConstructedGoldPbsExternalVerifier.response trusted.bundle
        (ConstructedGoldPbsExternalSetup.deploy trusted key
          (ConstructedGoldPbsExternalPacketCodec.decodeFiles initial (s.val.map wireByte)) roots)
        (b.val.map wireByte) world) :
    (match statement.joined_files input with
     | ok (some (s,b)) => match statement.statement s, statement.proof b profile 12#u32 with
       | ok (some _), ok (some _) => core s b
       | _, _ => false
     | _ => false) =
      ConstructedGoldPbsExternalVerifier.response trusted.bundle
        (ConstructedGoldPbsExternalSetup.deploy trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial) roots)
        (input.val.map wireByte) world := by
  rw [← calibrated_joined_scan_response_eq trusted key roots initial input world profile pinned]
  cases statement.joined_files input with
  | ok split =>
    cases split with
    | none => rfl
    | some files =>
      obtain ⟨s,b⟩ := files
      cases statementScan : statement.statement s with
      | ok st =>
        cases st with
        | none => simp only [statementScan]
        | some parsed =>
          cases proofScan : statement.proof b profile 12#u32 with
          | ok pr =>
            cases pr with
            | none => simp only [statementScan,proofScan]
            | some layout =>
              obtain ⟨l,r,o,packet,fields,st,decoded,typed,id,version⟩ :=
                typed_request_packet initial s b profile 12#u32 parsed layout statementScan proofScan
              simpa only [statementScan,proofScan] using
                coreEq s b l r o packet (fields ▸ statementScan) st decoded typed (id.trans pinned.symm) version
          | _ => simp only [statementScan,proofScan]
      | _ => simp only [statementScan]
  | _ => rfl

/-- Embed any length-representable caller tape as a Rust byte slice,
preserving every submitted byte. -/
def requestSlice (bytes : InputIndexedOracle.Input) (fits : bytes.length ≤ Std.Usize.max) :
    Slice Std.U8 :=
  ⟨bytes.map (fun b => ⟨BitVec.ofFin b⟩),by simpa only [List.length_map] using fits⟩

theorem requestSlice_bytes (bytes : InputIndexedOracle.Input) (fits : bytes.length ≤ Std.Usize.max) :
    (requestSlice bytes fits).val.map wireByte = bytes := by
  change (bytes.map (fun b => (⟨BitVec.ofFin b⟩ : Std.U8))).map wireByte = bytes
  rw [List.map_map]
  exact List.map_id _

/-- Interpret the native incorrect-claim event on the caller's byte tape.
An unrepresentable tape cannot supply a native statement. -/
def calibratedJoinedByteIncorrect (key : ConstructedGoldPbsExternalSetup.Key)
    (bytes : InputIndexedOracle.Input) : Prop :=
  if fits : bytes.length ≤ Std.Usize.max then
    calibratedJoinedIncorrect key (requestSlice bytes fits)
  else False

open ConstructedGoldPbsExternalSetup ConstructedGoldPbsExternalVerifier
  ConstructedGoldPbsExperiment InputIndexedOracle in
theorem calibrated_joined_bytes_claim_refinement {M : Type}
    (trusted : ConstructedGoldClassicalStandardEntry.Context M) (key : Key) (initial : M)
    (bytes : Input) (world : World) (profile : Array Std.U8 64#usize)
    (pinned : sha512 world
      (NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description trusted.bundle.specification)) =
      profileDigest profile)
    (accepted : response trusted.bundle (OracleProgram.run (setup trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial)) world).run.1
      bytes world = true)
    (incorrect : calibratedJoinedByteIncorrect key bytes) :
    let deployment := (OracleProgram.run (setup trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial)) world).run.1
    ∃ decoded mem, deployment.decode bytes = some (decoded,mem) ∧
      claimedOutput decoded.statement ≠ (reference deployment decoded).output := by
  unfold calibratedJoinedByteIncorrect at incorrect
  split at incorrect
  next fits =>
    have nativeAccepted : response trusted.bundle (OracleProgram.run (setup trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial)) world).run.1
        ((requestSlice bytes fits).val.map wireByte) world = true := by
      rwa [requestSlice_bytes]
    have refined := calibrated_setup_joined_claim_refinement trusted key initial
      (requestSlice bytes fits) world profile pinned nativeAccepted incorrect
    simpa only [requestSlice_bytes] using refined
  next => exact False.elim incorrect

private theorem chunkStep (input : Slice Std.U8) (pos : Std.Usize) (chunk : Slice Std.U8) (i : Std.Usize) :
    statement.match_chunk_loop input pos chunk i =
      match statement.match_chunk_loop.body input pos chunk i with
      | ok (.cont j) => statement.match_chunk_loop input pos chunk j
      | ok (.done result) => ok result
      | fail e => fail e
      | div => div := by
  unfold statement.match_chunk_loop
  rw [loop]
  cases step : statement.match_chunk_loop.body input pos chunk i with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

private theorem chunkLoop (input : Slice Std.U8) (pos : Std.Usize) (chunk : Slice Std.U8) (i stop : Std.Usize)
    (fit : pos.val + chunk.val.length ≤ input.val.length) (bound : i.val ≤ chunk.val.length)
    (run : statement.match_chunk_loop input pos chunk i = ok (some stop)) :
    stop.val = pos.val + chunk.val.length ∧
    (input.val.drop (pos.val+i.val)).map wireByte = suffix chunk i ++ suffix input stop := by
  rw [chunkStep] at run
  by_cases small : i < chunk.len
  · have lt : i.val < chunk.val.length := by simpa using small
    have capacity := input.length_ineq
    obtain ⟨atByte,add,off⟩ := WP.spec_imp_exists (Usize.add_spec (x := pos) (y := i) (by scalar_tac))
    have atVal : atByte.val = pos.val + i.val := off
    obtain ⟨a,read,_⟩ := WP.spec_imp_exists (Slice.index_usize_spec input atByte (by change atByte.val < input.val.length; omega))
    obtain ⟨b,src,_⟩ := WP.spec_imp_exists (Slice.index_usize_spec chunk i lt)
    obtain ⟨j,inc,offset⟩ := WP.spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have offJ : j.val = i.val + 1 := offset
    by_cases same : a = b
    · rw [← same] at src
      have test : ¬ ((a != a) = true) := by simp
      simp only [statement.match_chunk_loop.body,small,↓reduceIte,add,read,src,bind_tc_ok,test,Bool.false_eq_true,inc] at run
      obtain ⟨endAt,tail⟩ := chunkLoop input pos chunk j stop fit (by omega) run
      refine ⟨endAt,?_⟩
      have hp := index_prefix read
      have hc := index_prefix src
      change suffix chunk i = _ at hc
      rw [atVal] at hp
      rw [hp,hc,List.cons_append]
      congr 1
      simpa only [suffix,offJ,Nat.add_assoc] using tail
    · have test : (a != b) = true := by simpa using same
      simp only [statement.match_chunk_loop.body,small,↓reduceIte,add,read,src,bind_tc_ok,test] at run
      cases Result.ok.inj run
  · have eq : i.val = chunk.val.length := by
      have large : chunk.val.length ≤ i.val := by simpa using small
      omega
    have capacity := input.length_ineq
    obtain ⟨endPos,add,offset⟩ := WP.spec_imp_exists (Usize.add_spec (x := pos) (y := chunk.len) (by scalar_tac))
    simp [statement.match_chunk_loop.body,small,add] at run
    subst stop
    have endAt : endPos.val = pos.val + chunk.val.length := offset
    exact ⟨endAt,by simp [suffix,eq,endAt]⟩
termination_by chunk.val.length - i.val
decreasing_by omega

/-- Every successful write advances by the entire chunk, even for an empty write. -/
theorem match_chunk_frame (input : Slice Std.U8) (pos : Std.Usize) (chunk : Slice Std.U8) (stop : Std.Usize)
    (run : statement.match_chunk input pos chunk = ok (some stop)) :
    stop.val = pos.val + chunk.val.length ∧ suffix input pos = chunk.val.map wireByte ++ suffix input stop := by
  simp only [statement.match_chunk] at run
  split at run <;> try cases Result.ok.inj run
  obtain ⟨remaining,sub,run⟩ := successfulBind run
  split at run <;> try cases Result.ok.inj run
  rename_i enough
  have space : chunk.val.length ≤ remaining.val := by simpa using enough
  have hs := UScalar.sub_equiv input.len pos
  rw [sub] at hs
  have capacity : input.val.length = remaining.val + pos.val := hs.2.1
  simpa [suffix] using chunkLoop input pos chunk 0#usize stop (by omega) (Nat.zero_le _) run

private theorem chunkLoop_complete (input : Slice Std.U8) (pos : Std.Usize)
    (chunk : Slice Std.U8) (i : Std.Usize)
    (fit : pos.val + chunk.val.length ≤ input.val.length)
    (equal : ∀ j, j < chunk.val.length → input.val[pos.val+j]? = chunk.val[j]?) :
    ∃ stop, statement.match_chunk_loop input pos chunk i = ok (some stop) ∧
      stop.val = pos.val + chunk.val.length := by
  rw [chunkStep]
  have capacity := input.length_ineq
  by_cases small : i < chunk.len
  · have inside : i.val < chunk.val.length := by simpa using small
    obtain ⟨atByte,add,atVal⟩ := WP.spec_imp_exists (Usize.add_spec (x := pos) (y := i) (by scalar_tac))
    have inInput : atByte.val < input.val.length := by omega
    obtain ⟨a,read,atA⟩ := WP.spec_imp_exists (Slice.index_usize_spec input atByte inInput)
    obtain ⟨b,src,atB⟩ := WP.spec_imp_exists (Slice.index_usize_spec chunk i inside)
    obtain ⟨next,inc,offset⟩ := WP.spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have same := equal i.val inside
    rw [← atVal,List.getElem?_eq_getElem inInput,List.getElem?_eq_getElem inside,← atA,← atB] at same
    have eq := Option.some.inj same
    rw [← eq] at src
    have test : ¬ ((a != a) = true) := by simp
    simp only [statement.match_chunk_loop.body,small,↓reduceIte,add,read,src,bind_tc_ok,test,
      Bool.false_eq_true,inc]
    exact chunkLoop_complete input pos chunk next fit equal
  · obtain ⟨stop,add,offset⟩ :=
      WP.spec_imp_exists (Usize.add_spec (x := pos) (y := chunk.len) (by scalar_tac))
    exact ⟨stop,by simp [statement.match_chunk_loop.body,small,add],offset⟩
termination_by chunk.val.length - i.val
decreasing_by change next.val = i.val + 1 at offset; omega

/-- A matching chunk is accepted, including an empty write at EOF. -/
theorem match_chunk_complete (input : Slice Std.U8) (pos : Std.Usize) (chunk : Slice Std.U8)
    (inBounds : pos.val ≤ input.val.length) (tail : InputIndexedOracle.Input)
    (frame : suffix input pos = chunk.val.map wireByte ++ tail) :
    ∃ stop, statement.match_chunk input pos chunk = ok (some stop) ∧
      stop.val ≤ input.val.length ∧ suffix input stop = tail := by
  have length := congrArg List.length frame
  simp only [suffix,List.length_map,List.length_drop,List.length_append] at length
  have fit : pos.val + chunk.val.length ≤ input.val.length := by omega
  have equal (j : Nat) (inside : j < chunk.val.length) : input.val[pos.val+j]? = chunk.val[j]? := by
    have found := congrArg (fun xs : InputIndexedOracle.Input => xs[j]?) frame
    have index : j < (chunk.val.map wireByte).length := by simpa using inside
    simp only [suffix,List.getElem?_map,List.getElem?_drop,List.getElem?_append_left index] at found
    have injective : Function.Injective wireByte := fun _ _ h => UScalar.eq_of_val_eq (congrArg Fin.val h)
    exact Option.map_injective injective found
  obtain ⟨stop,run,offset⟩ := chunkLoop_complete input pos chunk 0#usize fit equal
  obtain ⟨remaining,sub,remVal,_⟩ :=
    WP.spec_imp_exists (UScalar.sub_spec (x := input.len) (y := pos) (by
      simpa only [Slice.len_val] using inBounds))
  have enough : ¬ chunk.val.length > remaining.val := by
    rw [remVal,Slice.len_val]
    change ¬ chunk.val.length > input.val.length - pos.val
    omega
  have matched : statement.match_chunk input pos chunk = ok (some stop) := by
    simp [statement.match_chunk,not_lt_of_ge inBounds,sub,enough,run]
  have actual := (match_chunk_frame input pos chunk stop matched).2
  exact ⟨stop,matched,by omega,List.append_cancel_left (actual.symm.trans frame)⟩

/-- Run the extracted comparison on consecutive chunks in write order. -/
def matchChunks (input : Slice Std.U8) (pos : Std.Usize) : List (Slice Std.U8) → Result (Option Std.Usize)
  | [] => ok (some pos)
  | chunk :: chunks => do
    let some next ← statement.match_chunk input pos chunk | return none
    matchChunks input next chunks

/-- The extracted helper used by the native Write sink accepts complete chunks
and updates the cursor only on a byte match. -/
theorem match_write_exact (input : Slice Std.U8) (pos : Std.Usize) (chunk : Slice Std.U8) :
    statement.match_write input pos chunk = (do
      match ← statement.match_chunk input pos chunk with
      | none => ok (none, pos)
      | some next => ok (some (Slice.len chunk), next)) := by
  rfl

/-- Replay successful writes through the helper called by the Rust Write sink.
A rejected write stops the stream at the same point as the byte comparisons. -/
def matchWrites (input : Slice Std.U8) (pos : Std.Usize) :
    List (Slice Std.U8) → Result (Option Std.Usize)
  | [] => ok (some pos)
  | chunk :: chunks => do
    let (written, next) ← statement.match_write input pos chunk
    match written with
    | none => ok none
    | some _ => matchWrites input next chunks

theorem matchWrites_eq_matchChunks (input : Slice Std.U8) (pos : Std.Usize)
    (chunks : List (Slice Std.U8)) :
    matchWrites input pos chunks = matchChunks input pos chunks := by
  induction chunks generalizing pos with
  | nil => rfl
  | cons chunk chunks ih =>
    simp only [matchWrites, matchChunks, match_write_exact]
    cases compared : statement.match_chunk input pos chunk with
    | fail _ | div => rfl
    | ok next =>
      cases next with
      | none => rfl
      | some next => exact ih next

/-- A successful stream comparison can be split at any writer boundary.
The intermediate cursor advances by exactly the bytes already compared. -/
theorem matchChunks_success_split (input : Slice Std.U8) (start stop : Std.Usize)
    (before after : List (Slice Std.U8))
    (matched : matchChunks input start (before ++ after) = ok (some stop)) :
    ∃ middle, matchChunks input start before = ok (some middle) ∧
      matchChunks input middle after = ok (some stop) ∧
      middle.val = start.val + (before.flatMap (fun c => c.val.map wireByte)).length := by
  induction before generalizing start with
  | nil => exact ⟨start, rfl, matched, by simp⟩
  | cons chunk before ih =>
    simp only [List.cons_append, matchChunks] at matched
    obtain ⟨read, first, later⟩ := successfulBind matched
    cases read with
    | none => cases Result.ok.inj later
    | some next =>
      obtain ⟨middle, prefixRun, suffixRun, cursor⟩ := ih next later
      refine ⟨middle, ?_, suffixRun, ?_⟩
      · simp only [matchChunks, first, bind_tc_ok, prefixRun]
      · rw [cursor, (match_chunk_frame input start chunk next first).1,
          List.flatMap_cons, List.length_append, List.length_map, Nat.add_assoc]

/-- Consecutive successful comparisons compose in writer order. -/
theorem matchChunks_success_append (input : Slice Std.U8) (start middle stop : Std.Usize)
    (before after : List (Slice Std.U8))
    (first : matchChunks input start before = ok (some middle))
    (last : matchChunks input middle after = ok (some stop)) :
    matchChunks input start (before ++ after) = ok (some stop) := by
  induction before generalizing start with
  | nil =>
    have same : start = middle := by simpa [matchChunks] using first
    simpa [same] using last
  | cons chunk before ih =>
    simp only [matchChunks] at first
    obtain ⟨read, compared, remaining⟩ := successfulBind first
    cases read with
    | none => cases Result.ok.inj remaining
    | some next =>
      simp only [List.cons_append, matchChunks, compared, bind_tc_ok]
      exact ih next remaining

/-- The extracted child loop's successful comparisons cover the complete
ordered serialization of its children, ending at the Rust return cursor. -/
theorem match_ntt_children_stream {E F : Type}
    (check : core.ops.function.FnMut F (Std.Usize × Std.Usize) (core.result.Result Std.Usize E))
    (input : Slice Std.U8) (start count stop : Std.Usize) (state : F)
    (writes : Nat → List (Slice Std.U8))
    (run : statement.match_ntt_children check start count state = ok (.Ok stop))
    (compares : ∀ current updated index pos next,
      index.val < count.val →
      check.call_mut current (index, pos) = ok (.Ok next, updated) →
      matchChunks input pos (writes index.val) = ok (some next)) :
    matchChunks input start ((List.range count.val).flatMap writes) = ok (some stop) := by
  obtain ⟨cursor, states, cursorAt, _, cursorEnd, each⟩ :=
    match_ntt_children_success_trace check start count stop state run
  have prefixRun (k : Nat) (within : k ≤ count.val) :
      matchChunks input start ((List.range k).flatMap writes) = ok (some (cursor k)) := by
    induction k with
    | zero => simp [matchChunks, cursorAt]
    | succ k ih =>
      have inside : k < count.val := by omega
      obtain ⟨index, indexAt, visit⟩ := each k inside
      have matched := compares (states k) (states (k + 1)) index (cursor k) (cursor (k + 1))
        (by omega) visit
      rw [indexAt] at matched
      simpa only [List.range_succ, List.flatMap_append, List.flatMap_singleton] using
        matchChunks_success_append input start (cursor k) (cursor (k + 1))
          ((List.range k).flatMap writes) (writes k) (ih (by omega)) matched
  rw [← cursorEnd]
  exact prefixRun count.val (Nat.le_refl _)

/-- Compose the three comparisons made by each native callback in entry.rs. -/
theorem match_ntt_children_opening_stream {E F : Type}
    (check : core.ops.function.FnMut F (Std.Usize × Std.Usize) (core.result.Result Std.Usize E))
    (input : Slice Std.U8) (start count stop : Std.Usize) (state : F)
    (tables coefficient evaluation : Nat → List (Slice Std.U8))
    (run : statement.match_ntt_children check start count state = ok (.Ok stop))
    (compares : ∀ current updated index pos next,
      index.val < count.val →
      check.call_mut current (index, pos) = ok (.Ok next, updated) →
      ∃ afterTables afterCoefficient,
        matchWrites input pos (tables index.val) = ok (some afterTables) ∧
        matchWrites input afterTables (coefficient index.val) = ok (some afterCoefficient) ∧
        matchWrites input afterCoefficient (evaluation index.val) = ok (some next)) :
    matchChunks input start ((List.range count.val).flatMap
      (fun k => tables k ++ (coefficient k ++ evaluation k))) = ok (some stop) := by
  apply match_ntt_children_stream check input start count stop state _ run
  intro current updated index pos next inside called
  obtain ⟨afterTables, afterCoefficient, tableRun, coefficientRun, evaluationRun⟩ :=
    compares current updated index pos next inside called
  simp only [matchWrites_eq_matchChunks] at tableRun coefficientRun evaluationRun
  exact matchChunks_success_append input pos afterTables next _ _ tableRun
    (matchChunks_success_append input afterTables afterCoefficient next _ _ coefficientRun evaluationRun)

private theorem chunksFrame (input : Slice Std.U8) (pos stop : Std.Usize) (chunks : List (Slice Std.U8))
    (run : matchChunks input pos chunks = ok (some stop)) :
    suffix input pos = chunks.flatMap (fun c => c.val.map wireByte) ++ suffix input stop := by
  induction chunks generalizing pos with
  | nil => cases run; rfl
  | cons c cs ih =>
    simp only [matchChunks] at run
    obtain ⟨opt,read,run⟩ := successfulBind run
    obtain _ | next := opt <;> try cases Result.ok.inj run
    rw [(match_chunk_frame _ _ _ _ read).2,ih next run,List.flatMap_cons,List.append_assoc]

/-- Match the ordered serialized fields of each live NTT child against the
proof bytes and recover the canonical child stream at the returned cursor.
The write boundaries may differ from those of the canonical codec. -/
theorem ntt_child_stream_frame
    (input : Slice Std.U8) (start count stop : Std.Usize)
    (children : List NativeGoldNttRelationWire.Proof)
    (countAt : count.val = children.length)
    (tables coefficient evaluation : Nat → List (Slice Std.U8)) :
    let bytes := fun chunks : List (Slice Std.U8) => chunks.flatMap (fun c => c.val.map wireByte)
    (∀ k (inside : k < children.length),
      bytes (tables k) =
        NativeLookupRequestWire.tableCodec.encode children[k].coefficients ++
          NativeLookupRequestWire.tableCodec.encode children[k].evaluations ∧
      bytes (coefficient k) =
        NativeGoldBatchOpening.codec.encode children[k].coefficientOpening ∧
      bytes (evaluation k) =
        NativeGoldBatchOpening.codec.encode children[k].evaluationOpening) →
    matchChunks input start ((List.range count.val).flatMap
      (fun k => tables k ++ (coefficient k ++ evaluation k))) = ok (some stop) →
    suffix input start =
      children.flatMap NativeGoldNttRelationWire.proofCodec.encode ++ suffix input stop := by
  intro bytes serialized matched
  let childWrites := fun k => tables k ++ (coefficient k ++ evaluation k)
  have ordered :
      (List.range count.val).map (fun k => bytes (childWrites k)) =
        children.map NativeGoldNttRelationWire.proofCodec.encode := by
    apply List.ext_getElem
    · simpa only [List.length_map, List.length_range] using countAt
    · intro k _ right
      have inside : k < children.length := by simpa only [List.length_map] using right
      obtain ⟨tableBytes, coBytes, evBytes⟩ := serialized k inside
      simp only [List.getElem_map, List.getElem_range]
      change bytes (tables k ++ (coefficient k ++ evaluation k)) =
        NativeGoldNttRelationWire.proofCodec.encode children[k]
      simp only [bytes, List.flatMap_append] at tableBytes coBytes evBytes ⊢
      rw [tableBytes, coBytes, evBytes, List.append_assoc]
      rfl
  have combined := congrArg List.flatten ordered
  simp only [List.flatten_eq_flatMap, List.flatMap_map, id_eq] at combined
  have frame := chunksFrame input start stop ((List.range count.val).flatMap childWrites) matched
  rw [List.flatMap_assoc] at frame
  exact frame.trans (congrArg (· ++ suffix input stop) combined)


/-- A canonical count followed by the matched child stream decodes to the
live children and leaves the suffix at the serializer's returned cursor. -/
theorem ntt_vector_decode_of_child_stream
    (input : Slice Std.U8) (start first stop : Std.Usize) (encoded : Std.U64)
    (children : NativePrefixCodec.Vector NativeGoldNttRelationWire.Proof)
    (countRead : statement.word input start = ok (some (encoded, first)))
    (countAt : encoded.val = children.val.length)
    (childFrame : suffix input first =
      children.val.flatMap NativeGoldNttRelationWire.proofCodec.encode ++ suffix input stop) :
    (NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec).read (suffix input start) =
      some (children, suffix input stop) := by
  have countFrame := word_prefixes input start encoded first countRead
  have countWord : wireWord encoded = (⟨children.val.length, children.property⟩ : NativeUsizeMessage.Usize) :=
    Fin.ext countAt
  change suffix input start = NativeUsizeMessage.encode (wireWord encoded) ++ suffix input first at countFrame
  rw [countFrame, countWord, childFrame, ← List.append_assoc]
  exact (NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec).read_encode children _

/-- The extracted count gate and child loop recover the live NTT vector
when the callback writes have the canonical field encodings. -/
theorem ntt_vector_decode_of_writer {E F : Type}
    (target : System.Platform.numBits = 64)
    (check : core.ops.function.FnMut F (Std.Usize × Std.Usize) (core.result.Result Std.Usize E))
    (input : Slice Std.U8) (start first count stop : Std.Usize) (state : F)
    (children : NativePrefixCodec.Vector NativeGoldNttRelationWire.Proof)
    (countAt : count.val = children.val.length)
    (tables coefficient evaluation : Nat → List (Slice Std.U8))
    (gate : statement.ntt_children_start input start count = ok (some first))
    (run : statement.match_ntt_children check first count state = ok (.Ok stop))
    (compares : ∀ current updated index pos next,
      index.val < count.val →
      check.call_mut current (index, pos) = ok (.Ok next, updated) →
      ∃ afterTables afterCoefficient,
        matchWrites input pos (tables index.val) = ok (some afterTables) ∧
        matchWrites input afterTables (coefficient index.val) = ok (some afterCoefficient) ∧
        matchWrites input afterCoefficient (evaluation index.val) = ok (some next)) :
    let bytes := fun chunks : List (Slice Std.U8) => chunks.flatMap (fun c => c.val.map wireByte)
    (∀ k (inside : k < children.val.length),
      bytes (tables k) =
        NativeLookupRequestWire.tableCodec.encode children.val[k].coefficients ++
          NativeLookupRequestWire.tableCodec.encode children.val[k].evaluations ∧
      bytes (coefficient k) = compiledBatchOpeningBytes children.val[k].coefficientOpening ∧
      bytes (evaluation k) = compiledBatchOpeningBytes children.val[k].evaluationOpening) →
    (NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec).read (suffix input start) =
      some (children, suffix input stop) := by
  intro bytes serialized
  simp only [compiled_batch_opening_bytes_exact] at serialized
  obtain ⟨encoded, countRead, rawAt⟩ := ntt_children_start_success target input start count first gate
  have matched := match_ntt_children_opening_stream check input first count stop state
    tables coefficient evaluation run compares
  have frame := ntt_child_stream_frame input first count stop children.val countAt
    tables coefficient evaluation serialized matched
  exact ntt_vector_decode_of_child_stream input start first stop encoded children
    countRead (rawAt.trans countAt) frame

def wireDigestPath (target : System.Platform.numBits = 64)
    (path : Slice statement.Digest512) : NativePrefixCodec.Vector NativeRootMessage.Digest :=
  ⟨path.val.map profileDigest, by
    have fits := path.len.hmax
    rw [UScalarTy.Usize_numBits_eq, target, Slice.len_val] at fits
    simpa only [List.length_map] using fits⟩

/-- A successful direct path comparison matches the length prefix and each
fixed-size digest, preserving the indexed path across calls. -/
theorem match_wire_path_frame (target : System.Platform.numBits = 64)
    (input : Slice Std.U8) (start stop : Std.Usize) (path : Slice statement.Digest512)
    (run : statement.match_wire_path input start path = ok (some stop)) :
    suffix input start = (NativePrefixCodec.vector NativeByteCodec.digest).encode (wireDigestPath target path) ++
      suffix input stop := by
  unfold statement.match_wire_path at run
  obtain ⟨result, matched, returned⟩ := successfulBind run
  cases result with
  | Err _ => cases Result.ok.inj returned
  | Ok next =>
    have ending := Option.some.inj (Result.ok.inj returned)
    subst next
    have count : path.len.val = (wireDigestPath target path).val.length := by
      simp only [Slice.len_val, wireDigestPath, List.length_map]
    apply match_wire_vector_codec_frame target NativeByteCodec.digest
      statement.match_wire_path.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultUsizeTuple
      input start path.len stop () (input, path) (wireDigestPath target path) count
      (fun capture => capture = (input, path)) rfl matched
    intro current updated index pos next inside called held
    subst current
    have bound : index.val < path.val.length := by simpa only [wireDigestPath, List.length_map] using inside
    obtain ⟨digest, indexed, atIndex⟩ := WP.spec_imp_exists (Slice.index_usize_spec path index bound)
    simp only [statement.match_wire_path.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultUsizeTuple.call_mut,
      indexed, bind_tc_ok, lift] at called
    obtain ⟨outcome, compared, verdict⟩ := successfulBind called
    cases outcome with
    | none => cases congrArg Prod.fst (Result.ok.inj verdict)
    | some endPos =>
      have same := Result.ok.inj verdict
      have status := congrArg Prod.fst same
      change core.result.Result.Ok (E := Unit) endPos = core.result.Result.Ok next at status
      have cursor := core.result.Result.Ok.inj status
      subst endPos
      refine ⟨(congrArg Prod.snd same).symm, ?_⟩
      have frame := (match_chunk_frame input pos (Array.to_slice digest) next compared).2
      rw [show (Array.to_slice digest).val = digest.val from rfl, ← profileDigest_bytes] at frame
      simpa only [atIndex, wireDigestPath, List.getElem_map] using frame

def wireColumnModel (target : System.Platform.numBits = 64)
    (column : statement.WireColumn statement.native_field.Goldilocks statement.Digest512) :
    NativeGoldColumnAuthentication.Column :=
  ⟨goldWireSliceRow target (alloc.vec.Vec.deref column.values),
    wireDigestPath target (alloc.vec.Vec.deref column.path)⟩

def wireOpeningModel (target : System.Platform.numBits = 64)
    (test : Slice statement.native_field.Goldilocks)
    (evaluations : Slice (alloc.vec.Vec statement.native_field.Goldilocks))
    (columns : Slice (statement.WireColumn statement.native_field.Goldilocks statement.Digest512)) :
    NativeGoldBatchOpening.Opening :=
  ⟨goldWireSliceRow target test, goldWireTable target evaluations,
    ⟨columns.val.map (wireColumnModel target), by
      have fits := columns.len.hmax
      rw [UScalarTy.Usize_numBits_eq, target, Slice.len_val] at fits
      simpa only [List.length_map] using fits⟩⟩

/-- The direct opening check identifies the exact canonical bytes of all
live responses and authenticated columns at the returned cursor. -/
theorem match_wire_opening_frame (target : System.Platform.numBits = 64)
    (input : Slice Std.U8) (start stop : Std.Usize)
    (test : Slice statement.native_field.Goldilocks)
    (evaluations : Slice (alloc.vec.Vec statement.native_field.Goldilocks))
    (columns : Slice (statement.WireColumn statement.native_field.Goldilocks statement.Digest512))
    (run : statement.match_wire_opening input start test evaluations columns = ok (some stop)) :
    suffix input start = NativeGoldBatchOpening.codec.encode (wireOpeningModel target test evaluations columns) ++
      suffix input stop := by
  let model := wireOpeningModel target test evaluations columns
  obtain ⟨afterTest, afterEvaluations, testRun, evaluationsRun, columnsRun⟩ :=
    match_wire_opening_success input start stop test evaluations columns run
  have testFrame := match_gold_wire_row_frame target input start afterTest test testRun
  have evaluationsFrame := match_gold_wire_table_frame target input afterTest afterEvaluations evaluations evaluationsRun
  have count : columns.len.val = model.columns.val.length := by simp only [Slice.len_val, model, wireOpeningModel, List.length_map]
  have columnsFrame := match_wire_vector_codec_frame target NativeGoldColumnAuthentication.columnCodec
    statement.match_wire_opening.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultUsizeTuple
    input afterEvaluations columns.len stop () (columns, input) model.columns count
    (fun capture => capture = (columns, input)) rfl columnsRun (by
      intro current updated index pos next inside called held
      subst current
      have bound : index.val < columns.val.length := by simpa only [model, wireOpeningModel, List.length_map] using inside
      obtain ⟨column, indexed, atIndex⟩ := WP.spec_imp_exists (Slice.index_usize_spec columns index bound)
      simp only [statement.match_wire_opening.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultUsizeTuple.call_mut,
        indexed, bind_tc_ok] at called
      obtain ⟨valuesResult, valuesRun, rest⟩ := successfulBind called
      cases valuesResult with
      | none => cases congrArg Prod.fst (Result.ok.inj rest)
      | some afterValues =>
        obtain ⟨pathResult, pathRun, returned⟩ := successfulBind rest
        cases pathResult with
        | none => cases congrArg Prod.fst (Result.ok.inj returned)
        | some endPos =>
          have same := Result.ok.inj returned
          have status := congrArg Prod.fst same
          change core.result.Result.Ok (E := Unit) endPos = core.result.Result.Ok next at status
          have cursor := core.result.Result.Ok.inj status
          subst endPos
          refine ⟨(congrArg Prod.snd same).symm, ?_⟩
          have valuesFrame := match_gold_wire_row_frame target input pos afterValues
            (alloc.vec.Vec.deref column.values) valuesRun
          have pathFrame := match_wire_path_frame target input afterValues next
            (alloc.vec.Vec.deref column.path) pathRun
          have columnFrame : suffix input pos =
              NativeGoldColumnAuthentication.columnCodec.encode (wireColumnModel target column) ++ suffix input next := by
            rw [valuesFrame, pathFrame, ← List.append_assoc]
            rfl
          simpa only [atIndex, model, wireOpeningModel, List.getElem_map] using columnFrame)
  rw [testFrame, evaluationsFrame, columnsFrame]
  change _ = (NativeLookupRequestWire.rowCodec.encode model.test ++
    (NativeLookupRequestWire.tableCodec.encode model.evaluations ++
      (NativePrefixCodec.vector NativeGoldColumnAuthentication.columnCodec).encode model.columns)) ++ suffix input stop
  simp only [List.append_assoc]
  rfl

/-- The direct Rust checks account for every canonical field of a live NTT
child through the returned cursor. -/
theorem ntt_child_frame_of_direct_checks (target : System.Platform.numBits = 64)
    (input : Slice Std.U8) (start afterTables afterCoefficient stop : Std.Usize)
    (coefficients evaluations coefficientRows evaluationRows : Slice (alloc.vec.Vec statement.native_field.Goldilocks))
    (coefficientTest evaluationTest : Slice statement.native_field.Goldilocks)
    (coefficientColumns evaluationColumns : Slice (statement.WireColumn statement.native_field.Goldilocks statement.Digest512))
    (tablesRun : statement.match_folded_tables input start coefficients evaluations = ok (some afterTables))
    (coefficientRun : statement.match_wire_opening input afterTables coefficientTest coefficientRows coefficientColumns =
      ok (some afterCoefficient))
    (evaluationRun : statement.match_wire_opening input afterCoefficient evaluationTest evaluationRows evaluationColumns =
      ok (some stop)) :
    let child : NativeGoldNttRelationWire.Proof :=
      ⟨goldWireTable target coefficients, goldWireTable target evaluations,
        wireOpeningModel target coefficientTest coefficientRows coefficientColumns,
        wireOpeningModel target evaluationTest evaluationRows evaluationColumns⟩
    suffix input start = NativeGoldNttRelationWire.proofCodec.encode child ++ suffix input stop := by
  intro child
  rw [match_folded_tables_frame target input start afterTables coefficients evaluations tablesRun,
    match_wire_opening_frame target input afterTables afterCoefficient
      coefficientTest coefficientRows coefficientColumns coefficientRun,
    match_wire_opening_frame target input afterCoefficient stop
      evaluationTest evaluationRows evaluationColumns evaluationRun]
  change _ = (NativeLookupRequestWire.tableCodec.encode child.coefficients ++
    (NativeLookupRequestWire.tableCodec.encode child.evaluations ++
      (NativeGoldBatchOpening.codec.encode child.coefficientOpening ++
        NativeGoldBatchOpening.codec.encode child.evaluationOpening))) ++ suffix input stop
  simp only [List.append_assoc]
  rfl

def wireBatchOpeningModel (target : System.Platform.numBits = 64)
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512) :
    NativeGoldBatchOpening.Opening :=
  wireOpeningModel target (alloc.vec.Vec.deref opening.test)
    (alloc.vec.Vec.deref opening.evaluations) (alloc.vec.Vec.deref opening.columns)

def wireNttChildModel (target : System.Platform.numBits = 64)
    (child : statement.WireNttProof statement.native_field.Goldilocks
      (statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)) :
    NativeGoldNttRelationWire.Proof :=
  ⟨goldWireTable target (alloc.vec.Vec.deref child.coefficients),
    goldWireTable target (alloc.vec.Vec.deref child.evaluations),
    wireBatchOpeningModel target child.coefficient_opening,
    wireBatchOpeningModel target child.evaluation_opening⟩

/-- A successful execution of the entrypoint's NTT child callback matches
the canonical bytes of the live proof through its returned cursor. -/
theorem match_wire_ntt_child_frame (target : System.Platform.numBits = 64)
    (input : Slice Std.U8) (start stop : Std.Usize)
    (child : statement.WireNttProof statement.native_field.Goldilocks
      (statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512))
    (run : statement.match_wire_ntt_child input start child = ok (.Ok stop)) :
    suffix input start = NativeGoldNttRelationWire.proofCodec.encode (wireNttChildModel target child) ++
      suffix input stop := by
  unfold statement.match_wire_ntt_child at run
  obtain ⟨tables, tablesRun, afterTableRun⟩ := successfulBind run
  cases tables with
  | none => cases Result.ok.inj afterTableRun
  | some afterTables =>
    obtain ⟨coefficient, coefficientRun, afterCoefficientRun⟩ := successfulBind afterTableRun
    cases coefficient with
    | none => cases Result.ok.inj afterCoefficientRun
    | some afterCoefficient =>
      obtain ⟨evaluation, evaluationRun, returned⟩ := successfulBind afterCoefficientRun
      cases evaluation with
      | none => cases Result.ok.inj returned
      | some next =>
        have ending : next = stop := core.result.Result.Ok.inj (Result.ok.inj returned)
        subst next
        exact ntt_child_frame_of_direct_checks target input start afterTables afterCoefficient stop
          _ _ _ _ _ _ _ _ tablesRun coefficientRun evaluationRun

def wireNttChildrenModel (target : System.Platform.numBits = 64)
    (children : Slice (statement.WireNttProof statement.native_field.Goldilocks
      (statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512))) :
    NativePrefixCodec.Vector NativeGoldNttRelationWire.Proof :=
  ⟨children.val.map (wireNttChildModel target), by
    have fits := children.len.hmax
    rw [UScalarTy.Usize_numBits_eq, target, Slice.len_val] at fits
    simpa only [List.length_map] using fits⟩

/-- The entrypoint's successful count, child, and range checks account for
the entire canonical NTT vector at its claimed ending cursor. -/
theorem check_ntt_opening_status_frame (target : System.Platform.numBits = 64)
    (input : Slice Std.U8) (start stop : Std.Usize)
    (children : Slice (statement.WireNttProof statement.native_field.Goldilocks
      (statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)))
    (run : statement.check_ntt_opening_status input start stop children = ok (.Ok ())) :
    suffix input start = (NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec).encode
      (wireNttChildrenModel target children) ++ suffix input stop := by
  let check := statement.check_ntt_opening_status.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultUsizeNttWireMismatch
  have gated : ∃ first, statement.ntt_children_start input start children.len = ok (some first) ∧
      statement.match_ntt_children check first children.len (input, children) = ok (.Ok stop) := by
    unfold statement.check_ntt_opening_status at run
    obtain ⟨countResult, checked, remaining⟩ := successfulBind run
    cases countResult with
    | none => cases Result.ok.inj remaining
    | some first =>
      obtain ⟨verdict, childrenRun, finished⟩ := successfulBind remaining
      cases verdict with
      | Err error =>
        change ok (core.result.Result.Err (T := Unit) error) =
          ok (core.result.Result.Ok ()) at finished
        cases Result.ok.inj finished
      | Ok cursor =>
        by_cases exactEnd : cursor = stop
        · exact ⟨first, checked, by simpa only [exactEnd] using childrenRun⟩
        · change (if cursor = stop then ok (core.result.Result.Ok ())
            else ok (core.result.Result.Err statement.NttWireMismatch.End)) =
              ok (core.result.Result.Ok ()) at finished
          simp [exactEnd] at finished
  obtain ⟨first, gate, childRun⟩ := gated
  obtain ⟨raw, read, rawAt⟩ := ntt_children_start_success target input start children.len first gate
  have fits := children.len.hmax
  rw [UScalarTy.Usize_numBits_eq, target] at fits
  have castAt : raw = UScalar.cast .U64 children.len := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt fits, rawAt]
  rw [castAt] at read
  have checkedCount :=
    (match_wire_word_iff input start first (UScalar.cast .U64 children.len)).mpr read
  have matched : statement.match_wire_vector check input start children.len statement.NttWireMismatch.Count
      (input, children) = ok (.Ok stop) := by
    simp only [statement.match_wire_vector, lift, bind_tc_ok, checkedCount]
    exact childRun
  have count : children.len.val = (wireNttChildrenModel target children).val.length := by
    simp only [Slice.len_val, wireNttChildrenModel, List.length_map]
  apply match_wire_vector_codec_frame target NativeGoldNttRelationWire.proofCodec check
    input start children.len stop statement.NttWireMismatch.Count (input, children)
    (wireNttChildrenModel target children) count (fun capture => capture = (input, children)) rfl matched
  intro current updated index pos next inside called held
  subst current
  have bound : index.val < children.val.length := by simpa only [wireNttChildrenModel, List.length_map] using inside
  obtain ⟨child, indexed, atIndex⟩ := WP.spec_imp_exists (Slice.index_usize_spec children index bound)
  change check.call_mut (input, children) (index, pos) = _ at called
  simp only [check, statement.check_ntt_opening_status.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultUsizeNttWireMismatch.call_mut,
    indexed, bind_tc_ok] at called
  obtain ⟨verdict, childChecked, returned⟩ := successfulBind called
  have same := Result.ok.inj returned
  have accepted : verdict = .Ok next := congrArg Prod.fst same
  rw [accepted] at childChecked
  refine ⟨(congrArg Prod.snd same).symm, ?_⟩
  have frame := match_wire_ntt_child_frame target input pos next child childChecked
  simpa only [atIndex, wireNttChildrenModel, List.getElem_map] using frame

/-- The native range check identifies the header NTT vector of the exact
proof decoded from the same file and scanned layout. -/
theorem calibrated_proof_live_ntt (target : System.Platform.numBits = 64)
    (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (layout : Std.Usize × Std.Usize × Std.Usize)
    (proof : ConstructedGoldPbsExternalPacketCodec.Proof)
    (children : Slice (statement.WireNttProof statement.native_field.Goldilocks
      (statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)))
    (scanned : statement.proof input profile version = ok (some layout))
    (decoded : NativeExactCodec.read ConstructedGoldPbsExternalPacketCodec.proofCodec
      (input.val.map wireByte) = some proof)
    (checked : statement.check_ntt_opening_status input layout.2.1 layout.2.2 children = ok (.Ok ())) :
    proof.1.payload.ntt = wireNttChildrenModel target children := by
  obtain ⟨p, _, _, _, _, read, frame⟩ :=
    calibrated_proof_counts_with_ntt input profile version layout scanned
  have proofAt : p = proof := Option.some.inj (read.symm.trans decoded)
  subst p
  let codec := NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec
  have live := check_ntt_opening_status_frame target input layout.2.1 layout.2.2 children checked
  exact (codec.prefix_injective _ _ _ _ (frame.symm.trans live)).1

/-- The packet used by the adaptive verifier has the same NTT children as
the typed Rust proof accepted by the direct range check. -/
theorem calibrated_packet_live_ntt {M : Type} (target : System.Platform.numBits = 64)
    (initial : M) (statementFile proofFile : Slice Std.U8)
    (profile : Array Std.U8 64#usize) (version : Std.U32) (layout : Std.Usize × Std.Usize × Std.Usize)
    (packet : ConstructedGoldPbsExternalSetup.Packet M)
    (children : Slice (statement.WireNttProof statement.native_field.Goldilocks
      (statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)))
    (scanned : statement.proof proofFile profile version = ok (some layout))
    (decoded : ConstructedGoldPbsExternalPacketCodec.decodeFiles initial
      (statementFile.val.map wireByte) (proofFile.val.map wireByte) = some packet)
    (checked : statement.check_ntt_opening_status proofFile layout.2.1 layout.2.2 children = ok (.Ok ())) :
    packet.proof.payload.ntt = wireNttChildrenModel target children := by
  have bytes := (ConstructedGoldPbsExternalPacketCodec.decodeFiles_sound _ _ _ _ decoded).2.1
  exact calibrated_proof_live_ntt target proofFile profile version layout
    (packet.proof, packet.accumulator, packet.monomial, packet.switching)
    children scanned ((NativeExactCodec.read_iff ..).mpr bytes) checked

/-- The live folded-table check and the two opening comparisons account for
one complete NTT child, through the evaluation writer's returned cursor. -/
theorem ntt_child_decode_of_live_checks (target : System.Platform.numBits = 64)
    (input : Slice Std.U8) (start afterTables afterCoefficient stop : Std.Usize)
    (coefficients evaluations : Slice (alloc.vec.Vec statement.native_field.Goldilocks))
    (coefficient evaluation : NativeGoldBatchOpening.Opening)
    (coefficientChunks evaluationChunks : List (Slice Std.U8))
    (tablesRun : statement.match_folded_tables input start coefficients evaluations = ok (some afterTables))
    (coefficientRun : matchWrites input afterTables coefficientChunks = ok (some afterCoefficient))
    (evaluationRun : matchWrites input afterCoefficient evaluationChunks = ok (some stop))
    (coefficientBytes : coefficientChunks.flatMap (fun c => c.val.map wireByte) =
      compiledBatchOpeningBytes coefficient)
    (evaluationBytes : evaluationChunks.flatMap (fun c => c.val.map wireByte) =
      compiledBatchOpeningBytes evaluation) :
    NativeGoldNttRelationWire.proofCodec.read (suffix input start) =
      some (⟨goldWireTable target coefficients, goldWireTable target evaluations, coefficient, evaluation⟩,
        suffix input stop) := by
  simp only [matchWrites_eq_matchChunks] at coefficientRun evaluationRun
  have tablesFrame := match_folded_tables_frame target input start afterTables coefficients evaluations tablesRun
  have coefficientFrame := chunksFrame input afterTables afterCoefficient coefficientChunks coefficientRun
  have evaluationFrame := chunksFrame input afterCoefficient stop evaluationChunks evaluationRun
  rw [coefficientBytes, compiled_batch_opening_bytes_exact] at coefficientFrame
  rw [evaluationBytes, compiled_batch_opening_bytes_exact] at evaluationFrame
  let child : NativeGoldNttRelationWire.Proof :=
    ⟨goldWireTable target coefficients, goldWireTable target evaluations, coefficient, evaluation⟩
  have frame : suffix input start = NativeGoldNttRelationWire.proofCodec.encode child ++ suffix input stop := by
    rw [tablesFrame, coefficientFrame, evaluationFrame]
    change _ = (NativeLookupRequestWire.tableCodec.encode (goldWireTable target coefficients) ++
      (NativeLookupRequestWire.tableCodec.encode (goldWireTable target evaluations) ++
        (NativeGoldBatchOpening.codec.encode coefficient ++ NativeGoldBatchOpening.codec.encode evaluation))) ++
      suffix input stop
    simp only [List.append_assoc]
  rw [frame]
  exact NativeGoldNttRelationWire.proofCodec.read_encode child _

/-- A completed sequence of native writer calls reproduces exactly the submitted file. -/
theorem serialized_file (input : Slice Std.U8) (chunks : List (Slice Std.U8)) (stop : Std.Usize)
    (writes : matchChunks input 0#usize chunks = ok (some stop))
    (complete : statement.matched_file input stop = ok true) :
    chunks.flatMap (fun c => c.val.map wireByte) = input.val.map wireByte := by
  have endAt : stop = input.len := by simpa [statement.matched_file] using Result.ok.inj complete
  simpa [suffix,endAt] using (chunksFrame input _ _ chunks writes).symm

private theorem matchChunks_complete (input : Slice Std.U8) (pos : Std.Usize)
    (chunks : List (Slice Std.U8)) (tail : InputIndexedOracle.Input)
    (bound : pos.val ≤ input.val.length)
    (frame : suffix input pos = chunks.flatMap (fun c => c.val.map wireByte) ++ tail) :
    ∃ stop, matchChunks input pos chunks = ok (some stop) ∧
      stop.val ≤ input.val.length ∧ suffix input stop = tail := by
  induction chunks generalizing pos with
  | nil => exact ⟨pos,rfl,bound,by simpa using frame⟩
  | cons chunk chunks ih =>
    have firstFrame : suffix input pos = chunk.val.map wireByte ++
        (chunks.flatMap (fun c => c.val.map wireByte) ++ tail) := by
      simpa only [List.flatMap_cons,List.append_assoc] using frame
    obtain ⟨next,first,fits,rest⟩ := match_chunk_complete input pos chunk bound _ firstFrame
    obtain ⟨stop,run,finalFit,unread⟩ := ih next fits rest
    exact ⟨stop,by simp [matchChunks,first,run],finalFit,unread⟩

/-- A streaming write succeeds exactly when its concatenated bytes match
at the starting cursor. The return cursor advances by that byte count. -/
theorem matchWrites_success_iff (input : Slice Std.U8) (start stop : Std.Usize)
    (chunks : List (Slice Std.U8)) (bound : start.val ≤ input.val.length) :
    let bytes := chunks.flatMap (fun c => c.val.map wireByte)
    matchWrites input start chunks = ok (some stop) ↔
      suffix input start = bytes ++ suffix input stop ∧ stop.val = start.val + bytes.length := by
  intro bytes
  rw [matchWrites_eq_matchChunks]
  have advance (next : Std.Usize) (run : matchChunks input start chunks = ok (some next)) :
      next.val = start.val + bytes.length := by
    obtain ⟨middle, _, empty, atMiddle⟩ :=
      matchChunks_success_split input start next chunks [] (by simpa only [List.append_nil] using run)
    have same : middle = next := by simpa [matchChunks] using empty
    exact (congrArg UScalar.val same.symm).trans atMiddle
  constructor
  · intro run
    exact ⟨chunksFrame input start stop chunks run, advance stop run⟩
  · rintro ⟨frame, stopAt⟩
    obtain ⟨next, run, _, _⟩ := matchChunks_complete input start chunks (suffix input stop) bound frame
    have same : next = stop := UScalar.eq_of_val_eq ((advance next run).trans stopAt.symm)
    simpa only [same] using run

/-- A bincode write stream can be replaced by canonically grouped chunks
with the same bytes and the same successful return cursor. -/
theorem matchWrites_success_rechunk (input : Slice Std.U8) (start stop : Std.Usize)
    (emitted canonical : List (Slice Std.U8)) (bound : start.val ≤ input.val.length)
    (sameBytes : emitted.flatMap (fun c => c.val.map wireByte) =
      canonical.flatMap (fun c => c.val.map wireByte)) :
    matchWrites input start emitted = ok (some stop) ↔
      matchWrites input start canonical = ok (some stop) := by
  have emittedSpec := matchWrites_success_iff input start stop emitted bound
  have canonicalSpec := matchWrites_success_iff input start stop canonical bound
  dsimp only at emittedSpec canonicalSpec
  rw [emittedSpec, canonicalSpec, sameBytes]

/-- The streaming comparison accepts exactly the submitted file bytes,
independently of how the serializer splits its writes. -/
theorem serialized_file_iff (input : Slice Std.U8) (chunks : List (Slice Std.U8)) :
    (∃ stop, matchChunks input 0#usize chunks = ok (some stop) ∧ statement.matched_file input stop = ok true) ↔
      chunks.flatMap (fun c => c.val.map wireByte) = input.val.map wireByte := by
  constructor
  · rintro ⟨stop,writes,complete⟩
    exact serialized_file input chunks stop writes complete
  · intro bytes
    have zero : (0#usize : Std.Usize).val = 0 := rfl
    obtain ⟨stop,writes,fit,unread⟩ := matchChunks_complete input 0#usize chunks []
      (by rw [zero]; exact Nat.zero_le _) (by simpa only [suffix,zero,List.drop_zero,List.append_nil] using bytes.symm)
    have len := congrArg List.length unread
    simp only [suffix,List.length_map,List.length_drop,List.length_nil] at len
    have eof : stop = input.len := UScalar.eq_of_val_eq (by
      rw [Slice.len_val]
      change stop.val = input.val.length
      omega)
    exact ⟨stop,writes,by simp [statement.matched_file,eof]⟩

private abbrev StatementCiphertext := Array Std.U64 728#usize × Std.U64

private def serializeConstructedCiphertext (c : StatementCiphertext) : Result InputIndexedOracle.Input := do
  let mask ← c.1.val.mapM fieldOps.new
  let body ← fieldOps.new c.2
  pure ((728#u64 :: mask ++ [body]).flatMap fun word => NativeUsizeMessage.encode (wireWord word))

private theorem serializeConstructedCiphertext_bytes (c : StatementCiphertext) :
    serializeConstructedCiphertext c = ok
      ((ciphertextWords c).flatMap fun word => NativeUsizeMessage.encode (wireWord word)) := by
  have retained (words : List Std.U64) : words.mapM fieldOps.new = ok words := by
    induction words with
    | nil => rfl
    | cons word tail ih =>
      simp only [List.mapM_cons,ih,bind_tc_ok]
      rfl
  simp only [serializeConstructedCiphertext,retained,bind_tc_ok,ciphertextWords]
  rfl

/-- The audited six-field statement serializer emits the exact bytes
consumed by the statement scanner. The field constructor retains the stored
word for every Goldilocks representative. -/
theorem native_statement_serializer_bytes (input : Slice Std.U8)
    (parsed : Array StatementCiphertext 3#usize)
    (run : statement.statement input = ok (some parsed)) :
    (do let pieces ← parsed.val.mapM serializeConstructedCiphertext
        pure pieces.flatten) = ok (input.val.map wireByte) := by
  obtain ⟨l,r,o,fields,_⟩ := statement_wire_fields input parsed run
  have consumed := reads_bytes (word_prefixes input) (statement_reads input parsed run)
  have exactBytes : (parsed.val.flatMap ciphertextWords).flatMap
      (fun word => NativeUsizeMessage.encode (wireWord word)) = input.val.map wireByte := by
    simpa [Slice.len_val] using consumed.symm
  rw [← exactBytes,fields]
  simp [Array.make,List.mapM_cons,serializeConstructedCiphertext_bytes,List.flatMap_append,
    List.flatten,pure]

/-- Once the typed statement serializer emits its stream, the native
comparison accepts any chunking of that stream. -/
theorem native_statement_serializer_check (input : Slice Std.U8)
    (parsed : Array StatementCiphertext 3#usize)
    (run : statement.statement input = ok (some parsed)) (chunks : List (Slice Std.U8))
    (emitted : (do let pieces ← parsed.val.mapM serializeConstructedCiphertext
                   pure pieces.flatten) = ok (chunks.flatMap (fun c => c.val.map wireByte))) :
    ∃ stop, matchChunks input 0#usize chunks = ok (some stop) ∧ statement.matched_file input stop = ok true :=
  (serialized_file_iff input chunks).mpr (Result.ok.inj (emitted.symm.trans (native_statement_serializer_bytes input parsed run)))

/-- The actual proof-file scan fixes the unique modeled decoding of every
complete byte stream accepted by the native reserialization check. -/
theorem serialized_proof_decode (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (layout : Std.Usize × Std.Usize × Std.Usize)
    (chunks : List (Slice Std.U8)) (stop : Std.Usize)
    (scanned : statement.proof input profile version = ok (some layout))
    (writes : matchChunks input 0#usize chunks = ok (some stop))
    (complete : statement.matched_file input stop = ok true) :
    ∃ p : ConstructedGoldPbsExternalPacketCodec.Proof,
      p.1.profileId = profileDigest profile ∧ p.1.protocolVersion = version.bv.toFin ∧
      ∀ q, ConstructedGoldPbsExternalPacketCodec.proofCodec.encode q = chunks.flatMap (fun c => c.val.map wireByte) ↔ q = p := by
  obtain ⟨p,id,ver,decoded⟩ := calibrated_proof_decode input profile version layout scanned
  refine ⟨p,id,ver,?_⟩
  intro q
  rw [serialized_file input chunks stop writes complete,← NativeExactCodec.read_iff,decoded]
  simp [eq_comm]

/-- Checking the decoded Rust header on the same file pins both typed fields
to the independently supplied profile and version. -/
theorem typed_header_agreement (input : Slice Std.U8) (expected typed : Array Std.U8 64#usize)
    (version actual : Std.U32) (layout : Std.Usize × Std.Usize × Std.Usize) (stop : Std.Usize)
    (file : statement.proof input expected version = ok (some layout))
    (checked : statement.proof_prefix input typed actual = ok (some stop)) :
    typed.val = expected.val ∧ actual = version := by
  unfold statement.proof at file
  obtain ⟨opt,first,file⟩ := successfulBind file
  obtain _ | start := opt <;> try cases Result.ok.inj file
  obtain ⟨id₁,w₁⟩ := (proof_prefix_iff ..).mp first
  obtain ⟨id₂,w₂⟩ := (proof_prefix_iff ..).mp checked
  have pair := Option.some.inj (Result.ok.inj (w₂.symm.trans w₁))
  have v := congrArg (fun p : Std.U64 × Std.Usize => p.1.val) pair
  refine ⟨id₂.symm.trans id₁,UScalar.eq_imp _ _ ?_⟩
  simpa only [core.convert.num.FromU64U32.from_val_eq] using v

/-- A typed proof whose serializer stream represents the modeled proof
automatically passes the typed header recheck once its bytes match the file. -/
theorem typed_proof_recheck_of_serialization (input : Slice Std.U8)
    (typed : Array Std.U8 64#usize) (actual : Std.U32)
    (proof : ConstructedGoldPbsExternalPacketCodec.Proof)
    (id : proof.1.profileId = profileDigest typed) (version : proof.1.protocolVersion = actual.bv.toFin)
    (chunks : List (Slice Std.U8)) (stop : Std.Usize)
    (serialized : ConstructedGoldPbsExternalPacketCodec.proofCodec.encode proof =
      chunks.flatMap (fun c => c.val.map wireByte))
    (writes : matchChunks input 0#usize chunks = ok (some stop))
    (complete : statement.matched_file input stop = ok true) :
    ∃ header, statement.proof_prefix input typed actual = ok (some header) := by
  have bytes := (serialized.trans (serialized_file input chunks stop writes complete)).symm
  rw [proofCodec_sections_frame, id, version] at bytes
  obtain ⟨header,run,_⟩ := canonical_proof_prefix input typed actual _ bytes
  exact ⟨header,run⟩

/-- The scanner and streaming check identify the same proof and header as
the modeled image of the Rust typed value. -/
theorem typed_proof_image_agreement (input : Slice Std.U8)
    (expected typed : Array Std.U8 64#usize) (version actual : Std.U32)
    (proof : ConstructedGoldPbsExternalPacketCodec.Proof)
    (id : proof.1.profileId = profileDigest typed) (ver : proof.1.protocolVersion = actual.bv.toFin)
    (layout : Std.Usize × Std.Usize × Std.Usize) (chunks : List (Slice Std.U8)) (stop : Std.Usize)
    (scanned : statement.proof input expected version = ok (some layout))
    (serialized : ConstructedGoldPbsExternalPacketCodec.proofCodec.encode proof =
      chunks.flatMap (fun c => c.val.map wireByte))
    (writes : matchChunks input 0#usize chunks = ok (some stop))
    (complete : statement.matched_file input stop = ok true) :
    NativeExactCodec.read ConstructedGoldPbsExternalPacketCodec.proofCodec (input.val.map wireByte) = some proof ∧
      (∃ header, statement.proof_prefix input typed actual = ok (some header)) ∧
      typed.val = expected.val ∧ actual = version := by
  obtain ⟨header,headerRun⟩ :=
    typed_proof_recheck_of_serialization input typed actual proof id ver chunks stop serialized writes complete
  exact ⟨(NativeExactCodec.read_iff ..).mpr (serialized.trans (serialized_file input chunks stop writes complete)),
    ⟨header,headerRun⟩,typed_header_agreement input expected typed version actual layout header scanned headerRun⟩

/-- Both typed serializer streams name the same modeled request as the two
submitted files. The typed profile and version also match the modeled header. -/
theorem serialized_request {M : Type} (initial : M) (s p : Slice Std.U8)
    (profile typed : Array Std.U8 64#usize) (version actual : Std.U32)
    (parsed : Array (Array Std.U64 728#usize × Std.U64) 3#usize)
    (layout : Std.Usize × Std.Usize × Std.Usize) (header se pe : Std.Usize)
    (statementChunks proofChunks : List (Slice Std.U8))
    (sr : statement.statement s = ok (some parsed)) (pr : statement.proof p profile version = ok (some layout))
    (typedHeader : statement.proof_prefix p typed actual = ok (some header))
    (sw : matchChunks s 0#usize statementChunks = ok (some se)) (sc : statement.matched_file s se = ok true)
    (pw : matchChunks p 0#usize proofChunks = ok (some pe)) (pc : statement.matched_file p pe = ok true) :
    ∃ packet : ConstructedGoldPbsExternalSetup.Packet M,
      packet.proof.profileId = profileDigest typed ∧ packet.proof.protocolVersion = actual.bv.toFin ∧
      packet.memory = initial ∧
      NativeGoldPbsSetupWire.statementCodec.encode packet.statement = statementChunks.flatMap (fun c => c.val.map wireByte) ∧
      ConstructedGoldPbsExternalPacketCodec.proofCodec.encode (packet.proof,packet.accumulator,packet.monomial,packet.switching) =
        proofChunks.flatMap (fun c => c.val.map wireByte) ∧
      ConstructedGoldPbsExternalPacketCodec.decodeFiles initial (s.val.map wireByte) (p.val.map wireByte) = some packet := by
  obtain ⟨_,_,_,packet,_,_,id,v,memory,files,_⟩ := calibrated_request_decode initial s p profile version parsed layout sr pr
  obtain ⟨typedId,rfl⟩ := typed_header_agreement p profile typed version actual layout header pr typedHeader
  have same : typed = profile := Subtype.ext typedId
  subst typed
  obtain ⟨left,right,_⟩ := ConstructedGoldPbsExternalPacketCodec.decodeFiles_sound _ _ _ _ files
  exact ⟨packet,id,v,memory,left.trans (serialized_file _ _ _ sw sc).symm,
    right.trans (serialized_file _ _ _ pw pc).symm,files⟩

/-- After both native byte comparisons succeed, any proposed model packet
decodes exactly when its two encodings are the serializer streams and its
memory is the initial memory supplied by the caller. -/
theorem serialized_packet_iff {M : Type} (initial : M) (s p : Slice Std.U8)
    (packet : ConstructedGoldPbsExternalSetup.Packet M)
    (statementChunks proofChunks : List (Slice Std.U8)) (se pe : Std.Usize)
    (sw : matchChunks s 0#usize statementChunks = ok (some se)) (sc : statement.matched_file s se = ok true)
    (pw : matchChunks p 0#usize proofChunks = ok (some pe)) (pc : statement.matched_file p pe = ok true) :
    ConstructedGoldPbsExternalPacketCodec.decodeFiles initial (s.val.map wireByte) (p.val.map wireByte) = some packet ↔
      packet.memory = initial ∧
      NativeGoldPbsSetupWire.statementCodec.encode packet.statement = statementChunks.flatMap (fun c => c.val.map wireByte) ∧
      ConstructedGoldPbsExternalPacketCodec.proofCodec.encode (packet.proof,packet.accumulator,packet.monomial,packet.switching) =
        proofChunks.flatMap (fun c => c.val.map wireByte) := by
  rw [serialized_file _ _ _ sw sc,serialized_file _ _ _ pw pc]
  exact ConstructedGoldPbsExternalPacketCodec.decodeFiles_iff ..

/-- For a decoded request, the two streaming checks succeed exactly when
the serializer streams encode the already-decoded model packet. -/
theorem packet_serialization_checks_iff {M : Type} (initial : M) (s p : Slice Std.U8)
    (packet : ConstructedGoldPbsExternalSetup.Packet M)
    (decoded : ConstructedGoldPbsExternalPacketCodec.decodeFiles initial
      (s.val.map wireByte) (p.val.map wireByte) = some packet)
    (statementChunks proofChunks : List (Slice Std.U8)) :
    ((∃ stop, matchChunks s 0#usize statementChunks = ok (some stop) ∧ statement.matched_file s stop = ok true) ∧
      (∃ stop, matchChunks p 0#usize proofChunks = ok (some stop) ∧ statement.matched_file p stop = ok true)) ↔
      statementChunks.flatMap (fun c => c.val.map wireByte) =
        NativeGoldPbsSetupWire.statementCodec.encode packet.statement ∧
      proofChunks.flatMap (fun c => c.val.map wireByte) =
        ConstructedGoldPbsExternalPacketCodec.proofCodec.encode
          (packet.proof,packet.accumulator,packet.monomial,packet.switching) := by
  obtain ⟨statementBytes,proofBytes,_⟩ :=
    ConstructedGoldPbsExternalPacketCodec.decodeFiles_sound _ _ _ _ decoded
  rw [serialized_file_iff,serialized_file_iff,statementBytes,proofBytes]

set_option maxRecDepth 8192 in
/-- The complete serializer stream for an accepted bundle decodes to the
calibrated profile. The extraction script embeds the Rust include file. -/
theorem calibrated_bundle_decode (input : Slice Std.U8) (chunks : List (Slice Std.U8))
    (stop : Std.Usize) (pin : input.val.map wireByte = compiledDescriptor)
    (writes : matchChunks input 0#usize chunks = ok (some stop))
    (complete : statement.matched_file input stop = ok true) :
    NativeExactCodec.read NativeGoldProfileWire.profileCodec
        (chunks.flatMap (fun c => c.val.map wireByte)) =
      some (NativeGoldProfileConstruction.description ClassicalGoldRoleBundleExists.calibrated) := by
  rw [NativeExactCodec.read_iff, serialized_file input chunks stop writes complete, pin]
  rfl

/-- At provisioning, the native typed setup serializes to exactly the public
data of the deployment with the roots returned by the public file decoder. -/
theorem serialized_deployment_setup {M : Type}
    (ctx : ConstructedGoldClassicalStandardEntry.Context M) (key : ConstructedGoldPbsExternalSetup.Key)
    (decode : InputIndexedOracle.Input → Option (ConstructedGoldPbsExternalSetup.Packet M))
    (input : Slice Std.U8) (chunks : List (Slice Std.U8)) (stop : Std.Usize)
    (writes : matchChunks input 0#usize chunks = ok (some stop))
    (complete : statement.matched_file input stop = ok true)
    (r : ConstructedGoldPbsExternalSetup.Roots) :
    ConstructedGoldPbsExternalSetup.decodePublicSetup (input.val.map wireByte) = some r ↔
      (ConstructedGoldPbsExternalSetup.deploy ctx key decode r).publicData =
        chunks.flatMap (fun c => c.val.map wireByte) := by
  rw [serialized_file input chunks stop writes complete]
  exact ConstructedGoldPbsExternalSetup.decodePublicSetup_iff _ r

open ConstructedGoldPbsExternalSetup InputIndexedOracle in
/-- The exact public-file decoder checks the byte agreement required by
the adaptive transfer theorem against the roots computed during setup. -/
theorem calibrated_setup_public_file_iff {M : Type}
    (trusted : ConstructedGoldClassicalStandardEntry.Context M) (key : Key) (initial : M)
    (world : World) (file : Slice Std.U8) :
    decodePublicSetup (file.val.map wireByte) = some (calibratedSetupRoots trusted key world) ↔
      file.val.map wireByte = (OracleProgram.run (setup trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial)) world).run.1.publicData := by
  rw [calibrated_setup_deployment]
  exact (decodePublicSetup_iff _ _).trans eq_comm

open ConstructedGoldClassicalStandardEntry ConstructedGoldPbsExternalSetup ConstructedGoldPbsExternalVerifier
  InputIndexedOracle PrivateCoinReplay OracleProgram MeasureTheory in
/-- Transfer the adaptive work bound to the joined request's parsed output
using the provisioned public file and the entrypoint verdict correspondence. -/
theorem calibrated_joined_entrypoint_adaptive_work_128 {M : Type} (ctx : Context M) (key : Key)
    (initial : M) (a : Machine) (coins : Measure Tape)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (calibrated : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)
    (publicFile : World → Slice Std.U8) (verdict : World → Input → Bool)
    (publicDecoded : ∀ world, decodePublicSetup ((publicFile world).val.map wireByte) =
      some (calibratedSetupRoots ctx key world))
    (verdictEq : ∀ world request, verdict world request =
      response ctx.bundle (run (setup ctx key (ConstructedGoldPbsExternalPacketCodec.decode initial)) world).run.1 request world)
    (profile : World → Array Std.U8 64#usize)
    (pinned : ∀ world, sha512 world
      (NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description ctx.bundle.specification)) =
      profileDigest (profile world)) :
    let publicBytes := fun world => (publicFile world).val.map wireByte
    let μ := coins.prod law
    (2 : ENNReal)^128 * μ {e | ∃ n,
      let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true ∧ verdict e.2 (s.machine.tapes 0) = true ∧ calibratedJoinedByteIncorrect key (s.machine.tapes 0)} ≤
      ∫⁻ e, ⨆ n : Nat, ((entrypointCallerState a publicBytes verdict e n).work : ENNReal) ∂μ := by
  intro publicBytes
  have publicEq : ∀ world, publicBytes world = (run (setup ctx key (ConstructedGoldPbsExternalPacketCodec.decode initial)) world).run.1.publicData :=
    fun world => (calibrated_setup_public_file_iff ctx key initial world (publicFile world)).mp (publicDecoded world)
  apply calibrated_entrypoint_adaptive_work_128 ctx key initial a coins cache reachable backend calibrated
    single batch small publicBytes verdict (fun _ => calibratedJoinedByteIncorrect key) publicEq verdictEq
  intro world bytes accepted incorrect
  exact calibrated_joined_bytes_claim_refinement ctx key initial bytes world (profile world) (pinned world)
    ((verdictEq world bytes).symm.trans accepted) incorrect

end HasteBootsExtractedStatement
