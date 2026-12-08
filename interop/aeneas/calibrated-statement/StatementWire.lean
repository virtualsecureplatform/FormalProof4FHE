namespace HasteBootsExtractedStatement
open FormalProof4FHE.HasteBoots
open Aeneas Aeneas.Std Result

def wireMask (mask : Array Std.U64 728#usize) : NativePrefixCodec.Vector NativeFieldRepresentation.GoldWord :=
  ⟨mask.val.map wireWord, by rw [List.length_map,mask.property]; decide⟩

def statementOf (l r o : Array Std.U64 728#usize × Std.U64) : NativeGoldPbsSetupWire.Statement :=
  ⟨wireMask l.1,wireWord l.2,wireMask r.1,wireWord r.2,wireMask o.1,wireWord o.2⟩

private theorem encodeCiphertext (c : Array Std.U64 728#usize × Std.U64) :
    (ciphertextWords c).flatMap (fun v => NativeUsizeMessage.encode (wireWord v)) =
      NativeGoldPbsSetupWire.wordsCodec.encode (wireMask c.1) ++ NativeUsizeMessage.encode (wireWord c.2) := by
  simp only [ciphertextWords, List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,
    NativeGoldPbsSetupWire.wordsCodec,NativePrefixCodec.vector,wireMask,List.length_map,c.1.property,
    List.flatMap_map,NativePrefixCodec.usize,List.append_assoc]
  congr 2

/-- The extracted array contains exactly three values. This relates its
flattened, canonically reencoded words to the modeled statement fields. -/
theorem statement_wire_fields (input : Slice Std.U8) (parsed : Array (Array Std.U64 728#usize × Std.U64) 3#usize)
    (run : statement.statement input = ok (some parsed)) :
    ∃ l r o, parsed = Array.make 3#usize [l,r,o] ∧
      (parsed.val.flatMap ciphertextWords).flatMap (fun v => NativeUsizeMessage.encode (wireWord v)) =
        NativeGoldPbsSetupWire.statementCodec.encode (statementOf l r o) := by
  obtain ⟨l,_,r,_,o,_,_,_,rfl⟩ := (statement_iff input parsed).mp run
  refine ⟨l,r,o,rfl,?_⟩
  simp [Array.make, List.flatMap_append, encodeCiphertext, NativeGoldPbsSetupWire.statement_encode,
    statementOf,List.append_assoc,NativePrefixCodec.usize]

/-- A local obligation on the generated integer reader at an arbitrary cursor. -/
def WordPrefixes (input : Slice Std.U8) : Prop :=
  ∀ pos value stop, statement.word input pos = ok (some (value,stop)) →
    (input.val.drop pos.val).map wireByte = NativeUsizeMessage.encode (wireWord value) ++
      (input.val.drop stop.val).map wireByte

private theorem reads_bytes {input pos words stop} (sound : WordPrefixes input)
    (reads : Reads input pos words stop) :
    (input.val.drop pos.val).map wireByte = words.flatMap (fun v => NativeUsizeMessage.encode (wireWord v)) ++
      (input.val.drop stop.val).map wireByte := by
  induction reads with
  | nil => rfl
  | cons first _ ih =>
    rw [sound _ _ _ first,ih,List.flatMap_cons,List.append_assoc]

theorem statement_decode_of_word_prefixes (input : Slice Std.U8) (parsed : Array (Array Std.U64 728#usize × Std.U64) 3#usize)
    (sound : WordPrefixes input) (run : statement.statement input = ok (some parsed)) :
    ∃ l r o, parsed = Array.make 3#usize [l,r,o] ∧
      NativeExactCodec.read NativeGoldPbsSetupWire.statementCodec (input.val.map wireByte) =
        some (statementOf l r o) := by
  obtain ⟨l,r,o,fields,encoded⟩ := statement_wire_fields input parsed run
  refine ⟨l,r,o,fields,(NativeExactCodec.read_iff ..).mpr ?_⟩
  have bytes := reads_bytes sound (statement_reads input parsed run)
  simpa [encoded] using bytes.symm

private abbrev fieldOps := statement.native_field.Goldilocks.Insts.StatementNative_fieldFieldU64

/-- Both observations of the native field agree with the model. Serialization
retains the raw word, including the extra representatives above the modulus. -/
def RepresentsField (raw : Std.U64) (word : NativeFieldRepresentation.GoldWord) : Prop :=
  ∃ field value, fieldOps.new raw = ok field ∧ wireWord field = word ∧
    fieldOps.value field = ok value ∧ value.val = (NativeFieldRepresentation.goldValue word).val

theorem native_gold_field (raw : Std.U64) : RepresentsField raw (wireWord raw) := by
  unfold RepresentsField
  rw [NativeFieldRepresentation.goldValue_val]
  let p := statement.native_field.P
  have hp : p.val = NativeFields.goldilocksModulus := by
    simp [p,statement.native_field.P,NativeFields.goldilocksModulus]
  have hw : (wireWord raw).val = raw.val := rfl
  by_cases large : p.val ≤ raw.val
  · obtain ⟨v, sub, val, _⟩ := WP.spec_imp_exists (UScalar.sub_spec large)
    refine ⟨raw,v,rfl,rfl,?_,?_⟩
    · change (if raw ≥ p then raw - p else ok raw) = ok v
      exact (ite_eq_left (show raw ≥ p from large)).trans sub
    · simpa [NativeFieldRepresentation.goldCanonical,hw,← hp,large] using val
  · refine ⟨raw,raw,rfl,rfl,?_,?_⟩
    · change (if raw ≥ p then raw - p else ok raw) = ok raw
      exact ite_eq_right (show ¬ raw ≥ p from large)
    · simp [NativeFieldRepresentation.goldCanonical,hw,← hp,large]

end HasteBootsExtractedStatement
