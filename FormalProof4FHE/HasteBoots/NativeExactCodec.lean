module

public import FormalProof4FHE.HasteBoots.NativeByteCodec
@[expose] public section

/-! Exact structural input views from existing native prefix codecs. A read
accepts only with no trailing bytes and identical canonical reencoding. This
is an analysis parser, not a refinement of the native proof deserializer. -/
namespace FormalProof4FHE.HasteBoots.NativeExactCodec
open InputIndexedOracle (Input)
open NativePrefixCodec (Codec)

def read {A : Type} (codec : Codec A) (input : Input) : Option A :=
  (codec.read input).bind (fun result =>
    if result.2 = [] ∧ codec.encode result.1 = input then some result.1 else none)

theorem read_encode {A : Type} (codec : Codec A) (value : A) :
    read codec (codec.encode value) = some value := by
  have parsed := codec.read_encode value []
  rw [List.append_nil] at parsed
  simp [read,parsed]

theorem read_sound {A : Type} (codec : Codec A) (input : Input) (value : A)
    (parsed : read codec input = some value) : codec.encode value = input := by
  unfold read at parsed
  cases first : codec.read input with
  | none => simp [first] at parsed
  | some result =>
    simp only [first,Option.bind_some] at parsed
    split at parsed
    · rename_i accepted
      have same := Option.some.inj parsed
      rw [← same]
      exact accepted.2
    · simp at parsed

theorem read_iff {A : Type} (codec : Codec A) (input : Input) (value : A) :
    read codec input = some value ↔ codec.encode value = input := by
  constructor
  · exact read_sound codec input value
  · intro same
    rw [← same]
    exact read_encode codec value

/-- The compiled nonempty writer's bounds guard is equivalent to the
end of the requested chunk lying within the input. A wrapping subtraction
on an invalid cursor cannot hide it from the first disjunct. -/
theorem chunk_word_bounds (length cursor size : BitVec 64) :
    (length.toNat < cursor.toNat ∨ (length - cursor).toNat < size.toNat) ↔
      length.toNat < cursor.toNat + size.toNat := by
  by_cases outside : length.toNat < cursor.toNat
  · simp [outside, show length.toNat < cursor.toNat + size.toNat by omega]
  · have inside : cursor ≤ length := by
      change cursor.toNat ≤ length.toNat
      omega
    rw [BitVec.toNat_sub_of_le inside]
    omega

/-- After the writer's bounds guard passes, adding the chunk length to the
cursor cannot wrap. The compiled empty-write branch returns before this guard. -/
theorem chunk_word_advance (length cursor size : BitVec 64)
    (within : cursor.toNat + size.toNat ≤ length.toNat) :
    (cursor + size).toNat = cursor.toNat + size.toNat := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt within length.isLt)

/-- The compiled comparison loop tests each chunk byte against the input
at cursor plus index. If every comparison succeeds, that chunk is exactly
the next segment and the untouched suffix starts at the updated cursor. -/
theorem chunk_comparisons_frame (input chunk : Input) (cursor : Nat)
    (within : cursor + chunk.length ≤ input.length)
    (byteMatches : ∀ index (valid : index < chunk.length),
      input[cursor + index]'(by omega) = chunk[index]) :
    input.drop cursor = chunk ++ input.drop (cursor + chunk.length) := by
  have suffixLength : chunk.length ≤ (input.drop cursor).length := by
    simp only [List.length_drop]
    omega
  have prefixEq : (input.drop cursor).take chunk.length = chunk := by
    apply List.ext_getElem
    · simpa only [List.length_take] using (Nat.min_eq_left suffixLength)
    · intro index lhs rhs
      simpa only [List.getElem_take, List.getElem_drop] using byteMatches index rhs
  calc
    input.drop cursor =
      (input.drop cursor).take chunk.length ++ (input.drop cursor).drop chunk.length :=
      (List.take_append_drop _ _).symm
    _ = chunk ++ input.drop (cursor + chunk.length) := by rw [prefixEq, List.drop_drop]

/-- Successful writer steps on the compiled path. The separate empty case
reflects the fast path, which does not inspect the cursor or input. -/
inductive ChunkWrites (input : Input) : BitVec 64 → List Input → BitVec 64 → Prop
  | done (cursor) : ChunkWrites input cursor [] cursor
  | empty {cursor rest final} (next : ChunkWrites input cursor rest final) :
      ChunkWrites input cursor ([] :: rest) final
  | chunk {cursor rest final} (bytes : Input)
      (within : cursor.toNat + bytes.length ≤ input.length)
      (byteMatches : ∀ index (valid : index < bytes.length),
        input[cursor.toNat + index]'(by omega) = bytes[index])
      (next : ChunkWrites input (cursor + BitVec.ofNat 64 bytes.length) rest final) :
      ChunkWrites input cursor (bytes :: rest) final

/-- All successful writes account for a prefix of the remaining input. -/
theorem chunk_writes_frame {input : Input} {start stop : BitVec 64} {chunks : List Input}
    (size : input.length < 2 ^ 64) (writes : ChunkWrites input start chunks stop) :
    input.drop start.toNat = chunks.flatten ++ input.drop stop.toNat := by
  induction writes with
  | done cursor => simp
  | empty next ih => simpa using ih
  | @chunk cursor rest final bytes within byteMatches next ih =>
    have sizeWord : (BitVec.ofNat 64 bytes.length).toNat = bytes.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have lengthWord : (BitVec.ofNat 64 input.length).toNat = input.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt size]
    have advance := chunk_word_advance (BitVec.ofNat 64 input.length) cursor
      (BitVec.ofNat 64 bytes.length) (by simpa only [sizeWord, lengthWord] using within)
    rw [sizeWord] at advance
    rw [advance] at ih
    rw [chunk_comparisons_frame input bytes cursor.toNat within byteMatches, ih,
      List.flatten_cons, List.append_assoc]

/-- A successful writer stream starting at zero and ending exactly at EOF
reproduces the whole submitted file, including arbitrary empty chunks. -/
theorem chunk_writes_exact {input : Input} {stop : BitVec 64} {chunks : List Input}
    (size : input.length < 2 ^ 64) (writes : ChunkWrites input 0 chunks stop)
    (atEnd : stop.toNat = input.length) : chunks.flatten = input := by
  have frame := chunk_writes_frame size writes
  simpa [atEnd] using frame.symm

/-- A proof-writer call under the audited word arithmetic and byte comparisons. -/
def chunkWrite (input chunk : Input) (cursor : BitVec 64) : Option (BitVec 64) :=
  if chunk.isEmpty then some cursor
  else
    let length := BitVec.ofNat 64 input.length
    let size := BitVec.ofNat 64 chunk.length
    if length.toNat < cursor.toNat ∨ (length - cursor).toNat < size.toNat then none
    else if (input.drop cursor.toNat).take chunk.length = chunk then some (cursor + size)
    else none

theorem chunkWrite_sound (input chunk : Input) (cursor stop : BitVec 64)
    (inputFits : input.length < 2 ^ 64) (chunkFits : chunk.length < 2 ^ 64)
    (success : chunkWrite input chunk cursor = some stop) :
    ChunkWrites input cursor [chunk] stop := by
  cases chunk with
  | nil =>
    have equal : cursor = stop := Option.some.inj success
    subst stop
    exact .empty (.done cursor)
  | cons byte tail =>
    simp only [chunkWrite, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at success
    rw [if_congr (chunk_word_bounds _ _ _) rfl rfl] at success
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt inputFits, Nat.mod_eq_of_lt chunkFits] at success
    split at success
    · contradiction
    next within =>
      split at success
      next equal =>
        have stopEq := Option.some.inj success
        subst stop
        refine .chunk _ (by omega) (fun index valid => ?_) (.done _)
        have inside : index < ((input.drop cursor.toNat).take (byte :: tail).length).length := by
          rw [equal]
          exact valid
        have compared := congrArg (fun bytes : Input => bytes[index]?) equal
        rw [List.getElem?_eq_getElem inside, List.getElem?_eq_getElem valid] at compared
        simpa only [List.getElem_take, List.getElem_drop] using Option.some.inj compared
      · contradiction

/-- Execute the compiled writer model across an ordered serializer stream. -/
def chunkWriteMany (input : Input) : List Input → BitVec 64 → Option (BitVec 64)
  | [], cursor => some cursor
  | chunk :: rest, cursor =>
    (chunkWrite input chunk cursor).bind (chunkWriteMany input rest)

theorem chunkWriteMany_sound (input : Input) (chunks : List Input) (start stop : BitVec 64)
    (inputFits : input.length < 2 ^ 64) (chunksFit : ∀ chunk ∈ chunks, chunk.length < 2 ^ 64)
    (success : chunkWriteMany input chunks start = some stop) :
    ChunkWrites input start chunks stop := by
  induction chunks generalizing start with
  | nil =>
    have equal : start = stop := Option.some.inj success
    subst stop
    exact .done start
  | cons chunk rest ih =>
    cases written : chunkWrite input chunk start with
    | none => simp [chunkWriteMany, written] at success
    | some cursor =>
      have remaining : chunkWriteMany input rest cursor = some stop := by
        simpa only [chunkWriteMany, written, Option.bind_some] using success
      have tail := ih cursor (fun bytes mem => chunksFit bytes (List.mem_cons_of_mem _ mem)) remaining
      have head := chunkWrite_sound input chunk start cursor inputFits
        (chunksFit chunk List.mem_cons_self) written
      cases head with
      | empty only => cases only; exact .empty tail
      | chunk bytes within byteMatches only =>
        cases only
        exact .chunk _ within byteMatches tail

theorem chunkWriteMany_at_eof (input : Input) (chunks : List Input) (stop : BitVec 64)
    (inputFits : input.length < 2 ^ 64) (chunksFit : ∀ chunk ∈ chunks, chunk.length < 2 ^ 64)
    (success : chunkWriteMany input chunks 0 = some stop)
    (eof : stop = BitVec.ofNat 64 input.length) :
    chunks.flatten = input := by
  apply chunk_writes_exact inputFits (chunkWriteMany_sound input chunks 0 stop inputFits chunksFit success)
  rw [eof, BitVec.toNat_ofNat, Nat.mod_eq_of_lt inputFits]

/-- A writer presented with the exact next segment accepts and leaves the
cursor at the end of that segment. -/
theorem chunkWrite_complete (input chunk suffix : Input) (cursor : BitVec 64)
    (inputFits : input.length < 2 ^ 64)
    (cursorFits : cursor.toNat ≤ input.length)
    (frame : input.drop cursor.toNat = chunk ++ suffix) :
    chunkWrite input chunk cursor = some (BitVec.ofNat 64 (cursor.toNat + chunk.length)) := by
  have sizeEq := congrArg List.length frame
  simp only [List.length_drop, List.length_append] at sizeEq
  have chunkFits : chunk.length < 2 ^ 64 := by omega
  have bound : ¬ input.length < cursor.toNat + chunk.length := by omega
  have cursorEq : cursor + BitVec.ofNat 64 chunk.length =
      BitVec.ofNat 64 (cursor.toNat + chunk.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt chunkFits, BitVec.toNat_ofNat]
  cases chunk with
  | nil =>
    simp only [chunkWrite, List.isEmpty_nil, ↓reduceIte, List.length_nil, Nat.add_zero]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  | cons byte rest =>
    simp only [chunkWrite, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [if_congr (chunk_word_bounds _ _ _) rfl rfl]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt inputFits, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt chunkFits, ite_eq_right bound, frame, List.take_left, ite_eq_left rfl, cursorEq]

theorem chunkWriteMany_complete (input : Input) (chunks : List Input) (start : BitVec 64)
    (inputFits : input.length < 2 ^ 64) (cursorFits : start.toNat ≤ input.length)
    (frame : input.drop start.toNat = chunks.flatten) :
    chunkWriteMany input chunks start = some (BitVec.ofNat 64 input.length) := by
  induction chunks generalizing start with
  | nil =>
    have size := congrArg List.length frame
    simp only [List.length_drop, List.flatten_nil, List.length_nil] at size
    have endAt : start.toNat = input.length := by omega
    have exactWord : start = BitVec.ofNat 64 input.length := by
      apply BitVec.eq_of_toNat_eq
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt inputFits] using endAt
    exact congrArg some exactWord
  | cons chunk rest ih =>
    have segment : input.drop start.toNat = chunk ++ rest.flatten := frame
    have size := congrArg List.length segment
    simp only [List.length_drop, List.length_append] at size
    have endWithin : start.toNat + chunk.length ≤ input.length := by omega
    let cursor := BitVec.ofNat 64 (start.toNat + chunk.length)
    have cursorValue : cursor.toNat = start.toNat + chunk.length := by
      exact Nat.mod_eq_of_lt (by omega)
    have nextFrame : input.drop cursor.toNat = rest.flatten := by
      rw [cursorValue, ← List.drop_drop, segment, List.drop_left]
    rw [chunkWriteMany, chunkWrite_complete input chunk rest.flatten start inputFits cursorFits segment,
      Option.bind_some]
    exact ih cursor (by simpa only [cursorValue] using endWithin) nextFrame

/-- The writer and final cursor check accept exactly the complete
serialization, independently of how the serializer splits it into chunks. -/
theorem chunkWriteMany_eof_iff (input : Input) (chunks : List Input)
    (inputFits : input.length < 2 ^ 64) (chunksFit : ∀ chunk ∈ chunks, chunk.length < 2 ^ 64) :
    chunkWriteMany input chunks 0 = some (BitVec.ofNat 64 input.length) ↔ chunks.flatten = input :=
  ⟨fun success => chunkWriteMany_at_eof input chunks _ inputFits chunksFit success rfl,
    fun exactBytes => chunkWriteMany_complete input chunks 0 inputFits (Nat.zero_le _)
      (by simpa using exactBytes.symm)⟩

/-- A serializer stream for a typed value passes the modeled writer and EOF
gate exactly when the structural exact decoder returns that value. -/
theorem chunkWriteMany_decode_iff {A : Type} (codec : Codec A) (value : A)
    (input : Input) (chunks : List Input)
    (inputFits : input.length < 2 ^ 64) (chunksFit : ∀ chunk ∈ chunks, chunk.length < 2 ^ 64)
    (serialized : chunks.flatten = codec.encode value) :
    chunkWriteMany input chunks 0 = some (BitVec.ofNat 64 input.length) ↔
      read codec input = some value := by
  rw [chunkWriteMany_eof_iff input chunks inputFits chunksFit, serialized, read_iff]

end FormalProof4FHE.HasteBoots.NativeExactCodec
