namespace HasteBootsExtractedStatement
open FormalProof4FHE.HasteBoots
open Aeneas Aeneas.Std Result

def wireByte (byte : Std.U8) : InputIndexedOracle.Byte := byte.bv.toFin

/-- Aeneas' little-endian integer assembly and the wire codec give the same
natural number for an arbitrary list of payload bytes. -/
theorem fromLEBytes_wire (bytes : List Std.U8) :
    (BitVec.fromLEBytes (bytes.map fun b => b.bv)).toNat =
      TranscriptFrame.fromLittleEndian (bytes.map wireByte) := by
  induction bytes with
  | nil => rfl
  | cons b bytes ih =>
    let n := 2^(8 * bytes.length)
    let value := (BitVec.fromLEBytes (bytes.map fun b => b.bv)).toNat
    have tailBound : value < n := by
      simpa [value,n] using (BitVec.fromLEBytes (bytes.map fun b => b.bv)).isLt
    have byteBound : b.bv.toNat < 256 := b.bv.isLt
    have positive : 0 < n := by dsimp [n]; positivity
    have grow : 2^(8*(bytes.length+1)) = n*256 := by rw [Nat.mul_add,Nat.pow_add]
    change (BitVec.fromLEBytes (b.bv :: bytes.map fun x => x.bv)).toNat = _
    simp only [List.map_cons,BitVec.fromLEBytes,BitVec.toNat_or,BitVec.toNat_setWidth,
      BitVec.toNat_shiftLeft,List.length_cons,List.length_map,grow,Nat.shiftLeft_eq,
      TranscriptFrame.fromLittleEndian]
    change b.bv.toNat % (n*256) ||| (value % (n*256) * 256 % (n*256)) =
      b.bv.toNat + 256 * TranscriptFrame.fromLittleEndian (List.map wireByte bytes)
    rw [Nat.mod_eq_of_lt (by omega : b.bv.toNat < n*256),
      Nat.mod_eq_of_lt (by omega : value < n*256),Nat.mod_eq_of_lt (by omega : value*256 < n*256)]
    change value = _ at ih
    rw [←ih,Nat.or_comm,Nat.mul_comm value 256,←Nat.two_pow_add_eq_or_of_lt (i := 8) byteBound]
    omega


def wireWord (value : Std.U64) : NativeUsizeMessage.Usize := value.bv.toFin

theorem small_encoding (tag : Std.U8) (small : tag.val < 251) :
    NativeUsizeMessage.encode (wireWord (core.convert.num.FromU64U8.from tag)) = [wireByte tag] := by
  have eqVal : (wireWord (core.convert.num.FromU64U8.from tag)).val = tag.val :=
    core.convert.num.FromU64U8.from_val_eq tag
  unfold NativeUsizeMessage.encode
  rw [dite_eq_left (eqVal.trans_lt small)]
  congr 1

/-- Relate a successful native byte load to the exact suffix of the wire input. -/
theorem index_prefix {input : Slice Std.U8} {pos : Std.Usize} {tag : Std.U8}
    (read : input.index_usize pos = ok tag) :
    (input.val.drop pos.val).map wireByte =
      wireByte tag :: (input.val.drop (pos.val+1)).map wireByte := by
  by_cases inside : pos.val < input.val.length
  · obtain ⟨loaded,exec,eqTag⟩ := WP.spec_imp_exists (Slice.index_usize_spec input pos inside)
    have same := Result.ok.inj (read.symm.trans exec)
    rw [List.drop_eq_getElem_cons inside, List.map_cons, same.trans eqTag]
  · simp [Slice.index_usize,Slice.getElem?_Usize_eq,List.getElem?_eq_none (by omega : input.val.length ≤ pos.val)] at read

/-- Arbitrary single-byte values return the exact canonical prefix and the
remaining slice. Both the load and the checked cursor increment succeed. -/
theorem word_small_prefix (input : Slice Std.U8) (pos : Std.Usize) (inside : pos.val < input.val.length)
    (small : (input.val[pos.val]).val < 251) :
    ∃ value next, statement.word input pos = ok (some (value,next)) ∧
      ((input.val.drop pos.val).map wireByte = NativeUsizeMessage.encode (wireWord value) ++
        (input.val.drop next.val).map wireByte) ∧ next.val = pos.val + 1 := by
  obtain ⟨tag,read,rfl⟩ := WP.spec_imp_exists (Slice.index_usize_spec input pos inside)
  have fits := input.length_ineq
  obtain ⟨next,advance,offset⟩ := WP.spec_imp_exists (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  refine ⟨_,next,word_small _ _ _ _ (by simpa using inside) read advance ((UScalar.le_equiv ..).mpr (show (input.val[pos.val]).val ≤ 250 from by omega)),?_,offset⟩
  have valNext : next.val = pos.val + 1 := offset
  rw [small_encoding _ small,valNext]
  exact index_prefix read

theorem word_reserved_tag (input : Slice Std.U8) (pos : Std.Usize)
    (inside : pos.val < input.val.length)
    (reserved : input.val[pos.val] = 254#u8 ∨ input.val[pos.val] = 255#u8) :
    statement.word input pos = ok none := by
  obtain ⟨tag,read,atPos⟩ := WP.spec_imp_exists (Slice.index_usize_spec input pos inside)
  have bound := input.length_ineq
  obtain ⟨next,advance,_⟩ := WP.spec_imp_exists (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have live : ¬pos ≥ input.len := not_le_of_gt (by simpa using inside)
  rw [←atPos] at reserved
  rcases reserved with rfl | rfl <;> simp [statement.word,live,read,advance] <;> rfl

theorem payload16_encoding (bytes : Array Std.U8 2#usize)
    (minimum : 251 ≤ (core.num.U16.from_le_bytes bytes).val) :
    NativeUsizeMessage.encode (wireWord (core.convert.num.FromU64U16.from (core.num.U16.from_le_bytes bytes))) =
      251 :: bytes.val.map wireByte := by
  let n := (core.num.U16.from_le_bytes bytes).val
  have eqVal : (wireWord (core.convert.num.FromU64U16.from (core.num.U16.from_le_bytes bytes))).val = n := core.convert.num.FromU64U16.from_val_eq _
  have number : n = TranscriptFrame.fromLittleEndian (bytes.val.map wireByte) := fromLEBytes_wire _
  have width : (bytes.val.map wireByte).length = 2 := by rw [List.length_map]; exact bytes.property
  have canonical := TranscriptFrame.littleEndian_fromLittleEndian (bytes.val.map wireByte)
  rw [width,←number] at canonical
  have bound : n < 2^16 := (core.num.U16.from_le_bytes bytes).bv.isLt
  change 251 ≤ n at minimum
  simp only [NativeUsizeMessage.encode,eqVal]
  rw [dite_eq_right (by omega),ite_eq_left bound,canonical]

theorem payload32_encoding (bytes : Array Std.U8 4#usize)
    (minimum : 2^16 ≤ (core.num.U32.from_le_bytes bytes).val) :
    NativeUsizeMessage.encode (wireWord (core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes bytes))) =
      252 :: bytes.val.map wireByte := by
  let n := (core.num.U32.from_le_bytes bytes).val
  have eqVal : (wireWord (core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes bytes))).val = n := core.convert.num.FromU64U32.from_val_eq _
  have number : n = TranscriptFrame.fromLittleEndian (bytes.val.map wireByte) := fromLEBytes_wire _
  have width : (bytes.val.map wireByte).length = 4 := by rw [List.length_map]; exact bytes.property
  have canonical := TranscriptFrame.littleEndian_fromLittleEndian (bytes.val.map wireByte)
  rw [width,←number] at canonical
  have bound : n < 2^32 := (core.num.U32.from_le_bytes bytes).bv.isLt
  change 2^16 ≤ n at minimum
  simp only [NativeUsizeMessage.encode,eqVal]
  rw [dite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left bound,canonical]

theorem payload64_encoding (bytes : Array Std.U8 8#usize)
    (minimum : 2^32 ≤ (core.num.U64.from_le_bytes bytes).val) :
    NativeUsizeMessage.encode (wireWord (core.num.U64.from_le_bytes bytes)) =
      253 :: bytes.val.map wireByte := by
  let n := (core.num.U64.from_le_bytes bytes).val
  have eqVal : (wireWord (core.num.U64.from_le_bytes bytes)).val = n := rfl
  have number : n = TranscriptFrame.fromLittleEndian (bytes.val.map wireByte) := fromLEBytes_wire _
  have width : (bytes.val.map wireByte).length = 8 := by rw [List.length_map]; exact bytes.property
  have canonical := TranscriptFrame.littleEndian_fromLittleEndian (bytes.val.map wireByte)
  rw [width,←number] at canonical
  have bound : n < 2^64 := (core.num.U64.from_le_bytes bytes).bv.isLt
  change 2^32 ≤ n at minimum
  simp only [NativeUsizeMessage.encode,eqVal]
  rw [dite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),canonical]

open FormalProof4FHE.HasteBoots in
/-- The pinned atomic index decoder reads one little-endian word and applies
the model's domain mask on the 64-bit verifier target. -/
theorem batch_atomic_index_word_exact (target : System.Platform.numBits = 64)
    (bytes : Array Std.U8 8#usize) (domain : Std.Usize) (positive : 0 < domain.val) :
    ∃ index, statement.batch_atomic_index_word bytes domain = ok index ∧
      index.val = NativeIndexRequest.word domain.val (bytes.val.map wireByte) := by
  have domainFits : domain.val < 2 ^ 64 := by
    change domain.bv.toNat < 2 ^ 64
    simpa only [UScalarTy.Usize_numBits_eq, target] using domain.bv.isLt
  have castAt : (UScalar.cast .U64 domain).val = domain.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt domainFits]
  obtain ⟨mask, subtracted, maskAt⟩ := WP.spec_imp_exists
    (U64.sub_spec (x := UScalar.cast .U64 domain) (y := 1#u64) (by rw [castAt]; exact positive))
  let masked := core.num.U64.from_le_bytes bytes &&& mask
  refine ⟨UScalar.cast .Usize masked, ?_, ?_⟩
  · simp only [statement.batch_atomic_index_word, lift, bind_tc_ok, subtracted, masked]
  · have fits : masked.val < 2 ^ 64 := masked.bv.isLt
    rw [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, target, Nat.mod_eq_of_lt fits]
    change (core.num.U64.from_le_bytes bytes &&& mask).val = _
    have rawAt : (core.num.U64.from_le_bytes bytes).val =
        TranscriptFrame.fromLittleEndian (bytes.val.map wireByte) := fromLEBytes_wire _
    rw [NativeIndexRequest.word, UScalar.val_and, rawAt, maskAt.1, castAt]
    rfl

open FormalProof4FHE.HasteBoots in
/-- Applying the extracted decoder to the eight-byte chunks of a SHAKE
reply yields precisely the model's draws in their original order. -/
theorem batch_atomic_index_words_exact (target : System.Platform.numBits = 64)
    (chunks : List (Array Std.U8 8#usize)) (domain : Std.Usize) (positive : 0 < domain.val) :
    ∃ indices,
      List.Forall₂ (fun bytes index => statement.batch_atomic_index_word bytes domain = ok index)
        chunks indices ∧
      indices.map UScalar.val = NativeIndexRequest.ordered domain.val chunks.length
        (chunks.flatMap (fun bytes => bytes.val.map wireByte)) := by
  have orderedStep (count : Nat) (bytes : InputIndexedOracle.Input) :
      NativeIndexRequest.ordered domain.val (count + 1) bytes =
        NativeIndexRequest.word domain.val (bytes.take 8) ::
          NativeIndexRequest.ordered domain.val count (bytes.drop 8) := by
    simp only [NativeIndexRequest.ordered, List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def, Nat.mul_zero, List.drop_zero, List.drop_drop]
    congr 1
    apply List.map_congr_left
    intro index _
    rw [Nat.mul_succ, Nat.add_comm]
  induction chunks with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons bytes rest ih =>
    obtain ⟨index, decoded, indexAt⟩ := batch_atomic_index_word_exact target bytes domain positive
    obtain ⟨indices, results, ordered⟩ := ih
    refine ⟨index :: indices, .cons decoded results, ?_⟩
    have size : (bytes.val.map wireByte).length = 8 := by
      rw [List.length_map]
      exact bytes.property
    simp only [List.length_cons, List.flatMap_cons, List.map_cons, orderedStep]
    let allBytes := bytes.val.map wireByte ++ rest.flatMap (fun bytes => bytes.val.map wireByte)
    have headBytes : allBytes.take 8 = bytes.val.map wireByte :=
      (congrArg (fun n => allBytes.take n) size).symm.trans List.take_left
    have tailBytes : allBytes.drop 8 = rest.flatMap (fun bytes => bytes.val.map wireByte) :=
      (congrArg (fun n => allBytes.drop n) size).symm.trans List.drop_left
    rw [show (bytes.val.map wireByte ++ rest.flatMap (fun bytes => bytes.val.map wireByte)).take 8 =
      bytes.val.map wireByte from headBytes, show
      (bytes.val.map wireByte ++ rest.flatMap (fun bytes => bytes.val.map wireByte)).drop 8 =
        rest.flatMap (fun bytes => bytes.val.map wireByte) from tailBytes, indexAt, ordered]

open FormalProof4FHE.HasteBoots in
/-- An exact-width SHAKE reply partitions into the native decoder's input
arrays with no trailing bytes, and their outputs retain the model's order. -/
theorem batch_atomic_index_reply_exact (target : System.Platform.numBits = 64)
    (reply : InputIndexedOracle.Input) (count : Nat) (size : reply.length = 8 * count)
    (domain : Std.Usize) (positive : 0 < domain.val) :
    ∃ (chunks : List (Array Std.U8 8#usize)) (indices : List Std.Usize),
      chunks.flatMap (fun bytes => bytes.val.map wireByte) = reply ∧
      List.Forall₂ (fun bytes index => statement.batch_atomic_index_word bytes domain = ok index)
        chunks indices ∧
      indices.map UScalar.val = NativeIndexRequest.ordered domain.val count reply := by
  have partition (n : Nat) (bytes : InputIndexedOracle.Input) (lengthAt : bytes.length = 8 * n) :
      ∃ chunks : List (Array Std.U8 8#usize),
        chunks.length = n ∧ chunks.flatMap (fun chunk => chunk.val.map wireByte) = bytes := by
    induction n generalizing bytes with
    | zero =>
      have empty : bytes = [] := List.length_eq_zero_iff.mp (by simpa using lengthAt)
      exact ⟨[], rfl, empty.symm⟩
    | succ n ih =>
      have headSize : (bytes.take 8).length = 8 := by rw [List.length_take]; omega
      have tailSize : (bytes.drop 8).length = 8 * n := by rw [List.length_drop]; omega
      obtain ⟨tail, length, serialized⟩ := ih (bytes.drop 8) tailSize
      let raw := (bytes.take 8).map (fun byte => (⟨BitVec.ofFin byte⟩ : Std.U8))
      have rawSize : raw.length = 8 := by simpa only [raw, List.length_map] using headSize
      let first := Array.make 8#usize raw rawSize
      refine ⟨first :: tail, by simp only [List.length_cons, length], ?_⟩
      have firstBytes : first.val.map wireByte = bytes.take 8 := by
        change raw.map wireByte = _
        rw [List.map_map]
        exact List.map_id _
      simp only [List.flatMap_cons, firstBytes, serialized, List.take_append_drop]
  obtain ⟨chunks, countAt, serialized⟩ := partition count reply size
  obtain ⟨indices, decoded, ordered⟩ := batch_atomic_index_words_exact target chunks domain positive
  rw [countAt, serialized] at ordered
  exact ⟨chunks, indices, serialized, decoded, ordered⟩

open FormalProof4FHE.HasteBoots in
/-- A checked native sort-and-deduplicate result equals the worklist for the
original SHAKE reply, in producer order. The checks apply to the actual
returned decoder words, including duplicates before the sort. -/
theorem batch_atomic_index_worklist_exact (target : System.Platform.numBits = 64)
    (chunks : List (Array Std.U8 8#usize)) (domain : Std.Usize) (positive : 0 < domain.val)
    (draws : List Std.Usize) (indices : List Nat)
    (decoded : List.Forall₂ (fun bytes index => statement.batch_atomic_index_word bytes domain = ok index)
      chunks draws)
    (ascending : indices.Pairwise (· < ·))
    (membership : ∀ index, index ∈ indices ↔ index ∈ draws.map UScalar.val) :
    indices = NativeIndexRequest.distinct (NativeIndexRequest.ordered domain.val chunks.length
      (chunks.flatMap (fun bytes => bytes.val.map wireByte))) := by
  obtain ⟨expected, evaluated, ordered⟩ := batch_atomic_index_words_exact target chunks domain positive
  have unique {inputs : List (Array Std.U8 8#usize)} {left right : List Std.Usize}
      (first : List.Forall₂ (fun bytes index => statement.batch_atomic_index_word bytes domain = ok index)
        inputs left)
      (second : List.Forall₂ (fun bytes index => statement.batch_atomic_index_word bytes domain = ok index)
        inputs right) : left = right := by
    induction first generalizing right with
    | nil => cases second; rfl
    | cons run rest ih =>
      cases second with
      | cons run' rest' =>
        exact congrArg₂ List.cons (Result.ok.inj (run.symm.trans run')) (ih rest')
  rw [unique decoded evaluated, ordered] at membership
  let model := NativeIndexRequest.ordered domain.val chunks.length (chunks.flatMap (fun bytes => bytes.val.map wireByte))
  have sameMembers : ∀ index, index ∈ indices ↔ index ∈ NativeIndexRequest.distinct model := by
    intro index
    exact (membership index).trans (NativeIndexRequest.mem_distinct model index).symm
  have perm := (List.perm_ext_iff_of_nodup (ascending.imp Nat.ne_of_lt)
    (NativeIndexRequest.distinct_nodup model)).mpr sameMembers
  exact List.Perm.eq_of_pairwise' (ascending.imp Nat.le_of_lt) (NativeIndexRequest.distinct_sorted model) perm

open FormalProof4FHE.HasteBoots in
/-- The extracted sort-and-deduplicate tail returns the modeled worklist
when the sort permutes the draws and dedup retains exactly the distinct values. -/
theorem batch_atomic_sort_dedup_exact {S D : Type} (target : System.Platform.numBits = 64)
    (chunks : List (Array Std.U8 8#usize)) (domain : Std.Usize) (positive : 0 < domain.val)
    (draws sorted selected : alloc.vec.Vec Std.Usize)
    (sort : core.ops.function.FnOnce S (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize))
    (dedup : core.ops.function.FnOnce D (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize))
    (sortState : S) (dedupState : D)
    (decoded : List.Forall₂ (fun bytes index => statement.batch_atomic_index_word bytes domain = ok index)
      chunks draws.val)
    (sortRun : sort.call_once sortState draws = ok sorted)
    (permuted : sorted.val.Perm draws.val)
    (dedupRun : dedup.call_once dedupState sorted = ok selected)
    (ascending : (selected.val.map UScalar.val).Pairwise (· < ·))
    (retained : ∀ index, index ∈ selected.val ↔ index ∈ sorted.val) :
    statement.batch_atomic_sort_dedup sort dedup draws sortState dedupState = ok selected ∧
      selected.val.map UScalar.val = NativeIndexRequest.distinct (NativeIndexRequest.ordered domain.val chunks.length
        (chunks.flatMap (fun bytes => bytes.val.map wireByte))) := by
  constructor
  · simp only [statement.batch_atomic_sort_dedup, bind_tc_ok, sortRun, dedupRun]
  · apply batch_atomic_index_worklist_exact target chunks domain positive draws.val _ decoded ascending
    intro index
    simp only [List.mem_map]
    exact ⟨fun ⟨word, found, eq⟩ => ⟨word, permuted.mem_iff.mp ((retained word).mp found), eq⟩,
      fun ⟨word, found, eq⟩ => ⟨word, (retained word).mpr (permuted.mem_iff.mpr found), eq⟩⟩

end HasteBootsExtractedStatement
