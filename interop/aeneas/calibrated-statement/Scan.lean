namespace HasteBootsExtractedStatement
open FormalProof4FHE.HasteBoots
open Aeneas Aeneas.Std Result
open statement

/-- The successful native scan consumes the encoding of a modeled field. -/
def ScanSound {R A : Type} (scanner : statement.Scan R) (codec : NativePrefixCodec.Codec A) : Prop :=
  ∀ input pos stop, scanner.«end» input pos = ok (some stop) →
    ∃ value, suffix input pos = codec.encode value ++ suffix input stop

theorem scanWord : ScanSound statement.U64.Insts.StatementScan NativePrefixCodec.usize := by
  intro input pos stop run
  change statement.U64.Insts.StatementScan.end input pos = _ at run
  unfold statement.U64.Insts.StatementScan.end at run
  obtain ⟨opt,read,run⟩ := successfulBind run
  obtain _ | ⟨v,next⟩ := opt <;> try cases Result.ok.inj run
  cases run
  exact ⟨wireWord v,word_prefixes input _ _ _ read⟩

theorem scanDigest : ScanSound ArrayU864.Insts.StatementScan NativeByteCodec.digest := by
  intro input pos stop run
  change ArrayU864.Insts.StatementScan.end input pos = _ at run
  simp only [ArrayU864.Insts.StatementScan.end] at run
  split at run <;> try cases Result.ok.inj run
  obtain ⟨remaining,sub,run⟩ := successfulBind run
  split at run <;> try cases Result.ok.inj run
  rename_i enough
  obtain ⟨next,add,run⟩ := successfulBind run
  cases run
  have off : stop.val = pos.val + 64 := cursorOffset add
  have hs := UScalar.sub_equiv input.len pos
  rw [sub] at hs
  have len : input.val.length = remaining.val + pos.val := hs.2.1
  have capacity : 64 ≤ remaining.val := by simpa using enough
  obtain ⟨roots,size,frame⟩ := digestBlock (suffix input pos) 1
    (by simp only [suffix,List.length_map,List.length_drop]; omega)
  obtain _ | ⟨d,rest⟩ := roots
  · simp at size
  cases rest with
  | cons _ _ => simp at size
  | nil =>
    refine ⟨d,?_⟩
    simpa [suffix,List.flatMap_cons,← List.map_drop,List.drop_drop,off] using frame

theorem scanPair {R S A B : Type} {x : statement.Scan R} {y : statement.Scan S}
    {a : NativePrefixCodec.Codec A} {b : NativePrefixCodec.Codec B} (hx : ScanSound x a) (hy : ScanSound y b) :
    ScanSound (Pair.Insts.StatementScan x y) (NativePrefixCodec.product a b) := by
  intro input pos stop run
  change Pair.Insts.StatementScan.end x y input pos = _ at run
  unfold Pair.Insts.StatementScan.end at run
  obtain ⟨opt,first,run⟩ := successfulBind run
  obtain _ | next := opt <;> try cases Result.ok.inj run
  obtain ⟨l,hl⟩ := hx _ _ _ first
  obtain ⟨r,hr⟩ := hy _ _ _ run
  exact ⟨(l,r),by rw [hl,hr]; exact (List.append_assoc ..).symm⟩

theorem scanTransport {R A B : Type} {x : statement.Scan R} {a : NativePrefixCodec.Codec A}
    (e : A ≃ B) (h : ScanSound x a) : ScanSound x (NativePrefixCodec.transport a e) := by
  intro input pos stop run
  obtain ⟨v,bytes⟩ := h _ _ _ run
  exact ⟨e v,by simpa only [NativePrefixCodec.transport,Equiv.symm_apply_apply] using bytes⟩

open statement.alloc.vec.Vec.Insts.StatementScan

private theorem scanLoopStep {R : Type} (x : statement.Scan R) (input : Slice Std.U8) (count : Std.U64)
    (pos : Std.Usize) : end_loop x input count pos =
    match end_loop.body x input count pos with
    | ok (.cont (c,next)) => end_loop x input c next
    | ok (.done result) => ok result
    | fail e => fail e
    | div => div := by
  unfold end_loop
  rw [loop]
  dsimp only
  cases step : end_loop.body x input count pos with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

private theorem scanElements {R A : Type} {x : statement.Scan R} {codec : NativePrefixCodec.Codec A}
    (sound : ScanSound x codec) (input : Slice Std.U8) (count : Std.U64) (pos stop : Std.Usize)
    (run : end_loop x input count pos = ok (some stop)) :
    ∃ vs : List A, vs.length = count.val ∧ suffix input pos = vs.flatMap codec.encode ++ suffix input stop := by
  rw [scanLoopStep] at run
  by_cases positive : count > 0#u64
  · have bound : 0 < count.val := (UScalar.lt_equiv ..).mp positive
    obtain ⟨c,sub,offset⟩ := WP.spec_imp_exists (U64.sub_spec (x := count) (y := 1#u64) (by scalar_tac))
    have off : c.val = count.val - 1 := offset.1
    cases first : x.«end» input pos with
    | fail _ | div => simp [end_loop.body,positive,first] at run
    | ok result =>
      cases result with
      | none => simp [end_loop.body,positive,first] at run
      | some next =>
        simp only [end_loop.body,positive,↓reduceIte,first,bind_tc_ok,sub] at run
        obtain ⟨v,bytes⟩ := sound input pos next first
        obtain ⟨vs,len,tail⟩ := scanElements sound input c next stop run
        refine ⟨v::vs,by simp only [List.length_cons]; omega,?_⟩
        rw [bytes,tail,List.flatMap_cons,List.append_assoc]
  · simp [end_loop.body,positive] at run
    subst stop
    have zero : count.val ≤ 0 := by simpa using positive
    exact ⟨[],by simp; omega,by simp⟩
termination_by count.val
decreasing_by omega

/-- The extracted vector scanner reads the length of the same vector witnessed
by its codec frame, at the original cursor. -/
theorem scanVectorCount {R A : Type} {x : statement.Scan R} {codec : NativePrefixCodec.Codec A}
    (sound : ScanSound x codec) (input : Slice Std.U8) (pos stop : Std.Usize)
    (run : (statement.alloc.vec.Vec.Insts.StatementScan x).«end» input pos = ok (some stop)) :
    ∃ (vs : NativePrefixCodec.Vector A), ∃ count next,
      statement.word input pos = ok (some (count,next)) ∧ vs.val.length = count.val ∧
      suffix input pos = (NativePrefixCodec.vector codec).encode vs ++ suffix input stop := by
  change statement.alloc.vec.Vec.Insts.StatementScan.end x input pos = _ at run
  unfold statement.alloc.vec.Vec.Insts.StatementScan.end at run
  obtain ⟨opt,read,run⟩ := successfulBind run
  obtain _ | ⟨count,next⟩ := opt <;> try cases Result.ok.inj run
  obtain ⟨vs,len,tail⟩ := scanElements sound input count next stop run
  have fits : vs.length < 2^64 := len ▸ count.bv.isLt
  have num : wireWord count = ⟨vs.length,fits⟩ := Fin.ext len.symm
  refine ⟨⟨vs,fits⟩,count,next,read,len,?_⟩
  have head := word_prefixes input _ _ _ read
  change suffix input pos = _ ++ suffix input next at head
  rw [head,num,tail]
  exact (List.append_assoc ..).symm

theorem scanVector {R A : Type} {x : statement.Scan R} {codec : NativePrefixCodec.Codec A}
    (sound : ScanSound x codec) :
    ScanSound (statement.alloc.vec.Vec.Insts.StatementScan x) (NativePrefixCodec.vector codec) := by
  intro input pos stop run
  obtain ⟨vs,_,_,_,_,frame⟩ := scanVectorCount sound input pos stop run
  exact ⟨vs,frame⟩

/-- The native scanner accepts a canonical field and leaves its suffix unread. -/
def ScanComplete {R A : Type} (scanner : statement.Scan R) (codec : NativePrefixCodec.Codec A) : Prop :=
  ∀ input pos value tail, suffix input pos = codec.encode value ++ tail →
    ∃ stop, scanner.«end» input pos = ok (some stop) ∧ suffix input stop = tail ∧ stop.val ≤ input.val.length

private theorem wordEncodingPositive (value : NativeUsizeMessage.Usize) :
    0 < (NativeUsizeMessage.encode value).length := by
  unfold NativeUsizeMessage.encode
  split
  · simp
  · split
    · simp
    · split <;> simp

theorem scanWord_complete : ScanComplete statement.U64.Insts.StatementScan NativePrefixCodec.usize := by
  intro input pos value tail frame
  obtain ⟨raw,stop,read,meaning,offset⟩ := word_canonical input pos value tail frame
  have actual := word_prefixes input pos raw stop read
  rw [meaning] at actual
  have space := framed_length input pos _ tail (wordEncodingPositive value) frame
  exact ⟨stop,by simp [statement.U64.Insts.StatementScan.end,read],
    List.append_cancel_left (actual.symm.trans frame),by rw [offset]; exact space⟩

theorem scanDigest_complete : ScanComplete ArrayU864.Insts.StatementScan NativeByteCodec.digest := by
  intro input pos value tail frame
  have width : (NativeByteCodec.digest.encode value).length = 64 := List.length_ofFn
  have space := framed_length input pos _ tail (by rw [width]; decide) frame
  rw [width] at space
  have bound := input.length_ineq
  obtain ⟨remaining,sub,remainingVal,_⟩ :=
    WP.spec_imp_exists (UScalar.sub_spec (x := input.len) (y := pos) (by
      rw [Slice.len_val]
      change pos.val ≤ input.val.length
      omega))
  obtain ⟨stop,advance,offset⟩ :=
    WP.spec_imp_exists (Usize.add_spec (x := pos) (y := 64#usize) (by scalar_tac))
  have cursor : stop.val = pos.val + 64 := offset
  have inside : ¬ pos.val > input.val.length := by omega
  have enough : ¬ remaining.val < 64 := by
    rw [remainingVal,Slice.len_val]
    change ¬ input.val.length - pos.val < 64
    omega
  refine ⟨stop,by simp [ArrayU864.Insts.StatementScan.end,inside,sub,enough,advance],?_,by omega⟩
  change (input.val.drop stop.val).map wireByte = tail
  rw [cursor,← List.drop_drop,List.map_drop]
  change (suffix input pos).drop 64 = tail
  have dropAt := congrArg (List.drop 64) frame
  exact dropAt.trans
    ((congrArg (fun n => (NativeByteCodec.digest.encode value ++ tail).drop n) width).symm.trans List.drop_left)

theorem scanPair_complete {R S A B : Type} {x : statement.Scan R} {y : statement.Scan S}
    {a : NativePrefixCodec.Codec A} {b : NativePrefixCodec.Codec B}
    (hx : ScanComplete x a) (hy : ScanComplete y b) :
    ScanComplete (Pair.Insts.StatementScan x y) (NativePrefixCodec.product a b) := by
  intro input pos value tail frame
  obtain ⟨mid,first,rest,_⟩ := hx input pos value.1 (b.encode value.2 ++ tail)
    (by simpa only [NativePrefixCodec.product,List.append_assoc] using frame)
  obtain ⟨stop,last,unread,fit⟩ := hy input mid value.2 tail rest
  exact ⟨stop,by simp [Pair.Insts.StatementScan.end,first,last],unread,fit⟩

theorem scanTransport_complete {R A B : Type} {x : statement.Scan R} {a : NativePrefixCodec.Codec A}
    (e : A ≃ B) (complete : ScanComplete x a) : ScanComplete x (NativePrefixCodec.transport a e) := by
  intro input pos value tail frame
  exact complete input pos (e.symm value) tail frame

private theorem scanElements_complete {R A : Type} {x : statement.Scan R} {codec : NativePrefixCodec.Codec A}
    (complete : ScanComplete x codec) (input : Slice Std.U8) (vs : List A) (count : Std.U64)
    (pos : Std.Usize) (tail : InputIndexedOracle.Input) (length : count.val = vs.length)
    (bound : pos.val ≤ input.val.length)
    (frame : suffix input pos = vs.flatMap codec.encode ++ tail) :
    ∃ stop, end_loop x input count pos = ok (some stop) ∧ suffix input stop = tail ∧ stop.val ≤ input.val.length := by
  induction vs generalizing count pos with
  | nil =>
    have done : ¬ count > 0#u64 := by simp [length]
    refine ⟨pos,?_,by simpa using frame,bound⟩
    rw [scanLoopStep]
    simp [end_loop.body,done]
  | cons v vs ih =>
    have positive : count > 0#u64 := (UScalar.lt_equiv ..).mpr (by
      change 0 < count.val
      simp [length])
    obtain ⟨next,first,rest,fit⟩ := complete input pos v _ (by
      simpa only [List.flatMap_cons,List.append_assoc] using frame)
    obtain ⟨c,sub,offset,_⟩ :=
      WP.spec_imp_exists (U64.sub_spec (x := count) (y := 1#u64) (by scalar_tac))
    have remaining : c.val = vs.length := by
      change c.val = count.val - 1 at offset
      simp only [List.length_cons] at length
      omega
    obtain ⟨stop,run,unread,finalFit⟩ := ih c next remaining fit rest
    refine ⟨stop,?_,unread,finalFit⟩
    rw [scanLoopStep]
    simp only [end_loop.body,positive,↓reduceIte,first,bind_tc_ok,sub]
    exact run

theorem scanVector_complete {R A : Type} {x : statement.Scan R} {codec : NativePrefixCodec.Codec A}
    (complete : ScanComplete x codec) :
    ScanComplete (statement.alloc.vec.Vec.Insts.StatementScan x) (NativePrefixCodec.vector codec) := by
  intro input pos vs tail frame
  let count : NativeUsizeMessage.Usize := ⟨vs.val.length,vs.property⟩
  have bytes : suffix input pos = NativeUsizeMessage.encode count ++ (vs.val.flatMap codec.encode ++ tail) := by
    simpa only [NativePrefixCodec.vector,NativePrefixCodec.usize,count,List.append_assoc] using frame
  obtain ⟨raw,next,read,meaning,offset⟩ := word_canonical input pos count _ bytes
  have actual := word_prefixes input pos raw next read
  rw [meaning] at actual
  have rest := List.append_cancel_left (actual.symm.trans bytes)
  have space := framed_length input pos _ _ (wordEncodingPositive count) bytes
  obtain ⟨stop,run,unread,fit⟩ :=
    scanElements_complete complete input vs.val raw next tail (congrArg Fin.val meaning) (by rw [offset]; exact space) rest
  exact ⟨stop,by simp [statement.alloc.vec.Vec.Insts.StatementScan.end,read,run],unread,fit⟩

private abbrev wordScanner := statement.U64.Insts.StatementScan
private abbrev rowScanner := statement.alloc.vec.Vec.Insts.StatementScan wordScanner
private abbrev rowsScanner := statement.alloc.vec.Vec.Insts.StatementScan rowScanner
private abbrev columnScanner := Pair.Insts.StatementScan rowScanner
  (statement.alloc.vec.Vec.Insts.StatementScan ArrayU864.Insts.StatementScan)
private abbrev openingScanner := Pair.Insts.StatementScan rowScanner
  (Pair.Insts.StatementScan rowScanner (statement.alloc.vec.Vec.Insts.StatementScan columnScanner))

private theorem scanColumn : ScanSound columnScanner NativeGoldColumnAuthentication.columnCodec := by
  have row : ScanSound rowScanner NativeLookupRequestWire.rowCodec := scanVector scanWord
  exact scanTransport NativeGoldColumnAuthentication.columnEquiv (scanPair row (scanVector scanDigest))

private theorem scanOpening : ScanSound openingScanner NativeGoldPcsOpening.codec := by
  have row : ScanSound rowScanner NativeLookupRequestWire.rowCodec := scanVector scanWord
  exact scanTransport NativeGoldPcsOpening.openingEquiv (scanPair row (scanPair row (scanVector scanColumn)))

private theorem scanColumn_complete : ScanComplete columnScanner NativeGoldColumnAuthentication.columnCodec := by
  have row : ScanComplete rowScanner NativeLookupRequestWire.rowCodec := scanVector_complete scanWord_complete
  exact scanTransport_complete NativeGoldColumnAuthentication.columnEquiv
    (scanPair_complete row (scanVector_complete scanDigest_complete))

private theorem scanOpening_complete : ScanComplete openingScanner NativeGoldPcsOpening.codec := by
  have row : ScanComplete rowScanner NativeLookupRequestWire.rowCodec := scanVector_complete scanWord_complete
  exact scanTransport_complete NativeGoldPcsOpening.openingEquiv
    (scanPair_complete row (scanPair_complete row (scanVector_complete scanColumn_complete)))

/-- The extracted Hadamard scanner accepts a canonical relation proof. -/
theorem canonical_hadamard_end (input : Slice Std.U8) (pos : Std.Usize)
    (proof : NativeGoldRelationVerification.Proof) (tail : InputIndexedOracle.Input)
    (frame : suffix input pos = ConstructedGoldPbsExternalPacketCodec.relationCodec.encode proof ++ tail) :
    ∃ stop, statement.hadamard_end input pos = ok (some stop) ∧ suffix input stop = tail := by
  have matrix : ScanComplete rowsScanner NativeGoldPackedZeroWire.firstCodec :=
    scanVector_complete (scanVector_complete scanWord_complete)
  have zero := scanTransport_complete NativeGoldPackedZeroWire.instanceEquiv (scanPair_complete matrix matrix)
  let scanner := Pair.Insts.StatementScan (Pair.Insts.StatementScan rowsScanner rowsScanner)
    (Pair.Insts.StatementScan rowsScanner (statement.alloc.vec.Vec.Insts.StatementScan openingScanner))
  have relation : ScanComplete scanner ConstructedGoldPbsExternalPacketCodec.relationCodec := by
    apply scanTransport_complete
    exact scanPair_complete zero (scanPair_complete matrix (scanVector_complete scanOpening_complete))
  obtain ⟨stop,run,unread,_⟩ := relation input pos proof tail frame
  exact ⟨stop,run,unread⟩

/-- Every successful native Hadamard scan consumes one canonical relation
proof, including every word, opening column and authentication path. -/
theorem hadamard_frame (input : Slice Std.U8) (pos stop : Std.Usize)
    (run : statement.hadamard_end input pos = ok (some stop)) :
    ∃ h, suffix input pos = ConstructedGoldPbsExternalPacketCodec.relationCodec.encode h ++ suffix input stop := by
  have matrix : ScanSound rowsScanner NativeGoldPackedZeroWire.firstCodec := scanVector (scanVector scanWord)
  have zero := scanTransport NativeGoldPackedZeroWire.instanceEquiv (scanPair matrix matrix)
  let scanner := Pair.Insts.StatementScan (Pair.Insts.StatementScan rowsScanner rowsScanner)
    (Pair.Insts.StatementScan rowsScanner (statement.alloc.vec.Vec.Insts.StatementScan openingScanner))
  have relation : ScanSound scanner ConstructedGoldPbsExternalPacketCodec.relationCodec := by
    apply scanTransport
    exact scanPair zero (scanPair matrix (scanVector scanOpening))
  exact relation input pos stop run

theorem hadamard_decode (input : Slice Std.U8) (pos stop : Std.Usize)
    (run : statement.hadamard_end input pos = ok (some stop)) :
    ∃ h, ConstructedGoldPbsExternalPacketCodec.relationCodec.read ((input.val.drop pos.val).map wireByte) =
      some (h,(input.val.drop stop.val).map wireByte) := by
  obtain ⟨h,frame⟩ := hadamard_frame input pos stop run
  refine ⟨h,?_⟩
  change ConstructedGoldPbsExternalPacketCodec.relationCodec.read (suffix input pos) = _
  rw [frame,ConstructedGoldPbsExternalPacketCodec.relationCodec.read_encode]

private abbrev batchScanner := Pair.Insts.StatementScan rowScanner
  (Pair.Insts.StatementScan rowsScanner (statement.alloc.vec.Vec.Insts.StatementScan columnScanner))

private theorem scanBatch : ScanSound batchScanner NativeGoldBatchOpening.codec := by
  have row : ScanSound rowScanner NativeLookupRequestWire.rowCodec := scanVector scanWord
  exact scanTransport NativeGoldBatchOpening.openingEquiv (scanPair row (scanPair (scanVector row) (scanVector scanColumn)))

private theorem scanBatch_complete : ScanComplete batchScanner NativeGoldBatchOpening.codec := by
  have row : ScanComplete rowScanner NativeLookupRequestWire.rowCodec := scanVector_complete scanWord_complete
  exact scanTransport_complete NativeGoldBatchOpening.openingEquiv
    (scanPair_complete row (scanPair_complete (scanVector_complete row) (scanVector_complete scanColumn_complete)))

private theorem match_ntt_children_unfold {E F : Type}
    (check : core.ops.function.FnMut F (Std.Usize × Std.Usize) (core.result.Result Std.Usize E))
    (range : core.ops.range.Range Std.Usize) (pos : Std.Usize) (state : F) :
    statement.match_ntt_children_loop check range pos state =
      match statement.match_ntt_children_loop.body check range pos state with
      | ok (.cont (next, cursor, updated)) => statement.match_ntt_children_loop check next cursor updated
      | ok (.done result) => ok result
      | fail error => fail error
      | div => div := by
  unfold statement.match_ntt_children_loop
  rw [loop]
  dsimp only
  cases statement.match_ntt_children_loop.body check range pos state with
  | ok action =>
    cases action with
    | cont pair => obtain ⟨_, _, _⟩ := pair; rfl
    | done _ => rfl
  | fail _ | div => rfl

/-- The extracted comparison checks the exact stored word and retains the
cursor from its canonical bincode read. -/
theorem match_wire_word_iff (input : Slice Std.U8)
    (start stop : Std.Usize) (expected : Std.U64) :
    statement.match_wire_word input start expected = ok (some stop) ↔
      statement.word input start = ok (some (expected, stop)) := by
  cases read : statement.word input start with
  | fail _ | div => simp [statement.match_wire_word, read]
  | ok result =>
    cases result with
    | none => simp [statement.match_wire_word, read]
    | some pair =>
      obtain ⟨actual, next⟩ := pair
      by_cases same : actual = expected
      · subst actual
        simp [statement.match_wire_word, read]
      · simp [statement.match_wire_word, read, same]

/-- Matching a stored word consumes exactly its canonical wire bytes. -/
theorem match_wire_word_frame (input : Slice Std.U8)
    (start stop : Std.Usize) (expected : Std.U64)
    (run : statement.match_wire_word input start expected = ok (some stop)) :
    suffix input start = NativeUsizeMessage.encode (wireWord expected) ++ suffix input stop :=
  word_prefixes input start expected stop ((match_wire_word_iff input start stop expected).mp run)

/-- A successful native child writer returns the cursor of the evaluation
opening, after matching the folded tables and the coefficient opening. -/
theorem match_ntt_child_success {E T C V : Type}
    (tables : core.ops.function.FnOnce T Std.Usize (core.result.Result Std.Usize E))
    (coefficient : core.ops.function.FnOnce C Std.Usize (core.result.Result Std.Usize E))
    (evaluation : core.ops.function.FnOnce V Std.Usize (core.result.Result Std.Usize E))
    (start stop : Std.Usize) (t : T) (c : C) (v : V)
    (run : statement.match_ntt_child tables coefficient evaluation start t c v = ok (.Ok stop)) :
    ∃ afterTables afterCoefficient,
      tables.call_once t start = ok (.Ok afterTables) ∧
      coefficient.call_once c afterTables = ok (.Ok afterCoefficient) ∧
      evaluation.call_once v afterCoefficient = ok (.Ok stop) := by
  unfold statement.match_ntt_child at run
  obtain ⟨tablesResult, tablesRun, rest⟩ := successfulBind run
  cases tablesResult with
  | Err error =>
    change ok (core.result.Result.Err (T := Std.Usize) error) = ok (core.result.Result.Ok stop) at rest
    cases Result.ok.inj rest
  | Ok afterTables =>
    change (coefficient.call_once c afterTables >>= _) = ok (core.result.Result.Ok (E := E) stop) at rest
    obtain ⟨coefficientResult, coefficientRun, last⟩ := successfulBind rest
    cases coefficientResult with
    | Err error =>
      change ok (core.result.Result.Err (T := Std.Usize) error) = ok (core.result.Result.Ok stop) at last
      cases Result.ok.inj last
    | Ok afterCoefficient =>
      exact ⟨afterTables, afterCoefficient, tablesRun, coefficientRun, last⟩

/-- Model the extracted writer loop, carrying the returned byte cursor
and stopping at the first serializer error. -/
def runNttChildWriter {E F : Type}
    (check : core.ops.function.FnMut F (Std.Usize × Std.Usize) (core.result.Result Std.Usize E)) :
    Nat → Std.Usize → Std.Usize → F → Result (core.result.Result Std.Usize E)
  | 0, _, pos, _ => ok (.Ok pos)
  | remaining + 1, index, pos, state => do
    let (result, updated) ← check.call_mut state (index, pos)
    match result with
    | .Err error => ok (.Err error)
    | .Ok endPos =>
      let next ← index + 1#usize
      runNttChildWriter check remaining next endPos updated

private theorem match_ntt_children_range_exact {E F : Type}
    (check : core.ops.function.FnMut F (Std.Usize × Std.Usize) (core.result.Result Std.Usize E))
    (range : core.ops.range.Range Std.Usize) (pos : Std.Usize) (state : F)
    (remaining : Nat) (count : range.end.val - range.start.val = remaining) :
    statement.match_ntt_children_loop check range pos state =
      runNttChildWriter check remaining range.start pos state := by
  induction remaining generalizing range pos state with
  | zero =>
    have exhausted : range.end.val ≤ range.start.val := by omega
    obtain ⟨⟨index, next⟩, fetched, indexEq, _⟩ :=
      WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec range exhausted)
    subst index
    rw [match_ntt_children_unfold]
    simp only [statement.match_ntt_children_loop.body, fetched, bind_tc_ok, runNttChildWriter]
  | succ remaining ih =>
    have nonempty : range.start.val < range.end.val := by omega
    obtain ⟨⟨index, next⟩, fetched, indexEq, startEq, endEq⟩ :=
      WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec range nonempty)
    subst index
    have nextCount : next.end.val - next.start.val = remaining := by rw [endEq, startEq]; omega
    rw [match_ntt_children_unfold]
    simp only [statement.match_ntt_children_loop.body, fetched, bind_tc_ok, runNttChildWriter]
    cases called : check.call_mut state (range.start, pos) with
    | fail _ | div => rfl
    | ok pair =>
      obtain ⟨result, updated⟩ := pair
      cases result with
      | Err error => rfl
      | Ok endPos =>
        have fits : range.start.val + (1#usize : Std.Usize).val ≤ Usize.max := by scalar_tac
        obtain ⟨nextIndex, added, value⟩ := WP.spec_imp_exists
          (Usize.add_spec (x := range.start) (y := 1#usize) fits)
        have same : nextIndex = next.start := UScalar.eq_of_val_eq (value.trans startEq.symm)
        subst nextIndex
        simp only [bind_tc_ok, added]
        exact ih next endPos updated nextCount

/-- The production range driver uses exactly the ordered cursor callbacks
and returns their last cursor or the original error. -/
theorem match_ntt_children_exact {E F : Type}
    (check : core.ops.function.FnMut F (Std.Usize × Std.Usize) (core.result.Result Std.Usize E))
    (pos count : Std.Usize) (state : F) :
    statement.match_ntt_children check pos count state =
      runNttChildWriter check count.val 0#usize pos state :=
  match_ntt_children_range_exact check ⟨0#usize, count⟩ pos state count.val (by simp)

/-- A successful serializer call for each child advances the extracted
driver through the same sequence of byte cursors. -/
theorem match_ntt_children_cursor_chain {E F : Type}
    (check : core.ops.function.FnMut F (Std.Usize × Std.Usize) (core.result.Result Std.Usize E))
    (count : Std.Usize) (cursor : Nat → Std.Usize) (state : Nat → F)
    (each : ∀ index : Std.Usize, index.val < count.val →
      check.call_mut (state index.val) (index, cursor index.val) =
        ok (.Ok (cursor (index.val + 1)), state (index.val + 1))) :
    statement.match_ntt_children check (cursor 0) count (state 0) = ok (.Ok (cursor count.val)) := by
  have run (remaining : Nat) (index : Std.Usize) (endAt : index.val + remaining = count.val) :
      runNttChildWriter check remaining index (cursor index.val) (state index.val) =
        ok (.Ok (cursor count.val)) := by
    induction remaining generalizing index with
    | zero =>
      have atEnd : index.val = count.val := by simpa using endAt
      simp only [runNttChildWriter, atEnd]
    | succ remaining ih =>
      have inside : index.val < count.val := by omega
      have fits : index.val + (1#usize : Std.Usize).val ≤ Usize.max := by scalar_tac
      obtain ⟨next, advanced, atNext⟩ :=
        WP.spec_imp_exists (Usize.add_spec (x := index) (y := 1#usize) fits)
      have nextAt : next.val = index.val + 1 := atNext
      have endNext : next.val + remaining = count.val := by omega
      simp only [runNttChildWriter, each index inside, bind_tc_ok, advanced]
      rw [← nextAt]
      exact ih next endNext
  rw [match_ntt_children_exact]
  exact run count.val 0#usize (by simp)

/-- Successful execution of the extracted Rust driver records one callback
per child in order, with its actual input and output cursor and state. -/
theorem match_ntt_children_success_trace {E F : Type}
    (check : core.ops.function.FnMut F (Std.Usize × Std.Usize) (core.result.Result Std.Usize E))
    (pos count stop : Std.Usize) (state : F)
    (success : statement.match_ntt_children check pos count state = ok (.Ok stop)) :
    ∃ (cursor : Nat → Std.Usize) (states : Nat → F),
      cursor 0 = pos ∧ states 0 = state ∧ cursor count.val = stop ∧
      ∀ k < count.val, ∃ index : Std.Usize, index.val = k ∧
        check.call_mut (states k) (index, cursor k) =
          ok (.Ok (cursor (k + 1)), states (k + 1)) := by
  have trace (remaining : Nat) (index pos : Std.Usize) (state : F)
      (endAt : index.val + remaining = count.val)
      (run : runNttChildWriter check remaining index pos state = ok (.Ok stop)) :
      ∃ (cursor : Nat → Std.Usize) (states : Nat → F),
        cursor 0 = pos ∧ states 0 = state ∧ cursor remaining = stop ∧
        ∀ k < remaining, ∃ child : Std.Usize, child.val = index.val + k ∧
          check.call_mut (states k) (child, cursor k) =
            ok (.Ok (cursor (k + 1)), states (k + 1)) := by
    induction remaining generalizing index pos state with
    | zero =>
      refine ⟨fun _ => pos, fun _ => state, rfl, rfl, ?_, ?_⟩
      · simpa [runNttChildWriter] using run
      · intro k inside
        omega
    | succ remaining ih =>
      have inside : index.val < count.val := by omega
      have fits : index.val + (1#usize : Std.Usize).val ≤ Usize.max := by scalar_tac
      obtain ⟨next, advanced, atNext⟩ :=
        WP.spec_imp_exists (Usize.add_spec (x := index) (y := 1#usize) fits)
      have nextAt : next.val = index.val + 1 := atNext
      have endNext : next.val + remaining = count.val := by omega
      cases called : check.call_mut state (index, pos) with
      | fail _ | div => simp [runNttChildWriter, called] at run
      | ok pair =>
        obtain ⟨outcome, updated⟩ := pair
        cases outcome with
        | Err _ => simp [runNttChildWriter, called] at run
        | Ok endPos =>
          simp only [runNttChildWriter, called, bind_tc_ok, advanced] at run
          obtain ⟨tailCursor, tailStates, cursorAt, stateAt, cursorEnd, each⟩ :=
            ih next endPos updated endNext run
          refine ⟨fun | 0 => pos | k + 1 => tailCursor k,
            fun | 0 => state | k + 1 => tailStates k, rfl, rfl, cursorEnd, ?_⟩
          intro k within
          cases k with
          | zero => exact ⟨index, Nat.add_zero _, by simpa [cursorAt, stateAt] using called⟩
          | succ k =>
            obtain ⟨child, childAt, visit⟩ := each k (by omega)
            exact ⟨child, by omega, visit⟩
  rw [match_ntt_children_exact] at success
  simpa using trace count.val 0#usize pos state (by simp) success

/-- A successful native vector comparison consumes its count word and
the bytes of each checked item, in index order. -/
theorem match_wire_vector_frame {E F : Type}
    (check : core.ops.function.FnMut F (Std.Usize × Std.Usize) (core.result.Result Std.Usize E))
    (input : Slice Std.U8) (start len stop : Std.Usize) (mismatch : E) (state : F)
    (items : Nat → InputIndexedOracle.Input) (invariant : F → Prop) (initial : invariant state)
    (run : statement.match_wire_vector check input start len mismatch state = ok (.Ok stop))
    (eachFrame : ∀ current updated index pos next,
      index.val < len.val →
      check.call_mut current (index, pos) = ok (.Ok next, updated) →
      invariant current → invariant updated ∧ suffix input pos = items index.val ++ suffix input next) :
    suffix input start = NativeUsizeMessage.encode (wireWord (UScalar.cast .U64 len)) ++
      ((List.range len.val).flatMap items ++ suffix input stop) := by
  simp only [statement.match_wire_vector, lift, bind_tc_ok] at run
  obtain ⟨firstResult, countRead, loopRun⟩ := successfulBind run
  cases firstResult with
  | none => cases Result.ok.inj loopRun
  | some first =>
    obtain ⟨cursor, states, cursorAt, stateAt, cursorEnd, calls⟩ :=
      match_ntt_children_success_trace check first len stop state loopRun
    have prefixFrame (k : Nat) (within : k ≤ len.val) :
        invariant (states k) ∧
          suffix input first = (List.range k).flatMap items ++ suffix input (cursor k) := by
      induction k with
      | zero => simpa [cursorAt, stateAt] using initial
      | succ k ih =>
        have inside : k < len.val := by omega
        obtain ⟨index, indexAt, called⟩ := calls k inside
        obtain ⟨before, comparedPrefix⟩ := ih (by omega)
        obtain ⟨after, frame⟩ := eachFrame (states k) (states (k + 1)) index (cursor k) (cursor (k + 1))
          (by omega) called before
        refine ⟨after, ?_⟩
        rw [indexAt] at frame
        rw [comparedPrefix, frame]
        simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    rw [match_wire_word_frame input start first (UScalar.cast .U64 len) countRead,
      (prefixFrame len.val (Nat.le_refl _)).2, cursorEnd]

/-- A native vector run with canonical item comparisons consumes the
canonical vector encoding of the live values. -/
theorem match_wire_vector_codec_frame {A E F : Type}
    (target : System.Platform.numBits = 64) (codec : NativePrefixCodec.Codec A)
    (check : core.ops.function.FnMut F (Std.Usize × Std.Usize) (core.result.Result Std.Usize E))
    (input : Slice Std.U8) (start len stop : Std.Usize) (mismatch : E) (state : F)
    (values : NativePrefixCodec.Vector A) (count : len.val = values.val.length)
    (invariant : F → Prop) (initial : invariant state)
    (run : statement.match_wire_vector check input start len mismatch state = ok (.Ok stop))
    (eachFrame : ∀ current updated index pos next (inside : index.val < values.val.length),
      check.call_mut current (index, pos) = ok (.Ok next, updated) →
      invariant current → invariant updated ∧
        suffix input pos = codec.encode values.val[index.val] ++ suffix input next) :
    suffix input start = (NativePrefixCodec.vector codec).encode values ++ suffix input stop := by
  let item k := if inside : k < values.val.length then codec.encode values.val[k] else []
  have frame := match_wire_vector_frame check input start len stop mismatch state item invariant initial run (by
    intro current updated index pos next within called held
    have inside : index.val < values.val.length := count ▸ within
    simpa only [item, dite_eq_left inside] using eachFrame current updated index pos next inside called held)
  have items : (List.range len.val).map item = values.val.map codec.encode := by
    apply List.ext_getElem
    · simpa only [List.length_map, List.length_range] using count
    · intro k _ right
      have inside : k < values.val.length := by simpa only [List.length_map] using right
      simp only [List.getElem_map, List.getElem_range, item, dite_eq_left inside]
  have all := congrArg List.flatten items
  simp only [List.flatten_eq_flatMap, List.flatMap_map, id_eq] at all
  have fits := len.hmax
  rw [UScalarTy.Usize_numBits_eq, target] at fits
  have countWord : wireWord (UScalar.cast .U64 len) =
      (⟨values.val.length, values.property⟩ : NativeUsizeMessage.Usize) := by
    apply Fin.ext
    change (UScalar.cast .U64 len).val = values.val.length
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt fits, count]
  rw [countWord, all, ← List.append_assoc] at frame
  exact frame

/-- A row callback that compares its exact stored words with the extracted
reader yields the canonical folded-row encoding. -/
theorem match_wire_row_codec_frame {E F : Type}
    (target : System.Platform.numBits = 64)
    (check : core.ops.function.FnMut F (Std.Usize × Std.Usize) (core.result.Result Std.Usize E))
    (input : Slice Std.U8) (start len stop : Std.Usize) (mismatch : E) (state : F)
    (row : NativeLookupRequestWire.Row) (count : len.val = row.val.length)
    (run : statement.match_wire_vector check input start len mismatch state = ok (.Ok stop))
    (eachWord : ∀ current updated index pos next (inside : index.val < row.val.length),
      check.call_mut current (index, pos) = ok (.Ok next, updated) →
      ∃ word : Std.U64, wireWord word = row.val[index.val] ∧
        statement.match_wire_word input pos word = ok (some next)) :
    suffix input start = NativeLookupRequestWire.rowCodec.encode row ++ suffix input stop := by
  apply match_wire_vector_codec_frame target NativePrefixCodec.usize check
    input start len stop mismatch state row count (fun _ => True) trivial run
  intro current updated index pos next inside called _
  obtain ⟨word, wordAt, matched⟩ := eachWord current updated index pos next inside called
  have frame := match_wire_word_frame input pos next word matched
  rw [wordAt] at frame
  exact ⟨trivial, frame⟩

/-- Nested native vector checks cover the entire folded table, provided
each indexed row callback checks the live row's length and stored words. -/
theorem match_wire_table_codec_frame {E F R : Type}
    (target : System.Platform.numBits = 64)
    (check : core.ops.function.FnMut F (Std.Usize × Std.Usize) (core.result.Result Std.Usize E))
    (rowCheck : core.ops.function.FnMut R (Std.Usize × Std.Usize) (core.result.Result Std.Usize E))
    (input : Slice Std.U8) (start len stop : Std.Usize) (mismatch : E) (state : F)
    (table : NativeLookupRequestWire.Table) (count : len.val = table.val.length)
    (run : statement.match_wire_vector check input start len mismatch state = ok (.Ok stop))
    (eachRow : ∀ current updated index pos next (inside : index.val < table.val.length),
      check.call_mut current (index, pos) = ok (.Ok next, updated) →
      let row := table.val[index.val]
      ∃ (rowLen : Std.Usize) (rowState : R), rowLen.val = row.val.length ∧
        statement.match_wire_vector rowCheck input pos rowLen mismatch rowState = ok (.Ok next) ∧
        ∀ before after cell wordPos wordNext (live : cell.val < row.val.length),
          rowCheck.call_mut before (cell, wordPos) = ok (.Ok wordNext, after) →
          ∃ word : Std.U64, wireWord word = row.val[cell.val] ∧
            statement.match_wire_word input wordPos word = ok (some wordNext)) :
    suffix input start = NativeLookupRequestWire.tableCodec.encode table ++ suffix input stop := by
  apply match_wire_vector_codec_frame target NativeLookupRequestWire.rowCodec check
    input start len stop mismatch state table count (fun _ => True) trivial run
  intro current updated index pos next inside called _
  obtain ⟨rowLen, rowState, length, rowRun, words⟩ := eachRow current updated index pos next inside called
  exact ⟨trivial, match_wire_row_codec_frame target rowCheck input pos rowLen next mismatch rowState
    table.val[index.val] length rowRun words⟩

/-- The extracted word callback compares the stored word of the actual
indexed row cell and preserves its captured input, reader, and row. -/
theorem match_wire_table_word_callback {T F : Type}
    (raw : core.ops.function.Fn F T Std.U64) (state : F)
    (input : Slice Std.U8) (row : Slice T) (index start stop : Std.Usize)
    (updated : statement.match_wire_table.closure.closure T F)
    (run : (statement.match_wire_table.closure.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultUsizeTuple raw).call_mut
      (input, state, row) (index, start) = ok (.Ok stop, updated)) :
    updated = (input, state, row) ∧
      ∃ cell word, row.index_usize index = ok cell ∧ raw.call state cell = ok word ∧
        statement.match_wire_word input start word = ok (some stop) := by
  change (do
    let cell ← row.index_usize index
    let word ← raw.call state cell
    match ← statement.match_wire_word input start word with
    | none => ok (core.result.Result.Err (T := Std.Usize) (), (input, state, row))
    | some next => ok (core.result.Result.Ok next, (input, state, row))) =
      ok (core.result.Result.Ok (E := Unit) stop, updated) at run
  obtain ⟨cell, cellRead, afterCell⟩ := successfulBind run
  obtain ⟨word, wordRead, afterWord⟩ := successfulBind afterCell
  obtain ⟨matched, compared, verdict⟩ := successfulBind afterWord
  cases matched with
  | none => cases congrArg Prod.fst (Result.ok.inj verdict)
  | some next =>
    have same := Result.ok.inj verdict
    have status := congrArg Prod.fst same
    change core.result.Result.Ok (E := Unit) next = core.result.Result.Ok stop at status
    have cursor := core.result.Result.Ok.inj status
    exact ⟨(congrArg Prod.snd same).symm, cell, word, cellRead, wordRead, by simpa only [cursor] using compared⟩

/-- The outer callback runs the extracted vector check on the indexed live
row, with the row's actual length and unchanged table and reader state. -/
theorem match_wire_table_row_callback {T F : Type}
    (raw : core.ops.function.Fn F T Std.U64) (state : F)
    (input : Slice Std.U8) (table : Slice (alloc.vec.Vec T)) (index start stop : Std.Usize)
    (updated : statement.match_wire_table.closure T F)
    (run : (statement.match_wire_table.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultUsizeTuple raw).call_mut
      (table, input, state) (index, start) = ok (.Ok stop, updated)) :
    updated = (table, input, state) ∧
      ∃ row, table.index_usize index = ok row ∧
        statement.match_wire_vector
          (statement.match_wire_table.closure.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultUsizeTuple raw)
          input start (alloc.vec.Vec.deref row).len () (input, state, alloc.vec.Vec.deref row) =
            ok (.Ok stop) := by
  let check := statement.match_wire_table.closure.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultUsizeTuple raw
  change (do
    let row ← table.index_usize index
    let cells := alloc.vec.Vec.deref row
    let status ← statement.match_wire_vector check input start cells.len () (input, state, cells)
    ok (status, (table, input, state))) = ok (.Ok stop, updated) at run
  obtain ⟨row, indexed, afterIndex⟩ := successfulBind run
  obtain ⟨status, matched, verdict⟩ := successfulBind afterIndex
  have same := Result.ok.inj verdict
  have accepted := congrArg Prod.fst same
  change status = core.result.Result.Ok stop at accepted
  rw [accepted] at matched
  exact ⟨(congrArg Prod.snd same).symm, row, indexed, matched⟩

/-- The live table checker consumes the codec's exact bytes on success.
The representation relates each native cell to the wire spelling returned
by the storage accessor. Both callback loops preserve their captured data. -/
theorem match_wire_table_live_frame {T F : Type}
    (target : System.Platform.numBits = 64)
    (raw : core.ops.function.Fn F T Std.U64) (state : F)
    (input : Slice Std.U8) (start stop : Std.Usize) (table : Slice (alloc.vec.Vec T))
    (model : NativeLookupRequestWire.Table) (meaning : T → NativeUsizeMessage.Usize)
    (tableAt : table.val.map (fun row => row.val.map meaning) = model.val.map Subtype.val)
    (stored : ∀ cell, ∃ word, raw.call state cell = ok word ∧ wireWord word = meaning cell)
    (run : statement.match_wire_table raw input start table state = ok (some stop)) :
    suffix input start = NativeLookupRequestWire.tableCodec.encode model ++ suffix input stop := by
  let rows := statement.match_wire_table.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultUsizeTuple raw
  let words := statement.match_wire_table.closure.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultUsizeTuple raw
  have count : table.len.val = model.val.length := by
    simpa only [Slice.len_val, List.length_map] using congrArg List.length tableAt
  change (do
    let verdict ← statement.match_wire_vector rows input start table.len () (table, input, state)
    match verdict with
    | .Ok next => ok (some next)
    | .Err _ => ok none) = ok (some stop) at run
  obtain ⟨verdict, matched, agreed⟩ := successfulBind run
  cases verdict with
  | Err _ => cases Result.ok.inj agreed
  | Ok next =>
    have ending : next = stop := Option.some.inj (Result.ok.inj agreed)
    subst next
    apply match_wire_vector_codec_frame target NativeLookupRequestWire.rowCodec rows
      input start table.len stop () (table, input, state) model count
      (fun capture => capture = (table, input, state)) rfl matched
    intro current updated index pos next inside called held
    subst current
    obtain ⟨same, liveRow, lookup, rowRun⟩ :=
      match_wire_table_row_callback raw state input table index pos next updated called
    refine ⟨same, ?_⟩
    have rowBound : index.val < table.val.length := by rwa [← count, Slice.len_val] at inside
    obtain ⟨picked, read, rowAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec table index rowBound)
    have liveAt := (Result.ok.inj (lookup.symm.trans read)).trans rowAt
    let live := alloc.vec.Vec.deref liveRow
    let row := model.val[index.val]
    have rowWords : live.val.map meaning = row.val := by
      have atIndex := congrArg (fun values : List (List NativeUsizeMessage.Usize) => values[index.val]?) tableAt
      simp only [List.getElem?_map, List.getElem?_eq_getElem rowBound, List.getElem?_eq_getElem inside,
        Option.map_some] at atIndex
      exact (congrArg (fun v : alloc.vec.Vec T => v.val.map meaning) liveAt).trans (Option.some.inj atIndex)
    have width : live.len.val = row.val.length := by
      simpa only [Slice.len_val, List.length_map] using congrArg List.length rowWords
    apply match_wire_vector_codec_frame target NativePrefixCodec.usize words
      input pos live.len next () (input, state, live) row width
      (fun capture => capture = (input, state, live)) rfl rowRun
    intro current updated index wordPos wordNext within called held
    subst current
    obtain ⟨same, cell, word, read, rawRead, compared⟩ :=
      match_wire_table_word_callback raw state input live index wordPos wordNext updated called
    refine ⟨same, ?_⟩
    have cellBound : index.val < live.val.length := by rwa [← width, Slice.len_val] at within
    obtain ⟨picked, lookup, cellAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec live index cellBound)
    have storedAt := (Result.ok.inj (read.symm.trans lookup)).trans cellAt
    obtain ⟨expected, rawExpected, meaningAt⟩ := stored cell
    have wordAt := Result.ok.inj (rawRead.symm.trans rawExpected)
    have cellMeaning : meaning cell = row.val[index.val] := by
      have atIndex := congrArg (fun values : List NativeUsizeMessage.Usize => values[index.val]?) rowWords
      simp only [List.getElem?_map, List.getElem?_eq_getElem cellBound, List.getElem?_eq_getElem within,
        Option.map_some] at atIndex
      exact (congrArg meaning storedAt).trans (Option.some.inj atIndex)
    have frame := match_wire_word_frame input wordPos wordNext word compared
    rw [wordAt, meaningAt, cellMeaning] at frame
    exact frame

/-- The extracted Goldilocks accessor returns the constructor's stored
word, including values above the field modulus. -/
theorem gold_wire_word_exact (cell : statement.native_field.Goldilocks) :
    statement.native_field.Goldilocks.wire_word cell = ok cell := rfl

def goldWireRow (target : System.Platform.numBits = 64)
    (row : alloc.vec.Vec statement.native_field.Goldilocks) : NativeLookupRequestWire.Row :=
  ⟨row.val.map wireWord, by
    have fits := row.len.hmax
    rw [UScalarTy.Usize_numBits_eq, target, alloc.vec.Vec.len_val] at fits
    simpa only [List.length_map] using fits⟩

/-- The canonical table made from the live vectors retains each stored word. -/
def goldWireTable (target : System.Platform.numBits = 64)
    (table : Slice (alloc.vec.Vec statement.native_field.Goldilocks)) : NativeLookupRequestWire.Table :=
  ⟨table.val.map (goldWireRow target), by
    have fits := table.len.hmax
    rw [UScalarTy.Usize_numBits_eq, target, Slice.len_val] at fits
    simpa only [List.length_map] using fits⟩

/-- A successful call to the Goldilocks table checker used by the entrypoint
matches the table of actual stored words, through its returned cursor. -/
theorem match_gold_wire_table_frame (target : System.Platform.numBits = 64)
    (input : Slice Std.U8) (start stop : Std.Usize)
    (table : Slice (alloc.vec.Vec statement.native_field.Goldilocks))
    (run : statement.match_gold_wire_table input start table = ok (some stop)) :
    suffix input start = NativeLookupRequestWire.tableCodec.encode (goldWireTable target table) ++
      suffix input stop := by
  let raw := statement.match_gold_wire_table.closure.Insts.CoreOpsFunctionFnTupleSharedGoldilocksU64
  refine match_wire_table_live_frame target raw () input start stop table (goldWireTable target table)
    wireWord ?_ ?_ run
  · change _ = (table.val.map (goldWireRow target)).map Subtype.val
    rw [List.map_map]
    rfl
  · intro cell
    exact ⟨cell, gold_wire_word_exact cell, rfl⟩

/-- The production folded-table callback matches the live coefficient table
followed by the live evaluation table. -/
theorem match_folded_tables_frame (target : System.Platform.numBits = 64)
    (input : Slice Std.U8) (start stop : Std.Usize)
    (coefficients evaluations : Slice (alloc.vec.Vec statement.native_field.Goldilocks))
    (run : statement.match_folded_tables input start coefficients evaluations = ok (some stop)) :
    suffix input start =
      (NativeLookupRequestWire.tableCodec.encode (goldWireTable target coefficients) ++
        NativeLookupRequestWire.tableCodec.encode (goldWireTable target evaluations)) ++ suffix input stop := by
  unfold statement.match_folded_tables at run
  obtain ⟨outcome, coefficientRun, evaluationRun⟩ := successfulBind run
  cases outcome with
  | none => cases Result.ok.inj evaluationRun
  | some next =>
    rw [match_gold_wire_table_frame target input start next coefficients coefficientRun,
      match_gold_wire_table_frame target input next stop evaluations evaluationRun, List.append_assoc]

def goldWireSliceRow (target : System.Platform.numBits = 64)
    (row : Slice statement.native_field.Goldilocks) : NativeLookupRequestWire.Row :=
  ⟨row.val.map wireWord, by
    have fits := row.len.hmax
    rw [UScalarTy.Usize_numBits_eq, target, Slice.len_val] at fits
    simpa only [List.length_map] using fits⟩

/-- A successful row check consumes the canonical bytes of its live words. -/
theorem match_gold_wire_row_frame (target : System.Platform.numBits = 64)
    (input : Slice Std.U8) (start stop : Std.Usize) (row : Slice statement.native_field.Goldilocks)
    (run : statement.match_gold_wire_row input start row = ok (some stop)) :
    suffix input start = NativeLookupRequestWire.rowCodec.encode (goldWireSliceRow target row) ++
      suffix input stop := by
  let model := goldWireSliceRow target row
  unfold statement.match_gold_wire_row at run
  obtain ⟨outcome, rows, returned⟩ := successfulBind run
  cases outcome with
  | Err _ => cases Result.ok.inj returned
  | Ok next =>
    have ending := Option.some.inj (Result.ok.inj returned)
    subst next
    have count : row.len.val = model.val.length := by simp only [Slice.len_val, model, goldWireSliceRow, List.length_map]
    apply match_wire_vector_codec_frame target NativePrefixCodec.usize
      statement.match_gold_wire_row.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultUsizeTuple
      input start row.len stop () (input, row) model count (fun capture => capture = (input, row)) rfl rows
    intro current updated index pos next inside called held
    subst current
    have bound : index.val < row.val.length := by simpa only [model, goldWireSliceRow, List.length_map] using inside
    obtain ⟨cell, indexed, atIndex⟩ := WP.spec_imp_exists (Slice.index_usize_spec row index bound)
    simp only [statement.match_gold_wire_row.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultUsizeTuple.call_mut,
      indexed, bind_tc_ok, gold_wire_word_exact] at called
    obtain ⟨compared, checked, verdict⟩ := successfulBind called
    cases compared with
    | none => cases congrArg Prod.fst (Result.ok.inj verdict)
    | some endPos =>
      have same := Result.ok.inj verdict
      have status := congrArg Prod.fst same
      change core.result.Result.Ok (E := Unit) endPos = core.result.Result.Ok next at status
      have cursor := core.result.Result.Ok.inj status
      subst endPos
      refine ⟨(congrArg Prod.snd same).symm, ?_⟩
      have frame := match_wire_word_frame input pos next cell checked
      change suffix input pos = NativeUsizeMessage.encode model.val[index.val] ++ suffix input next
      simpa only [atIndex, model, goldWireSliceRow, List.getElem_map] using frame

/-- A successful live opening check consumes the test row and response
table before visiting the indexed columns. -/
theorem match_wire_opening_success
    (input : Slice Std.U8) (start stop : Std.Usize)
    (test : Slice statement.native_field.Goldilocks)
    (evaluations : Slice (alloc.vec.Vec statement.native_field.Goldilocks))
    (columns : Slice (statement.WireColumn statement.native_field.Goldilocks statement.Digest512))
    (run : statement.match_wire_opening input start test evaluations columns = ok (some stop)) :
    ∃ afterTest afterEvaluations,
      statement.match_gold_wire_row input start test = ok (some afterTest) ∧
      statement.match_gold_wire_table input afterTest evaluations = ok (some afterEvaluations) ∧
      statement.match_wire_vector
        statement.match_wire_opening.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultUsizeTuple
        input afterEvaluations columns.len () (columns, input) = ok (.Ok stop) := by
  unfold statement.match_wire_opening at run
  obtain ⟨testResult, testRun, rest⟩ := successfulBind run
  cases testResult with
  | none => cases Result.ok.inj rest
  | some afterTest =>
    obtain ⟨evaluationsResult, evaluationsRun, tailRun⟩ := successfulBind rest
    cases evaluationsResult with
    | none => cases Result.ok.inj tailRun
    | some afterEvaluations =>
      obtain ⟨outcome, columnsRun, returned⟩ := successfulBind tailRun
      cases outcome with
      | Err _ => cases Result.ok.inj returned
      | Ok next =>
        have ending := Option.some.inj (Result.ok.inj returned)
        subst next
        exact ⟨afterTest, afterEvaluations, testRun, evaluationsRun, columnsRun⟩

/-- The Rust range reader compares the typed child count with the
decoded word and returns the cursor produced by that word read. -/
theorem ntt_children_start_of_word (target : System.Platform.numBits = 64)
    (input : Slice Std.U8) (pos count next : Std.Usize) (encoded : Std.U64)
    (read : statement.word input pos = ok (some (encoded, next))) :
    statement.ntt_children_start input pos count =
      ok (if encoded.val = count.val then some next else none) := by
  have bound : count.val < 2 ^ 64 := by
    have fits := count.hmax
    rwa [UScalarTy.Usize_numBits_eq, target] at fits
  have castAt : (UScalar.cast .U64 count).val = count.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt bound]
  have same : encoded = UScalar.cast .U64 count ↔ encoded.val = count.val := by
    rw [← castAt]
    exact ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  simp only [statement.ntt_children_start, read, bind_tc_ok, lift, same]
  by_cases equal : encoded.val = count.val <;> simp [equal]

/-- A successful count comparison exposes the actual decoded canonical word
and the cursor returned by its read. -/
theorem ntt_children_start_success (target : System.Platform.numBits = 64)
    (input : Slice Std.U8) (pos count first : Std.Usize)
    (run : statement.ntt_children_start input pos count = ok (some first)) :
    ∃ raw, statement.word input pos = ok (some (raw, first)) ∧ raw.val = count.val := by
  cases read : statement.word input pos with
  | fail _ | div => simp [statement.ntt_children_start, read] at run
  | ok result =>
    cases result with
    | none => simp [statement.ntt_children_start, read] at run
    | some pair =>
      obtain ⟨raw, next⟩ := pair
      rw [ntt_children_start_of_word target input pos count next raw read] at run
      split at run
      next same =>
        have cursor : next = first := Option.some.inj (Result.ok.inj run)
        subst next
        exact ⟨raw, rfl, same⟩
      next => cases Result.ok.inj run

/-- At a canonical vector prefix, the Rust range check consumes exactly
the count word and leaves the complete child stream unread. -/
theorem canonical_ntt_children_start (target : System.Platform.numBits = 64)
    (input : Slice Std.U8) (pos count : Std.Usize)
    (children : NativePrefixCodec.Vector NativeGoldNttRelationWire.Proof)
    (countAt : count.val = children.val.length) (tail : InputIndexedOracle.Input)
    (frame : (input.val.drop pos.val).map wireByte =
      (NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec).encode children ++ tail) :
    ∃ next, statement.ntt_children_start input pos count = ok (some next) ∧
      next.val = pos.val + (NativeUsizeMessage.encode ⟨children.val.length, children.property⟩).length ∧
      (input.val.drop next.val).map wireByte =
        children.val.flatMap NativeGoldNttRelationWire.proofCodec.encode ++ tail := by
  let length : NativeUsizeMessage.Usize := ⟨children.val.length, children.property⟩
  let remainder := children.val.flatMap NativeGoldNttRelationWire.proofCodec.encode ++ tail
  have countFrame : (input.val.drop pos.val).map wireByte = NativeUsizeMessage.encode length ++ remainder := by
    change _ = (NativeUsizeMessage.encode length ++
      children.val.flatMap NativeGoldNttRelationWire.proofCodec.encode) ++ tail at frame
    simpa only [List.append_assoc] using frame
  obtain ⟨raw, next, read, value, cursor⟩ := word_canonical input pos length remainder countFrame
  have rawAt : raw.val = count.val := by
    have same := congrArg Fin.val value
    change raw.val = children.val.length at same
    exact same.trans countAt.symm
  refine ⟨next, ?_, cursor, ?_⟩
  · rw [ntt_children_start_of_word target input pos count next raw read, ite_eq_left rawAt]
  · have consumed := word_prefixes input pos raw next read
    rw [value, countFrame] at consumed
    exact List.append_cancel_left consumed.symm

/-- The extracted NTT scanner accepts the canonical proof vector. -/
theorem canonical_ntts_end (input : Slice Std.U8) (pos : Std.Usize)
    (proofs : NativePrefixCodec.Vector NativeGoldNttRelationWire.Proof) (tail : InputIndexedOracle.Input)
    (frame : suffix input pos = (NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec).encode proofs ++ tail) :
    ∃ stop, statement.ntts_end input pos = ok (some stop) ∧ suffix input stop = tail := by
  have table : ScanComplete rowsScanner NativeLookupRequestWire.tableCodec :=
    scanVector_complete (scanVector_complete scanWord_complete)
  have transform := scanTransport_complete NativeGoldNttRelationWire.proofEquiv
    (scanPair_complete table (scanPair_complete table (scanPair_complete scanBatch_complete scanBatch_complete)))
  obtain ⟨stop,run,unread,_⟩ := scanVector_complete transform input pos proofs tail frame
  exact ⟨stop,run,unread⟩

/-- The vector of native transform proofs includes both folded tables and
both complete batch openings per element. -/
theorem ntts_count_frame (input : Slice Std.U8) (pos stop : Std.Usize)
    (run : statement.ntts_end input pos = ok (some stop)) :
    ∃ (ts : NativePrefixCodec.Vector NativeGoldNttRelationWire.Proof), ∃ count next,
      statement.word input pos = ok (some (count,next)) ∧ ts.val.length = count.val ∧
      suffix input pos = (NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec).encode ts ++ suffix input stop := by
  have table : ScanSound rowsScanner NativeLookupRequestWire.tableCodec := scanVector (scanVector scanWord)
  have transform := scanTransport NativeGoldNttRelationWire.proofEquiv
    (scanPair table (scanPair table (scanPair scanBatch scanBatch)))
  exact scanVectorCount transform input pos stop run

theorem ntts_frame (input : Slice Std.U8) (pos stop : Std.Usize)
    (run : statement.ntts_end input pos = ok (some stop)) :
    ∃ ts, suffix input pos = (NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec).encode ts ++ suffix input stop := by
  obtain ⟨ts,_,_,_,_,frame⟩ := ntts_count_frame input pos stop run
  exact ⟨ts,frame⟩

/-- The payload immediately following the five source vectors decodes to the
same Hadamard proof and NTT vector and ends at the Rust cursor. -/
theorem relation_ntts_decode (input : Slice Std.U8) (pos next stop : Std.Usize)
    (relation : statement.hadamard_end input pos = ok (some next))
    (transforms : statement.ntts_end input next = ok (some stop)) :
    ∃ h ts, (NativePrefixCodec.product ConstructedGoldPbsExternalPacketCodec.relationCodec
      (NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec)).read ((input.val.drop pos.val).map wireByte) =
        some ((h,ts),(input.val.drop stop.val).map wireByte) := by
  obtain ⟨h,left⟩ := hadamard_frame input pos next relation
  obtain ⟨ts,right⟩ := ntts_frame input next stop transforms
  refine ⟨h,ts,?_⟩
  change (NativePrefixCodec.product _ _).read (suffix input pos) = _
  rw [left,right,← List.append_assoc]
  exact (NativePrefixCodec.product ConstructedGoldPbsExternalPacketCodec.relationCodec
    (NativePrefixCodec.vector NativeGoldNttRelationWire.proofCodec)).read_encode (h,ts) _

end HasteBootsExtractedStatement
