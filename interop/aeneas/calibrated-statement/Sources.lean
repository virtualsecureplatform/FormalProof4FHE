namespace HasteBootsExtractedStatement
open FormalProof4FHE.HasteBoots
open Aeneas Aeneas.Std Result

private abbrev suffix (input : Slice Std.U8) (p : Std.Usize) := (input.val.drop p.val).map wireByte

private theorem digestBlock (bytes : InputIndexedOracle.Input) (count : Nat)
    (fits : count * 64 ≤ bytes.length) :
    ∃ roots : List NativeRootMessage.Digest, roots.length = count ∧
      bytes = roots.flatMap NativeByteCodec.digest.encode ++ bytes.drop (count * 64) := by
  induction count generalizing bytes with
  | zero => exact ⟨[],rfl,by simp⟩
  | succ n ih =>
    have enough : 64 ≤ bytes.length := by omega
    let first : NativeRootMessage.Digest := fun j => bytes[j.val]'(by omega)
    have hdr : NativeByteCodec.digest.encode first = bytes.take 64 := by
      rw [NativeByteCodec.digest_encode]
      apply List.ext_getElem
      · simp [enough]
      · intro j hj hk; simp only [List.getElem_ofFn, List.getElem_take, first]
    obtain ⟨rest,len,parts⟩ := ih (bytes.drop 64) (by simp only [List.length_drop]; omega)
    refine ⟨first :: rest,by simp [len],?_⟩
    simp only [List.flatMap_cons,hdr,List.append_assoc]
    rw [show (n+1)*64 = 64+n*64 by omega, ← List.drop_drop]
    conv_lhs => rw [← List.take_append_drop 64 bytes]
    exact congrArg (bytes.take 64 ++ ·) parts

private theorem rootsFrame {input : Slice Std.U8} {pos count stop : Std.Usize}
    (fits : count.val < 2^64) (run : statement.roots_end input pos count = ok (some stop)) :
    ∃ roots : NativePrefixCodec.Vector NativeRootMessage.Digest, roots.val.length = count.val ∧
      suffix input pos = NativeGoldPbsSetupWire.rootsCodec.encode roots ++ suffix input stop := by
  unfold statement.roots_end at run
  obtain ⟨opt,read,run⟩ := successfulBind run
  cases opt with
  | none => cases Result.ok.inj run
  | some pair =>
    obtain ⟨value,start⟩ := pair
    simp only [lift,bind_tc_ok] at run
    split at run <;> try cases Result.ok.inj run
    rename_i same
    have eq : value = UScalar.cast .U64 count := by simpa only [bne_iff_ne,not_not] using same
    split at run <;> try cases Result.ok.inj run
    obtain ⟨remaining,sub,run⟩ := successfulBind run
    obtain ⟨slots,divide,slotVal⟩ := UScalar.div_spec remaining (y := 64#usize) (by decide)
    simp only [divide,bind_tc_ok] at run
    split at run <;> try cases Result.ok.inj run
    rename_i room
    obtain ⟨size,mul,run⟩ := successfulBind run
    obtain ⟨endPos,add,run⟩ := successfulBind run
    cases run
    have hs := UScalar.sub_equiv input.len start
    rw [sub] at hs
    have space : input.val.length = remaining.val + start.val := hs.2.1
    have product := UScalar.mul_equiv count 64#usize
    change UScalar.mul count 64#usize = ok size at mul
    rw [mul] at product
    have width : size.val = count.val * 64 := product.2.1
    have endAt := cursorOffset add
    have cap : count.val ≤ slots.val := by simpa using room
    change slots.val = remaining.val / 64 at slotVal
    obtain ⟨roots,len,payload⟩ := digestBlock (suffix input start) count.val
      (by simp only [suffix,List.length_map,List.length_drop]; omega)
    let v : NativePrefixCodec.Vector NativeRootMessage.Digest := ⟨roots,len ▸ fits⟩
    refine ⟨v,len,?_⟩
    have countEq : wireWord value = ⟨roots.length,len ▸ fits⟩ := by
      apply Fin.ext
      change value.val = roots.length
      rw [eq,UScalar.cast_val_eq,len]
      exact Nat.mod_eq_of_lt fits
    have after : (suffix input start).drop (count.val * 64) = suffix input stop := by
      simp only [suffix,← List.map_drop,List.drop_drop,endAt,width]
    rw [after] at payload
    have words := word_prefixes input _ _ _ read
    change suffix input pos = _ ++ suffix input start at words
    rw [words,countEq,payload]
    simp [NativeGoldPbsSetupWire.rootsCodec,NativePrefixCodec.vector,NativePrefixCodec.usize,v,List.append_assoc]

private theorem digest_payload_length (roots : List NativeRootMessage.Digest) :
    (roots.flatMap NativeByteCodec.digest.encode).length = roots.length * 64 := by
  induction roots with
  | nil => rfl
  | cons root roots ih =>
    simp only [List.flatMap_cons,List.length_append,NativeByteCodec.digest_encode,
      List.length_ofFn,List.length_cons,ih]
    omega

/-- A correctly sized canonical root vector passes the count and capacity
guards and leaves the original suffix unread. -/
theorem canonical_roots_end (input : Slice Std.U8) (pos expected : Std.Usize)
    (roots : NativePrefixCodec.Vector NativeRootMessage.Digest) (tail : InputIndexedOracle.Input)
    (count : roots.val.length = expected.val)
    (frame : suffix input pos = NativeGoldPbsSetupWire.rootsCodec.encode roots ++ tail) :
    ∃ stop, statement.roots_end input pos expected = ok (some stop) ∧ suffix input stop = tail := by
  let n : NativeUsizeMessage.Usize := ⟨roots.val.length,roots.property⟩
  let payload := roots.val.flatMap NativeByteCodec.digest.encode
  have bytes : suffix input pos = NativeUsizeMessage.encode n ++ (payload ++ tail) := by
    simpa only [NativeGoldPbsSetupWire.rootsCodec,NativePrefixCodec.vector,NativePrefixCodec.usize,
      n,payload,List.append_assoc] using frame
  obtain ⟨word,start,read,meaning,_⟩ := word_canonical input pos n _ bytes
  have countEq : word = UScalar.cast .U64 expected := by
    apply UScalar.eq_of_val_eq
    have raw : word.val = roots.val.length := congrArg Fin.val meaning
    rw [raw,UScalar.cast_val_eq,← count]
    exact (Nat.mod_eq_of_lt roots.property).symm
  subst word
  have seen := word_prefixes input pos _ start read
  rw [meaning] at seen
  have rest : suffix input start = payload ++ tail := List.append_cancel_left (seen.symm.trans bytes)
  have startFits : start.val ≤ input.val.length := by
    rcases word_total_bounded input pos with rejected | ⟨other,endPos,otherRun,fits⟩
    · rw [read] at rejected
      cases Result.ok.inj rejected
    · have same : start = endPos := congrArg Prod.snd (Option.some.inj (Result.ok.inj (read.symm.trans otherRun)))
      rw [same]
      exact fits
  have len : payload.length = expected.val * 64 := by rw [digest_payload_length roots.val,count]
  have room := congrArg List.length rest
  simp only [suffix,List.length_map,List.length_drop,List.length_append,len] at room
  obtain ⟨remaining,sub,remVal,_⟩ :=
    WP.spec_imp_exists (UScalar.sub_spec (x := input.len) (y := start) (by
      simpa only [Slice.len_val] using startFits))
  have remAt : remaining.val = input.val.length - start.val := remVal.trans (by rw [Slice.len_val])
  obtain ⟨slots,divide,slotVal⟩ := UScalar.div_spec remaining (y := 64#usize) (by decide)
  have enough : ¬ expected > slots := by
    apply not_lt_of_ge
    apply (UScalar.le_equiv ..).mpr
    change slots.val = remaining.val / 64 at slotVal
    rw [slotVal,remAt]
    omega
  have inputFits := input.length_ineq
  obtain ⟨size,mul,sizeVal⟩ :=
    WP.spec_imp_exists (Usize.mul_spec (x := expected) (y := 64#usize) (by
      change expected.val * 64 ≤ Usize.max
      omega))
  have width : size.val = expected.val * 64 := sizeVal
  obtain ⟨stop,advance,offset⟩ :=
    WP.spec_imp_exists (Usize.add_spec (x := start) (y := size) (by omega))
  have cursor : stop.val = start.val + payload.length := by rw [offset,width,len]
  have live : ¬ start > input.len := not_lt_of_ge ((UScalar.le_equiv ..).mpr (by
    simpa only [Slice.len_val] using startFits))
  refine ⟨stop,?_,?_⟩
  · simp only [statement.roots_end,read,bind_tc_ok,lift,bne_self_eq_false,Bool.false_eq_true,
      live,↓reduceIte,sub,divide,enough,mul,advance]
  · change (input.val.drop stop.val).map wireByte = tail
    rw [cursor,← List.drop_drop,List.map_drop]
    change (suffix input start).drop payload.length = tail
    rw [rest,List.drop_left]

private theorem sourceLoopStep (input : Slice Std.U8) (pos : Std.Usize) (i : Std.I32) :
    statement.sources_end_loop input pos i =
      match statement.sources_end_loop.body input pos i with
      | ok (.cont (next,j)) => statement.sources_end_loop input next j
      | ok (.done result) => ok result
      | fail e => fail e
      | div => div := by
  unfold statement.sources_end_loop
  rw [loop]
  dsimp only
  cases step : statement.sources_end_loop.body input pos i with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

private theorem sourceWords (input : Slice Std.U8) (pos stop : Std.Usize) (i : Std.I32)
    (lo : 0 ≤ i.val) (hi : i.val ≤ 2048)
    (run : statement.sources_end_loop input pos i = ok (some stop)) :
    ∃ ws, Reads input pos ws stop ∧ ws.length = (2048 - i.val).toNat := by
  rw [sourceLoopStep] at run
  by_cases small : i < 2048#i32
  · have hlt : i.val < 2048 := (IScalar.lt_equiv ..).mp small
    obtain ⟨j,inc,offset⟩ := WP.spec_imp_exists (IScalar.add_spec (x := i) (y := 1#i32) (by scalar_tac) (by scalar_tac))
    have off : j.val = i.val + 1 := offset
    cases read : statement.word input pos with
    | div | fail _ => simp [statement.sources_end_loop.body,small,read] at run
    | ok opt =>
      cases opt with
      | none => simp [statement.sources_end_loop.body,small,read] at run
      | some pair =>
        obtain ⟨w,next⟩ := pair
        simp only [statement.sources_end_loop.body,small,↓reduceIte,read,bind_tc_ok,inc] at run
        obtain ⟨rest,reads,len⟩ := sourceWords input next stop j (by omega) (by omega) run
        exact ⟨w :: rest,.cons read reads,by simp only [List.length_cons]; omega⟩
  · simp [statement.sources_end_loop.body,small] at run
    subst stop
    have large : 2048 ≤ i.val := by simpa using small
    exact ⟨[],.nil _,by simp only [List.length_nil]; omega⟩
termination_by (2048 - i.val).toNat
decreasing_by omega

private theorem sourceLoop_of_reads {input pos words stop} (reads : Reads input pos words stop)
    (i : Std.I32) (lo : 0 ≤ i.val) (count : i.val + words.length = 2048) :
    statement.sources_end_loop input pos i = ok (some stop) := by
  induction reads generalizing i with
  | nil pos =>
    have done : ¬ i < 2048#i32 := by
      simp only [List.length_nil,Int.ofNat_zero,add_zero] at count
      simp [count]
    rw [sourceLoopStep]
    simp [statement.sources_end_loop.body,done]
  | @cons pos word next words stop read _ ih =>
    have small : i < 2048#i32 := (IScalar.lt_equiv ..).mpr (by
      change i.val < 2048
      simp only [List.length_cons,Int.natCast_succ] at count
      omega)
    obtain ⟨nextIndex,inc,offset⟩ :=
      WP.spec_imp_exists (IScalar.add_spec (x := i) (y := 1#i32) (by scalar_tac) (by scalar_tac))
    have atNext : nextIndex.val = i.val + 1 := offset
    rw [sourceLoopStep]
    simp only [statement.sources_end_loop.body,small,↓reduceIte,read,inc,bind_tc_ok]
    exact ih nextIndex (by omega) (by simp only [List.length_cons,Int.natCast_succ] at count; omega)

/-- The extracted source scan accepts all five canonical source vectors of
the calibrated lengths, and returns the cursor at their exact end. -/
theorem canonical_sources_end (input : Slice Std.U8) (pos : Std.Usize)
    (s : NativeGoldPbsSetupWire.Sources) (tail : InputIndexedOracle.Input)
    (co : s.coefficients.val.length = 17) (ev : s.evaluations.val.length = 17)
    (ins : s.inputs.val.length = 2) (acc : s.accumulators.val.length = 4)
    (finalSize : s.finalAccumulator.val.length = 2048)
    (frame : suffix input pos = NativeGoldPbsSetupWire.sourceCodec.encode s ++ tail) :
    ∃ stop, statement.sources_end input pos = ok (some stop) ∧ suffix input stop = tail := by
  have bytes : suffix input pos = NativeGoldPbsSetupWire.rootsCodec.encode s.coefficients ++
      (NativeGoldPbsSetupWire.rootsCodec.encode s.evaluations ++
        (NativeGoldPbsSetupWire.rootsCodec.encode s.inputs ++
          (NativeGoldPbsSetupWire.rootsCodec.encode s.accumulators ++
            (NativeGoldPbsSetupWire.wordsCodec.encode s.finalAccumulator ++ tail)))) := by
    change suffix input pos = (NativeGoldPbsSetupWire.rootsCodec.encode s.coefficients ++
      (NativeGoldPbsSetupWire.rootsCodec.encode s.evaluations ++
        (NativeGoldPbsSetupWire.rootsCodec.encode s.inputs ++
          (NativeGoldPbsSetupWire.rootsCodec.encode s.accumulators ++
            NativeGoldPbsSetupWire.wordsCodec.encode s.finalAccumulator)))) ++ tail at frame
    simpa only [List.append_assoc] using frame
  obtain ⟨p1,r1,b1⟩ := canonical_roots_end input pos 17#usize s.coefficients _ co bytes
  obtain ⟨p2,r2,b2⟩ := canonical_roots_end input p1 17#usize s.evaluations _ ev b1
  obtain ⟨p3,r3,b3⟩ := canonical_roots_end input p2 2#usize s.inputs _ ins b2
  obtain ⟨p4,r4,b4⟩ := canonical_roots_end input p3 4#usize s.accumulators _ acc b3
  have countEq : (⟨s.finalAccumulator.val.length,s.finalAccumulator.property⟩ : NativeUsizeMessage.Usize) =
      wireWord 2048#u64 := Fin.ext finalSize
  have words : suffix input p4 = NativeUsizeMessage.encode (wireWord 2048#u64) ++
      (s.finalAccumulator.val.flatMap NativeUsizeMessage.encode ++ tail) := by
    simpa only [NativeGoldPbsSetupWire.wordsCodec,NativePrefixCodec.vector,NativePrefixCodec.usize,
      countEq,List.append_assoc] using b4
  obtain ⟨count,p5,r5,countWord,_⟩ := word_canonical input p4 (wireWord 2048#u64) _ words
  have same : count = 2048#u64 := UScalar.eq_of_val_eq (congrArg Fin.val countWord)
  subst count
  have readCount := word_prefixes input p4 _ p5 r5
  have payload : suffix input p5 = s.finalAccumulator.val.flatMap NativeUsizeMessage.encode ++ tail :=
    List.append_cancel_left (readCount.symm.trans words)
  obtain ⟨raw,stop,reads,values,unread⟩ := canonical_words_read input p5 _ tail payload
  have rawLen : raw.length = 2048 := by
    simpa only [List.length_map,finalSize] using congrArg List.length values
  have loopRun := sourceLoop_of_reads reads 0#i32 (by decide) (by simp [rawLen])
  exact ⟨stop,by simp [statement.sources_end,r1,r2,r3,r4,r5,loopRun],unread⟩

/-- The expected header followed by calibrated source vectors reaches the
next proof section with the exact suffix. -/
theorem canonical_proof_sources_end (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (s : NativeGoldPbsSetupWire.Sources) (tail : InputIndexedOracle.Input)
    (co : s.coefficients.val.length = 17) (ev : s.evaluations.val.length = 17)
    (ins : s.inputs.val.length = 2) (acc : s.accumulators.val.length = 4)
    (finalSize : s.finalAccumulator.val.length = 2048)
    (frame : input.val.map wireByte =
      (NativePrefixCodec.product NativeByteCodec.digest NativeGoldPbsSetupWire.bitsCodec).encode
        (profileDigest profile,version.bv.toFin) ++ (NativeGoldPbsSetupWire.sourceCodec.encode s ++ tail)) :
    ∃ start stop, statement.proof_prefix input profile version = ok (some start) ∧
      statement.sources_end input start = ok (some stop) ∧ suffix input stop = tail := by
  obtain ⟨start,header,rest⟩ := canonical_proof_prefix input profile version _ frame
  obtain ⟨stop,sources,unread⟩ := canonical_sources_end input start s tail co ev ins acc finalSize rest
  exact ⟨start,stop,header,sources,unread⟩

/-- The five vectors consumed by the Rust scan are exact canonical fields,
with their calibrated lengths and the same untouched suffix. -/
theorem sources_frame (input : Slice Std.U8) (pos stop : Std.Usize)
    (run : statement.sources_end input pos = ok (some stop)) :
    ∃ s : NativeGoldPbsSetupWire.Sources,
      s.coefficients.val.length = 17 ∧ s.evaluations.val.length = 17 ∧
      s.inputs.val.length = 2 ∧ s.accumulators.val.length = 4 ∧ s.finalAccumulator.val.length = 2048 ∧
      suffix input pos = NativeGoldPbsSetupWire.sourceCodec.encode s ++ suffix input stop := by
  unfold statement.sources_end at run
  obtain ⟨opt,co,run⟩ := successfulBind run
  obtain _ | p1 := opt <;> try cases Result.ok.inj run
  obtain ⟨opt,ev,run⟩ := successfulBind run
  obtain _ | p2 := opt <;> try cases Result.ok.inj run
  obtain ⟨opt,ins,run⟩ := successfulBind run
  obtain _ | p3 := opt <;> try cases Result.ok.inj run
  obtain ⟨opt,acc,run⟩ := successfulBind run
  obtain _ | p4 := opt <;> try cases Result.ok.inj run
  obtain ⟨opt,header,run⟩ := successfulBind run
  obtain _ | ⟨count,p5⟩ := opt <;> try cases Result.ok.inj run
  change (if count != 2048#u64 then ok none else statement.sources_end_loop input p5 0#i32) = ok (some stop) at run
  split at run <;> try cases Result.ok.inj run
  rename_i same
  have eq : count = 2048#u64 := by simpa only [bne_iff_ne,not_not] using same
  subst count
  obtain ⟨c,lc,hc⟩ := rootsFrame (by decide) co
  obtain ⟨e,le,he⟩ := rootsFrame (by decide) ev
  obtain ⟨i,li,hi⟩ := rootsFrame (by decide) ins
  obtain ⟨a,la,ha⟩ := rootsFrame (by decide) acc
  obtain ⟨ws,reads,len⟩ := sourceWords input p5 stop 0#i32 (by decide) (by decide) run
  have length : ws.length = 2048 := len
  let words : NativePrefixCodec.Vector NativeFieldRepresentation.GoldWord :=
    ⟨ws.map wireWord,by simp only [List.length_map,length]; decide⟩
  refine ⟨⟨c,e,i,a,words⟩,lc,le,li,la,by simpa only [words,List.length_map] using length,?_⟩
  have bytes := reads_bytes (word_prefixes input) reads
  have countBytes := word_prefixes input _ _ _ header
  change suffix input p4 = _ ++ suffix input p5 at countBytes
  change suffix input p5 = _ ++ suffix input stop at bytes
  have countWord : (⟨words.val.length, words.property⟩ : NativeUsizeMessage.Usize) = wireWord 2048#u64 :=
    Fin.ext (by
      rw [show (wireWord 2048#u64).val = 2048 by decide]
      simpa only [words,List.length_map] using length)
  have encoded : NativeGoldPbsSetupWire.wordsCodec.encode words =
      NativeUsizeMessage.encode (wireWord 2048#u64) ++ ws.flatMap (fun v => NativeUsizeMessage.encode (wireWord v)) := by
    change NativeUsizeMessage.encode ⟨words.val.length,words.property⟩ ++ _ = _
    rw [countWord]
    simp only [words,List.flatMap_map,NativePrefixCodec.usize]
  change suffix input pos = (NativeGoldPbsSetupWire.rootsCodec.encode c ++
    (NativeGoldPbsSetupWire.rootsCodec.encode e ++ (NativeGoldPbsSetupWire.rootsCodec.encode i ++
    (NativeGoldPbsSetupWire.rootsCodec.encode a ++ NativeGoldPbsSetupWire.wordsCodec.encode words)))) ++ suffix input stop
  rw [hc,he,hi,ha,countBytes,bytes,encoded]
  simp only [List.append_assoc]

theorem sources_decode (input : Slice Std.U8) (pos stop : Std.Usize)
    (run : statement.sources_end input pos = ok (some stop)) :
    ∃ s : NativeGoldPbsSetupWire.Sources,
      NativeGoldPbsSetupWire.sourceCodec.read ((input.val.drop pos.val).map wireByte) =
        some (s,(input.val.drop stop.val).map wireByte) := by
  obtain ⟨s,_,_,_,_,_,frame⟩ := sources_frame input pos stop run
  refine ⟨s,?_⟩
  change NativeGoldPbsSetupWire.sourceCodec.read (suffix input pos) = _
  rw [frame,NativeGoldPbsSetupWire.sourceCodec.read_encode]

/-- Compose the two checks performed before native proof deserialization.
The next byte belongs to the Hadamard proof. -/
theorem proof_sources_decode (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (version : Std.U32) (start stop : Std.Usize)
    (header : statement.proof_prefix input profile version = ok (some start))
    (sources : statement.sources_end input start = ok (some stop)) :
    ∃ s : NativeGoldPbsSetupWire.Sources,
      (NativePrefixCodec.product (NativePrefixCodec.product NativeByteCodec.digest NativeGoldPbsSetupWire.bitsCodec)
        NativeGoldPbsSetupWire.sourceCodec).read (input.val.map wireByte) =
        some (((profileDigest profile,version.bv.toFin),s),(input.val.drop stop.val).map wireByte) := by
  obtain ⟨s,parsed⟩ := sources_decode input start stop sources
  refine ⟨s,?_⟩
  have first := proof_prefix_decode input profile version start header
  change Option.bind _ _ = _
  rw [first]
  simp only [Option.bind_some,parsed,Option.map_some]

end HasteBootsExtractedStatement
