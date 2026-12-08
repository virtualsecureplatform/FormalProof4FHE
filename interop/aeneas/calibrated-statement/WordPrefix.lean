namespace HasteBootsExtractedStatement
open FormalProof4FHE.HasteBoots
open Aeneas Aeneas.Std Result

private theorem successfulBind {α β : Type} {act : Result α} {k : α → Result β} {out : β}
    (run : (act >>= k) = ok out) : ∃ a, act = ok a ∧ k a = ok out := by
  cases act <;> simp_all

private theorem cursorOffset {a b c : Std.Usize} (run : a + b = ok c) :
    c.val = a.val + b.val := by
  have spec := UScalar.add_equiv a b
  rw [run] at spec
  exact spec.2.1

private theorem loadOffset (input : Slice Std.U8) (start offset : Std.Usize)
    (inside : start.val + offset.val < input.val.length) :
    ∃ pos byte, start + offset = ok pos ∧ pos.val = start.val + offset.val ∧
      input.index_usize pos = ok byte ∧ byte = input.val[start.val + offset.val] := by
  have fits := input.length_ineq
  obtain ⟨pos,add,atPos⟩ := WP.spec_imp_exists (Usize.add_spec (x := start) (y := offset) (by scalar_tac))
  obtain ⟨byte,read,atByte⟩ := WP.spec_imp_exists (Slice.index_usize_spec input pos (by rw [atPos]; exact inside))
  exact ⟨pos,byte,add,atPos,read,by simpa only [atPos] using atByte⟩

/-- An in-bounds tag-251 payload reaches its canonicality check. The
generated scanner returns the assembled word exactly when it is at least 251. -/
theorem word_payload16_run (input : Slice Std.U8) (pos : Std.Usize)
    (fits : pos.val + 3 ≤ input.val.length)
    (tag251 : input.val[pos.val]'(by omega) = 251#u8) :
    ∃ value stop, stop.val = pos.val + 3 ∧
      value = core.convert.num.FromU64U16.from (core.num.U16.from_le_bytes
        (Array.make 2#usize [input.val[pos.val+1]'(by omega),input.val[pos.val+2]'(by omega)])) ∧
      statement.word input pos = if 251#u64 ≤ value then ok (some (value,stop)) else ok none := by
  have inside : pos.val < input.val.length := by omega
  obtain ⟨tag,read,atTag⟩ := WP.spec_imp_exists (Slice.index_usize_spec input pos inside)
  rw [tag251] at atTag
  subst tag
  have lenBound := input.length_ineq
  obtain ⟨start,advance,atStart⟩ :=
    WP.spec_imp_exists (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have startAt : start.val = pos.val + 1 := atStart
  obtain ⟨remaining,sub,left,_⟩ :=
    WP.spec_imp_exists (UScalar.sub_spec (x := input.len) (y := start) (by
      rw [Slice.len_val,startAt]
      change pos.val + 1 ≤ input.val.length
      omega))
  have enough : ¬ 2#usize > remaining := by
    apply not_lt_of_ge
    apply (UScalar.le_equiv ..).mpr
    rw [left,Slice.len_val,startAt]
    change 2 ≤ input.val.length - (pos.val + 1)
    omega
  obtain ⟨b0,load0,at0⟩ := WP.spec_imp_exists (Slice.index_usize_spec input start (by
    change start.val < input.val.length
    omega))
  obtain ⟨_,b1,add1,_,load1,at1⟩ := loadOffset input start 1#usize (by
    change start.val + 1 < input.val.length
    omega)
  obtain ⟨stop,finish,atStop⟩ :=
    WP.spec_imp_exists (Usize.add_spec (x := start) (y := 2#usize) (by scalar_tac))
  have stopAt : stop.val = pos.val + 3 := by
    change stop.val = start.val + 2 at atStop
    omega
  have live : ¬ pos ≥ input.len := not_le_of_gt (by simpa using inside)
  let value := core.convert.num.FromU64U16.from (core.num.U16.from_le_bytes (Array.make 2#usize [b0,b1]))
  refine ⟨value,stop,stopAt,?_,?_⟩
  · have at1' : b1 = input.val[pos.val+2]'(by omega) := by
      have offset : start.val + (1#usize : Std.Usize).val = pos.val + 2 := by
        change start.val + 1 = pos.val + 2
        omega
      simpa only [offset] using at1
    simp only [value,at1',at0,startAt]
  · simp [statement.word,live,read,advance,sub,load0,add1,load1,lift,finish,value]
    split <;> simp_all
    · exact False.elim ((by decide : 251#u8 ≠ 252#u8) (by assumption))
    · exact False.elim ((by decide : 251#u8 ≠ 253#u8) (by assumption))
    · exact False.elim ((by assumption : ¬ (251#u8 : Std.U8).val = 251) rfl)

/-- A complete tag-252 payload advances 5 bytes exactly when its decoded value is canonical. -/
theorem word_payload32_run (input : Slice Std.U8) (pos : Std.Usize)
    (fits : pos.val + 5 ≤ input.val.length)
    (tag252 : input.val[pos.val]'(by omega) = 252#u8) :
    ∃ value stop, stop.val = pos.val + 5 ∧
      value = core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes
        (Array.make 4#usize [input.val[pos.val+1]'(by omega), input.val[pos.val+2]'(by omega),
          input.val[pos.val+3]'(by omega), input.val[pos.val+4]'(by omega)])) ∧
      statement.word input pos = if 65536#u64 ≤ value then ok (some (value,stop)) else ok none := by
  have inside : pos.val < input.val.length := by omega
  obtain ⟨tag,read,atTag⟩ := WP.spec_imp_exists (Slice.index_usize_spec input pos inside)
  rw [tag252] at atTag
  subst tag
  have lenBound := input.length_ineq
  obtain ⟨start,advance,atStart⟩ :=
    WP.spec_imp_exists (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have startAt : start.val = pos.val + 1 := atStart
  obtain ⟨remaining,sub,left,_⟩ :=
    WP.spec_imp_exists (UScalar.sub_spec (x := input.len) (y := start) (by
      rw [Slice.len_val,startAt]
      change pos.val + 1 ≤ input.val.length
      omega))
  have enough : ¬ 4#usize > remaining := by
    apply not_lt_of_ge
    apply (UScalar.le_equiv ..).mpr
    rw [left,Slice.len_val,startAt]
    change 4 ≤ input.val.length - (pos.val + 1)
    omega
  obtain ⟨b0,load0,at0⟩ := WP.spec_imp_exists (Slice.index_usize_spec input start (by
    change start.val < input.val.length
    omega))
  obtain ⟨_,b1,add1,_,load1,at1⟩ := loadOffset input start 1#usize (by
    change start.val + 1 < input.val.length
    omega)
  obtain ⟨_,b2,add2,_,load2,at2⟩ := loadOffset input start 2#usize (by
    change start.val + 2 < input.val.length
    omega)
  obtain ⟨_,b3,add3,_,load3,at3⟩ := loadOffset input start 3#usize (by
    change start.val + 3 < input.val.length
    omega)
  obtain ⟨stop,finish,atStop⟩ :=
    WP.spec_imp_exists (Usize.add_spec (x := start) (y := 4#usize) (by scalar_tac))
  have stopAt : stop.val = pos.val + 5 := by
    change stop.val = start.val + 4 at atStop
    omega
  have live : ¬ pos ≥ input.len := not_le_of_gt (by simpa using inside)
  have shifted : (1#u64 <<< 16#i32) = ok 65536#u64 := rfl
  let value := core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]))
  refine ⟨value,stop,stopAt,?_,?_⟩
  · simp only [value,at0,at1,at2,at3,startAt]
    rfl
  · simp [statement.word,live,read,advance,shifted,sub,load0,add1,load1,add2,load2,add3,load3,
      lift,finish,value]
    split <;> simp_all
    · exact False.elim ((by decide : 252#u8 ≠ 251#u8) (by assumption))
    · exact False.elim ((by decide : 252#u8 ≠ 253#u8) (by assumption))
    · exact False.elim ((by assumption : ¬ (252#u8 : Std.U8).val = 252) rfl)

/-- A complete tag-253 payload advances 9 bytes exactly when its decoded value is canonical. -/
theorem word_payload64_run (input : Slice Std.U8) (pos : Std.Usize)
    (fits : pos.val + 9 ≤ input.val.length)
    (tag253 : input.val[pos.val]'(by omega) = 253#u8) :
    ∃ value stop, stop.val = pos.val + 9 ∧
      value = core.num.U64.from_le_bytes (Array.make 8#usize
        [input.val[pos.val+1]'(by omega), input.val[pos.val+2]'(by omega),
          input.val[pos.val+3]'(by omega), input.val[pos.val+4]'(by omega),
          input.val[pos.val+5]'(by omega), input.val[pos.val+6]'(by omega),
          input.val[pos.val+7]'(by omega), input.val[pos.val+8]'(by omega)]) ∧
      statement.word input pos = if 4294967296#u64 ≤ value then ok (some (value,stop)) else ok none := by
  have inside : pos.val < input.val.length := by omega
  obtain ⟨tag,read,atTag⟩ := WP.spec_imp_exists (Slice.index_usize_spec input pos inside)
  rw [tag253] at atTag
  subst tag
  have lenBound := input.length_ineq
  obtain ⟨start,advance,atStart⟩ :=
    WP.spec_imp_exists (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have startAt : start.val = pos.val + 1 := atStart
  obtain ⟨remaining,sub,left,_⟩ :=
    WP.spec_imp_exists (UScalar.sub_spec (x := input.len) (y := start) (by
      rw [Slice.len_val,startAt]
      change pos.val + 1 ≤ input.val.length
      omega))
  have enough : ¬ 8#usize > remaining := by
    apply not_lt_of_ge
    apply (UScalar.le_equiv ..).mpr
    rw [left,Slice.len_val,startAt]
    change 8 ≤ input.val.length - (pos.val + 1)
    omega
  obtain ⟨b0,load0,at0⟩ := WP.spec_imp_exists (Slice.index_usize_spec input start (by
    change start.val < input.val.length
    omega))
  obtain ⟨_,b1,add1,_,load1,at1⟩ := loadOffset input start 1#usize (by
    change start.val + 1 < input.val.length
    omega)
  obtain ⟨_,b2,add2,_,load2,at2⟩ := loadOffset input start 2#usize (by
    change start.val + 2 < input.val.length
    omega)
  obtain ⟨_,b3,add3,_,load3,at3⟩ := loadOffset input start 3#usize (by
    change start.val + 3 < input.val.length
    omega)
  obtain ⟨_,b4,add4,_,load4,at4⟩ := loadOffset input start 4#usize (by
    change start.val + 4 < input.val.length
    omega)
  obtain ⟨_,b5,add5,_,load5,at5⟩ := loadOffset input start 5#usize (by
    change start.val + 5 < input.val.length
    omega)
  obtain ⟨_,b6,add6,_,load6,at6⟩ := loadOffset input start 6#usize (by
    change start.val + 6 < input.val.length
    omega)
  obtain ⟨_,b7,add7,_,load7,at7⟩ := loadOffset input start 7#usize (by
    change start.val + 7 < input.val.length
    omega)
  obtain ⟨stop,finish,atStop⟩ :=
    WP.spec_imp_exists (Usize.add_spec (x := start) (y := 8#usize) (by scalar_tac))
  have stopAt : stop.val = pos.val + 9 := by
    change stop.val = start.val + 8 at atStop
    omega
  have live : ¬ pos ≥ input.len := not_le_of_gt (by simpa using inside)
  have shifted : (1#u64 <<< 32#i32) = ok 4294967296#u64 := rfl
  let value := core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])
  refine ⟨value,stop,stopAt,?_,?_⟩
  · simp only [value,at0,at1,at2,at3,at4,at5,at6,at7,startAt]
    rfl
  · simp [statement.word,live,read,advance,shifted,sub,load0,add1,load1,add2,load2,add3,load3,
      add4,load4,add5,load5,add6,load6,add7,load7,lift,finish,value]
    split <;> simp_all
    · exact False.elim ((by decide : 253#u8 ≠ 251#u8) (by assumption))
    · exact False.elim ((by decide : 253#u8 ≠ 252#u8) (by assumption))
    · exact False.elim ((by assumption : ¬ (253#u8 : Std.U8).val = 253) rfl)

/-- The length guard rejects incomplete wide integers before reading their payload. -/
theorem word_payload_truncated (input : Slice Std.U8) (pos : Std.Usize)
    (inside : pos.val < input.val.length)
    (short : (input.val[pos.val] = 251#u8 ∧ input.val.length < pos.val + 3) ∨
      (input.val[pos.val] = 252#u8 ∧ input.val.length < pos.val + 5) ∨
      (input.val[pos.val] = 253#u8 ∧ input.val.length < pos.val + 9)) :
    statement.word input pos = ok none := by
  obtain ⟨tag,read,atTag⟩ := WP.spec_imp_exists (Slice.index_usize_spec input pos inside)
  have bound := input.length_ineq
  obtain ⟨start,advance,atStart⟩ :=
    WP.spec_imp_exists (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have startAt : start.val = pos.val + 1 := atStart
  obtain ⟨remaining,sub,left,_⟩ :=
    WP.spec_imp_exists (UScalar.sub_spec (x := input.len) (y := start) (by
      rw [Slice.len_val,startAt]
      change pos.val + 1 ≤ input.val.length
      omega))
  have leftBytes : remaining.val = input.val.length - (pos.val + 1) := by
    simpa only [Slice.len_val,startAt] using left
  have live : ¬ pos ≥ input.len := not_le_of_gt (by simpa using inside)
  have shift16 : (1#u64 <<< 16#i32) = ok 65536#u64 := rfl
  have shift32 : (1#u64 <<< 32#i32) = ok 4294967296#u64 := rfl
  rw [← atTag] at short
  rcases short with ⟨rfl,short⟩ | ⟨rfl,short⟩ | ⟨rfl,short⟩
  · have missing : remaining.val < 2 := by omega
    simp [statement.word,live,read,advance,sub]
    split <;> simp_all
    · exact False.elim ((by decide : 251#u8 ≠ 252#u8)
        ((show 251#u8 = input.val[pos.val] from by assumption).trans atTag.symm))
    · exact False.elim ((by decide : 251#u8 ≠ 253#u8)
        ((show 251#u8 = input.val[pos.val] from by assumption).trans atTag.symm))
  · have missing : remaining.val < 4 := by omega
    simp [statement.word,live,read,advance,sub,shift16]
    split <;> simp_all
    · exact False.elim ((by decide : 252#u8 ≠ 251#u8)
        ((show 252#u8 = input.val[pos.val] from by assumption).trans atTag.symm))
    · exact False.elim ((by decide : 252#u8 ≠ 253#u8)
        ((show 252#u8 = input.val[pos.val] from by assumption).trans atTag.symm))
  · have missing : remaining.val < 8 := by omega
    simp [statement.word,live,read,advance,sub,shift32]
    split <;> simp_all
    · exact False.elim ((by decide : 253#u8 ≠ 251#u8)
        ((show 253#u8 = input.val[pos.val] from by assumption).trans atTag.symm))
    · exact False.elim ((by decide : 253#u8 ≠ 252#u8)
        ((show 253#u8 = input.val[pos.val] from by assumption).trans atTag.symm))

private theorem framed_length (input : Slice Std.U8) (pos : Std.Usize)
    (head tail : InputIndexedOracle.Input) (nonempty : 0 < head.length)
    (frame : (input.val.drop pos.val).map wireByte = head ++ tail) :
    pos.val + head.length ≤ input.val.length := by
  have sizes := congrArg List.length frame
  simp only [List.length_map,List.length_drop,List.length_append] at sizes
  omega

private theorem framed_byte (input : Slice Std.U8) (pos : Std.Usize)
    (head tail : InputIndexedOracle.Input)
    (frame : (input.val.drop pos.val).map wireByte = head ++ tail)
    (j : Nat) (inside : j < head.length) :
    wireByte (input.val[pos.val+j]'(by have := framed_length input pos head tail (by omega) frame; omega)) =
      head[j] := by
  have inSlice := framed_length input pos head tail (by omega) frame
  have bytes := congrArg (fun xs : InputIndexedOracle.Input => xs[j]?) frame
  simp only [List.getElem?_map,List.getElem?_drop,
    List.getElem?_eq_getElem (by omega : pos.val+j < input.val.length),
    Option.map_some,List.getElem?_append_left inside,List.getElem?_eq_getElem inside] at bytes
  exact Option.some.inj bytes

/-- The native scanner accepts a canonical single-byte integer prefix. -/
theorem word_canonical_small (input : Slice Std.U8) (pos : Std.Usize)
    (value : NativeUsizeMessage.Usize) (tail : InputIndexedOracle.Input) (small : value.val < 251)
    (frame : (input.val.drop pos.val).map wireByte = NativeUsizeMessage.encode value ++ tail) :
    ∃ raw stop, statement.word input pos = ok (some (raw,stop)) ∧
      wireWord raw = value ∧ stop.val = pos.val+1 := by
  let byte : InputIndexedOracle.Byte := ⟨value.val,by omega⟩
  have formatted : (input.val.drop pos.val).map wireByte = [byte] ++ tail := by
    simpa only [NativeUsizeMessage.encode,dite_eq_left small] using frame
  have fits : pos.val + 1 ≤ input.val.length :=
    framed_length input pos [byte] tail (by simp) formatted
  have first := framed_byte input pos [byte] tail formatted 0 (by simp)
  have tagVal : (input.val[pos.val]'(by omega)).val = value.val := congrArg Fin.val first
  have inside : pos.val < input.val.length := by omega
  obtain ⟨tag,read,atTag⟩ := WP.spec_imp_exists (Slice.index_usize_spec input pos inside)
  have bound := input.length_ineq
  obtain ⟨stop,advance,offset⟩ :=
    WP.spec_imp_exists (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have numeric : tag.val = value.val := (congrArg UScalar.val atTag).trans tagVal
  have canonical : tag ≤ 250#u8 := (UScalar.le_equiv ..).mpr (by
    change tag.val ≤ 250
    omega)
  refine ⟨_,stop,word_small input pos stop tag (by simpa using inside) read advance canonical,?_,offset⟩
  apply Fin.ext
  exact (core.convert.num.FromU64U8.from_val_eq tag).trans numeric

/-- The native scanner accepts a canonical tag-251 prefix, with an arbitrary suffix. -/
theorem word_canonical16 (input : Slice Std.U8) (pos : Std.Usize)
    (value : NativeUsizeMessage.Usize) (tail : InputIndexedOracle.Input)
    (lower : 251 ≤ value.val) (upper : value.val < 2^16)
    (frame : (input.val.drop pos.val).map wireByte = NativeUsizeMessage.encode value ++ tail) :
    ∃ raw stop, statement.word input pos = ok (some (raw,stop)) ∧
      wireWord raw = value ∧ stop.val = pos.val+3 := by
  let payload := TranscriptFrame.littleEndian 2 value.val
  have width : payload.length = 2 := TranscriptFrame.littleEndian_length _ _
  have formatted : (input.val.drop pos.val).map wireByte = (251 :: payload) ++ tail := by
    simpa only [NativeUsizeMessage.encode,dite_eq_right (not_lt_of_ge lower),ite_eq_left upper] using frame
  have fits : pos.val + 3 ≤ input.val.length := by
    simpa only [List.length_cons,width] using
      framed_length input pos (251 :: payload) tail (by simp) formatted
  have tagByte := framed_byte input pos (251 :: payload) tail formatted 0 (by simp)
  have tag : input.val[pos.val]'(by omega) = 251#u8 :=
    UScalar.eq_of_val_eq (congrArg Fin.val tagByte)
  obtain ⟨raw,stop,offset,assembled,run⟩ := word_payload16_run input pos fits tag
  have first := framed_byte input pos (251 :: payload) tail formatted 1 (by simp [width])
  have second := framed_byte input pos (251 :: payload) tail formatted 2 (by simp [width])
  let bytes := [input.val[pos.val+1]'(by omega),input.val[pos.val+2]'(by omega)]
  have mapped : bytes.map wireByte = payload := by
    apply List.ext_getElem
    · simp [bytes,width]
    · intro j hj hPayload
      have range : j < 2 := by simpa [bytes] using hj
      interval_cases j
      · exact first
      · exact second
  have assembledValue : raw.val = value.val := by
    rw [assembled,core.convert.num.FromU64U16.from_val_eq]
    change (BitVec.fromLEBytes (bytes.map fun b => b.bv)).toNat = value.val
    rw [fromLEBytes_wire,mapped]
    exact TranscriptFrame.fromLittleEndian_littleEndian 2 value.val upper
  have canonical : 251#u64 ≤ raw := (UScalar.le_equiv ..).mpr (by
    change 251 ≤ raw.val
    rwa [assembledValue])
  exact ⟨raw,stop,by rw [run,ite_eq_left canonical],Fin.ext assembledValue,offset⟩

/-- The native scanner accepts a canonical tag-252 prefix, with an arbitrary suffix. -/
theorem word_canonical32 (input : Slice Std.U8) (pos : Std.Usize)
    (value : NativeUsizeMessage.Usize) (tail : InputIndexedOracle.Input)
    (lower : 2^16 ≤ value.val) (upper : value.val < 2^32)
    (frame : (input.val.drop pos.val).map wireByte = NativeUsizeMessage.encode value ++ tail) :
    ∃ raw stop, statement.word input pos = ok (some (raw,stop)) ∧
      wireWord raw = value ∧ stop.val = pos.val+5 := by
  let payload := TranscriptFrame.littleEndian 4 value.val
  have width : payload.length = 4 := TranscriptFrame.littleEndian_length _ _
  have formatted : (input.val.drop pos.val).map wireByte = (252 :: payload) ++ tail := by
    simpa only [NativeUsizeMessage.encode,dite_eq_right (by omega : ¬ value.val < 251),
      ite_eq_right (not_lt_of_ge lower),ite_eq_left upper] using frame
  have fits : pos.val + 5 ≤ input.val.length := by
    simpa only [List.length_cons,width] using
      framed_length input pos (252 :: payload) tail (by simp) formatted
  have tagByte := framed_byte input pos (252 :: payload) tail formatted 0 (by simp)
  have tag : input.val[pos.val]'(by omega) = 252#u8 :=
    UScalar.eq_of_val_eq (congrArg Fin.val tagByte)
  obtain ⟨raw,stop,offset,assembled,run⟩ := word_payload32_run input pos fits tag
  have byte1 := framed_byte input pos (252 :: payload) tail formatted 1 (by simp [width])
  have byte2 := framed_byte input pos (252 :: payload) tail formatted 2 (by simp [width])
  have byte3 := framed_byte input pos (252 :: payload) tail formatted 3 (by simp [width])
  have byte4 := framed_byte input pos (252 :: payload) tail formatted 4 (by simp [width])
  let bytes := [input.val[pos.val+1]'(by omega), input.val[pos.val+2]'(by omega),
    input.val[pos.val+3]'(by omega), input.val[pos.val+4]'(by omega)]
  have mapped : bytes.map wireByte = payload := by
    apply List.ext_getElem
    · simp [bytes,width]
    · intro j hj hPayload
      have range : j < 4 := by simpa [bytes] using hj
      interval_cases j
      · exact byte1
      · exact byte2
      · exact byte3
      · exact byte4
  have assembledValue : raw.val = value.val := by
    rw [assembled,core.convert.num.FromU64U32.from_val_eq]
    change (BitVec.fromLEBytes (bytes.map fun b => b.bv)).toNat = value.val
    rw [fromLEBytes_wire,mapped]
    exact TranscriptFrame.fromLittleEndian_littleEndian 4 value.val upper
  have canonical : 65536#u64 ≤ raw := (UScalar.le_equiv ..).mpr (by
    change 65536 ≤ raw.val
    rw [assembledValue]
    exact lower)
  exact ⟨raw,stop,by rw [run,ite_eq_left canonical],Fin.ext assembledValue,offset⟩

/-- The native scanner accepts a canonical tag-253 prefix, with an arbitrary suffix. -/
theorem word_canonical64 (input : Slice Std.U8) (pos : Std.Usize)
    (value : NativeUsizeMessage.Usize) (tail : InputIndexedOracle.Input)
    (lower : 2^32 ≤ value.val)
    (frame : (input.val.drop pos.val).map wireByte = NativeUsizeMessage.encode value ++ tail) :
    ∃ raw stop, statement.word input pos = ok (some (raw,stop)) ∧
      wireWord raw = value ∧ stop.val = pos.val+9 := by
  let payload := TranscriptFrame.littleEndian 8 value.val
  have width : payload.length = 8 := TranscriptFrame.littleEndian_length _ _
  have formatted : (input.val.drop pos.val).map wireByte = (253 :: payload) ++ tail := by
    simpa only [NativeUsizeMessage.encode,dite_eq_right (by omega : ¬ value.val < 251),
      ite_eq_right (by omega : ¬ value.val < 2^16),ite_eq_right (not_lt_of_ge lower)] using frame
  have fits : pos.val + 9 ≤ input.val.length := by
    simpa only [List.length_cons,width] using
      framed_length input pos (253 :: payload) tail (by simp) formatted
  have tagByte := framed_byte input pos (253 :: payload) tail formatted 0 (by simp)
  have tag : input.val[pos.val]'(by omega) = 253#u8 :=
    UScalar.eq_of_val_eq (congrArg Fin.val tagByte)
  obtain ⟨raw,stop,offset,assembled,run⟩ := word_payload64_run input pos fits tag
  have byte1 := framed_byte input pos (253 :: payload) tail formatted 1 (by simp [width])
  have byte2 := framed_byte input pos (253 :: payload) tail formatted 2 (by simp [width])
  have byte3 := framed_byte input pos (253 :: payload) tail formatted 3 (by simp [width])
  have byte4 := framed_byte input pos (253 :: payload) tail formatted 4 (by simp [width])
  have byte5 := framed_byte input pos (253 :: payload) tail formatted 5 (by simp [width])
  have byte6 := framed_byte input pos (253 :: payload) tail formatted 6 (by simp [width])
  have byte7 := framed_byte input pos (253 :: payload) tail formatted 7 (by simp [width])
  have byte8 := framed_byte input pos (253 :: payload) tail formatted 8 (by simp [width])
  let bytes := [input.val[pos.val+1]'(by omega), input.val[pos.val+2]'(by omega),
    input.val[pos.val+3]'(by omega), input.val[pos.val+4]'(by omega),
    input.val[pos.val+5]'(by omega), input.val[pos.val+6]'(by omega),
    input.val[pos.val+7]'(by omega), input.val[pos.val+8]'(by omega)]
  have mapped : bytes.map wireByte = payload := by
    apply List.ext_getElem
    · simp [bytes,width]
    · intro j hj hPayload
      have range : j < 8 := by simpa [bytes] using hj
      interval_cases j
      · exact byte1
      · exact byte2
      · exact byte3
      · exact byte4
      · exact byte5
      · exact byte6
      · exact byte7
      · exact byte8
  have assembledValue : raw.val = value.val := by
    rw [assembled]
    change (BitVec.fromLEBytes (bytes.map fun b => b.bv)).toNat = value.val
    rw [fromLEBytes_wire,mapped]
    exact TranscriptFrame.fromLittleEndian_littleEndian 8 value.val value.isLt
  have canonical : 4294967296#u64 ≤ raw := (UScalar.le_equiv ..).mpr (by
    change 4294967296 ≤ raw.val
    rw [assembledValue]
    exact lower)
  exact ⟨raw,stop,by rw [run,ite_eq_left canonical],Fin.ext assembledValue,offset⟩

/-- Every canonical model integer prefix is accepted by the extracted scanner
with the same numeric value and exactly its encoded byte length. -/
theorem word_canonical (input : Slice Std.U8) (pos : Std.Usize)
    (value : NativeUsizeMessage.Usize) (tail : InputIndexedOracle.Input)
    (frame : (input.val.drop pos.val).map wireByte = NativeUsizeMessage.encode value ++ tail) :
    ∃ raw stop, statement.word input pos = ok (some (raw,stop)) ∧ wireWord raw = value ∧
      stop.val = pos.val + (NativeUsizeMessage.encode value).length := by
  by_cases small : value.val < 251
  · simpa only [NativeUsizeMessage.encode,dite_eq_left small,List.length_cons,List.length_nil] using
      word_canonical_small input pos value tail small frame
  · by_cases fits16 : value.val < 2^16
    · simpa only [NativeUsizeMessage.encode,dite_eq_right small,ite_eq_left fits16,
        List.length_cons,TranscriptFrame.littleEndian_length] using
        word_canonical16 input pos value tail (by omega) fits16 frame
    · by_cases fits32 : value.val < 2^32
      · simpa only [NativeUsizeMessage.encode,dite_eq_right small,ite_eq_right fits16,ite_eq_left fits32,
          List.length_cons,TranscriptFrame.littleEndian_length] using
          word_canonical32 input pos value tail (by omega) fits32 frame
      · simpa only [NativeUsizeMessage.encode,dite_eq_right small,ite_eq_right fits16,ite_eq_right fits32,
          List.length_cons,TranscriptFrame.littleEndian_length] using
          word_canonical64 input pos value tail (by omega) frame

/-- The extracted scanner rejects or returns an in-bounds end cursor. -/
theorem word_total_bounded (input : Slice Std.U8) (pos : Std.Usize) :
    statement.word input pos = ok none ∨
      ∃ value stop, statement.word input pos = ok (some (value,stop)) ∧ stop.val ≤ input.val.length := by
  by_cases inside : pos.val < input.val.length
  · let tag := input.val[pos.val]
    have tagBound : tag.val < 256 := tag.bv.isLt
    by_cases small : tag.val < 251
    · obtain ⟨value,stop,run,_,offset⟩ := word_small_prefix input pos inside small
      exact Or.inr ⟨value,stop,run,by omega⟩
    · have cases : tag = 251#u8 ∨ tag = 252#u8 ∨ tag = 253#u8 ∨
          tag = 254#u8 ∨ tag = 255#u8 := by
        have vals : tag.val = 251 ∨ tag.val = 252 ∨ tag.val = 253 ∨
            tag.val = 254 ∨ tag.val = 255 := by omega
        rcases vals with h | h | h | h | h
        · exact Or.inl (UScalar.eq_of_val_eq h)
        · exact Or.inr (Or.inl (UScalar.eq_of_val_eq h))
        · exact Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (UScalar.eq_of_val_eq h))))
      rcases cases with t | t | t | t | t
      · by_cases fits : pos.val + 3 ≤ input.val.length
        · obtain ⟨value,stop,offset,_,run⟩ := word_payload16_run input pos fits t
          rw [run]
          split
          · exact Or.inr ⟨value,stop,rfl,by omega⟩
          · exact Or.inl rfl
        · exact Or.inl (word_payload_truncated input pos inside (Or.inl ⟨t,by omega⟩))
      · by_cases fits : pos.val + 5 ≤ input.val.length
        · obtain ⟨value,stop,offset,_,run⟩ := word_payload32_run input pos fits t
          rw [run]
          split
          · exact Or.inr ⟨value,stop,rfl,by omega⟩
          · exact Or.inl rfl
        · exact Or.inl (word_payload_truncated input pos inside (Or.inr (Or.inl ⟨t,by omega⟩)))
      · by_cases fits : pos.val + 9 ≤ input.val.length
        · obtain ⟨value,stop,offset,_,run⟩ := word_payload64_run input pos fits t
          rw [run]
          split
          · exact Or.inr ⟨value,stop,rfl,by omega⟩
          · exact Or.inl rfl
        · exact Or.inl (word_payload_truncated input pos inside (Or.inr (Or.inr ⟨t,by omega⟩)))
      · exact Or.inl (word_reserved_tag input pos inside (Or.inl t))
      · exact Or.inl (word_reserved_tag input pos inside (Or.inr t))
  · exact Or.inl (word_at_end input pos ((UScalar.le_equiv ..).mpr (by
      change input.val.length ≤ pos.val
      omega)))

/-- The extracted scanner returns a decision at every cursor. -/
theorem word_total (input : Slice Std.U8) (pos : Std.Usize) :
    ∃ result, statement.word input pos = ok result := by
  rcases word_total_bounded input pos with h | ⟨value,stop,h,_⟩
  · exact ⟨none,h⟩
  · exact ⟨some (value,stop),h⟩

private theorem prefix16 {input : Slice Std.U8} {pos start stop : Std.Usize} {value : Std.U64}
    (live : ¬ pos ≥ input.len) (read : input.index_usize pos = ok 251#u8)
    (advance : pos + 1#usize = ok start)
    (run : statement.word input pos = ok (some (value,stop))) :
    (input.val.drop pos.val).map wireByte = NativeUsizeMessage.encode (wireWord value) ++
      (input.val.drop stop.val).map wireByte := by
  simp [statement.word, live, read, advance] at run
  obtain ⟨remaining, _, run⟩ := successfulBind run
  split at run <;> try cases Result.ok.inj run
  obtain ⟨b0, load0, run⟩ := successfulBind run
  obtain ⟨p1, add1, run⟩ := successfulBind run
  obtain ⟨b1, load1, run⟩ := successfulBind run
  simp only [lift, bind_tc_ok] at run
  split at run <;> try cases Result.ok.inj run
  rename_i canonical
  obtain ⟨last, finish, run⟩ := successfulBind run
  have pair := Option.some.inj (Result.ok.inj run)
  have v := congrArg Prod.fst pair
  have cursor := congrArg Prod.snd pair
  dsimp only at v cursor
  rw [← v, ← cursor]
  rw [payload16_encoding _ (by simpa only [core.convert.num.FromU64U16.from_val_eq] using canonical)]
  have startAt : start.val = pos.val + 1 := cursorOffset advance
  have offset1 : p1.val = start.val + 1 := cursorOffset add1
  have byte1 := index_prefix load1
  rw [offset1] at byte1
  have endAt : last.val = start.val + 2 := cursorOffset finish
  rw [endAt, index_prefix read, ← startAt, index_prefix load0, byte1]
  rfl

private theorem prefix32 {input : Slice Std.U8} {pos start stop : Std.Usize} {value : Std.U64}
    (live : ¬ pos ≥ input.len) (read : input.index_usize pos = ok 252#u8)
    (advance : pos + 1#usize = ok start)
    (run : statement.word input pos = ok (some (value,stop))) :
    (input.val.drop pos.val).map wireByte = NativeUsizeMessage.encode (wireWord value) ++
      (input.val.drop stop.val).map wireByte := by
  simp [statement.word, live, read, advance] at run
  obtain ⟨minimum, shifted, run⟩ := successfulBind run
  have fixed : minimum = 65536#u64 := Result.ok.inj (shifted.symm.trans (by rfl))
  subst minimum
  obtain ⟨remaining, _, run⟩ := successfulBind run
  split at run <;> try cases Result.ok.inj run
  obtain ⟨b0, load0, run⟩ := successfulBind run
  obtain ⟨p1, add1, run⟩ := successfulBind run
  obtain ⟨b1, load1, run⟩ := successfulBind run
  simp only [load1, bind_tc_ok] at run
  obtain ⟨p2, add2, run⟩ := successfulBind run
  obtain ⟨b2, load2, run⟩ := successfulBind run
  obtain ⟨p3, add3, run⟩ := successfulBind run
  obtain ⟨b3, load3, run⟩ := successfulBind run
  simp only [lift, bind_tc_ok] at run
  split at run <;> try cases Result.ok.inj run
  rename_i canonical
  obtain ⟨last, finish, run⟩ := successfulBind run
  have pair := Option.some.inj (Result.ok.inj run)
  have v := congrArg Prod.fst pair
  have cursor := congrArg Prod.snd pair
  dsimp only at v cursor
  rw [← v, ← cursor]
  rw [payload32_encoding _ (by have h := (UScalar.le_equiv ..).mp canonical; rw [core.convert.num.FromU64U32.from_val_eq] at h; exact h)]
  have startAt : start.val = pos.val + 1 := cursorOffset advance
  have offset1 : p1.val = start.val + 1 := cursorOffset add1
  have byte1 := index_prefix load1
  rw [offset1] at byte1
  have offset2 : p2.val = start.val + 2 := cursorOffset add2
  have byte2 := index_prefix load2
  rw [offset2] at byte2
  have offset3 : p3.val = start.val + 3 := cursorOffset add3
  have byte3 := index_prefix load3
  rw [offset3] at byte3
  have endAt : last.val = start.val + 4 := cursorOffset finish
  rw [endAt, index_prefix read, ← startAt, index_prefix load0, byte1, byte2, byte3]
  rfl

private theorem prefix64 {input : Slice Std.U8} {pos start stop : Std.Usize} {value : Std.U64}
    (live : ¬ pos ≥ input.len) (read : input.index_usize pos = ok 253#u8)
    (advance : pos + 1#usize = ok start)
    (run : statement.word input pos = ok (some (value,stop))) :
    (input.val.drop pos.val).map wireByte = NativeUsizeMessage.encode (wireWord value) ++
      (input.val.drop stop.val).map wireByte := by
  simp [statement.word, live, read, advance] at run
  obtain ⟨minimum, shifted, run⟩ := successfulBind run
  have fixed : minimum = 4294967296#u64 := Result.ok.inj (shifted.symm.trans (by rfl))
  subst minimum
  obtain ⟨remaining, _, run⟩ := successfulBind run
  split at run <;> try cases Result.ok.inj run
  obtain ⟨b0, load0, run⟩ := successfulBind run
  obtain ⟨p1, add1, run⟩ := successfulBind run
  obtain ⟨b1, load1, run⟩ := successfulBind run
  simp only [load1, bind_tc_ok] at run
  obtain ⟨p2, add2, run⟩ := successfulBind run
  obtain ⟨b2, load2, run⟩ := successfulBind run
  obtain ⟨p3, add3, run⟩ := successfulBind run
  obtain ⟨b3, load3, run⟩ := successfulBind run
  obtain ⟨p4, add4, run⟩ := successfulBind run
  obtain ⟨b4, load4, run⟩ := successfulBind run
  obtain ⟨p5, add5, run⟩ := successfulBind run
  obtain ⟨b5, load5, run⟩ := successfulBind run
  obtain ⟨p6, add6, run⟩ := successfulBind run
  obtain ⟨b6, load6, run⟩ := successfulBind run
  obtain ⟨p7, add7, run⟩ := successfulBind run
  obtain ⟨b7, load7, run⟩ := successfulBind run
  simp only [lift, bind_tc_ok] at run
  split at run <;> try cases Result.ok.inj run
  rename_i canonical
  obtain ⟨last, finish, run⟩ := successfulBind run
  have pair := Option.some.inj (Result.ok.inj run)
  have v := congrArg Prod.fst pair
  have cursor := congrArg Prod.snd pair
  dsimp only at v cursor
  rw [← v, ← cursor]
  rw [payload64_encoding _ (by exact (UScalar.le_equiv ..).mp canonical)]
  have startAt : start.val = pos.val + 1 := cursorOffset advance
  have offset1 : p1.val = start.val + 1 := cursorOffset add1
  have byte1 := index_prefix load1
  rw [offset1] at byte1
  have offset2 : p2.val = start.val + 2 := cursorOffset add2
  have byte2 := index_prefix load2
  rw [offset2] at byte2
  have offset3 : p3.val = start.val + 3 := cursorOffset add3
  have byte3 := index_prefix load3
  rw [offset3] at byte3
  have offset4 : p4.val = start.val + 4 := cursorOffset add4
  have byte4 := index_prefix load4
  rw [offset4] at byte4
  have offset5 : p5.val = start.val + 5 := cursorOffset add5
  have byte5 := index_prefix load5
  rw [offset5] at byte5
  have offset6 : p6.val = start.val + 6 := cursorOffset add6
  have byte6 := index_prefix load6
  rw [offset6] at byte6
  have offset7 : p7.val = start.val + 7 := cursorOffset add7
  have byte7 := index_prefix load7
  rw [offset7] at byte7
  have endAt : last.val = start.val + 8 := cursorOffset finish
  rw [endAt, index_prefix read, ← startAt, index_prefix load0, byte1, byte2, byte3, byte4, byte5, byte6, byte7]
  rfl

/-- Every successful read consumes the unique canonical encoding of its result. -/
theorem word_prefixes (input : Slice Std.U8) : WordPrefixes input := by
  intro pos value stop run
  by_cases inside : pos.val < input.val.length
  · by_cases small : (input.val[pos.val]).val < 251
    · obtain ⟨v,s,exec,bytes,_⟩ := word_small_prefix input pos inside small
      cases exec.symm.trans run
      exact bytes
    obtain ⟨tag,read,atPos⟩ := WP.spec_imp_exists (Slice.index_usize_spec input pos inside)
    have fits := input.length_ineq
    obtain ⟨start,advance,_⟩ := WP.spec_imp_exists (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
    have live : ¬ pos ≥ input.len := not_le_of_gt (by simpa using inside)
    rw [← atPos] at small
    have bound : tag.val < 256 := tag.bv.isLt
    have tags : tag.val = 251 ∨ tag.val = 252 ∨ tag.val = 253 ∨ tag.val = 254 ∨ tag.val = 255 := by omega
    rcases tags with h | h | h | h | h
    · exact prefix16 live (read.trans (congrArg ok (UScalar.eq_imp _ _ h))) advance run
    · exact prefix32 live (read.trans (congrArg ok (UScalar.eq_imp _ _ h))) advance run
    · exact prefix64 live (read.trans (congrArg ok (UScalar.eq_imp _ _ h))) advance run
    · have reserved := word_reserved_tag input pos inside (Or.inl (atPos.symm.trans (UScalar.eq_imp _ _ h)))
      rw [reserved] at run
      cases Result.ok.inj run
    · have reserved := word_reserved_tag input pos inside (Or.inr (atPos.symm.trans (UScalar.eq_imp _ _ h)))
      rw [reserved] at run
      cases Result.ok.inj run
  · have past : pos ≥ input.len := by simpa using Nat.le_of_not_gt inside
    rw [word_at_end input pos past] at run
    cases Result.ok.inj run

/-- A sequence of model integers can be read consecutively by the extracted
scanner, with the exact model suffix left unread. -/
theorem canonical_words_read (input : Slice Std.U8) (pos : Std.Usize)
    (values : List NativeUsizeMessage.Usize) (tail : InputIndexedOracle.Input)
    (frame : (input.val.drop pos.val).map wireByte =
      values.flatMap NativeUsizeMessage.encode ++ tail) :
    ∃ raw stop, Reads input pos raw stop ∧ raw.map wireWord = values ∧
      (input.val.drop stop.val).map wireByte = tail := by
  induction values generalizing pos with
  | nil => exact ⟨[],pos,.nil _,rfl,by simpa using frame⟩
  | cons value values ih =>
    simp only [List.flatMap_cons,List.append_assoc] at frame
    obtain ⟨word,next,one,meaning,_⟩ := word_canonical input pos value _ frame
    have native := word_prefixes input pos word next one
    rw [meaning] at native
    have remaining := List.append_cancel_left (native.symm.trans frame)
    obtain ⟨raw,stop,reads,words,suffix⟩ := ih next remaining
    exact ⟨word :: raw,stop,.cons one reads,by simp only [List.map_cons,meaning,words],suffix⟩

theorem calibrated_statement_decode (input : Slice Std.U8)
    (parsed : Array (Array Std.U64 728#usize × Std.U64) 3#usize)
    (run : statement.statement input = ok (some parsed)) :
    ∃ l r o, parsed = Array.make 3#usize [l,r,o] ∧
      NativeExactCodec.read NativeGoldPbsSetupWire.statementCodec (input.val.map wireByte) =
        some (statementOf l r o) :=
  statement_decode_of_word_prefixes input parsed (word_prefixes input) run
/-- The joined request's native statement cursor leaves precisely the
suffix read by the modeled proof decoder. -/
theorem calibrated_statement_prefix_decode (input : Slice Std.U8)
    (parsed : Array (Array Std.U64 728#usize × Std.U64) 3#usize) (stop : Std.Usize)
    (run : statement.statement_prefix input = ok (some (parsed,stop))) :
    ∃ l r o, parsed = Array.make 3#usize [l,r,o] ∧
      NativeGoldPbsSetupWire.statementCodec.read (input.val.map wireByte) =
        some (statementOf l r o,(input.val.drop stop.val).map wireByte) := by
  obtain ⟨l,p,r,q,o,left,right,output,fields⟩ := (statement_prefix_iff input parsed stop).mp run
  have a := ciphertext_reads input _ _ l.1 l.2 left
  have b := ciphertext_reads input _ _ r.1 r.2 right
  have c := ciphertext_reads input _ _ o.1 o.2 output
  have bytes := reads_bytes (word_prefixes input) (a.append (b.append c))
  have frame : input.val.map wireByte = NativeGoldPbsSetupWire.statementCodec.encode (statementOf l r o) ++
      (input.val.drop stop.val).map wireByte := by
    have encLeft := encodeCiphertext l
    have encRight := encodeCiphertext r
    have encOut := encodeCiphertext o
    simp only [ciphertextWords,List.flatMap_append] at encLeft encRight encOut
    simp only [List.flatMap_append] at bytes
    rw [encLeft,encRight,encOut] at bytes
    have zero : (0#usize : Std.Usize).val = 0 := rfl
    simpa only [zero,List.drop_zero,NativeGoldPbsSetupWire.statement_encode,statementOf,List.append_assoc,
      NativePrefixCodec.usize] using bytes
  refine ⟨l,r,o,fields,?_⟩
  rw [frame,NativePrefixCodec.Codec.read_encode]

/-- The extracted mask loop consumes at most the remaining mask slots.
Rejected words exit the loop through its failure flag. -/
theorem ciphertext_loop_total (input : Slice Std.U8) (pos : Std.Usize)
    (mask : Array Std.U64 728#usize) (i : Std.Usize) :
    ∃ result, statement.ciphertext_loop input pos mask i false = ok result := by
  rw [loop_step]
  by_cases inside : i < statement.MASK_WORDS
  · have bound : i.val < 728 := by simpa [statement.MASK_WORDS] using inside
    obtain ⟨result,wordRun⟩ := word_total input pos
    cases result with
    | none =>
      exact ⟨(pos,mask,true),by simp [statement.ciphertext_loop.body,inside,wordRun,failed_loop]⟩
    | some pair =>
      obtain ⟨value,next⟩ := pair
      have len : mask.val.length = 728 := mask.property
      obtain ⟨updated,setOk,_⟩ := WP.spec_imp_exists
        (Array.update_spec mask i value (by simpa only [Array.length] using bound.trans_le len.ge))
      obtain ⟨nextIndex,add,advance⟩ :=
        WP.spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp only [statement.ciphertext_loop.body,inside,↓reduceIte,Bool.false_eq_true,wordRun,
        bind_tc_ok,setOk,add]
      exact ciphertext_loop_total input next updated nextIndex
  · exact ⟨(pos,mask,false),by simp [statement.ciphertext_loop.body,inside]⟩
termination_by 728 - i.val
decreasing_by change nextIndex.val = i.val + 1 at advance; omega

/-- Ciphertext parsing returns either a rejection or a ciphertext ending within the slice. -/
theorem ciphertext_total_bounded (input : Slice Std.U8) (pos : Std.Usize) :
    statement.ciphertext input pos = ok none ∨
      ∃ fields stop, statement.ciphertext input pos = ok (some (fields,stop)) ∧
        stop.val ≤ input.val.length := by
  rcases word_total_bounded input pos with first | ⟨count,start,first,bound⟩
  · exact Or.inl (by simp [statement.ciphertext,first])
  · have cast : UScalar.cast .U64 statement.MASK_WORDS = 728#u64 := by
      apply UScalar.eq_imp
      simp [statement.MASK_WORDS,UScalar.cast_val_eq]
    by_cases wrong : count.val ≠ 728
    · exact Or.inl (by simp [statement.ciphertext,first,lift,cast,wrong])
    · have correct : count.val = 728 := by omega
      obtain ⟨remaining,sub,_,_⟩ :=
        WP.spec_imp_exists (UScalar.sub_spec (x := input.len) (y := start) (by
          simpa only [Slice.len_val] using bound))
      by_cases short : remaining.val ≤ statement.MASK_WORDS.val
      · exact Or.inl (by simp [statement.ciphertext,first,lift,cast,correct,sub,short])
      · obtain ⟨⟨bodyPos,mask,failed⟩,loopRun⟩ :=
          ciphertext_loop_total input start (Array.repeat 728#usize 0#u64) 0#usize
        cases failed with
        | true =>
          exact Or.inl (by simp [statement.ciphertext,first,lift,cast,correct,sub,loopRun])
        | false =>
          rcases word_total_bounded input bodyPos with last | ⟨body,stop,last,fits⟩
          · exact Or.inl (by simp [statement.ciphertext,first,lift,cast,correct,sub,loopRun,last])
          · exact Or.inr ⟨(mask,body),stop,by
              simp [statement.ciphertext,first,lift,cast,correct,sub,short,loopRun,last],fits⟩

private theorem encoded_words_length (words : List Std.U64) :
    words.length ≤ (words.flatMap (fun word => NativeUsizeMessage.encode (wireWord word))).length := by
  induction words with
  | nil => simp
  | cons word words ih =>
    have positive : 0 < (NativeUsizeMessage.encode (wireWord word)).length := by
      unfold NativeUsizeMessage.encode
      split
      · simp
      · split
        · simp
        · split <;> simp
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

/-- A canonical count, mask and body drive the extracted ciphertext parser to success. -/
theorem ciphertext_of_reads (input : Slice Std.U8) (pos stop : Std.Usize)
    (mask : Array Std.U64 728#usize) (body : Std.U64)
    (reads : Reads input pos (ciphertextWords (mask,body)) stop) :
    statement.ciphertext input pos = ok (some ((mask,body),stop)) := by
  unfold ciphertextWords at reads
  cases reads with
  | @cons _ _ start _ _ first words =>
    obtain ⟨bodyPos,maskReads,bodyReads⟩ := Reads.split _ _ words
    have bytes := reads_bytes (word_prefixes input) words
    have size := congrArg List.length bytes
    simp only [List.length_map,List.length_drop,List.length_append] at size
    change input.val.length - start.val =
      ((mask.val ++ [body]).flatMap fun word => NativeUsizeMessage.encode (wireWord word)).length +
        (input.val.length - stop.val) at size
    have maskLen : mask.val.length = 728 := mask.property
    have minimum := encoded_words_length (mask.val ++ [body])
    simp only [List.length_append,maskLen,List.length_cons,List.length_nil] at minimum
    have available : 729 ≤ input.val.length - start.val := by
      rw [size]
      exact minimum.trans (Nat.le_add_right ..)
    obtain ⟨remaining,sub,atRemaining,_⟩ :=
      WP.spec_imp_exists (UScalar.sub_spec (x := input.len) (y := start) (by
        rw [Slice.len_val]
        change start.val ≤ input.val.length
        omega))
    have longNat : ¬ input.val.length - start.val ≤ 728 := by omega
    have long : ¬ remaining.val ≤ statement.MASK_WORDS.val := by
      simpa [atRemaining,statement.MASK_WORDS] using longNat
    obtain ⟨out,loopRun,outWords⟩ :=
      loop_of_reads maskReads (Array.repeat 728#usize 0#u64) 0#usize (by simp [maskLen])
    have same : out = mask := Subtype.ext (by simpa using outWords)
    subst out
    have cast : UScalar.cast .U64 statement.MASK_WORDS = 728#u64 := by
      apply UScalar.eq_imp
      simp [statement.MASK_WORDS,UScalar.cast_val_eq]
    cases bodyReads with
    | cons last empty =>
      cases empty
      simp [statement.ciphertext,first,lift,cast,sub,long,loopRun,last]

/-- A canonically encoded ciphertext is read in full, leaving its suffix untouched. -/
theorem canonical_ciphertext_read (input : Slice Std.U8) (pos : Std.Usize)
    (ciphertext : Array Std.U64 728#usize × Std.U64) (tail : InputIndexedOracle.Input)
    (frame : (input.val.drop pos.val).map wireByte =
      (NativeGoldPbsSetupWire.wordsCodec.encode (wireMask ciphertext.1) ++
        NativeUsizeMessage.encode (wireWord ciphertext.2)) ++ tail) :
    ∃ stop, statement.ciphertext input pos = ok (some (ciphertext,stop)) ∧
      (input.val.drop stop.val).map wireByte = tail := by
  rw [← encodeCiphertext] at frame
  have framed : (input.val.drop pos.val).map wireByte =
      ((ciphertextWords ciphertext).map wireWord).flatMap NativeUsizeMessage.encode ++ tail := by
    simpa only [List.flatMap_map,Function.comp_def] using frame
  obtain ⟨raw,stop,reads,values,suffix⟩ := canonical_words_read input pos _ tail framed
  have injective : Function.Injective wireWord := fun _ _ h => UScalar.eq_of_val_eq (congrArg Fin.val h)
  have same : raw = ciphertextWords ciphertext := (List.map_injective_iff.mpr injective) values
  subst raw
  exact ⟨stop,ciphertext_of_reads input pos stop ciphertext.1 ciphertext.2 reads,suffix⟩

/-- Every canonical calibrated statement prefix drives the extracted parser
through all three ciphertexts, leaving the original proof suffix unread. -/
theorem canonical_statement_prefix_read (input : Slice Std.U8)
    (left right output : Array Std.U64 728#usize × Std.U64) (tail : InputIndexedOracle.Input)
    (frame : input.val.map wireByte =
      NativeGoldPbsSetupWire.statementCodec.encode (statementOf left right output) ++ tail) :
    ∃ stop, statement.statement_prefix input = ok (some (Array.make 3#usize [left,right,output],stop)) ∧
      (input.val.drop stop.val).map wireByte = tail := by
  have start : (input.val.drop (0#usize : Std.Usize).val).map wireByte =
      (NativeGoldPbsSetupWire.wordsCodec.encode (wireMask left.1) ++
        NativeUsizeMessage.encode (wireWord left.2)) ++
      ((NativeGoldPbsSetupWire.wordsCodec.encode (wireMask right.1) ++
        NativeUsizeMessage.encode (wireWord right.2)) ++
      ((NativeGoldPbsSetupWire.wordsCodec.encode (wireMask output.1) ++
        NativeUsizeMessage.encode (wireWord output.2)) ++ tail)) := by
    have zero : (0#usize : Std.Usize).val = 0 := rfl
    simpa only [zero,List.drop_zero,NativeGoldPbsSetupWire.statement_encode,statementOf,
      NativePrefixCodec.usize,List.append_assoc] using frame
  obtain ⟨p,first,remaining⟩ := canonical_ciphertext_read input 0#usize left _ start
  obtain ⟨q,second,remaining⟩ := canonical_ciphertext_read input p right _ remaining
  obtain ⟨stop,third,suffix⟩ := canonical_ciphertext_read input q output tail remaining
  exact ⟨stop,(statement_prefix_iff input _ stop).mpr
    ⟨left,p,right,q,output,first,second,third,rfl⟩,suffix⟩

/-- The statement prefix rejects or produces its three ciphertexts with an in-bounds boundary. -/
theorem statement_prefix_total_bounded (input : Slice Std.U8) :
    statement.statement_prefix input = ok none ∨
      ∃ fields stop, statement.statement_prefix input = ok (some (fields,stop)) ∧
        stop.val ≤ input.val.length := by
  rcases ciphertext_total_bounded input 0#usize with first | ⟨left,p,first,_⟩
  · exact Or.inl (by simp [statement.statement_prefix,first])
  · rcases ciphertext_total_bounded input p with second | ⟨right,q,second,_⟩
    · exact Or.inl (by simp [statement.statement_prefix,first,second])
    · rcases ciphertext_total_bounded input q with third | ⟨output,stop,third,fits⟩
      · exact Or.inl (by simp [statement.statement_prefix,first,second,third])
      · exact Or.inr ⟨_,stop,(statement_prefix_iff input _ stop).mpr
          ⟨left,p,right,q,output,first,second,third,rfl⟩,fits⟩

/-- The extracted joined splitter returns a rejection or two borrowed slices on every input. -/
theorem joined_files_total (input : Slice Std.U8) :
    ∃ result, statement.joined_files input = ok result := by
  rcases statement_prefix_total_bounded input with scan | ⟨fields,stop,scan,bound⟩
  · exact ⟨none,by simp [statement.joined_files,scan]⟩
  · obtain ⟨⟨left,right⟩,splitRun,_,_,_,_⟩ :=
      WP.spec_imp_exists (core.slice.Slice.split_at.spec input stop bound)
    exact ⟨some (left,right),by simp [statement.joined_files,scan,bound,splitRun]⟩

private def rawWord (value : NativeUsizeMessage.Usize) : Std.U64 := ⟨⟨value⟩⟩

private theorem wireWord_rawWord (value : NativeUsizeMessage.Usize) :
    wireWord (rawWord value) = value := rfl

private def rawMask (words : NativePrefixCodec.Vector NativeFieldRepresentation.GoldWord)
    (length : words.val.length = 728) : Array Std.U64 728#usize :=
  ⟨words.val.map rawWord, by rw [List.length_map,length]; rfl⟩

private theorem wireMask_rawMask (words : NativePrefixCodec.Vector NativeFieldRepresentation.GoldWord)
    (length : words.val.length = 728) : wireMask (rawMask words length) = words := by
  apply Subtype.ext
  change (words.val.map rawWord).map wireWord = words.val
  simp [List.map_map,Function.comp_def,wireWord_rawWord]

/-- The standalone scanner accepts a canonical statement at EOF. -/
theorem canonical_statement_read (input : Slice Std.U8)
    (left right output : Array Std.U64 728#usize × Std.U64)
    (frame : input.val.map wireByte = NativeGoldPbsSetupWire.statementCodec.encode (statementOf left right output)) :
    statement.statement input = ok (some (Array.make 3#usize [left,right,output])) := by
  obtain ⟨stop,scan,unread⟩ := canonical_statement_prefix_read input left right output [] (by simpa using frame)
  have len := congrArg List.length unread
  simp only [List.length_map,List.length_drop,List.length_nil] at len
  have lower : input.val.length ≤ stop.val := by omega
  have upper : stop.val ≤ input.val.length := by
    rcases statement_prefix_total_bounded input with rejected | ⟨fields,endPos,parsed,fits⟩
    · rw [scan] at rejected
      cases Result.ok.inj rejected
    · have eq := Option.some.inj (Result.ok.inj (scan.symm.trans parsed))
      have cursor : stop = endPos := congrArg Prod.snd eq
      rw [cursor]
      exact fits
  have eof : stop = input.len := UScalar.eq_of_val_eq (by
    rw [Slice.len_val]
    exact Nat.le_antisymm upper lower)
  simp [statement.statement,scan,eof]

/-- A model statement with calibrated mask lengths yields an exact native
statement/proof split, for every proof suffix. -/
theorem canonical_joined_files (input : Slice Std.U8) (st : NativeGoldPbsSetupWire.Statement)
    (hl : st.leftA.val.length = 728) (hr : st.rightA.val.length = 728)
    (ho : st.outputA.val.length = 728) (tail : InputIndexedOracle.Input)
    (frame : input.val.map wireByte = NativeGoldPbsSetupWire.statementCodec.encode st ++ tail) :
    ∃ statementFile proofFile, statement.joined_files input = ok (some (statementFile,proofFile)) ∧
      statementFile.val.map wireByte = NativeGoldPbsSetupWire.statementCodec.encode st ∧
      proofFile.val.map wireByte = tail ∧
      ∃ parsed, statement.statement statementFile = ok (some parsed) := by
  let left := (rawMask st.leftA hl,rawWord st.leftB)
  let right := (rawMask st.rightA hr,rawWord st.rightB)
  let output := (rawMask st.outputA ho,rawWord st.outputB)
  have model : statementOf left right output = st := by
    cases st
    simp [statementOf,left,right,output,wireMask_rawMask,wireWord_rawWord]
  rw [← model] at frame
  obtain ⟨stop,scan,suffix⟩ := canonical_statement_prefix_read input left right output tail frame
  have bound : stop.val ≤ input.val.length := by
    rcases statement_prefix_total_bounded input with rejected | ⟨fields,endPos,parsed,fits⟩
    · rw [scan] at rejected
      cases Result.ok.inj rejected
    · have eq := Option.some.inj (Result.ok.inj (scan.symm.trans parsed))
      have cursor : stop = endPos := congrArg Prod.snd eq
      rw [cursor]
      exact fits
  obtain ⟨⟨s,b⟩,splitRun,_,_,_,back⟩ :=
    WP.spec_imp_exists (core.slice.Slice.split_at.spec input stop bound)
  have run : statement.joined_files input = ok (some (s,b)) := by
    simp [statement.joined_files,scan,bound,splitRun]
  have proofBytes : b.val.map wireByte = tail := by rw [back,suffix]
  have allBytes := congrArg (List.map wireByte) (joined_files_reconstruct input s b run)
  rw [List.map_append,proofBytes,frame,model] at allBytes
  have statementBytes := List.append_cancel_right allBytes
  exact ⟨s,b,run,statementBytes,proofBytes,_,canonical_statement_read s left right output
    (statementBytes.trans (congrArg NativeGoldPbsSetupWire.statementCodec.encode model.symm))⟩

end HasteBootsExtractedStatement
