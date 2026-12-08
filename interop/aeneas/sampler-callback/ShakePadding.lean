/-- The delimiter is written before the high bit is added, including when
both operations address the last byte of the rate block. -/
theorem shake_pad.shake_padding_exact (block : Array U8 136#usize) (pos : Usize)
    (inside : pos.val < 136) :
    let inserted := block.set pos 31#u8
    shake_padding block pos = .ok
      (inserted.set 135#usize
        (inserted.val[(135#usize : Usize).val]'(by rw [Array.length_eq]; decide) ||| 128#u8)) := by
  have blockLength := Array.length_eq block
  obtain ⟨inserted, insertOk, insertEq⟩ := WP.spec_imp_exists
    (Array.update_spec block pos 31#u8 (by change pos.val < block.val.length; rw [blockLength]; exact inside))
  obtain ⟨last, subOk, lastValue⟩ :=
    WP.spec_imp_exists (Usize.sub_spec (x := 136#usize) (y := 1#usize) (by decide))
  have lastEq : last = 135#usize := by
    apply UScalar.eq_of_val_eq
    exact lastValue.1.trans (by decide)
  subst last
  obtain ⟨previous, readOk, readEq⟩ := WP.spec_imp_exists
    (Array.index_usize_spec inserted 135#usize (by
      change 135 < inserted.val.length
      rw [Array.length_eq]
      decide))
  obtain ⟨result, updateOk, resultEq⟩ := WP.spec_imp_exists
    (Array.update_spec inserted 135#usize (previous ||| 128#u8) (by
      change 135 < inserted.val.length
      rw [Array.length_eq]
      decide))
  have sliceSize : inserted.to_slice.len = 136#usize := by
    apply UScalar.eq_of_val_eq
    exact inserted.length_to_slice
  simp only [shake_padding, insertOk, bind_tc_ok, lift, sliceSize, subOk, readOk, updateOk]
  subst previous
  subst inserted
  rw [resultEq]

/-- After the unused suffix has been zeroed, the final byte is 0x80,
or 0x9f when the delimiter itself is in that byte. -/
theorem shake_pad.shake_padding_zero_tail (block : Array U8 136#usize) (pos : Usize)
    (inside : pos.val < 136)
    (zeroLast : block.val[(135#usize : Usize).val]'(by rw [Array.length_eq]; decide) = 0#u8) :
    shake_padding block pos = .ok
      ((block.set pos 31#u8).set 135#usize
        (if pos.val = (135#usize : Usize).val then 159#u8 else 128#u8)) := by
  rw [shake_padding_exact block pos inside]
  change Aeneas.Std.Result.ok ((block.set pos 31#u8).set 135#usize
    ((block.val.set pos.val 31#u8)[(135#usize : Usize).val]'(by
       rw [List.length_set, Array.length_eq]; decide) ||| 128#u8)) = _
  rw [List.getElem_set]
  by_cases last : pos.val = (135#usize : Usize).val
  · have merged : (31#u8 ||| 128#u8) = 159#u8 := by decide
    simp only [last, ite_true, merged]
  · have lastBit : (0#u8 ||| 128#u8) = 128#u8 := by decide
    simp only [last, ite_false, zeroLast, lastBit]

def shake_pad.zeroedTail (block : Array U8 136#usize) (pos : Usize) : Array U8 136#usize :=
    let read := fun i : Fin 136 => block.val[i.val]'(by
      rw [Array.length_eq]
      exact i.isLt)
    Array.make 136#usize
      (List.ofFn fun i : Fin 136 => if i.val < pos.val then read i else 0#u8) List.length_ofFn

def shake_pad.finalBlockBytes (block : Array U8 136#usize) (pos : Usize) : List U8 :=
  let read := fun i : Fin 136 => block.val[i.val]'(by rw [Array.length_eq]; exact i.isLt)
  List.ofFn fun i : Fin 136 =>
        if i.val = 135 then (if pos.val = 135 then 159#u8 else 128#u8)
        else if i.val = pos.val then 31#u8
        else if i.val < pos.val then read i else 0#u8

/-- Value model of the buffer's zeroing loop, followed by the extracted
padding writes. Every byte before the cursor comes from the input buffer. -/
theorem shake_pad.shake_final_block (block : Array U8 136#usize) (pos : Usize)
    (inside : pos.val < 136) :
    ∃ result, shake_padding (zeroedTail block pos) pos = .ok result ∧
      result.val = finalBlockBytes block pos := by
  let read := fun i : Fin 136 => block.val[i.val]'(by
    rw [Array.length_eq]
    exact i.isLt)
  let zeroed := Array.make 136#usize
    (List.ofFn fun i : Fin 136 => if i.val < pos.val then read i else 0#u8) List.length_ofFn
  let last := (135#usize : Usize)
  have lastValue : last.val = 135 := by decide
  have notBefore : ¬ last.val < pos.val := by omega
  have zeroLast : zeroed.val[last.val]'(by rw [Array.length_eq]; decide) = 0#u8 := by
    change (List.ofFn (fun i : Fin 136 => if i.val < pos.val then read i else 0#u8))[last.val]'(by
      rw [List.length_ofFn, lastValue]; decide) = _
    simp only [List.getElem_ofFn, notBefore, ite_false]
  let result := (zeroed.set pos 31#u8).set last
    (if pos.val = last.val then 159#u8 else 128#u8)
  refine ⟨result, shake_padding_zero_tail zeroed pos inside zeroLast, ?_⟩
  apply List.ext_getElem
  · rw [Array.length_eq, finalBlockBytes, List.length_ofFn]
    decide
  · intro i inResult inModel
    simp only [result, Array.set_val_eq, List.getElem_set, finalBlockBytes, List.getElem_ofFn, lastValue]
    by_cases endByte : i = 135
    · simp only [endByte, ite_true]
    · by_cases delimiter : i = pos.val
      · have beforeEnd : pos.val ≠ 135 := fun atEnd => endByte (delimiter.trans atEnd)
        simp only [delimiter, beforeEnd, Ne.symm beforeEnd, ite_false, ite_true]
      · simp only [endByte, Ne.symm endByte, delimiter, Ne.symm delimiter, ite_false, zeroed,
          Array.make, List.getElem_ofFn, read]
