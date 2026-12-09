namespace HasteBootsExtractedStatement
open Aeneas Aeneas.Std Result

/-- A one-column worker reads exactly the row's block, with all native
index arithmetic defined when that block fits in the encoded allocation. -/
theorem column_block_read {T : Type} (encoded : Slice T) (row stride column block : Std.Usize)
    (positive : 0 < block.val)
    (fits : row.val*stride.val + column.val*block.val + block.val ≤ encoded.length) :
    let lo := row.val*stride.val + column.val*block.val
    ∃ part, statement.column_block encoded row stride column block = ok part ∧
      part.val = encoded.val.slice lo (lo + block.val) ∧ part.length = block.val := by
  have cap : encoded.length ≤ Usize.max := encoded.length_ineq
  have incFits := Nat.le_mul_of_pos_right (column.val+1) positive
  rw [Nat.add_mul,Nat.one_mul] at incFits
  obtain ⟨base,m0,v0⟩ := WP.spec_imp_exists (Usize.mul_spec (x := row) (y := stride) (by omega))
  obtain ⟨offset,m1,v1⟩ := WP.spec_imp_exists (Usize.mul_spec (x := column) (y := block) (by omega))
  obtain ⟨lo,a0,l⟩ := WP.spec_imp_exists (Usize.add_spec (x := base) (y := offset) (by omega))
  obtain ⟨next,inc,n⟩ := WP.spec_imp_exists (Usize.add_spec (x := column) (y := 1#usize) (by scalar_tac))
  change next.val = column.val + 1 at n
  obtain ⟨endOffset,m2,v2⟩ := WP.spec_imp_exists (Usize.mul_spec (x := next) (y := block)
    (by rw [n,Nat.add_mul,Nat.one_mul]; omega))
  rw [n,Nat.add_mul,Nat.one_mul] at v2
  obtain ⟨hi,a1,h⟩ := WP.spec_imp_exists (Usize.add_spec (x := base) (y := endOffset) (by omega))
  obtain ⟨part,get,data,size⟩ := WP.spec_imp_exists
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec {start := lo, «end» := hi} encoded
      (by change lo.val ≤ hi.val; omega) (by change hi.val ≤ encoded.length; omega))
  have read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T)
      encoded {start := lo, «end» := hi} = ok part := get
  refine ⟨part,?_,?_,?_⟩
  · simp only [statement.column_block,m0,m1,a0,inc,m2,a1,read,bind_tc_ok]
  · change part.val = encoded.val.slice lo.val hi.val at data
    rw [data,l,h,v0,v1,v2,Nat.add_assoc]
  · change part.length = hi.val - lo.val at size
    omega

theorem packed_copy_row_exact {T : Type} (c : core.marker.Copy T) (values vector : Slice T)
    (index width : Std.Usize) (positive : 0 < width.val) (size : vector.length = width.val)
    (fits : (index.val+1)*width.val ≤ values.length) :
    statement.packed_copy_row c values index width vector =
      ok (values.setSlice! (index.val*width.val) vector.val) := by
  have cap : values.length ≤ Usize.max := values.length_ineq
  have incFits := Nat.le_mul_of_pos_right (index.val+1) positive
  have ends : (index.val+1)*width.val = index.val*width.val+width.val := Nat.succ_mul _ _
  obtain ⟨lo,mul,lv⟩ := WP.spec_imp_exists (Usize.mul_spec (x := index) (y := width) (by omega))
  obtain ⟨next,inc,nv⟩ := WP.spec_imp_exists (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  change next.val = index.val+1 at nv
  obtain ⟨hi,mulHi,hv⟩ := WP.spec_imp_exists (Usize.mul_spec (x := next) (y := width) (by rw [nv]; omega))
  rw [nv,ends] at hv
  obtain ⟨part,back,borrow,copy,put⟩ := borrow_copy c values vector lo hi (by omega) (by omega) (by omega)
  simp only [statement.packed_copy_row,mul,inc,mulHi,borrow,copy,put,lv,bind_tc_ok]

/-- The extracted mutable row-copy operations implement the scheduled
flat-buffer updates without changing the allocated size. -/
theorem packed_row_copies_exact {T : Type} {count : Nat} (copy : core.marker.Copy T)
    (jobs : List (Fin count)) (width : Std.Usize) (positive : 0 < width.val)
    (output : Fin count → Slice T) (rowSize : ∀ i, (output i).length = width.val)
    (capacity : count ≤ 2^UScalarTy.Usize.numBits)
    (initial : Slice T) (extent : initial.length = count*width.val) :
    jobs.foldlM (fun buf i => statement.packed_copy_row copy buf
      (Usize.ofNatCore i.val (i.isLt.trans_le capacity)) width (output i)) initial =
      ok (jobs.foldl (fun buf i => buf.setSlice! (i.val*width.val) (output i).val) initial) := by
  induction jobs generalizing initial with
  | nil => rfl
  | cons i rest ih =>
    let index := Usize.ofNatCore i.val (i.isLt.trans_le capacity)
    have value : index.val = i.val := Usize.ofNatCore_val_eq _
    have fits : (index.val+1)*width.val ≤ initial.length := by
      rw [value,extent]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
    have step := packed_copy_row_exact copy initial (output i) index width positive (rowSize i) fits
    rw [value] at step
    simp only [List.foldlM_cons,List.foldl_cons]
    rw [show statement.packed_copy_row copy initial (Usize.ofNatCore i.val _) width (output i) = _ from step,
      bind_tc_ok]
    exact ih _ (by simpa using extent)

private theorem uniform_flat_length {T : Type} (rows : List (List T)) (width : Nat)
    (uniform : ∀ row ∈ rows, row.length = width) : rows.flatten.length = rows.length*width := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    rw [List.flatten_cons,List.length_append,uniform row (by simp),
      ih (fun r hr => uniform r (List.mem_cons_of_mem _ hr)),List.length_cons,Nat.succ_mul,Nat.add_comm]

/-- Updating the native flat allocation at a row boundary replaces precisely
the corresponding logical row, with the untouched tail still available to the next read. -/
theorem packed_copy_flat_rows {T : Type} (c : core.marker.Copy T) (values vector : Slice T)
    (index width : Std.Usize) (before after : List (List T)) (old : List T)
    (position : index.val = before.length) (positive : 0 < width.val)
    (uniform : ∀ row ∈ before, row.length = width.val)
    (oldSize : old.length = width.val) (newSize : vector.length = width.val)
    (contents : values.val = before.flatten ++ old ++ after.flatten) :
    ∃ out, statement.packed_copy_row c values index width vector = ok out ∧
      out.val = (before ++ vector.val :: after).flatten := by
  have offset : index.val*width.val = before.flatten.length := by
    rw [position,uniform_flat_length before width.val uniform]
  have capacity : values.length = before.flatten.length + old.length + after.flatten.length := by
    change values.val.length = _
    rw [contents]
    simp [Nat.add_assoc]
  have fits : (index.val+1)*width.val ≤ values.length := by rw [Nat.succ_mul,offset]; omega
  refine ⟨_,packed_copy_row_exact c values vector index width positive newSize fits,?_⟩
  rw [Slice.setSlice!_val,List.setSlice!,offset]
  have newLen : vector.val.length = old.length := newSize.trans oldSize.symm
  have room : vector.val.length ≤ values.val.length - before.flatten.length := by
    change vector.val.length ≤ values.length - before.flatten.length
    omega
  rw [Nat.min_eq_left room,List.take_length,contents,newLen]
  simp [List.append_assoc,List.drop_append]

/-- Once all retained rows are written, truncating the flat buffer to its
retained word count gives exactly their concatenation, including at count zero. -/
theorem packed_truncate_flat_rows {T : Type} (kept discarded : List (List T)) (width : Nat)
    (uniform : ∀ row ∈ kept, row.length = width) :
    ((kept ++ discarded).flatten.take (kept.length*width)) = kept.flatten := by
  rw [← uniform_flat_length kept width uniform,List.flatten_append,List.take_left]

theorem packed_remaining_rows {T : Type} (values : Slice T) (kept discarded : List (List T)) (width : Nat)
    (contents : values.val = (kept ++ discarded).flatten) (halves : discarded.length = kept.length)
    (rows : ∀ row ∈ kept, row.length = width) (tailRows : ∀ row ∈ discarded, row.length = width) :
    ∃ retained, statement.packed_remaining values = ok retained ∧ retained.val = kept.length*width ∧
      values.val.take retained.val = kept.flatten := by
  obtain ⟨retained,divided,words⟩ := UScalar.div_spec (Slice.len values) (y := 2#usize) (by decide)
  change retained.val = values.val.length / 2 at words
  rw [contents,List.flatten_append,List.length_append,uniform_flat_length kept width rows,
    uniform_flat_length discarded width tailRows,halves] at words
  have count : retained.val = kept.length*width := by omega
  exact ⟨retained,divided,count,by rw [count,contents,packed_truncate_flat_rows kept discarded width rows]⟩

def packedCopyRows {T : Type} (c : core.marker.Copy T) (width : Std.Usize) (index : Nat)
    (values : Slice T) : List (Slice T) → Result (Slice T)
  | [] => ok values
  | row :: rest => do
    let next ← statement.packed_copy_row c values ⟨BitVec.ofNat _ index⟩ width row
    packedCopyRows c width (index+1) next rest

/-- Every extracted copy receives the flat allocation returned by the previous
copy. Its untouched suffix is preserved even when stored words repeat. -/
theorem packed_copy_sequence {T : Type} (c : core.marker.Copy T) (width : Std.Usize)
    (positive : 0 < width.val) (replacements : List (Slice T)) (before old tail : List (List T))
    (values : Slice T) (count : replacements.length = old.length)
    (contents : values.val = (before ++ old ++ tail).flatten)
    (uniform : ∀ row ∈ before ++ old, row.length = width.val)
    (sizes : ∀ row ∈ replacements, row.length = width.val) :
    ∃ out, packedCopyRows c width before.length values replacements = ok out ∧
      out.val = (before ++ replacements.map (fun r : Slice T => r.val) ++ tail).flatten := by
  induction replacements generalizing before old values with
  | nil =>
    have empty : old = [] := List.length_eq_zero_iff.mp count.symm
    refine ⟨values,rfl,?_⟩
    change values.val = (before ++ [] ++ tail).flatten
    simpa [empty] using contents
  | cons row rest ih =>
    cases old with
    | nil => simp at count
    | cons x xs =>
      have pre : ∀ r ∈ before, r.length = width.val := fun r h => uniform r (List.mem_append_left _ h)
      have oldSize := uniform x (List.mem_append_right _ List.mem_cons_self)
      have rowSize := sizes row List.mem_cons_self
      have layout : values.val = before.flatten ++ x ++ (xs ++ tail).flatten := by
        simpa [List.flatten_append,List.append_assoc] using contents
      have cap : values.val.length < 2^UScalarTy.Usize.numBits := by
        have cap := values.length_ineq
        scalar_tac
      have offset : before.length ≤ before.length*width.val := Nat.le_mul_of_pos_right _ positive
      have length := congrArg List.length layout
      rw [List.length_append,List.length_append,uniform_flat_length before width.val pre] at length
      have fits : before.length < 2^UScalarTy.Usize.numBits := by omega
      let index : Std.Usize := ⟨BitVec.ofNat _ before.length⟩
      have atIndex : index.val = before.length := Nat.mod_eq_of_lt fits
      obtain ⟨next,copy,nextVal⟩ := packed_copy_flat_rows c values row index width before (xs ++ tail) x
        atIndex positive pre oldSize rowSize layout
      have nextLayout : next.val = ((before ++ [row.val]) ++ xs ++ tail).flatten := by
        simpa [List.append_assoc] using nextVal
      obtain ⟨out,loop,final⟩ := ih (before ++ [row.val]) xs next (by simpa using count) nextLayout
        (by
          intro r hr
          simp only [List.mem_append,List.mem_singleton] at hr
          rcases hr with (prior | rfl) | later
          · exact pre _ prior
          · exact rowSize
          · exact uniform _ (List.mem_append_right _ (List.mem_cons_of_mem _ later)))
        (fun r hr => sizes _ (List.mem_cons_of_mem _ hr))
      refine ⟨out,?_,?_⟩
      swap
      · change out.val = (before ++ (row.val :: rest.map (fun r : Slice T => r.val)) ++ tail).flatten
        simpa [List.append_assoc] using final
      change (do let updated ← statement.packed_copy_row c values index width row
                 packedCopyRows c width (before.length+1) updated rest) = _
      rw [copy,bind_tc_ok]
      simpa only [List.length_append,List.length_singleton] using loop

/-- The retained prefix after the whole pass uses the word count calculated
on entry, before any output row overwrites the original allocation. -/
theorem packed_flat_pass {T : Type} (c : core.marker.Copy T) (width : Std.Usize) (positive : 0 < width.val)
    (values : Slice T) (old tail : List (List T)) (outputs : List (Slice T))
    (contents : values.val = (old ++ tail).flatten) (halves : tail.length = old.length)
    (count : outputs.length = old.length) (rows : ∀ r ∈ old, r.length = width.val)
    (tailRows : ∀ r ∈ tail, r.length = width.val) (sizes : ∀ r ∈ outputs, r.length = width.val) :
    (do let retained ← statement.packed_remaining values
        let out ← packedCopyRows c width 0 values outputs
        ok (out.val.take retained.val)) = ok ((outputs.map (fun r => r.val)).flatten) := by
  obtain ⟨n,size,nv,_⟩ := packed_remaining_rows values old tail width.val contents halves rows tailRows
  obtain ⟨out,run,data⟩ := packed_copy_sequence c width positive outputs [] old tail values count
    (by simpa using contents) (by simpa using rows) sizes
  simp only [List.length_nil,List.nil_append] at run data
  rw [size,bind_tc_ok,run,bind_tc_ok,data,nv,← count]
  have uniform : ∀ r ∈ outputs.map (fun v : Slice T => v.val), r.length = width.val := by
    intro r member
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp member
    exact sizes v h
  have kept := packed_truncate_flat_rows (outputs.map (fun v : Slice T => v.val)) tail width.val uniform
  simpa only [List.length_map] using congrArg Result.ok kept

/-- Visible words after the compiled unsigned length comparison and guarded
length store. The backing words are those present just before truncation. -/
def packedTruncatedView (buffer : Slice Std.U64) (requested : Std.Usize) : Slice Std.U64 :=
  ⟨if requested.val > buffer.length then buffer.val else buffer.val.take requested.val, by
    split
    · exact buffer.property
    · simp only [List.length_take]; have := buffer.property; omega⟩

theorem packed_truncate_view (buffer : Slice Std.U64) (requested : Std.Usize) :
    (packedTruncatedView buffer requested).val = buffer.val.take requested.val := by
  change (if requested.val > buffer.length then buffer.val else buffer.val.take requested.val) = _
  split
  · rename_i oversized
    exact (List.take_of_length_le (Nat.le_of_lt oversized)).symm
  · rfl

/-- The next fold can consume the returned slice directly. An oversized
request preserves the old length, matching the compiled early return. -/
def packedNextBuffer (c : core.marker.Copy Std.U64) (width : Std.Usize)
    (buffer : Slice Std.U64) (outputs : List (Slice Std.U64)) : Result (Slice Std.U64) := do
  let retained ← statement.packed_remaining buffer
  let written ← packedCopyRows c width 0 buffer outputs
  ok (packedTruncatedView written retained)

theorem packed_next_buffer_exact (c : core.marker.Copy Std.U64) (width : Std.Usize) (positive : 0 < width.val)
    (values : Slice Std.U64) (old tail : List (List Std.U64)) (outputs : List (Slice Std.U64))
    (contents : values.val = (old ++ tail).flatten) (halves : tail.length = old.length)
    (count : outputs.length = old.length) (rows : ∀ r ∈ old, r.length = width.val)
    (tailRows : ∀ r ∈ tail, r.length = width.val) (sizes : ∀ r ∈ outputs, r.length = width.val) :
    ∃ next, packedNextBuffer c width values outputs = ok next ∧ next.val = (outputs.map (fun r => r.val)).flatten := by
  obtain ⟨n,size,_,_⟩ := packed_remaining_rows values old tail width.val contents halves rows tailRows
  obtain ⟨out,run,_⟩ := packed_copy_sequence c width positive outputs [] old tail values count
    (by simpa using contents) (by simpa using rows) sizes
  have pass := packed_flat_pass c width positive values old tail outputs contents halves count rows tailRows sizes
  simp only [List.length_nil] at run
  rw [size,bind_tc_ok,run,bind_tc_ok] at pass
  exact ⟨packedTruncatedView out n,by simp only [packedNextBuffer,size,run,bind_tc_ok],
    (packed_truncate_view out n).trans (Result.ok.inj pass)⟩

/-- The enumerated output row selects the left index by division and the
table lane by remainder, in the same order as the commitment payload. -/
theorem encoder_row_coordinates (leftCount width : Nat) (r : Fin (leftCount*width)) :
    ∃ (left : Fin leftCount) (lane : Fin width),
      r.val = left.val*width+lane.val ∧ left.val = r.val/width ∧ lane.val = r.val%width := by
  have positive : 0 < width := by
    by_contra h
    have zero : width = 0 := by omega
    have bound := r.isLt
    have empty : leftCount*width = 0 := by simp [zero]
    omega
  have leftFits : r.val/width < leftCount := (Nat.div_lt_iff_lt_mul positive).mpr r.isLt
  refine ⟨⟨_,leftFits⟩,⟨_,Nat.mod_lt _ positive⟩,?_,rfl,rfl⟩
  exact (Nat.div_add_mod' r.val width).symm

/-- The extracted row callback obtains both coordinates within the
table shape, without division by zero or an out-of-range lane. -/
theorem extracted_encoder_coordinates_exact (row width : Std.Usize) (leftCount : Nat)
    (bound : row.val < leftCount*width.val) :
    ∃ (left lane : Std.Usize), statement.encoder_coordinates row width = ok (left,lane) ∧
      left.val < leftCount ∧ lane.val < width.val ∧ row.val = left.val*width.val+lane.val := by
  have positive : 0 < width.val := by
    by_contra bad
    have zero : width.val = 0 := by omega
    rw [zero,Nat.mul_zero] at bound
    omega
  obtain ⟨left,div,lval⟩ := (UScalar.div_spec row (y := width) (Nat.ne_of_gt positive))
  obtain ⟨lane,rem,rval⟩ := WP.spec_imp_exists (UScalar.rem_spec row (y := width) (Nat.ne_of_gt positive))
  obtain ⟨l,c,address,lcoord,ccoord⟩ :=
    encoder_row_coordinates leftCount width.val ⟨row.val,bound⟩
  change l.val = row.val/width.val at lcoord
  change c.val = row.val%width.val at ccoord
  have sameL : left.val = l.val := lval.trans lcoord.symm
  have sameC : lane.val = c.val := rval.trans ccoord.symm
  exact ⟨left,lane,by simp only [statement.encoder_coordinates,div,rem,bind_tc_ok],
    sameL ▸ l.isLt,sameC ▸ c.isLt,by simpa only [sameL,sameC] using address⟩

/-- The source address expression shifts the right index and adds the
left index without wrapping when the combined table row fits in usize. -/
theorem encoder_table_index_exact (left right bits : Std.Usize)
    (valid : bits.val < UScalarTy.Usize.numBits)
    (fits : left.val+right.val*2^bits.val ≤ Usize.max) :
    ∃ index : Std.Usize, (do
      let high ← right <<< bits
      left + high) = ok index ∧ index.val = left.val+right.val*2^bits.val := by
  obtain ⟨high,shift,value,_⟩ := WP.spec_imp_exists
    (UScalar.ShiftLeft_spec right bits (2^UScalarTy.Usize.numBits) valid (by simp [Usize.size,Usize.numBits]))
  have maxSize : Usize.max+1 = 2^UScalarTy.Usize.numBits := by scalar_tac
  have noWrap : right.val*2^bits.val < 2^UScalarTy.Usize.numBits := by omega
  change high.val = (right.val <<< bits.val) % _ at value
  rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt noWrap] at value
  obtain ⟨index,add,result⟩ := WP.spec_imp_exists (Usize.add_spec (x := left) (y := high) (by omega))
  exact ⟨index,by simp only [shift,bind_tc_ok,add],by omega⟩

/-- Read the encoder's input at the packed table address with the left
index in the low bits and the right index in the high bits. -/
theorem encoder_table_read {T : Type} (values : Slice T) (rowCount width lane : Std.Usize)
    (leftBits rightCount : Nat) (left : Fin (2^leftBits)) (right : Fin rightCount)
    (shape : rowCount.val = rightCount*2^leftBits) (inside : lane.val < width.val)
    (extent : values.length = rowCount.val*width.val) :
    ∃ result, (do
      let row ← statement.packed_at values
        (Usize.ofNatCore (left.val + (right.val <<< leftBits)) (by
          rw [Nat.shiftLeft_eq]
          have h := Nat.mul_le_mul_right (2^leftBits) (Nat.succ_le_of_lt right.isLt)
          rw [Nat.succ_mul] at h
          exact (show left.val+right.val*2^leftBits < rowCount.val by rw [shape]; omega).trans rowCount.hmax))
        width
      Slice.index_usize row lane) = ok result ∧
      ∃ bound : (left.val+right.val*2^leftBits)*width.val+lane.val < values.val.length,
        result = values.val[(left.val+right.val*2^leftBits)*width.val+lane.val]'bound := by
  have h := Nat.mul_le_mul_right (2^leftBits) (Nat.succ_le_of_lt right.isLt)
  rw [Nat.succ_mul] at h
  have index : left.val+(right.val <<< leftBits) < rowCount.val := by
    rw [Nat.shiftLeft_eq,shape]
    omega
  let native := Usize.ofNatCore (left.val+(right.val <<< leftBits)) (index.trans rowCount.hmax)
  have address : native.val = left.val+right.val*2^leftBits := by
    rw [Usize.ofNatCore_val_eq,Nat.shiftLeft_eq]
  obtain ⟨row,read,data,count⟩ := single_weight_lane values native width rowCount
    (by exact index) extent
  change statement.packed_at values native width = ok row at read
  obtain ⟨result,load,value⟩ := WP.spec_imp_exists
    (Slice.index_usize_spec row lane (by simpa only [count] using inside))
  refine ⟨result,?_,?_⟩
  · change (do let row ← statement.packed_at values native width
               Slice.index_usize row lane) = ok result
    simp only [read,load,bind_tc_ok]
  · have last := Nat.mul_le_mul_right width.val (Nat.succ_le_of_lt index)
    have bound : (left.val+right.val*2^leftBits)*width.val+lane.val < values.val.length := by
      change values.val.length = rowCount.val*width.val at extent
      rw [Nat.succ_mul,← extent,Nat.shiftLeft_eq] at last
      change lane.val < width.val at inside
      omega
    refine ⟨bound,?_⟩
    rw [value]
    simp [data,List.slice,address,List.getElem_take,List.getElem_drop]

/-- The machine shift, addition, row borrow and lane read together return
the encoder input word at the corresponding mathematical table address. -/
theorem encoder_native_table_read {T : Type} (values : Slice T)
    (rowCount width lane bits left right : Std.Usize) (rightCount : Nat)
    (valid : bits.val < UScalarTy.Usize.numBits) (low : left.val < 2^bits.val)
    (high : right.val < rightCount) (shape : rowCount.val = rightCount*2^bits.val)
    (inside : lane.val < width.val) (extent : values.length = rowCount.val*width.val) :
    ∃ result, (do
      let shifted ← right <<< bits
      let index ← left + shifted
      let row ← statement.packed_at values index width
      Slice.index_usize row lane) = ok result ∧
      ∃ bound : (left.val+right.val*2^bits.val)*width.val+lane.val < values.val.length,
        result = values.val[(left.val+right.val*2^bits.val)*width.val+lane.val]'bound := by
  have product := Nat.mul_le_mul_right (2^bits.val) (Nat.succ_le_of_lt high)
  rw [Nat.succ_mul] at product
  have rowBound : left.val+right.val*2^bits.val < rowCount.val := by omega
  have cap : rowCount.val ≤ Usize.max := by scalar_tac
  obtain ⟨index,address,indexVal⟩ := encoder_table_index_exact left right bits valid
    (rowBound.le.trans cap)
  obtain ⟨result,read,bound,data⟩ := encoder_table_read values rowCount width lane
    bits.val rightCount ⟨left.val,low⟩ ⟨right.val,high⟩ shape inside extent
  have nativeIndex : Usize.ofNatCore (left.val+(right.val <<< bits.val))
      (by rw [Nat.shiftLeft_eq]; exact rowBound.trans rowCount.hmax) = index := by
    apply UScalar.eq_of_val_eq
    rw [Usize.ofNatCore_val_eq,Nat.shiftLeft_eq,indexVal]
  change (do
    let row ← statement.packed_at values (Usize.ofNatCore (left.val+(right.val <<< bits.val)) _) width
    Slice.index_usize row lane) = ok result at read
  rw [nativeIndex] at read
  refine ⟨result,?_,bound,data⟩
  calc
    _ = (do
      let i ← (do let shifted ← right <<< bits; left + shifted)
      let row ← statement.packed_at values i width
      Slice.index_usize row lane) := by simp only [bind_assoc]
    _ = _ := by simpa only [address,bind_tc_ok] using read

/-- The extracted coefficient callback implements the checked packed
table read at the encoder's source address. -/
theorem extracted_encoder_read_exact {T : Type} (copy : core.marker.Copy T) (values : Slice T)
    (rowCount width lane bits left right : Std.Usize) (rightCount : Nat)
    (valid : bits.val < UScalarTy.Usize.numBits) (low : left.val < 2^bits.val)
    (high : right.val < rightCount) (shape : rowCount.val = rightCount*2^bits.val)
    (inside : lane.val < width.val) (extent : values.length = rowCount.val*width.val) :
    ∃ result, statement.encoder_read copy values width left right bits lane = ok result ∧
      ∃ bound : (left.val+right.val*2^bits.val)*width.val+lane.val < values.val.length,
        result = values.val[(left.val+right.val*2^bits.val)*width.val+lane.val]'bound :=
  encoder_native_table_read values rowCount width lane bits left right rightCount
    valid low high shape inside extent

/-- Read a full encoder input row in increasing right-index order. -/
def readEncoderRow {T : Type} (values : Slice T) (width lane bits left : Std.Usize)
    (rightCount : Nat) (limit : rightCount ≤ 2^UScalarTy.Usize.numBits) : Result (List T) :=
  (List.finRange rightCount).mapM fun right => do
    let native := Usize.ofNatCore right.val (right.isLt.trans_le limit)
    let shifted ← native <<< bits
    let index ← left + shifted
    let row ← statement.packed_at values index width
    Slice.index_usize row lane

/-- Collecting the extracted callback in the Rust range order is the
verified encoder row reader. -/
theorem readEncoderRow_extracted {T : Type} (copy : core.marker.Copy T)
    (values : Slice T) (width lane bits left : Std.Usize)
    (rightCount : Nat) (limit : rightCount ≤ 2^UScalarTy.Usize.numBits) :
    ((List.finRange rightCount).mapM fun right =>
      statement.encoder_read copy values width left
        (Usize.ofNatCore right.val (right.isLt.trans_le limit)) bits lane) =
      readEncoderRow values width lane bits left rightCount limit := rfl

/-- Collect the packed table lane in the encoder's right-index order. -/
theorem encoder_native_row_read {T : Type} (values : Slice T)
    (rowCount width lane bits left : Std.Usize) (rightCount : Nat)
    (valid : bits.val < UScalarTy.Usize.numBits) (low : left.val < 2^bits.val)
    (shape : rowCount.val = rightCount*2^bits.val)
    (inside : lane.val < width.val) (extent : values.length = rowCount.val*width.val)
    (expected : Fin rightCount → T)
    (cells : ∀ (right : Fin rightCount) (h : (left.val+right.val*2^bits.val)*width.val+lane.val < values.val.length),
      values.val[(left.val+right.val*2^bits.val)*width.val+lane.val]'h = expected right) :
    readEncoderRow values width lane bits left rightCount
      ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bits.val)).trans (shape.symm ▸ rowCount.hmax.le))
      = ok (List.ofFn expected) := by
  have limit : rightCount ≤ 2^UScalarTy.Usize.numBits :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bits.val)).trans (shape.symm ▸ rowCount.hmax.le)
  unfold readEncoderRow
  let read := fun right : Fin rightCount => do
    let native := Usize.ofNatCore right.val (right.isLt.trans_le limit)
    let shifted ← native <<< bits
    let index ← left + shifted
    let row ← statement.packed_at values index width
    Slice.index_usize row lane
  change (List.finRange rightCount).mapM read = ok _
  rw [List.ofFn_eq_map]
  have each (right : Fin rightCount) : read right = ok (expected right) := by
    let native := Usize.ofNatCore right.val (right.isLt.trans_le limit)
    have value : native.val = right.val := Usize.ofNatCore_val_eq _
    obtain ⟨out,run,bound,data⟩ := encoder_native_table_read values rowCount width lane bits left native rightCount
      valid low (value ▸ right.isLt) shape inside extent
    change read right = ok out at run
    have readWord : values.val[(left.val+native.val*2^bits.val)*width.val+lane.val]? = some out :=
      (List.getElem?_eq_getElem bound).trans (congrArg some data.symm)
    rw [value] at readWord
    have atRight : (left.val+right.val*2^bits.val)*width.val+lane.val < values.val.length := by
      simpa only [value] using bound
    rw [List.getElem?_eq_getElem atRight,cells right atRight] at readWord
    rw [run,Option.some.inj readWord]
  generalize List.finRange rightCount = indices
  induction indices with
  | nil => rfl
  | cons right rest ih => simp only [List.mapM_cons,each,ih,List.map_cons,bind_tc_ok]; rfl

/-- The extracted row-coordinate and coefficient callbacks collect the
input of the selected left index and lane in ascending right-index order. -/
theorem extracted_encoder_input_exact {T : Type} (copy : core.marker.Copy T)
    (values : Slice T) (row rowCount width bits : Std.Usize) (rightCount : Nat)
    (valid : bits.val < UScalarTy.Usize.numBits) (inRow : row.val < 2^bits.val*width.val)
    (shape : rowCount.val = rightCount*2^bits.val) (extent : values.length = rowCount.val*width.val)
    (table : Fin (2^bits.val) → Fin rightCount → Fin width.val → T)
    (cells : ∀ (left : Fin (2^bits.val)) (right : Fin rightCount) (lane : Fin width.val)
      (h : (left.val+right.val*2^bits.val)*width.val+lane.val < values.val.length),
      values.val[(left.val+right.val*2^bits.val)*width.val+lane.val]'h = table left right lane) :
    let limit := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bits.val)).trans (shape.symm ▸ rowCount.hmax.le)
    ∃ (left : Fin (2^bits.val)) (lane : Fin width.val), row.val = left.val*width.val+lane.val ∧
      (do let (l,c) ← statement.encoder_coordinates row width
          (List.finRange rightCount).mapM (fun right =>
            statement.encoder_read copy values width l
              (Usize.ofNatCore right.val (right.isLt.trans_le limit)) bits c)) =
        ok (List.ofFn (fun right => table left right lane)) := by
  obtain ⟨left,lane,coords,low,inside,address⟩ :=
    extracted_encoder_coordinates_exact row width (2^bits.val) inRow
  dsimp only
  refine ⟨⟨left.val,low⟩,⟨lane.val,inside⟩,address,?_⟩
  rw [coords,bind_tc_ok]
  rw [readEncoderRow_extracted copy values width lane bits left rightCount
    ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bits.val)).trans (shape.symm ▸ rowCount.hmax.le))]
  exact encoder_native_row_read values rowCount width lane bits left rightCount valid low shape inside
    extent _ (cells ⟨left.val,low⟩ · ⟨lane.val,inside⟩)

/-- The extracted input collection passes the selected row to its encoder
and returns a length-preserving output for the assigned mutable slice. -/
theorem extracted_encoder_callback_exact {T : Type} (copy : core.marker.Copy T)
    (values target : Slice T) (row rowCount width bits : Std.Usize) (rightCount : Nat)
    (valid : bits.val < UScalarTy.Usize.numBits) (inRow : row.val < 2^bits.val*width.val)
    (shape : rowCount.val = rightCount*2^bits.val) (extent : values.length = rowCount.val*width.val)
    (table : Fin (2^bits.val) → Fin rightCount → Fin width.val → T)
    (cells : ∀ (left : Fin (2^bits.val)) (right : Fin rightCount) (lane : Fin width.val)
      (h : (left.val+right.val*2^bits.val)*width.val+lane.val < values.val.length),
      values.val[(left.val+right.val*2^bits.val)*width.val+lane.val]'h = table left right lane)
    (encode : List T → Slice T → Result (Slice T))
    (expected : Fin (2^bits.val) → Fin width.val → List T)
    (encoder : ∀ left lane, ∃ output,
      encode (List.ofFn (fun right => table left right lane)) target = ok output ∧
        output.length = target.length ∧ output.val = expected left lane) :
    let limit := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bits.val)).trans (shape.symm ▸ rowCount.hmax.le)
    ∃ (left : Fin (2^bits.val)) (lane : Fin width.val) (output : Slice T),
      row.val = left.val*width.val+lane.val ∧
      (do let (l,c) ← statement.encoder_coordinates row width
          let input ← (List.finRange rightCount).mapM (fun right =>
            statement.encoder_read copy values width l
              (Usize.ofNatCore right.val (right.isLt.trans_le limit)) bits c)
          encode input target) = ok output ∧ output.length = target.length ∧
      output.val = expected left lane := by
  obtain ⟨left,lane,address,input⟩ :=
    extracted_encoder_input_exact copy values row rowCount width bits rightCount valid inRow
      shape extent table cells
  obtain ⟨output,run,size,words⟩ := encoder left lane
  refine ⟨left,lane,output,address,?_,size,words⟩
  rw [← bind_assoc,input,bind_tc_ok]
  exact run

open FormalProof4FHE.HasteBoots NativeFields NativeFieldRepresentation in
/-- Decode the collected machine words to the table row while preserving
the raw input used by the encoder, including noncanonical representatives. -/
theorem encoder_read_row_decodes (values : Slice Std.U64)
    (rowCount width lane bits left : Std.Usize) (rightCount : Nat)
    (valid : bits.val < UScalarTy.Usize.numBits) (low : left.val < 2^bits.val)
    (shape : rowCount.val = rightCount*2^bits.val)
    (inside : lane.val < width.val) (extent : values.length = rowCount.val*width.val)
    (expected : Fin rightCount → Goldilocks)
    (cells : ∀ (right : Fin rightCount) (h : (left.val+right.val*2^bits.val)*width.val+lane.val < values.val.length),
      goldValue (wireWord (values.val[(left.val+right.val*2^bits.val)*width.val+lane.val]'h)) = expected right) :
    let limit := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bits.val)).trans (shape.symm ▸ rowCount.hmax.le)
    ∃ raw, readEncoderRow values width lane bits left rightCount limit = ok raw ∧
      (raw.map wireWord).map goldValue = List.ofFn expected := by
  have rowBound (right : Fin rightCount) : left.val+right.val*2^bits.val < rowCount.val := by
    have h := Nat.mul_le_mul_right (2^bits.val) (Nat.succ_le_of_lt right.isLt)
    rw [Nat.succ_mul] at h
    omega
  have bound (right : Fin rightCount) : (left.val+right.val*2^bits.val)*width.val+lane.val < values.val.length := by
    have h := Nat.mul_le_mul_right width.val (Nat.succ_le_of_lt (rowBound right))
    change values.val.length = rowCount.val*width.val at extent
    rw [Nat.succ_mul,← extent] at h
    omega
  let stored := fun right : Fin rightCount =>
    values.val[(left.val+right.val*2^bits.val)*width.val+lane.val]'(bound right)
  refine ⟨List.ofFn stored,encoder_native_row_read values rowCount width lane bits left rightCount
    valid low shape inside extent stored (fun _ _ => rfl),?_⟩
  simp only [List.map_ofFn]
  congr 1
  funext right
  exact cells right (bound right)

/-- A read beyond the written prefix returns the original input row. For
output index k this applies to both source indices 2*k and 2*k+1. -/
theorem packed_live_operand {T : Type} (written original : List (List T)) (tail : List T)
    (current initial : Slice T) (row rows width : Std.Usize)
    (currentView : current.val = written.flatten ++ tail) (initialView : initial.val = original.flatten ++ tail)
    (sameCount : written.length = original.length) (uniform : ∀ r ∈ written, r.length = width.val)
    (oldUniform : ∀ r ∈ original, r.length = width.val)
    (past : written.length ≤ row.val) (bound : row.val < rows.val)
    (size : current.length = rows.val*width.val) :
    ∃ part, statement.packed_at current row width = ok part ∧
      part.val = initial.val.slice (row.val*width.val) ((row.val+1)*width.val) := by
  obtain ⟨part,read,data,_⟩ := single_weight_lane current row width rows bound size
  refine ⟨part,read,?_⟩
  have beyond := Nat.mul_le_mul_right width.val past
  have oldLen := uniform_flat_length original width.val oldUniform
  have newLen := uniform_flat_length written width.val uniform
  rw [← sameCount] at oldLen
  rw [data,currentView,initialView]
  simp [List.slice,List.drop_append,oldLen,newLen,List.drop_of_length_le (newLen ▸ beyond),
    List.drop_of_length_le (oldLen ▸ beyond)]

open FormalProof4FHE.HasteBoots in
theorem packed_live_lane (written original : List (List Std.U64)) (tail : List Std.U64)
    (current initial : Slice Std.U64) (left right rows width : Std.Usize)
    (currentView : current.val = written.flatten ++ tail) (initialView : initial.val = original.flatten ++ tail)
    (sameCount : written.length = original.length) (uniform : ∀ r ∈ written, r.length = width.val)
    (oldUniform : ∀ r ∈ original, r.length = width.val)
    (leftIndex : left.val = 2*written.length) (rightIndex : right.val = 2*written.length+1)
    (bound : right.val < rows.val) (size : current.length = rows.val*width.val)
    (pair : NativeGoldCoefficientsQuery.Pair) (lane : Fin width.val) (zeroRow oneRow : List Std.U64)
    (zeroRead : zeroRow.map wireWord = NativeGoldMatrix.row pair.zero lane.val)
    (oneRead : oneRow.map wireWord = NativeGoldMatrix.row pair.one lane.val) :
    let source := fun i : Std.Usize => (initial.val.slice (i.val*width.val) ((i.val+1)*width.val)).map wireWord
    ∃ out, (do let l ← statement.packed_at current left width
               let r ← statement.packed_at current right width
               let first ← packedRowAccumulate zeroRow l.val 0#u64
               packedRowAccumulate oneRow r.val first) = ok out ∧
      wireWord out = (NativeGoldPackedFold.combine width.val pair (source left) (source right))[lane.val]'(by
        rw [NativeGoldPackedFold.combine_length]; exact lane.isLt) := by
  obtain ⟨l,readL,lv⟩ := packed_live_operand written original tail current initial left rows width
    currentView initialView sameCount uniform oldUniform (by omega) (by omega) size
  obtain ⟨r,readR,rv⟩ := packed_live_operand written original tail current initial right rows width
    currentView initialView sameCount uniform oldUniform (by omega) bound size
  obtain ⟨out,ran,value⟩ := packed_fold_lane_exact width.val pair l.val r.val zeroRow oneRow lane zeroRead oneRead
  exact ⟨out,by simpa only [readL,readR,bind_tc_ok] using ran,by simpa only [lv,rv] using value⟩

open FormalProof4FHE.HasteBoots in
/-- One ascending iteration reads its operands before replacing its destination. -/
theorem packed_live_row_copy (c : core.marker.Copy Std.U64)
    (written original after : List (List Std.U64)) (old : List Std.U64)
    (current initial : Slice Std.U64) (index left right rows width : Std.Usize)
    (currentView : current.val = written.flatten ++ old ++ after.flatten)
    (initialView : initial.val = original.flatten ++ old ++ after.flatten)
    (sameCount : written.length = original.length) (uniform : ∀ r ∈ written, r.length = width.val)
    (oldUniform : ∀ r ∈ original, r.length = width.val) (oldSize : old.length = width.val)
    (position : index.val = written.length) (positive : 0 < width.val)
    (leftIndex : left.val = 2*written.length) (rightIndex : right.val = 2*written.length+1)
    (bound : right.val < rows.val) (size : current.length = rows.val*width.val)
    (pair : NativeGoldCoefficientsQuery.Pair) (zero one : List Std.U64)
    (zeroWidth : pair.zero.width = width.val) (oneWidth : pair.one.width = width.val)
    (zeroWords : pair.zero.values = zero.map wireWord) (oneWords : pair.one.values = one.map wireWord) :
    let source := fun i : Std.Usize => (initial.val.slice (i.val*width.val) ((i.val+1)*width.val)).map wireWord
    ∃ (vector out : Slice Std.U64),
      (do let l ← statement.packed_at current left width
          let r ← statement.packed_at current right width
          packedComputeRow width.val zero one l.val r.val) = ok vector.val ∧
      vector.val.map wireWord = NativeGoldPackedFold.combine width.val pair (source left) (source right) ∧
      statement.packed_copy_row c current index width vector = ok out ∧
      out.val = (written ++ vector.val :: after).flatten := by
  obtain ⟨l,readL,lv⟩ := packed_live_operand written original (old ++ after.flatten) current initial left rows width
    (by simpa only [List.append_assoc] using currentView) (by simpa only [List.append_assoc] using initialView)
    sameCount uniform oldUniform (by omega) (by omega) size
  obtain ⟨r,readR,rv⟩ := packed_live_operand written original (old ++ after.flatten) current initial right rows width
    (by simpa only [List.append_assoc] using currentView) (by simpa only [List.append_assoc] using initialView)
    sameCount uniform oldUniform (by omega) bound size
  obtain ⟨words,ran,value⟩ := packed_compute_row_exact width.val pair zero one l.val r.val
    zeroWidth oneWidth zeroWords oneWords
  have wordCount : words.length = width.val := by
    simpa only [List.length_map,NativeGoldPackedFold.combine_length] using congrArg List.length value
  let vector : Slice Std.U64 := ⟨words,by rw [wordCount]; scalar_tac⟩
  obtain ⟨out,copied,contents⟩ := packed_copy_flat_rows c current vector index width written after old
    position positive uniform oldSize wordCount currentView
  exact ⟨vector,out,by simpa only [readL,readR,bind_tc_ok] using ran,
    by simpa only [lv,rv] using value,copied,contents⟩

private def packedRowIndex (k : Nat) : Std.Usize := ⟨BitVec.ofNat _ k⟩

/-- Execute the first k nonconstant row writes on the same allocation. -/
def packedLivePrefix (c : core.marker.Copy Std.U64) (width : Std.Usize)
    (zero one : List Std.U64) (initial : Slice Std.U64) : Nat → Result (Slice Std.U64)
  | 0 => ok initial
  | k+1 => do
    let current ← packedLivePrefix c width zero one initial k
    let words ← (do let left ← statement.packed_at current (packedRowIndex (2*k)) width
                    let right ← statement.packed_at current (packedRowIndex (2*k+1)) width
                    packedComputeRow width.val zero one left.val right.val)
    if cap : words.length ≤ Usize.max then
      statement.packed_copy_row c current (packedRowIndex k) width ⟨words,cap⟩
    else fail .panic

open FormalProof4FHE.HasteBoots in
theorem packed_live_prefix_exact (c : core.marker.Copy Std.U64) (rows width : Std.Usize)
    (initial : Slice Std.U64) (table : List (List Std.U64)) (positive : 0 < width.val)
    (layout : initial.val = table.flatten) (count : table.length = rows.val)
    (uniform : ∀ r ∈ table, r.length = width.val) (pair : NativeGoldCoefficientsQuery.Pair)
    (zero one : List Std.U64) (zw : pair.zero.width = width.val) (ow : pair.one.width = width.val)
    (zs : pair.zero.values = zero.map wireWord) (os : pair.one.values = one.map wireWord)
    (k : Nat) (fits : 2*k ≤ rows.val) :
    let source := fun i : Nat => (initial.val.slice (i*width.val) ((i+1)*width.val)).map wireWord
    ∃ out written, packedLivePrefix c width zero one initial k = ok out ∧
      out.val = (written ++ table.drop k).flatten ∧ written.length = k ∧
      (∀ r ∈ written, r.length = width.val) ∧
      written.map (List.map wireWord) = (List.range k).map (fun i =>
        NativeGoldPackedFold.combine width.val pair (source (2*i)) (source (2*i+1))) := by
  induction k with
  | zero => exact ⟨initial,[],rfl,by simpa using layout,rfl,by simp,rfl⟩
  | succ k ih =>
    obtain ⟨current,written,ran,view,wn,wu,model⟩ := ih (by omega)
    have inside : k < table.length := by omega
    have takeCount : (table.take k).length = k := by simp [Nat.min_eq_left (Nat.le_of_lt inside)]
    have orig : initial.val = ((table.take k) ++ table.drop k).flatten := by simpa using layout
    have oldSize := uniform table[k] (List.getElem_mem inside)
    have mainView := view
    rw [List.drop_eq_getElem_cons inside,List.flatten_append,List.flatten_cons] at mainView orig
    have room : 2*k+1 < 2^UScalarTy.Usize.numBits := by have := rows.hmax; omega
    have idx : (packedRowIndex k).val = k := Nat.mod_eq_of_lt (by omega)
    have li : (packedRowIndex (2*k)).val = 2*k := Nat.mod_eq_of_lt (by omega)
    have ri : (packedRowIndex (2*k+1)).val = 2*k+1 := Nat.mod_eq_of_lt room
    have dims : current.length = rows.val*width.val := by
      change current.val.length = _
      rw [view,uniform_flat_length _ width.val (by
        intro r hr
        rcases List.mem_append.mp hr with h | h
        · exact wu _ h
        · exact uniform _ (List.mem_of_mem_drop h))]
      simp only [List.length_append,List.length_drop,wn,count]
      congr 1; omega
    obtain ⟨v,next,computed,words,copy,data⟩ := packed_live_row_copy c written (table.take k)
      (table.drop (k+1)) table[k] current initial (packedRowIndex k) (packedRowIndex (2*k))
      (packedRowIndex (2*k+1)) rows width (by simpa only [List.append_assoc] using mainView)
      (by simpa only [List.append_assoc] using orig) (wn.trans takeCount.symm) wu
      (fun r h => uniform r (List.mem_of_mem_take h)) oldSize (idx.trans wn.symm) positive
      (by omega) (by omega) (by omega) dims pair zero one zw ow zs os
    have vlen : v.val.length = width.val := by
      simpa only [List.length_map,NativeGoldPackedFold.combine_length] using congrArg List.length words
    refine ⟨next,written ++ [v.val],?_,by simpa [List.append_assoc] using data,by simp [wn],?_,?_⟩
    · simp only [packedLivePrefix,ran,bind_tc_ok,computed,dite_eq_left v.property]
      exact copy
    · intro r hr
      rcases List.mem_append.mp hr with h | h
      · exact wu _ h
      · simpa only [List.mem_singleton.mp h] using vlen
    · simp only [List.map_append,List.map_cons,List.map_nil,model,List.range_succ]
      simp only [li,ri] at words
      simp [words]

def packedLiveFold (c : core.marker.Copy Std.U64) (rows width : Std.Usize)
    (zero one : List Std.U64) (initial : Slice Std.U64) : Result (Slice Std.U64) := do
  let retained ← statement.packed_remaining initial
  let out ← packedLivePrefix c width zero one initial (rows.val/2)
  ok (packedTruncatedView out retained)

open FormalProof4FHE.HasteBoots in
theorem packed_live_fold_exact (c : core.marker.Copy Std.U64) (rows width : Std.Usize)
    (initial : Slice Std.U64) (table : List (List Std.U64)) (positive : 0 < width.val)
    (layout : initial.val = table.flatten) (count : table.length = rows.val)
    (even : rows.val % 2 = 0) (uniform : ∀ r ∈ table, r.length = width.val)
    (pair : NativeGoldCoefficientsQuery.Pair) (zero one : List Std.U64)
    (zw : pair.zero.width = width.val) (ow : pair.one.width = width.val)
    (zs : pair.zero.values = zero.map wireWord) (os : pair.one.values = one.map wireWord) :
    let source := fun i : Nat => (initial.val.slice (i*width.val) ((i+1)*width.val)).map wireWord
    ∃ next, packedLiveFold c rows width zero one initial = ok next ∧
      next.val.map wireWord = ((List.range (rows.val/2)).map (fun i =>
        NativeGoldPackedFold.combine width.val pair (source (2*i)) (source (2*i+1)))).flatten := by
  let k := rows.val/2
  have fits : 2*k ≤ rows.val := by dsimp [k]; omega
  obtain ⟨out,written,loop,view,wn,wu,model⟩ := packed_live_prefix_exact c rows width initial table
    positive layout count uniform pair zero one zw ow zs os k fits
  have kl : (table.take k).length = k := by simp [Nat.min_eq_left (show k ≤ table.length by omega)]
  obtain ⟨retained,read,words,_⟩ := packed_remaining_rows initial (table.take k) (table.drop k) width.val
    (by simpa using layout) (by rw [List.length_drop,kl,count]; dsimp [k]; omega)
    (fun r h => uniform r (List.mem_of_mem_take h)) (fun r h => uniform r (List.mem_of_mem_drop h))
  dsimp [k] at loop
  refine ⟨packedTruncatedView out retained,by simp only [packedLiveFold,read,bind_tc_ok, loop],?_⟩
  rw [packed_truncate_view,words,kl,← wn,view,packed_truncate_flat_rows written _ width.val wu]
  exact (List.map_flatten ..).trans (congrArg List.flatten model)

/-- Compute from the cached first row once, then copy the resulting raw vector
into every retained row of the constant branch. -/
def packedConstantFold (c : core.marker.Copy Std.U64) (rows width : Std.Usize)
    (zero one : List Std.U64) (initial : Slice Std.U64) : Result (Slice Std.U64) := do
  let lanes := packedChunk initial width.val 0
  let words ← packedComputeRow width.val zero one lanes.val lanes.val
  if cap : words.length ≤ Usize.max then
    packedNextBuffer c width initial (List.replicate (rows.val/2) ⟨words,cap⟩)
  else fail .panic

open FormalProof4FHE.HasteBoots in
theorem packed_constant_fold_exact (c : core.marker.Copy Std.U64) (rows width : Std.Usize)
    (initial : Slice Std.U64) (table : List (List Std.U64)) (positive : 0 < width.val)
    (layout : initial.val = table.flatten) (count : table.length = rows.val)
    (even : rows.val % 2 = 0) (uniform : ∀ r ∈ table, r.length = width.val)
    (pair : NativeGoldCoefficientsQuery.Pair) (zero one : List Std.U64)
    (zw : pair.zero.width = width.val) (ow : pair.one.width = width.val)
    (zs : pair.zero.values = zero.map wireWord) (os : pair.one.values = one.map wireWord) :
    let lanes := (packedChunk initial width.val 0).val.map wireWord
    ∃ next, packedConstantFold c rows width zero one initial = ok next ∧
      next.val.map wireWord = (List.replicate (rows.val/2)
        (NativeGoldPackedFold.combine width.val pair lanes lanes)).flatten := by
  let lanes := packedChunk initial width.val 0
  obtain ⟨words,run,value⟩ := packed_compute_row_exact width.val pair zero one lanes.val lanes.val zw ow zs os
  have length : words.length = width.val := by
    simpa only [List.length_map,NativeGoldPackedFold.combine_length] using congrArg List.length value
  let v : Slice Std.U64 := ⟨words,by rw [length]; scalar_tac⟩
  let k := rows.val/2
  have kl : (table.take k).length = k := by
    simp [Nat.min_eq_left (show k ≤ table.length by dsimp [k]; omega)]
  obtain ⟨next,copied,data⟩ := packed_next_buffer_exact c width positive initial (table.take k) (table.drop k)
    (List.replicate k v) (by simpa using layout) (by rw [List.length_drop,kl,count]; dsimp [k]; omega)
    (by simp [kl]) (fun r h => uniform r (List.mem_of_mem_take h)) (fun r h => uniform r (List.mem_of_mem_drop h))
    (by intro r h; obtain rfl := List.eq_of_mem_replicate h; exact length)
  refine ⟨next,?_,?_⟩
  · change (do let result ← packedComputeRow width.val zero one lanes.val lanes.val
               if cap : result.length ≤ Usize.max then
                 packedNextBuffer c width initial (List.replicate k ⟨result,cap⟩)
               else fail .panic) = _
    rw [run,bind_tc_ok,dite_eq_left v.property]
    exact copied
  · rw [data,List.map_flatten]
    simpa only [List.map_replicate] using congrArg (fun row => (List.replicate k row).flatten) value

private theorem packed_partition {T : Type} (n width : Nat) (values : List T)
    (size : values.length = n*width) :
    ∃ rows : List (List T), rows.flatten = values ∧ rows.length = n ∧
      ∀ r ∈ rows, r.length = width := by
  induction n generalizing values with
  | zero =>
    have empty : values = [] := List.length_eq_zero_iff.mp (by simpa using size)
    exact ⟨[],empty.symm,rfl,by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at size
    obtain ⟨tail,data,count,uniform⟩ := ih (values.drop width) (by rw [List.length_drop,size]; omega)
    refine ⟨values.take width :: tail,by simp [data],by simp [count],?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | member
    · simp [Nat.min_eq_left (show width ≤ values.length by omega)]
    · exact uniform _ member

def packedDispatchedFold (c : core.marker.Copy Std.U64) (rows width : Std.Usize)
    (zero one : List Std.U64) (initial : Slice Std.U64) : Result (Slice Std.U64) := do
  let constant ← (List.range rows.val).allM (fun i => claim_compare.constant_cell
    statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
    (packedChunk initial width.val i) (packedChunk initial width.val 0))
  if constant then packedConstantFold c rows width zero one initial
  else packedLiveFold c rows width zero one initial

open FormalProof4FHE.HasteBoots in
theorem packed_dispatched_fold_exact (c : core.marker.Copy Std.U64) (rows width : Std.Usize)
    (initial : Slice Std.U64) (table : NativeGoldPackedFold.Table)
    (valid : NativeGoldPackedFold.validate table = true) (live : table.numVars ≠ 0)
    (stored : table.values = initial.val.map wireWord)
    (rowCount : rows.val = 2^table.numVars) (w : width.val = table.width)
    (pair : NativeGoldCoefficientsQuery.Pair) (zero one : List Std.U64)
    (zw : pair.zero.width = width.val) (ow : pair.one.width = width.val)
    (zs : pair.zero.values = zero.map wireWord) (os : pair.one.values = one.map wireWord) :
    ∃ next, packedDispatchedFold c rows width zero one initial = ok next ∧
      next.val.map wireWord = NativeGoldPackedFold.foldedValues table pair := by
  have shape := (NativeGoldPackedFold.validate_iff table).mp valid
  have positive : 0 < width.val := by rw [w]; omega
  have sz := shape.2.2.2
  rw [stored,List.length_map,← rowCount,← w] at sz
  obtain ⟨raw,data,count,uniform⟩ := packed_partition rows.val width.val initial.val sz
  have double : rows.val = 2^(table.numVars-1)*2 := by
    have step : table.numVars = (table.numVars-1)+1 := by omega
    conv_lhs => rw [rowCount,step,pow_succ]
  have even : rows.val % 2 = 0 := by omega
  have half : rows.val/2 = 2^(table.numVars-1) := by omega
  have scan := packed_flat_constant_scan initial table valid stored
  rw [← rowCount,← w] at scan
  unfold packedDispatchedFold
  rw [scan,bind_tc_ok]
  cases h : NativeGoldPackedFold.constant table with
  | true =>
    obtain ⟨next,run,words⟩ := packed_constant_fold_exact c rows width initial raw positive data.symm
      count even uniform pair zero one zw ow zs os
    refine ⟨next,run,?_⟩
    rw [words,w,packed_chunk_cell initial table valid stored 0 (by positivity),half]
    simp [NativeGoldPackedFold.foldedValues,h,List.ofFn_const]
  | false =>
    obtain ⟨next,run,words⟩ := packed_live_fold_exact c rows width initial raw positive data.symm
      count even uniform pair zero one zw ow zs os
    refine ⟨next,run,?_⟩
    rw [words,NativeGoldPackedFold.foldedValues]
    congr 1
    apply List.ext_getElem
    · simp [half]
    · intro i hi _
      have bound : i < rows.val/2 := by simpa using hi
      have cell (j : Nat) (hj : j < rows.val) :
          (initial.val.slice (j*width.val) ((j+1)*width.val)).map wireWord = NativeGoldPackedFold.cell table j := by
        rw [w]
        exact packed_chunk_cell initial table valid stored j (rowCount ▸ hj)
      simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,h,Bool.false_eq_true,ite_false]
      rw [cell _ (by omega),cell _ (by omega),w]

open FormalProof4FHE.HasteBoots in
def packedRawPair (width : Std.Usize) (coefficients : List Std.U64 × List Std.U64) :
    NativeGoldCoefficientsQuery.Pair :=
  ⟨⟨width.val,coefficients.1.map wireWord⟩,⟨width.val,coefficients.2.map wireWord⟩⟩

open FormalProof4FHE.HasteBoots in
private def packedQueryWords (query : List NativeGoldCoefficientsQuery.Pair) :
    List (List Std.U64 × List Std.U64) :=
  query.map (fun pair => (packedTerminalWords pair.zero.values,packedTerminalWords pair.one.values))

open FormalProof4FHE.HasteBoots in
/-- The ordered native words for the sampled matrices reconstruct the
original query, including both matrix widths. -/
theorem packed_query_words_exact (width : Std.Usize) (query : List NativeGoldCoefficientsQuery.Pair)
    (matrices : ∀ pair ∈ query, NativeGoldMatrix.validate pair.zero width.val = true ∧
      NativeGoldMatrix.validate pair.one width.val = true) :
    (packedQueryWords query).map (packedRawPair width) = query := by
  unfold packedQueryWords
  apply Eq.trans _ (List.map_id query)
  rw [List.map_map]
  apply List.map_congr_left
  intro pair member
  obtain ⟨zeroValid,oneValid⟩ := matrices pair member
  have zeroWidth := ((NativeGoldMatrix.validate_iff pair.zero width.val).mp zeroValid).2.1
  have oneWidth := ((NativeGoldMatrix.validate_iff pair.one width.val).mp oneValid).2.1
  change packedRawPair width (packedTerminalWords pair.zero.values,packedTerminalWords pair.one.values) = pair
  simp only [packedRawPair,packed_terminal_words_roundtrip,← zeroWidth]
  exact congrArg (fun w => NativeGoldCoefficientsQuery.Pair.mk pair.zero ⟨w,pair.one.values⟩)
    (zeroWidth.trans oneWidth.symm)

/-- The suffix passes the returned truncated slice directly to the next fold. -/
def packedBufferSuffix (c : core.marker.Copy Std.U64) (width : Std.Usize) :
    Slice Std.U64 → List (List Std.U64 × List Std.U64) → Result (Slice Std.U64)
  | buffer,[] => ok buffer
  | buffer,pair :: tail => do
    let rows := packedRowIndex (buffer.length / width.val)
    let next ← packedDispatchedFold c rows width pair.1 pair.2 buffer
    packedBufferSuffix c width next tail

open FormalProof4FHE.HasteBoots in
theorem packed_buffer_suffix_exact (c : core.marker.Copy Std.U64) (width : Std.Usize)
    (query : List (List Std.U64 × List Std.U64)) (buffer : Slice Std.U64)
    (table final : NativeGoldPackedFold.Table) (w : width.val = table.width)
    (stored : table.values = buffer.val.map wireWord)
    (success : NativeGoldPackedFold.loop table (query.map (packedRawPair width)) = some final) :
    ∃ out, packedBufferSuffix c width buffer query = ok out ∧ out.val.map wireWord = final.values := by
  induction query generalizing buffer table with
  | nil =>
    have same : table = final := Option.some.inj success
    exact ⟨buffer,rfl,stored.symm.trans (congrArg NativeGoldPackedFold.Table.values same)⟩
  | cons pair tail ih =>
    obtain ⟨middle,folded,rest⟩ := Option.bind_eq_some_iff.mp success
    have step : NativeGoldPackedFold.fold table (packedRawPair width pair) = some middle := folded
    unfold NativeGoldPackedFold.fold at step
    split at step
    next guard =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at guard
      have valid := guard.1.1.1
      have live := guard.2
      have shape := (NativeGoldPackedFold.validate_iff table).mp valid
      have sz := shape.2.2.2
      rw [stored,List.length_map,← w] at sz
      have positive : 0 < width.val := by rw [w]; omega
      have divide : buffer.length / width.val = 2^table.numVars := by
        change buffer.val.length / width.val = _
        rw [sz,Nat.mul_div_cancel _ positive]
      have cap : buffer.length < 2^UScalarTy.Usize.numBits := by have := buffer.length_ineq; scalar_tac
      have bound := Nat.div_le_self buffer.length width.val
      have rows : (packedRowIndex (buffer.length/width.val)).val = 2^table.numVars :=
        (Nat.mod_eq_of_lt (by omega)).trans divide
      obtain ⟨next,run,result⟩ := packed_dispatched_fold_exact c _ width buffer table valid live stored rows w
        (packedRawPair width pair) pair.1 pair.2 rfl rfl rfl rfl
      cases Option.some.inj step
      obtain ⟨out,finish,words⟩ := ih next ⟨table.numVars-1,table.width,NativeGoldPackedFold.foldedValues table (packedRawPair width pair)⟩ w result.symm rest
      exact ⟨out,by simp only [packedBufferSuffix,run,bind_tc_ok,finish],words⟩
    next => contradiction

open FormalProof4FHE.HasteBoots in
/-- The extracted in-place fold supplies the actual words of a successful
packed table evaluation, including the public key-switch mask and target. -/
theorem packed_buffer_evaluate_exact (table : NativeGoldPackedFold.Table)
    (query : List NativeGoldCoefficientsQuery.Pair) (expected : List NativeFieldRepresentation.GoldWord)
    (success : NativeGoldPackedFold.evaluate table query = some expected)
    (c : core.marker.Copy Std.U64) (width : Std.Usize) (w : width.val = table.width)
    (coefficients : List (List Std.U64 × List Std.U64))
    (pairs : coefficients.map (packedRawPair width) = query) (input : Slice Std.U64)
    (stored : input.val.map wireWord = table.values) :
    ∃ output, packedBufferSuffix c width input coefficients = ok output ∧ output.val.map wireWord = expected := by
  unfold NativeGoldPackedFold.evaluate at success
  split at success
  · obtain ⟨final,loop,finished⟩ := Option.map_eq_some_iff.mp success
    rw [← pairs] at loop
    obtain ⟨output,ran,words⟩ := packed_buffer_suffix_exact c width coefficients input table final w stored.symm loop
    exact ⟨output,ran,words.trans finished⟩
  · contradiction

open FormalProof4FHE.HasteBoots NativeGoldNttRelationWire NativeGoldNttRelationData in
/-- A prepared NTT response is the exact buffer returned by the extracted
packed evaluator for the same native row and compression matrices. -/
theorem ntt_compressed_buffer_exact (shape : Shape)
    (compression : List NativeGoldCoefficientsQuery.Pair) (row response : NativeLookupRequestWire.Row)
    (computed : compressedValue shape compression row = some response)
    (copy : core.marker.Copy Std.U64) (width : Std.Usize) (widthValue : width.val = shape.width.val)
    (matrices : ∀ pair ∈ compression, NativeGoldMatrix.validate pair.zero width.val = true ∧
      NativeGoldMatrix.validate pair.one width.val = true)
    (input : Slice Std.U64) (stored : input.val.map wireWord = row.val) :
    ∃ output, packedBufferSuffix copy width input (packedQueryWords compression) = ok output ∧
      output.val.map wireWord = response.val := by
  obtain ⟨expected,evaluated,encoded⟩ := Option.bind_eq_some_iff.mp computed
  have responseWords := vector_spec _ _ encoded
  obtain ⟨output,ran,words⟩ := packed_buffer_evaluate_exact _ compression expected evaluated
    copy width widthValue (packedQueryWords compression) (packed_query_words_exact width compression matrices)
    input stored
  exact ⟨output,ran,words.trans responseWords.symm⟩

open FormalProof4FHE.HasteBoots NativeGoldNttRelationWire NativeGoldNttRelationData in
private theorem ntt_compressed_buffer_rows (shape : Shape)
    (compression : List NativeGoldCoefficientsQuery.Pair) (copy : core.marker.Copy Std.U64)
    (width : Std.Usize) (widthValue : width.val = shape.width.val)
    (matrices : ∀ pair ∈ compression, NativeGoldMatrix.validate pair.zero width.val = true ∧
      NativeGoldMatrix.validate pair.one width.val = true)
    (rows responses : List NativeLookupRequestWire.Row) (inputs : List (Slice Std.U64))
    (stored : List.Forall₂ (fun input row => input.val.map wireWord = row.val) inputs rows)
    (computed : List.Forall₂ (fun row response => compressedValue shape compression row = some response)
      rows responses) :
    List.Forall₂ (fun input response => ∃ output,
      packedBufferSuffix copy width input (packedQueryWords compression) = ok output ∧
        output.val.map wireWord = response.val) inputs responses := by
  induction stored generalizing responses with
  | nil =>
      cases computed
      exact .nil
  | cons head tail ih =>
      cases computed with
      | cons evaluated rest =>
          exact .cons (ntt_compressed_buffer_exact shape compression _ _ evaluated copy width widthValue
            matrices _ head) (ih _ rest)

open FormalProof4FHE.HasteBoots NativeGoldNttRelationWire NativeGoldNttRelationData in
/-- In both native batch openings, each response can be supplied by the
checked packed evaluator without changing the prepared response words. -/
theorem prepared_ntt_native_responses (target : System.Platform.numBits = 64) (shape : Shape)
    (proof : Proof) (points : List (List NativeFieldRepresentation.GoldWord))
    (compression : List NativeGoldCoefficientsQuery.Pair) (obligations : Obligations)
    (prepared : calibratedNttPrepare target shape proof points compression = some obligations)
    (copy : core.marker.Copy Std.U64) (width : Std.Usize) (widthValue : width.val = shape.width.val)
    (matrices : ∀ pair ∈ compression, NativeGoldMatrix.validate pair.zero width.val = true ∧
      NativeGoldMatrix.validate pair.one width.val = true)
    (co ev : List (Slice Std.U64))
    (coefficients : List.Forall₂ (fun input row => input.val.map wireWord = row.val) co proof.coefficients.val)
    (evaluations : List.Forall₂ (fun input row => input.val.map wireWord = row.val) ev proof.evaluations.val) :
    let computed := fun (input : Slice Std.U64) (response : NativeLookupRequestWire.Row) => ∃ output,
      packedBufferSuffix copy width input (packedQueryWords compression) = ok output ∧
        output.val.map wireWord = response.val
    List.Forall₂ computed co obligations.coefficients.val ∧
      List.Forall₂ computed ev obligations.evaluations.val := by
  rw [calibrated_ntt_prepare_exact] at prepared
  obtain ⟨_,coValues,evValues⟩ := prepare_spec shape proof points compression obligations prepared
  exact ⟨ntt_compressed_buffer_rows shape compression copy width widthValue matrices _ _ _
    coefficients coValues,
    ntt_compressed_buffer_rows shape compression copy width widthValue matrices _ _ _
    evaluations evValues⟩

open FormalProof4FHE.HasteBoots in
/-- A checked table and query produce an actual folded buffer with the
modeled values. Each suffix step preserves table validity and width. -/
theorem packed_buffer_evaluate_checked (table : NativeGoldPackedFold.Table)
    (query : List NativeGoldCoefficientsQuery.Pair) (valid : NativeGoldPackedFold.validate table = true)
    (arity : query.length = table.numVars)
    (matrices : ∀ pair ∈ query, NativeGoldMatrix.validate pair.zero table.width = true ∧
      NativeGoldMatrix.validate pair.one table.width = true)
    (c : core.marker.Copy Std.U64) (width : Std.Usize) (w : width.val = table.width)
    (coefficients : List (List Std.U64 × List Std.U64))
    (pairs : coefficients.map (packedRawPair width) = query) (input : Slice Std.U64)
    (stored : input.val.map wireWord = table.values) :
    ∃ output, packedBufferSuffix c width input coefficients = ok output ∧
      NativeGoldPackedFold.evaluate table query = some (output.val.map wireWord) := by
  have total (table : NativeGoldPackedFold.Table) (query : List NativeGoldCoefficientsQuery.Pair)
      (valid : NativeGoldPackedFold.validate table = true) (arity : query.length = table.numVars)
      (matrices : ∀ pair ∈ query, NativeGoldMatrix.validate pair.zero table.width = true ∧
        NativeGoldMatrix.validate pair.one table.width = true) :
      ∃ final, NativeGoldPackedFold.loop table query = some final := by
    induction query generalizing table with
    | nil => exact ⟨table,rfl⟩
    | cons pair rest ih =>
      obtain ⟨zero,one⟩ := matrices pair List.mem_cons_self
      have positive : table.numVars ≠ 0 := by simp only [List.length_cons] at arity; omega
      let next : NativeGoldPackedFold.Table :=
        ⟨table.numVars-1,table.width,NativeGoldPackedFold.foldedValues table pair⟩
      have folded : NativeGoldPackedFold.fold table pair = some next :=
        NativeGoldPackedFold.fold_success table pair valid zero one positive
      obtain ⟨checked,remaining,sameWidth⟩ := NativeGoldPackedFold.fold_spec table next pair folded
      obtain ⟨out,ran⟩ := ih next checked (by simp only [List.length_cons] at arity; omega) (by
        intro item member
        rw [sameWidth]
        exact matrices item (List.mem_cons_of_mem _ member))
      exact ⟨out,by simp only [NativeGoldPackedFold.loop,folded,Option.bind_some,ran]⟩
  obtain ⟨final,loop⟩ := total table query valid arity matrices
  have evaluated : NativeGoldPackedFold.evaluate table query = some final.values := by
    simp only [NativeGoldPackedFold.evaluate,valid,arity,decide_true,Bool.true_and,ite_true,loop,Option.map_some]
  obtain ⟨output,ran,words⟩ := packed_buffer_evaluate_exact table query final.values evaluated
    c width w coefficients pairs input stored
  exact ⟨output,ran,by rw [words,evaluated]⟩

open FormalProof4FHE.HasteBoots in
theorem packed_buffer_claim_verdict {C : Type} (params : NativeBrakedownContext.Parameters C)
    (query : NativeGoldPcsWire.Query) (response : List NativeFieldRepresentation.GoldWord)
    (claimed : NativeLookupRequestWire.Row) (value initial : Slice Std.U64)
    (c : core.marker.Copy Std.U64) (width : Std.Usize) (w : width.val = params.width.val)
    (coefficients : List (List Std.U64 × List Std.U64))
    (pairs : coefficients.map (packedRawPair width) = query.models.drop params.leftVariables.val)
    (input : initial.val.map wireWord = NativeGoldPcsArithmetic.transpose params.width.val
      (2^(params.numVariables.val-params.leftVariables.val)) response)
    (claimWords : claimed.val = value.val.map wireWord)
    (expected : List NativeFieldRepresentation.GoldWord)
    (success : NativeGoldPcsArithmetic.finish params.numVariables.val params.width.val params.leftVariables.val
      query.models response = some expected) :
    (do let out ← packedBufferSuffix c width initial coefficients
        claim_compare.mismatch statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
          ⟨out.val,out.property⟩ value) =
      ok (decide (NativeGoldPcsClaim.verify params query response claimed ≠ .ok ())) := by
  have run := success
  unfold NativeGoldPcsArithmetic.finish at run
  split at run
  next =>
    dsimp only at run
    split at run
    next =>
      unfold NativeGoldPackedFold.evaluate at run
      split at run
      next =>
        obtain ⟨final,loop,finished⟩ := Option.map_eq_some_iff.mp run
        rw [← pairs] at loop
        obtain ⟨out,ran,words⟩ := packed_buffer_suffix_exact c width coefficients initial _ final w input.symm loop
        rw [ran,bind_tc_ok]
        apply single_claim_verdict _ _ _ _ _ _ claimWords
        rw [success]
        exact congrArg some (words.trans finished).symm
      next => contradiction
    next => contradiction
  next => contradiction

private theorem packed_map_reads {A B : Type} (indices : List A) (read : A → Result B)
    (value : A → B) (exactRead : ∀ i, read i = ok (value i)) :
    indices.mapM read = ok (indices.map value) := by
  induction indices with
  | nil => rfl
  | cons i rest ih => simp [List.mapM_cons,exactRead,ih,pure]

def packedResponseBuffer (c : core.marker.Copy Std.U64) (response : Slice Std.U64)
    (width cols : Std.Usize) : Result (Slice Std.U64) := do
  let rows ← (List.finRange cols.val).mapM (fun right =>
    (List.finRange width.val).mapM (fun lane => claim_compare.response_cell c response
      (Usize.ofNatCore lane.val (lane.isLt.trans width.hmax)) cols
      (Usize.ofNatCore right.val (right.isLt.trans cols.hmax))))
  if cap : rows.flatten.length ≤ Usize.max then ok ⟨rows.flatten,cap⟩ else fail .panic

open FormalProof4FHE.HasteBoots in
theorem packed_response_buffer_exact (c : core.marker.Copy Std.U64) (response : Slice Std.U64)
    (width cols : Std.Usize) (size : response.length = width.val*cols.val) :
    ∃ out, packedResponseBuffer c response width cols = ok out ∧
      out.val.map wireWord = NativeGoldPcsArithmetic.transpose width.val cols.val (response.val.map wireWord) := by
  obtain ⟨cells,reads,model⟩ := single_finish_transpose c response width cols size
  let rows := List.ofFn (fun right => List.ofFn (cells right))
  have run := packed_map_reads (List.finRange cols.val) _ (fun right => List.ofFn (cells right))
    (fun right => (packed_map_reads (List.finRange width.val) _ _ (reads right)).trans
      (congrArg Result.ok (List.ofFn_eq_map.symm)))
  have cap : rows.flatten.length ≤ Usize.max := by
    have bound : response.length ≤ Usize.max := response.length_ineq
    rw [size] at bound
    simpa [rows,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm] using bound
  refine ⟨⟨rows.flatten,cap⟩,?_,?_⟩
  · unfold packedResponseBuffer
    rw [run,bind_tc_ok,← List.ofFn_eq_map]
    exact dite_eq_left cap
  · simpa only [rows,List.map_flatten,List.map_ofFn,Function.comp_def] using model

open FormalProof4FHE.HasteBoots in
theorem packed_response_claim_verdict {C : Type} (params : NativeBrakedownContext.Parameters C)
    (query : NativeGoldPcsWire.Query) (response value : Slice Std.U64) (claimed : NativeLookupRequestWire.Row)
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize) (w : width.val = params.width.val)
    (right : cols.val = 2^(params.numVariables.val-params.leftVariables.val))
    (size : response.length = width.val*cols.val) (coefficients : List (List Std.U64 × List Std.U64))
    (pairs : coefficients.map (packedRawPair width) = query.models.drop params.leftVariables.val)
    (claimWords : claimed.val = value.val.map wireWord) (expected : List NativeFieldRepresentation.GoldWord)
    (success : NativeGoldPcsArithmetic.finish params.numVariables.val params.width.val params.leftVariables.val
      query.models (response.val.map wireWord) = some expected) :
    (do let initial ← packedResponseBuffer c response width cols
        let out ← packedBufferSuffix c width initial coefficients
        claim_compare.mismatch statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
          ⟨out.val,out.property⟩ value) =
      ok (decide (NativeGoldPcsClaim.verify params query (response.val.map wireWord) claimed ≠ .ok ())) := by
  obtain ⟨initial,run,input⟩ := packed_response_buffer_exact c response width cols size
  rw [run,bind_tc_ok]
  rw [w,right] at input
  exact packed_buffer_claim_verdict params query _ claimed value initial c width w coefficients pairs input
    claimWords expected success

open FormalProof4FHE.HasteBoots in
/-- On a prepared batch, the extracted response transpose, suffix fold and
claim comparison return the rejection bit for the original query index. -/
theorem prepared_batch_extracted_claim_verdict (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (index : Fin work.binding.queries.val.length) (loaded claimed : NativeLookupRequestWire.Row)
    (responseAt : ctx.opening.evaluations.val[
      (NativeGoldQueryGroups.group ctx.parameters.leftVariables.val work.binding.queries index).val]? = some loaded)
    (claimAt : work.binding.values.val[index.val]? = some claimed)
    (response value : Slice Std.U64) (responseWords : loaded.val = response.val.map wireWord)
    (claimWords : claimed.val = value.val.map wireWord)
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val))
    (coefficients : List (List Std.U64 × List Std.U64))
    (pairs : coefficients.map (packedRawPair width) =
      (work.binding.queries.val.get index).models.drop ctx.parameters.leftVariables.val) :
    (do let initial ← packedResponseBuffer c response width cols
        let out ← packedBufferSuffix c width initial coefficients
        claim_compare.mismatch statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
          ⟨out.val,out.property⟩ value) =
      ok (decide (NativeGoldBatchPcsProgram.claim ctx.parameters work.binding ctx.opening index ≠ .ok ())) := by
  obtain ⟨stored,declared,result,storedAt,declaredAt,finished,verdict⟩ :=
    prepared_batch_claim_finish ctx world work prepared index
  have storedEq : stored = loaded := Option.some.inj (storedAt.symm.trans responseAt)
  have claimedEq : declared = claimed := Option.some.inj (declaredAt.symm.trans claimAt)
  subst stored
  subst declared
  have readSize : loaded.val.length = ctx.parameters.width.val * 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val) := by
    unfold NativeGoldPcsArithmetic.finish at finished
    split at finished
    · dsimp only at finished
      split at finished
      · assumption
      · contradiction
    · contradiction
  have size : response.length = width.val*cols.val := by
    rw [w,right,show response.length = (response.val.map wireWord).length by simp,← responseWords]
    exact readSize
  rw [responseWords] at finished
  rw [packed_response_claim_verdict ctx.parameters _ response value claimed c width cols w right size
    coefficients pairs claimWords result finished,verdict,NativeGoldPcsClaim.verify,finished]
  by_cases equal : NativeGoldPcsClaim.equal result claimed.val = true <;> simp [equal]

/-- Check a batch claim against its selected response and value. -/
def checkBatchClaimOperands {Q R V : Type}
    (responseWords : R → Slice Std.U64) (valueWords : V → Slice Std.U64)
    (coefficients : Q → List (List Std.U64 × List Std.U64))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize) (operands : Q × R × V) :
    Result (core.result.Result Unit String) := do
  let (query, response, value) := operands
  let initial ← packedResponseBuffer c (responseWords response) width cols
  let out ← packedBufferSuffix c width initial (coefficients query)
  let bad ← claim_compare.mismatch statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
    ⟨out.val, out.property⟩ (valueWords value)
  ok (if bad then .Err "incorrect batch opening value" else .Ok () : core.result.Result Unit String)

/-- Run one original claim using the operand selector called by the Rust verifier. -/
def selectedBatchClaim {Q R V : Type}
    (queries : Slice Q) (responses : Slice R) (values : Slice V) (groups : Slice Std.Usize)
    (responseWords : R → Slice Std.U64) (valueWords : V → Slice Std.U64)
    (coefficients : Q → List (List Std.U64 × List Std.U64))
    (c : core.marker.Copy Std.U64) (width cols index : Std.Usize) :
    Result (core.result.Result Unit String) := do
  let operands ← statement.batch_claim_operands queries responses values groups index
  checkBatchClaimOperands responseWords valueWords coefficients c width cols operands

open FormalProof4FHE.HasteBoots in
/-- Compare the actual selected response and value using the right suffix of
the selected query. No second lookup or modeled response buffer is needed. -/
theorem prepared_batch_selected_claim_verdict {Q R V : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (queries : Slice Q) (responses : Slice R) (values : Slice V) (groups : Slice Std.Usize)
    (queryModel : Q → NativeGoldPcsWire.Query) (responseModel : R → NativeLookupRequestWire.Row)
    (valueModel : V → NativeLookupRequestWire.Row)
    (queriesAt : queries.val.map queryModel = work.binding.queries.val)
    (responsesAt : responses.val.map responseModel = ctx.opening.evaluations.val)
    (valuesAt : values.val.map valueModel = work.binding.values.val)
    (groupsAt : groups.val.map UScalar.val = (BatchGrouping.compute
      (NativeGoldQueryGroups.keys ctx.parameters.leftVariables.val work.binding.queries)).2)
    (responseWords : R → Slice Std.U64) (valueWords : V → Slice Std.U64)
    (coefficients : Q → List (List Std.U64 × List Std.U64))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (responseExact : ∀ response, (responseModel response).val = (responseWords response).val.map wireWord)
    (valueExact : ∀ value, (valueModel value).val = (valueWords value).val.map wireWord)
    (coefficientsExact : ∀ query ∈ queries.val, (coefficients query).map (packedRawPair width) =
      (queryModel query).models.drop ctx.parameters.leftVariables.val)
    (index : Std.Usize) (slot : Fin work.binding.queries.val.length) (indexAt : index.val = slot.val) :
    selectedBatchClaim queries responses values groups responseWords valueWords coefficients c width cols index =
      ok (if NativeGoldBatchPcsProgram.claim ctx.parameters work.binding ctx.opening slot = .ok ()
        then .Ok () else .Err "incorrect batch opening value") := by
  obtain ⟨query, response, value, queryMember, queryAt, responseAt, valueAt, selected⟩ :=
    prepared_batch_claim_operands_exact ctx world work prepared queries responses values
      queryModel responseModel valueModel groups index slot indexAt queriesAt responsesAt valuesAt groupsAt
  have pairs := coefficientsExact query queryMember
  rw [queryAt] at pairs
  have compared := prepared_batch_extracted_claim_verdict ctx world work prepared slot
    (responseModel response) (valueModel value) responseAt valueAt (responseWords response)
    (valueWords value) (responseExact response) (valueExact value) c width cols w right (coefficients query) pairs
  rw [selectedBatchClaim, selected, bind_tc_ok, checkBatchClaimOperands]
  have evaluated := congrArg (fun result : Result Bool => do
    let bad ← result
    ok (if bad then .Err "incorrect batch opening value" else .Ok () : core.result.Result Unit String))
    compared
  simp only [bind_assoc_eq, bind_tc_ok] at evaluated
  by_cases valid : NativeGoldBatchPcsProgram.claim ctx.parameters work.binding ctx.opening slot = .ok () <;>
    simpa [valid] using evaluated

/-- The native last loop checks the stored group response for each original
claim and stops at the first mismatch. -/
private def batchClaimLoop {Index : Type} (compare : Index → Result Bool) : List Index → Result Bool
  | [] => ok true
  | i :: rest => do
    let mismatch ← compare i
    if mismatch then ok false else batchClaimLoop compare rest

open FormalProof4FHE.HasteBoots in
private theorem batchClaimLoop_agrees (params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (binding : NativeGoldBatchBinding.Bound) (opening : NativeGoldBatchOpening.Opening)
    (compare : Fin binding.queries.val.length → Result Bool)
    (checked : ∀ i, compare i = ok (decide
      (NativeGoldBatchPcsProgram.claim params binding opening i ≠ .ok ())))
    (indices : List (Fin binding.queries.val.length)) :
    batchClaimLoop compare indices = ok (decide (NativeGoldBatchPcsProgram.claims params binding opening indices = .ok ())) := by
  induction indices with
  | nil => rfl
  | cons first rest ih =>
    cases observed : NativeGoldBatchPcsProgram.claim params binding opening first with
    | ok value =>
      cases value
      simp [batchClaimLoop,checked,observed,bind_tc_ok,NativeGoldBatchPcsProgram.claims,ih]
    | error reason =>
      simp [batchClaimLoop,checked,observed,bind_tc_ok,NativeGoldBatchPcsProgram.claims]

open FormalProof4FHE.HasteBoots in
theorem batch_original_claim_loop_verdict (params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (binding : NativeGoldBatchBinding.Bound) (opening : NativeGoldBatchOpening.Opening)
    (compare : Fin binding.queries.val.length → Result Bool)
    (checked : ∀ i, compare i = ok (decide
      (NativeGoldBatchPcsProgram.claim params binding opening i ≠ .ok ()))) :
    batchClaimLoop compare (List.finRange binding.queries.val.length) =
      ok (decide (NativeGoldBatchPcsProgram.finish params binding opening = .ok ())) :=
  batchClaimLoop_agrees params binding opening compare checked _

open FormalProof4FHE.HasteBoots in
private def batchNativeRow (target : System.Platform.numBits = 64) (row : NativeLookupRequestWire.Row) :
    Slice Std.U64 :=
  ⟨row.val.map (fun word => ⟨BitVec.ofFin word⟩),by
    rw [List.length_map]
    have cap := Usize.max_succ_eq_pow
    rw [target] at cap
    have bound := row.property
    omega⟩

open FormalProof4FHE.HasteBoots in
private theorem batchNativeWords (words : List NativeFieldRepresentation.GoldWord) :
    (words.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))).map wireWord = words := by
  rw [List.map_map]
  exact List.map_id _

open FormalProof4FHE.HasteBoots in
private theorem batchPackedRawPairs (width : Std.Usize) (pairs : List NativeGoldCoefficientsQuery.Pair)
    (valid : NativeGoldMatrixWeights.QueryValid width.val pairs) :
    (pairs.map (fun pair =>
      (pair.zero.values.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64)),
        pair.one.values.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))))).map (packedRawPair width) =
        pairs := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id pairs]
  apply List.map_congr_left
  intro pair member
  obtain ⟨zero,one⟩ := valid pair member
  have zw := (NativeGoldMatrix.validate_iff _ _).mp zero |>.2.1
  have ow := (NativeGoldMatrix.validate_iff _ _).mp one |>.2.1
  change (⟨⟨width.val,(_ : List Std.U64).map wireWord⟩,⟨width.val,(_ : List Std.U64).map wireWord⟩⟩ :
    NativeGoldCoefficientsQuery.Pair) = pair
  rw [batchNativeWords,batchNativeWords]
  clear valid member zero one
  cases pair with
  | mk zero one => cases zero; cases one; simp_all

open FormalProof4FHE.HasteBoots in
private noncomputable def preparedBatchComparison (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared)
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (i : Fin work.binding.queries.val.length) : Result Bool := do
  let group := NativeGoldQueryGroups.group ctx.parameters.leftVariables.val work.binding.queries i
  let empty : NativeLookupRequestWire.Row := ⟨[],by decide⟩
  let response := batchNativeRow target (ctx.opening.evaluations.val[group.val]?.getD empty)
  let claimed := batchNativeRow target (work.binding.values.val[i.val]?.getD empty)
  let coefficients := ((work.binding.queries.val.get i).models.drop ctx.parameters.leftVariables.val).map
    (fun pair => (pair.zero.values.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64)),
      pair.one.values.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))))
  let initial ← packedResponseBuffer c response width cols
  let out ← packedBufferSuffix c width initial coefficients
  claim_compare.mismatch statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
    ⟨out.val,out.property⟩ claimed

open FormalProof4FHE.HasteBoots in
/-- Each prepared native comparison returns the modeled claim mismatch bit. -/
theorem prepared_batch_comparison_exact (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val))
    (index : Fin work.binding.queries.val.length) :
    preparedBatchComparison target ctx work c width cols index = ok (decide
      (NativeGoldBatchPcsProgram.claim ctx.parameters work.binding ctx.opening index ≠ .ok ())) := by
  obtain ⟨loaded,claimed,_,responseAt,claimAt,_,_⟩ := prepared_batch_claim_finish ctx world work prepared index
  have valid := NativeGoldBatchPcsProgram.prepared_query_valid ctx world work prepared index
  have pairs := batchPackedRawPairs width ((work.binding.queries.val.get index).models.drop ctx.parameters.leftVariables.val)
    (fun pair member => by rw [w]; exact valid pair (List.mem_of_mem_drop member))
  unfold preparedBatchComparison
  dsimp only
  rw [responseAt,claimAt]
  exact prepared_batch_extracted_claim_verdict ctx world work prepared index loaded claimed responseAt claimAt
    (batchNativeRow target loaded) (batchNativeRow target claimed)
    (batchNativeWords loaded.val).symm (batchNativeWords claimed.val).symm c width cols w right _ pairs

open FormalProof4FHE.HasteBoots in
theorem prepared_batch_claim_loop_exact (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val)) :
    batchClaimLoop (preparedBatchComparison target ctx work c width cols) (List.finRange work.binding.queries.val.length) =
      ok (decide (NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ())) :=
  batch_original_claim_loop_verdict _ _ _ _ (prepared_batch_comparison_exact target ctx world work prepared c width cols w right)

open FormalProof4FHE.HasteBoots in
/-- A prepared batch with accepted columns reaches the extracted suffix
loop and returns the modeled acceptance bit for every original claim. -/
theorem prepared_batch_suffix_verdict {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest M work.jobs.length)
    (columns : HashWorkerPool.allAccepted pool.workers = true)
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val)) :
    batchClaimLoop (preparedBatchComparison target ctx work c width cols) (List.finRange work.binding.queries.val.length) =
      ok true ↔ NativeGoldBatchPcsProgram.status ctx work pool = .accepted work.sample.transcript := by
  rw [prepared_batch_claim_loop_exact target ctx world work prepared c width cols w right, Result.ok.injEq, decide_eq_true_eq,
    NativeGoldBatchPcsProgram.status_accepted ctx work pool work.sample.transcript]
  simp only [columns,true_and,and_true]

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- For each job of an actual prepared batch, the native array checks use
the verified sizes and preserve the hash-cache replay verdict. -/
theorem prepared_batch_worker_verdict (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (slot : Fin work.jobs.length) (cache : (InputIndexedOracle.Input →ₒ NativeRootMessage.Digest).QueryCache)
    (auth : Bool)
    (observed : simulateQ cache.toPartialImpl (NativeGoldColumnWorker.authentication work.geometry.height
      (work.jobs.get slot).index work.root (work.jobs.get slot).column) = some auth) :
    let job := work.jobs.get slot
    let words := fun raw : List NativeFieldRepresentation.GoldWord =>
      raw.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
    let groups := work.groups.map (fun pair => (words pair.1,words pair.2))
    ∃ verdict, (if auth then (List.range work.width).allM (fun lane => (List.range work.geometry.blockWidth).allM
      (batchRawCoordinate work.geometry (words work.random) (words work.test)
        (words job.column.values.val) groups job.index lane)) else ok false) = ok verdict ∧
      simulateQ cache.toPartialImpl (NativeGoldBatchPcsProgram.workers work slot) = some verdict := by
  let job := work.jobs.get slot
  let words := fun raw : List NativeFieldRepresentation.GoldWord =>
    raw.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
  let groups := work.groups.map (fun pair => (words pair.1,words pair.2))
  obtain ⟨layout,bounded,randomSize,testSize,columnSize,groupSizes⟩ :=
    prepared_batch_worker_shape ctx world work prepared tables message block blowup constructed job (List.get_mem _ _)
  have rawSizes : ∀ group ∈ groups,
      group.1.length = work.width*work.geometry.rows ∧ group.2.length = work.width*work.geometry.stride := by
    intro group member
    obtain ⟨pair,inGroups,rfl⟩ := List.mem_map.mp member
    simpa only [words,List.length_map] using groupSizes pair inGroups
  have groupWords : batchGroupWords groups = work.groups := by
    unfold batchGroupWords
    dsimp only [groups]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id work.groups]
    apply List.map_congr_left
    intro pair _
    change ((words pair.1).map wireWord,(words pair.2).map wireWord) = pair
    rw [batchNativeWords,batchNativeWords]
  obtain ⟨verdict,loop,worker⟩ := batch_authenticated_worker work.geometry (words work.random) (words work.test)
    (words job.column.values.val) groups work.width job.index layout bounded
    (by simpa only [words,List.length_map] using randomSize)
    (by simpa only [words,List.length_map] using testSize)
    (by simpa only [words,List.length_map] using columnSize) rawSizes
    work.root job.column (batchNativeWords _).symm cache auth observed
  refine ⟨verdict,loop,?_⟩
  rw [batchNativeWords,batchNativeWords,groupWords] at worker
  exact worker

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- The observed hash history replays the extracted operations of every
finished batch callback, including callbacks that returned a rejection. -/
theorem prepared_batch_finished_column_replay {M : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (fuel : Nat) (memory : M) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (completion : NativeGoldBatchPcsProgram.Completion M work.jobs.length)
    (executed : (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world).run.1 =
      .completed work completion)
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (history : List NativeTranscript.Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world).run.2.Sublist history)
    (slot : Fin work.jobs.length) (verdict : Bool)
    (finished : completion.pool.workers slot = pure verdict) :
    let job := work.jobs.get slot
    let words := fun raw : List NativeFieldRepresentation.GoldWord =>
      raw.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
    let groups := work.groups.map (fun pair => (words pair.1,words pair.2))
    ∃ auth, simulateQ (JointHashCache.project history).cache.toPartialImpl
      (NativeGoldColumnWorker.authentication work.geometry.height job.index work.root job.column) = some auth ∧
    (if auth then (List.range work.width).allM (fun lane => (List.range work.geometry.blockWidth).allM
      (batchRawCoordinate work.geometry (words work.random) (words work.test)
        (words job.column.values.val) groups job.index lane)) else ok false) = ok verdict := by
  let origin := NativeGoldBatchPcsProgram.completed_origin ctx choose fuel memory world work completion executed
  let cache := (JointHashCache.project history).cache
  let job := work.jobs.get slot
  have known : CausalHashWorkerPool.Known cache
      (OracleProgram.run (CausalHashWorkerPool.program (choose work) fuel (NativeGoldBatchPcsProgram.workers work)
        memory) world).run.2 := by
    intro input digest member
    apply NativeHashOracleBridge.cache_known world _ truthful input digest
    apply observed.subset
    rw [origin.log]
    exact List.mem_append_right _ member
  have replay := CausalHashWorkerPool.program_replays (choose work) fuel
    (NativeGoldBatchPcsProgram.workers work) memory world cache known slot
  rw [← origin.pool,finished,simulateQ_pure] at replay
  have read := replay
  change simulateQ cache.toPartialImpl
    (NativeGoldBatchColumnWorker.worker work.geometry work.width work.random work.test
      work.groups work.root job.index job.column) = some verdict at read
  rw [NativeGoldBatchColumnWorker.worker,simulateQ_bind] at read
  obtain ⟨auth,authenticated,_⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨result,loop,checked⟩ := prepared_batch_worker_verdict ctx world work origin.prepared
    tables message block blowup constructed slot cache auth authenticated
  have equal : result = verdict := Option.some.inj (checked.symm.trans replay)
  exact ⟨auth,authenticated,equal ▸ loop⟩

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- Once the batch pool has accepted, the mixed verifier history suffices to
replay each original native column check successfully. This applies before
the final suffix claims are compared. -/
theorem prepared_batch_accepted_columns_replay {M : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (fuel : Nat) (memory : M) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (completion : NativeGoldBatchPcsProgram.Completion M work.jobs.length)
    (executed : (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world).run.1 =
      .completed work completion)
    (columns : HashWorkerPool.allAccepted completion.pool.workers = true)
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (history : List NativeTranscript.Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world).run.2.Sublist history)
    (slot : Fin work.jobs.length) :
    let job := work.jobs.get slot
    let words := fun raw : List NativeFieldRepresentation.GoldWord =>
      raw.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
    let groups := work.groups.map (fun pair => (words pair.1,words pair.2))
    simulateQ (JointHashCache.project history).cache.toPartialImpl
      (NativeGoldColumnWorker.authentication work.geometry.height job.index work.root job.column) = some true ∧
    ((List.range work.width).allM (fun lane => (List.range work.geometry.blockWidth).allM
      (batchRawCoordinate work.geometry (words work.random) (words work.test)
        (words job.column.values.val) groups job.index lane))) = ok true := by
  obtain ⟨auth,read,loop⟩ := prepared_batch_finished_column_replay ctx choose fuel memory world work
    completion executed tables message block blowup constructed history truthful observed slot true
    (HashWorkerPool.allAccepted_sound completion.pool.workers columns slot)
  cases auth with
  | false => simp at loop
  | true => exact ⟨read,loop⟩

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- An accepted batch execution replays all original column checks and
returns true from the extracted suffix comparison under the same history. -/
theorem accepted_batch_checks_and_suffix {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (fuel : Nat) (memory : M) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (completion : NativeGoldBatchPcsProgram.Completion M work.jobs.length)
    (executed : (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world).run.1 =
      .completed work completion)
    (accepted : completion.status = .accepted work.sample.transcript)
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (history : List NativeTranscript.Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world).run.2.Sublist history)
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val)) :
    (∀ slot : Fin work.jobs.length,
      let job := work.jobs.get slot
      let words := fun raw : List NativeFieldRepresentation.GoldWord =>
        raw.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
      let groups := work.groups.map (fun pair => (words pair.1,words pair.2))
      simulateQ (JointHashCache.project history).cache.toPartialImpl
        (NativeGoldColumnWorker.authentication work.geometry.height job.index work.root job.column) = some true ∧
      ((List.range work.width).allM (fun lane => (List.range work.geometry.blockWidth).allM
        (batchRawCoordinate work.geometry (words work.random) (words work.test)
          (words job.column.values.val) groups job.index lane))) = ok true) ∧
    batchClaimLoop (preparedBatchComparison target ctx work c width cols)
      (List.finRange work.binding.queries.val.length) = ok true := by
  have origin := NativeGoldBatchPcsProgram.completed_origin ctx choose fuel memory world work completion executed
  have columns := (NativeGoldBatchPcsProgram.accepted_flags ctx choose fuel memory world work completion
    executed work.sample.transcript accepted).1
  refine ⟨prepared_batch_accepted_columns_replay ctx choose fuel memory world work completion executed
    columns tables message block blowup constructed history truthful observed, ?_⟩
  exact (prepared_batch_suffix_verdict target ctx world work origin.prepared completion.pool columns
    c width cols w right).mpr (origin.status.symm.trans accepted)

/-- Concatenate the extracted contiguous row reads in the order of the
direct column worker's range and flat_map. -/
def directColumnReads {T : Type} (encoded : Slice T) (rows stride column block : Std.Usize) :
    List {r // r ∈ List.range rows.val} → Result (List T)
  | [] => ok []
  | r :: rest => do
    let nativeRow := Usize.ofNatCore r.val ((List.mem_range.mp r.property).trans rows.hmax)
    let part ← statement.column_block encoded nativeRow stride column block
    let tail ← directColumnReads encoded rows stride column block rest
    ok (part.val ++ tail)

/-- On an allocated rectangular encoding, the direct gather succeeds for
each legal column and retains every stored word in the prescribed order. -/
theorem direct_column_reads_exact {T : Type} (encoded : Slice T) (rows stride column block : Std.Usize)
    (length : Nat) (columnIn : column.val < length) (positive : 0 < block.val)
    (strideSize : stride.val = length * block.val) (extent : encoded.length = rows.val * stride.val) :
    directColumnReads encoded rows stride column block (List.range rows.val).attach =
      ok ((List.range rows.val).flatMap (fun r => (encoded.val.drop
        (r*stride.val + column.val*block.val)).take block.val)) := by
  let read := fun r => (encoded.val.drop (r*stride.val + column.val*block.val)).take block.val
  have loop (rs : List {r // r ∈ List.range rows.val}) :
      directColumnReads encoded rows stride column block rs = ok ((rs.map Subtype.val).flatMap read) := by
    induction rs with
    | nil => rfl
    | cons r rest ih =>
      let nativeRow := Usize.ofNatCore r.val ((List.mem_range.mp r.property).trans rows.hmax)
      have rv : nativeRow.val = r.val := Usize.ofNatCore_val_eq _
      have rend := Nat.mul_le_mul_right stride.val (List.mem_range.mp r.property)
      have cend := Nat.mul_le_mul_right block.val columnIn
      rw [Nat.succ_mul] at rend cend
      have fits : nativeRow.val*stride.val + column.val*block.val + block.val ≤ encoded.length := by
        rw [rv,extent]; omega
      obtain ⟨part,step,data,_⟩ := column_block_read encoded nativeRow stride column block positive fits
      have words : part.val = read r.val := by simpa [read,List.slice,rv] using data
      dsimp only [nativeRow] at step
      simp only [directColumnReads,step,ih,bind_tc_ok,words,List.map_cons,List.flatMap_cons]
  simpa only [List.attach_map_subtype_val] using loop (List.range rows.val).attach

section
open FormalProof4FHE.HasteBoots
open NativeFields in
/-- The scalar predicate in the native shared-column guard. The field
comparison runs only after checking the stored representation. -/
def canonicalZeroWord (raw : Std.U64) : Result Bool :=
  if raw.val < goldilocksModulus then statement.native_field.equal_words raw 0#u64 else ok false

open NativeFields NativeFieldRepresentation in
theorem canonical_zero_word_exact (raw : Std.U64) :
    canonicalZeroWord raw = ok (decide (raw = 0#u64)) := by
  by_cases canonical : raw.val < goldilocksModulus
  · have eqv : goldValue (wireWord raw) = goldValue (wireWord (0#u64)) ↔ raw = 0#u64 := by
      constructor
      · intro eq
        have same := goldValue_inj_of_canonical (wireWord raw) (wireWord (0#u64))
          canonical (by decide +kernel) eq
        exact UScalar.eq_of_val_eq (congrArg Fin.val same)
      · rintro rfl
        rfl
    simp only [canonicalZeroWord,ite_eq_left canonical,equal_words_exact,eqv]
  · have nonzero : raw ≠ 0#u64 := fun eq => canonical (eq.symm ▸ (by decide +kernel))
    simp [canonicalZeroWord,canonical,nonzero]

/-- Short-circuit in stored-word order, as in the pinned iterator's all call. -/
def canonicalZeroWords : List Std.U64 → Result Bool
  | [] => ok true
  | raw :: rest => do
    let zero ← canonicalZeroWord raw
    if zero then canonicalZeroWords rest else ok false

theorem canonical_zero_words_exact (raw : List Std.U64) :
    canonicalZeroWords raw = ok (raw.all fun w => decide (w = 0#u64)) := by
  induction raw with
  | nil => rfl
  | cons word rest ih =>
    by_cases zero : word = 0#u64 <;>
      simp [canonicalZeroWords,canonical_zero_word_exact,zero,ih,bind_tc_ok]

/-- The native shortcut checks the stored table first and the encoded
allocation second. -/
def sharedColumnGuard (table encoded : Slice Std.U64) : Result Bool := do
  let tableZero ← canonicalZeroWords table.val
  if tableZero then canonicalZeroWords encoded.val else ok false

theorem shared_column_guard_exact (table encoded : Slice Std.U64) :
    sharedColumnGuard table encoded = ok true ↔
      (∀ w ∈ table.val, w = 0#u64) ∧ (∀ w ∈ encoded.val, w = 0#u64) := by
  simp only [sharedColumnGuard,canonical_zero_words_exact,bind_tc_ok]
  split
  · rename_i accepted
    simp only [Result.ok.injEq,List.all_eq_true,decide_eq_true_eq] at accepted ⊢
    tauto
  · rename_i rejected
    have bad : ¬ ∀ w ∈ table.val, w = 0#u64 := by simpa using rejected
    simp [bad]

open NativeFieldRepresentation NativeFields in
/-- A taken shared-column branch implies every decoded table coefficient is zero. -/
theorem shared_column_guard_table_zero {leftCount rightCount width : Nat}
    (values encoded : Slice Std.U64)
    (extent : values.length = (rightCount*leftCount)*width)
    (table : Fin leftCount → Fin rightCount → Fin width → Goldilocks)
    (stored : ∀ (left : Fin leftCount) (right : Fin rightCount) (lane : Fin width)
      (atWord : (left.val+right.val*leftCount)*width+lane.val < values.length),
      goldValue (wireWord (values.val[(left.val+right.val*leftCount)*width+lane.val]'atWord)) =
        table left right lane)
    (taken : sharedColumnGuard values encoded = ok true) :
    ∀ left right lane, table left right lane = 0 := by
  intro left right lane
  have rowEnd := Nat.mul_le_mul_right leftCount (Nat.succ_le_of_lt right.isLt)
  rw [Nat.succ_mul] at rowEnd
  have row : left.val+right.val*leftCount < rightCount*leftCount := by have := left.isLt; omega
  have dataEnd := Nat.mul_le_mul_right width (Nat.succ_le_of_lt row)
  rw [Nat.succ_mul,← extent] at dataEnd
  have atWord : (left.val+right.val*leftCount)*width+lane.val < values.length := by
    have := lane.isLt
    omega
  have zero := ((shared_column_guard_exact values encoded).mp taken).1 _ (List.getElem_mem atWord)
  have decoded := stored left right lane atWord
  rw [zero] at decoded
  refine decoded.symm.trans ?_
  change goldValue 0 = 0
  simp [goldValue]

end

open FormalProof4FHE.HasteBoots NativeFieldRepresentation NativeFields in
/-- Either ordinary commitment branch yields the direct column's stored
word sequence. The table-side guard may be false even for an all-zero
encoded buffer; the extracted reads cover that case as well. -/
theorem calibrated_column_hash_words (encoded : Slice Std.U64) (rows stride column block : Std.Usize)
    (length : Nat) (columnIn : column.val < length) (positive : 0 < block.val)
    (strideSize : stride.val = length * block.val) (extent : encoded.length = rows.val * stride.val)
    (tableZero : Bool) :
    let raw := encoded.val.map wireWord
    let guarded := raw.all fun w => decide (w.val < goldilocksModulus ∧ goldValue w = goldValue 0)
    (if tableZero && guarded then ok (List.replicate (rows.val*block.val) (wireWord (0#u64))) else do
      let words ← directColumnReads encoded rows stride column block (List.range rows.val).attach
      ok (words.map wireWord)) =
      ok ((List.range rows.val).flatMap (fun r => (raw.drop
        (r*stride.val + column.val*block.val)).take block.val)) := by
  dsimp only
  split
  · rename_i shortcut
    have allZero := (Bool.and_eq_true_iff.mp shortcut).2
    have zero := zero_shortcut_gather (encoded.val.map wireWord) rows.val length block.val column.val
      (by simpa only [List.length_map,← strideSize] using extent) columnIn
      (fun w mem => of_decide_eq_true (List.all_eq_true.mp allZero w mem))
    rw [strideSize,zero]
    rfl
  · rw [direct_column_reads_exact encoded rows stride column block length columnIn positive strideSize extent]
    simp only [bind_tc_ok,List.map_flatMap,List.map_take,List.map_drop]


/-- One guarded copy in the coordinate packing loop writes the stored
lane word or preserves the buffer when a final chunk lacks that lane. -/
theorem coordinate_copy_exact {T : Type} (copy : core.marker.Copy T) (buffer input : Slice T)
    (block lane : Std.Usize) (fits : block.val < buffer.length) :
    statement.coordinate_copy copy buffer block input lane =
      ok (match input.val[lane.val]? with
        | some x => buffer.set block x
        | none => buffer) := by
  unfold statement.coordinate_copy
  by_cases h : lane < input.len
  · rw [ite_eq_left h]
    have inside : lane.val < input.val.length := by
      change lane.val < (Slice.len input).val at h
      exact h
    obtain ⟨x,read,rfl⟩ := WP.spec_imp_exists (Slice.index_usize_spec input lane inside)
    obtain ⟨out,write,rfl⟩ := WP.spec_imp_exists (Slice.update_spec buffer block input.val[lane.val] fits)
    simp only [read,bind_tc_ok,write,List.getElem?_eq_getElem inside]
  · rw [ite_eq_right h]
    have outside : input.val.length ≤ lane.val := by
      change ¬ lane.val < (Slice.len input).val at h
      exact Nat.le_of_not_gt h
    simp [List.getElem?_eq_none outside]

/-- An enumerated input chunk initializes its coefficient from the flat
message index used by the scalar NTT model, with zero padding on the right. -/
theorem coordinate_copy_padded {T : Type} (copy : core.marker.Copy T) (buffer chunk : Slice T)
    (message : List T) (width : Nat) (block lane : Std.Usize) (zero : T)
    (fits : block.val < buffer.length) (inLane : lane.val < width)
    (segment : chunk.val = (message.drop (block.val*width)).take width)
    (initial : buffer.val[block.val]'fits = zero) :
    statement.coordinate_copy copy buffer block chunk lane =
      ok (buffer.set block (message[block.val*width + lane.val]?.getD zero)) := by
  rw [coordinate_copy_exact copy buffer chunk block lane fits,segment,
    List.getElem?_take_of_lt inLane,List.getElem?_drop]
  cases message[block.val*width + lane.val]? with
  | some value => rfl
  | none =>
    simp only [Option.getD_none]
    congr 1
    apply Subtype.ext
    rw [Slice.set_val_eq,← initial]
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_set]
    split <;> simp_all

/-- The source iterator terminates on an empty remainder. -/
theorem row_chunks_empty {T : Type} (it : statement.row_chunks.Chunks T) (empty : it.v.length = 0) :
    it.next = ok (none,it) := by
  simp [statement.row_chunks.Chunks.next,core.slice.Slice.is_empty,empty]

/-- Each nonempty step returns the next bounded prefix and retains exactly
the suffix, including when the last chunk is shorter than the width. -/
theorem row_chunks_step {T : Type} (it : statement.row_chunks.Chunks T) (live : it.v.length ≠ 0) :
    ∃ part tail : Slice T, it.next = ok (some part,{it with v := tail}) ∧
      part.val = it.v.val.take it.chunk_size.val ∧ tail.val = it.v.val.drop it.chunk_size.val := by
  let n := core.cmp.impls.OrdUsize.min it.v.len it.chunk_size
  have nv : n.val = min it.v.length it.chunk_size.val := by simp [n]
  obtain ⟨⟨part,tail⟩,run,_,_,first,last⟩ := WP.spec_imp_exists
    (core.slice.Slice.split_at.spec it.v n (nv ▸ Nat.min_le_left _ _))
  refine ⟨part,tail,?_,?_,?_⟩
  · simp [statement.row_chunks.Chunks.next,core.slice.Slice.is_empty,live,show core.slice.Slice.split_at it.v (core.cmp.impls.OrdUsize.min it.v.len it.chunk_size) = _ from run]
  · rw [first,nv]
    by_cases h : it.v.length ≤ it.chunk_size.val
    · simp [Nat.min_eq_left h,List.take_of_length_le (show it.v.val.length ≤ _ from h)]
    · rw [Nat.min_eq_right (by omega)]
  · rw [last,nv]
    by_cases h : it.v.length ≤ it.chunk_size.val
    · simp [Nat.min_eq_left h,List.drop_of_length_le (show it.v.val.length ≤ _ from h)]
    · rw [Nat.min_eq_right (by omega)]

/-- Apply the extracted copy to each enumerated input chunk in order. -/
def packCoordinateChunks {T : Type} (copy : core.marker.Copy T) (lane : Std.Usize) :
    Nat → List (Slice T) → Slice T → Result (Slice T)
  | _, [], buffer => ok buffer
  | base, chunk :: more, buffer => do
    if h : base < buffer.length then
      let block := Usize.ofNatCore base (h.trans buffer.len.hmax)
      let next ← statement.coordinate_copy copy buffer block chunk lane
      packCoordinateChunks copy lane (base+1) more next
    else fail .arrayOutOfBounds

/-- Running the packing loop consumes one initialized slot per chunk and
preserves the remaining NTT padding. Missing lanes contribute zero. -/
theorem pack_coordinate_chunks_exact {T : Type} (copy : core.marker.Copy T) (lane : Std.Usize)
    (chunks : List (Slice T)) (zero : T) (extra : Nat) (packed : List T) (buffer : Slice T)
    (initial : buffer.val = packed ++ List.replicate (chunks.length + extra) zero) :
    ∃ out, packCoordinateChunks copy lane packed.length chunks buffer = ok out ∧
      out.val = packed ++ chunks.map (fun s => s.val[lane.val]?.getD zero) ++ List.replicate extra zero := by
  induction chunks generalizing packed buffer with
  | nil => exact ⟨buffer,rfl,by simpa using initial⟩
  | cons chunk more ih =>
    rw [List.length_cons,Nat.succ_add,List.replicate_succ] at initial
    have fits : packed.length < buffer.length := by simp [Slice.length,initial]
    let block := Usize.ofNatCore packed.length (fits.trans buffer.len.hmax)
    have bv : block.val = packed.length := Usize.ofNatCore_val_eq _
    let x := chunk.val[lane.val]?.getD zero
    let next := match chunk.val[lane.val]? with
      | some w => buffer.set block w
      | none => buffer
    have step : statement.coordinate_copy copy buffer block chunk lane = ok next :=
      coordinate_copy_exact copy buffer chunk block lane (bv ▸ fits)
    have state : next.val = (packed ++ [x]) ++ List.replicate (more.length + extra) zero := by
      cases hx : chunk.val[lane.val]? with
      | none => simp [next,x,hx,initial]
      | some w => simp [next,x,hx,Slice.set_val_eq,bv,initial]
    obtain ⟨out,run,words⟩ := ih (packed ++ [x]) next state
    refine ⟨out,?_,by simpa [x,List.append_assoc] using words⟩
    simp only [packCoordinateChunks,dite_eq_left fits]
    change (do let next ← statement.coordinate_copy copy buffer block chunk lane
               packCoordinateChunks copy lane (packed.length+1) more next) = ok out
    rw [step]
    simpa using run

/-- Consume the source iterator and execute the extracted copy on each
yield. Capacity counts the remaining slots of the allocated NTT buffer. -/
def packRowIterator {T : Type} (copy : core.marker.Copy T) (lane : Std.Usize)
    (it : statement.row_chunks.Chunks T) (base : Nat) (buffer : Slice T) :
    Nat → Result (Slice T)
  | 0 => do
    let (item,_) ← it.next
    match item with
    | none => ok buffer
    | some _ => fail .arrayOutOfBounds
  | capacity+1 => do
    let (item,rest) ← it.next
    match item with
    | none => ok buffer
    | some chunk =>
      if h : base < buffer.length then
        let block := Usize.ofNatCore base (h.trans buffer.len.hmax)
        let next ← statement.coordinate_copy copy buffer block chunk lane
        packRowIterator copy lane rest (base+1) next capacity
      else fail .arrayOutOfBounds

/-- The iterator and guarded copies produce the flat strided lane, padded
to the transform size, for every message fitting the allocated buffer. -/
theorem pack_row_iterator_exact {T : Type} (copy : core.marker.Copy T) (lane : Std.Usize)
    (capacity : Nat) (it : statement.row_chunks.Chunks T) (packed : List T)
    (buffer : Slice T) (zero : T) (valid : lane.val < it.chunk_size.val)
    (room : it.v.length ≤ capacity * it.chunk_size.val)
    (initial : buffer.val = packed ++ List.replicate capacity zero) :
    ∃ out, packRowIterator copy lane it packed.length buffer capacity = ok out ∧
      out.val = packed ++ List.ofFn (fun i : Fin capacity =>
        it.v.val[i.val * it.chunk_size.val + lane.val]?.getD zero) := by
  induction capacity generalizing it packed buffer with
  | zero =>
    have empty : it.v.length = 0 := by simpa using room
    exact ⟨buffer,by simp [packRowIterator,row_chunks_empty it empty],by simpa using initial⟩
  | succ n ih =>
    by_cases empty : it.v.length = 0
    · have nil : it.v.val = [] := List.length_eq_zero_iff.mp empty
      exact ⟨buffer,by simp [packRowIterator,row_chunks_empty it empty],by simpa [nil,List.replicate_succ] using initial⟩
    obtain ⟨part,tail,step,first,last⟩ := row_chunks_step it empty
    rw [List.replicate_succ] at initial
    have fits : packed.length < buffer.length := by simp [Slice.length,initial]
    let block := Usize.ofNatCore packed.length (fits.trans buffer.len.hmax)
    have bv : block.val = packed.length := Usize.ofNatCore_val_eq _
    let x := it.v.val[lane.val]?.getD zero
    let next := match part.val[lane.val]? with
      | some w => buffer.set block w
      | none => buffer
    have copied : statement.coordinate_copy copy buffer block part lane = ok next :=
      coordinate_copy_exact copy buffer part block lane (bv ▸ fits)
    have selected : part.val[lane.val]? = it.v.val[lane.val]? := by
      rw [first,List.getElem?_take_of_lt valid]
    have state : next.val = (packed ++ [x]) ++ List.replicate n zero := by
      cases hx : it.v.val[lane.val]? with
      | none => simp [next,x,selected,hx,initial]
      | some w => simp [next,x,selected,hx,Slice.set_val_eq,bv,initial]
    have roomTail : tail.length ≤ n * it.chunk_size.val := by
      change tail.val.length ≤ _
      rw [last,List.length_drop]
      rw [Nat.succ_mul] at room
      change it.v.val.length ≤ _ at room
      omega
    obtain ⟨out,run,words⟩ := ih {it with v := tail} (packed ++ [x]) next valid roomTail state
    refine ⟨out,?_,?_⟩
    · simp only [packRowIterator,step,bind_tc_ok,dite_eq_left fits]
      change (do let v ← statement.coordinate_copy copy buffer block part lane
                 packRowIterator copy lane _ (packed.length+1) v n) = ok out
      rw [copied]
      simpa using run
    · rw [List.ofFn_succ]
      simpa [x,last,List.getElem?_drop,Nat.succ_mul,List.append_assoc,Nat.add_assoc,
        Nat.add_left_comm,Nat.add_comm] using words

open FormalProof4FHE.HasteBoots NativeFields NativeFieldRepresentation in
/-- Packing a lane and running the calibrated normalized SIMD transform
evaluates the strided coefficients of the original row at each domain node. -/
theorem packed_zip_row (domain : CalibratedNttSize) (eight : Bool) (n lane : Std.Usize)
    (it : statement.row_chunks.Chunks Std.U64) (copy : core.marker.Copy Std.U64)
    (scratch : Slice Std.U64) (size : n.val = 2^domain.log)
    (valid : lane.val < it.chunk_size.val) (room : it.v.length ≤ 2^domain.log * it.chunk_size.val)
    (initial : scratch.val = List.replicate (2^domain.log) (0#u64)) :
    ∃ packed t out, packRowIterator copy lane it 0 scratch (2^domain.log) = ok packed ∧
      statement.scalar_start n = ok (true,t,1#usize,1#usize) ∧
      normalizedZipRow domain eight n t packed.val = ok out ∧
      ∀ i : Fin (2^domain.log), wireWord (out i.val) = ConstructedGoldPbsSetupExists.word (
        NTTRowCheck.evaluation (NTTButterfly.nodes domain.log (NativeNTTRoots.goldilocksRoot domain.log))
          (fun j => goldValue (wireWord (it.v.val[j.val*it.chunk_size.val+lane.val]?.getD 0#u64))) i) := by
  obtain ⟨packed,run,words⟩ := pack_row_iterator_exact copy lane (2^domain.log) it [] scratch
    (0#u64) valid room initial
  simp only [List.nil_append] at words
  obtain ⟨t,out,start,transform,bound,values⟩ := normalized_zip_row_words domain eight n packed.val size
    (by rw [words,List.length_ofFn,size])
  refine ⟨packed,t,out,run,start,transform,?_⟩
  intro i
  apply Fin.ext
  change (out i.val).val = _
  have actual := congrArg ZMod.val (values i)
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (bound i.val)] at actual
  simpa only [ConstructedGoldPbsSetupExists.word,words,List.getElem?_ofFn,Fin.isLt,dite_true,Option.getD_some] using actual

/-- Apply the pinned output assignment to the paired symbols and
coordinate words. A short coordinate leaves the remaining symbols intact. -/
def storeCoordinate {T : Type} (copy : core.marker.Copy T) (lane : Std.Usize) :
    List (Slice T) → List T → Result (List (Slice T))
  | [], _ => ok []
  | symbols, [] => ok symbols
  | symbol :: symbols, value :: values => do
    let head ← statement.symbol_store copy symbol lane value
    let rest ← storeCoordinate copy lane symbols values
    ok (head :: rest)

/-- Each zipped pair updates just its selected lane and preserves all
other words, even when one iterator exhausts before the other. -/
theorem store_coordinate_exact {T : Type} (copy : core.marker.Copy T) (lane : Std.Usize)
    (symbols : List (Slice T)) (values : List T)
    (fits : ∀ s ∈ symbols, lane.val < s.length) :
    storeCoordinate copy lane symbols values =
      ok ((symbols.zipWith (fun s v => s.set lane v) values) ++ symbols.drop values.length) := by
  induction symbols generalizing values with
  | nil => simp [storeCoordinate]
  | cons s ss ih =>
    cases values with
    | nil => simp [storeCoordinate]
    | cons v vs =>
      obtain ⟨out,write,rfl⟩ := WP.spec_imp_exists (Slice.update_spec s lane v (fits s List.mem_cons_self))
      have later := ih vs (fun a h => fits a (List.mem_cons_of_mem _ h))
      simp [storeCoordinate,statement.symbol_store,write,later]

/-- Reading the reassembled fixed-width symbols after a lane write returns
the transformed word at that lane and the original word at every other lane. -/
theorem store_coordinate_flat_read {T : Type} (copy : core.marker.Copy T) (lane : Std.Usize)
    (symbols : List (Slice T)) (values : List T) (width : Nat)
    (uniform : ∀ s ∈ symbols, s.length = width) (inLane : lane.val < width)
    (count : values.length = symbols.length) :
    ∃ out, storeCoordinate copy lane symbols values = ok out ∧
      ∀ i < symbols.length, ∀ j < width,
        (out.flatMap Subtype.val)[i*width+j]? =
          if j = lane.val then values[i]? else (symbols.flatMap Subtype.val)[i*width+j]? := by
  induction symbols generalizing values with
  | nil => exact ⟨[],by cases values <;> simp_all [storeCoordinate],by simp⟩
  | cons s ss ih =>
    cases values with
    | nil => simp at count
    | cons v vs =>
      have w := uniform s List.mem_cons_self
      have hv : lane.val < s.length := w ▸ inLane
      obtain ⟨out,write,rfl⟩ := WP.spec_imp_exists (Slice.update_spec s lane v hv)
      obtain ⟨rest,run,read⟩ := ih vs (fun a mem => uniform a (List.mem_cons_of_mem _ mem))
        (by simpa using count)
      refine ⟨s.set lane v :: rest,by simp [storeCoordinate,statement.symbol_store,write,run],?_⟩
      intro i hi j hj
      change s.val.length = width at w
      have before : j < s.val.length := by omega
      have size : (s.set lane v).val.length = width := by simpa using w
      have after : j < (s.set lane v).val.length := by omega
      change ((s.set lane v).val ++ rest.flatMap Subtype.val)[i*width+j]? =
        if j = lane.val then (v :: vs)[i]? else (s.val ++ ss.flatMap Subtype.val)[i*width+j]?
      cases i with
      | zero =>
        simp only [Nat.zero_mul,Nat.zero_add,List.getElem?_cons_zero]
        rw [List.getElem?_append_left after,List.getElem?_append_left before,Slice.set_val_eq,List.getElem?_set]
        by_cases same : j = lane.val
        · subst j
          simp [hv]
        · simp [same,Ne.symm same]
      | succ i =>
        have off : i.succ*width+j = width+(i*width+j) := by rw [Nat.succ_mul]; omega
        have skipNew : (s.set lane v).val.length ≤ width+(i*width+j) := by omega
        have skipOld : s.val.length ≤ width+(i*width+j) := by omega
        simp only [off,List.getElem?_append_right skipNew,List.getElem?_append_right skipOld,
          size,w,Nat.add_sub_cancel_left,List.getElem?_cons_succ]
        exact read i (by simpa using hi) j hj

/-- Split the next mutable symbol, run the extracted assignment, then
restore both borrows into the flat row. -/
def storeFlatCoordinate {T : Type} (copy : core.marker.Copy T) (width lane : Std.Usize) :
    List T → Slice T → Result (Slice T)
  | [], row => ok row
  | v :: vs, row => do
    let ((symbol,tail),back) ← core.slice.Slice.split_at_mut row width
    let head ← statement.symbol_store copy symbol lane v
    let rest ← storeFlatCoordinate copy width lane vs tail
    ok (back (head,rest))

/-- The mutable splits themselves supply the fixed-width symbols and
restore the updated words to the original row allocation. -/
theorem store_flat_coordinate_symbols {T : Type} (copy : core.marker.Copy T) (width lane : Std.Usize)
    (values : List T) (row : Slice T) (inside : lane.val < width.val)
    (extent : row.length = values.length * width.val) :
    ∃ symbols written out, symbols.length = values.length ∧ (∀ s ∈ symbols, s.length = width.val) ∧
      symbols.flatMap Subtype.val = row.val ∧ storeCoordinate copy lane symbols values = ok written ∧
      storeFlatCoordinate copy width lane values row = ok out ∧ out.val = written.flatMap Subtype.val ∧
      out.length = row.length := by
  induction values generalizing row with
  | nil =>
    have empty : row.val = [] := List.length_eq_zero_iff.mp (by simpa using extent)
    exact ⟨[],[],row,rfl,by simp,empty.symm,rfl,rfl,empty,rfl⟩
  | cons v vs ih =>
    rw [List.length_cons,Nat.succ_mul] at extent
    obtain ⟨⟨⟨s,tail⟩,back⟩,splitRun,sw,tw,first,last,restore⟩ :=
      WP.spec_imp_exists (core.slice.Slice.split_at_mut.spec row width (by omega))
    change tail.length = row.length-width.val at tw
    obtain ⟨ss,ws,result,count,uniform,original,stores,run,flat,same⟩ := ih tail (by omega)
    obtain ⟨head,write,rfl⟩ := WP.spec_imp_exists (Slice.update_spec s lane v (sw ▸ inside))
    obtain ⟨returned,size⟩ := restore (s.set lane v) result (by simpa using sw) (same.trans tw)
    refine ⟨s :: ss,s.set lane v :: ws,back (s.set lane v,result),by simp [count],?_,?_,?_,?_,?_,size⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact sw
      · exact uniform _ h
    · change s.val ++ ss.flatMap Subtype.val = row.val
      rw [original,first,last,List.take_append_drop]
    · simp [storeCoordinate,statement.symbol_store,write,stores]
    · simp [storeFlatCoordinate,splitRun,statement.symbol_store,write,run]
    · change (back (s.set lane v,result)).val = (s.set lane v).val ++ ws.flatMap Subtype.val
      rw [returned,flat]

/-- The reassembled row contains each emitted coordinate word at its
physical output address and retains the prior values of all other lanes. -/
theorem store_flat_coordinate_read {T : Type} (copy : core.marker.Copy T) (width lane : Std.Usize)
    (values : List T) (row : Slice T) (inside : lane.val < width.val)
    (extent : row.length = values.length * width.val) :
    ∃ out, storeFlatCoordinate copy width lane values row = ok out ∧ out.length = row.length ∧
      ∀ i < values.length, ∀ j < width.val, out.val[i*width.val+j]? =
        if j = lane.val then values[i]? else row.val[i*width.val+j]? := by
  obtain ⟨symbols,written,out,count,uniform,original,stores,run,flat,size⟩ :=
    store_flat_coordinate_symbols copy width lane values row inside extent
  obtain ⟨other,same,read⟩ :=
    store_coordinate_flat_read copy lane symbols values width.val uniform inside count.symm
  rw [stores] at same
  cases same
  refine ⟨out,run,size,?_⟩
  intro i hi j hj
  rw [flat,← original]
  exact read i (count ▸ hi) j hj

/-- Execute one encoder lane from its original input through normalization,
the calibrated transform and restoration of the flat output row. -/
def encodeFlatLane (domain : CalibratedNttSize) (eight : Bool) (n lane : Std.Usize)
    (it : statement.row_chunks.Chunks Std.U64) (copy : core.marker.Copy Std.U64)
    (scratch row : Slice Std.U64) : Result (Slice Std.U64) := do
  let packed ← packRowIterator copy lane it 0 scratch (2^domain.log)
  let (_,t,_,_) ← statement.scalar_start n
  let transformed ← normalizedZipRow domain eight n t packed.val
  storeFlatCoordinate copy it.chunk_size lane
    (List.ofFn (fun i : Fin (2^domain.log) => transformed i.val)) row

open FormalProof4FHE.HasteBoots NativeFields NativeFieldRepresentation in
theorem encode_flat_lane_exact (domain : CalibratedNttSize) (eight : Bool) (n lane : Std.Usize)
    (it : statement.row_chunks.Chunks Std.U64) (copy : core.marker.Copy Std.U64)
    (scratch row : Slice Std.U64) (size : n.val = 2^domain.log)
    (valid : lane.val < it.chunk_size.val) (room : it.v.length ≤ 2^domain.log * it.chunk_size.val)
    (initial : scratch.val = List.replicate (2^domain.log) (0#u64))
    (extent : row.length = 2^domain.log * it.chunk_size.val) :
    ∃ out, encodeFlatLane domain eight n lane it copy scratch row = ok out ∧ out.length = row.length ∧
      ∀ i : Fin (2^domain.log), ∀ j < it.chunk_size.val,
        (out.val[i.val*it.chunk_size.val+j]?).map wireWord = if j = lane.val then
          some (ConstructedGoldPbsSetupExists.word (NTTRowCheck.evaluation
            (NTTButterfly.nodes domain.log (NativeNTTRoots.goldilocksRoot domain.log))
            (fun k => goldValue (wireWord (it.v.val[k.val*it.chunk_size.val+lane.val]?.getD 0#u64))) i))
          else (row.val[i.val*it.chunk_size.val+j]?).map wireWord := by
  obtain ⟨packed,t,transformed,pack,start,transform,canonical⟩ :=
    packed_zip_row domain eight n lane it copy scratch size valid room initial
  obtain ⟨out,store,length,read⟩ := store_flat_coordinate_read copy it.chunk_size lane
    (List.ofFn (fun i : Fin (2^domain.log) => transformed i.val)) row valid (by simpa using extent)
  refine ⟨out,by simp only [encodeFlatLane,pack,start,transform,bind_tc_ok,store],length,?_⟩
  intro i j hj
  rw [read i.val (by simp) j hj]
  by_cases same : j = lane.val
  · simpa [same,List.getElem?_ofFn] using congrArg some (canonical i)
  · simp [same]

/-- Run the encoder's successive lane writes against one shared output row. -/
def encodeFlatLanes (write : Std.Usize → Slice Std.U64 → Result (Slice Std.U64))
    (lanes : List Std.Usize) (row : Slice Std.U64) : Result (Slice Std.U64) :=
  lanes.foldlM (fun current lane => write lane current) row

/-- Any completed lane has its prescribed word throughout the row. Later
writes to distinct lanes preserve it. -/
theorem encode_flat_lanes_exact {W : Type} (project : Std.U64 → W) (width count : Nat)
    (write : Std.Usize → Slice Std.U64 → Result (Slice Std.U64))
    (expected : Nat → Nat → W) (lanes : List Std.Usize)
    (valid : ∀ lane ∈ lanes, lane.val < width)
    (step : ∀ lane : Std.Usize, lane.val < width → ∀ row : Slice Std.U64,
      row.length = count * width → ∃ out, write lane row = ok out ∧ out.length = row.length ∧
        ∀ i < count, ∀ j < width, (out.val[i*width+j]?).map project =
          if j = lane.val then some (expected i j) else (row.val[i*width+j]?).map project)
    (row : Slice Std.U64) (extent : row.length = count * width) :
    ∃ out, encodeFlatLanes write lanes row = ok out ∧ out.length = row.length ∧
      ∀ i < count, ∀ j < width, (out.val[i*width+j]?).map project =
        if j ∈ lanes.map (fun lane => lane.val) then some (expected i j) else (row.val[i*width+j]?).map project := by
  induction lanes generalizing row with
  | nil => exact ⟨row,rfl,rfl,by simp⟩
  | cons lane rest ih =>
    obtain ⟨next,run,size,read⟩ := step lane (valid lane List.mem_cons_self) row extent
    obtain ⟨out,done,length,values⟩ := ih (fun a ha => valid a (List.mem_cons_of_mem _ ha))
      next (size.trans extent)
    refine ⟨out,?_,length.trans size,?_⟩
    · simpa only [encodeFlatLanes,List.foldlM_cons,run,bind_tc_ok] using done
    · intro i hi j hj
      rw [values i hi j hj,read i hi j hj]
      by_cases present : j ∈ rest.map (fun a => a.val)
      · simp [present]
      · simp [present]

def encoderLanes (width : Std.Usize) : List Std.Usize :=
  (List.range width.val).attach.map fun j =>
    Usize.ofNatCore j.val ((List.mem_range.mp j.property).trans width.hmax)

theorem encoder_lanes_indices (width : Std.Usize) :
    (encoderLanes width).map (fun lane => lane.val) = List.range width.val := by
  simp only [encoderLanes,List.map_map,Function.comp_def,Usize.ofNatCore_val_eq,List.attach_map_subtype_val]

/-- The encoder's half-open lane range contains each valid native lane. -/
theorem encoder_lane_range (width : Std.Usize) :
    ∃ lanes : List Std.Usize, lanes.map (fun lane => lane.val) = List.range width.val ∧
      (∀ lane ∈ lanes, lane.val < width.val) ∧
      (∀ j < width.val, j ∈ lanes.map (fun lane => lane.val)) := by
  have indices := encoder_lanes_indices width
  refine ⟨encoderLanes width,indices,?_,?_⟩
  · intro lane member
    apply List.mem_range.mp
    rw [← indices]
    exact List.mem_map.mpr ⟨lane,member,rfl⟩
  · intro j valid
    rw [indices]
    exact List.mem_range.mpr valid


/-- The native half-open iterator emits its current lane, advances by one,
and retains the original bound. The increment fits whenever a lane exists. -/
theorem packed_evaluator_range_next (range : core.ops.range.Range Std.Usize)
    (inside : range.start.val < range.end.val) :
    ∃ next, core.iter.range.IteratorRange.next core.iter.range.StepUsize range =
        ok (some range.start,{range with start := next}) ∧ next.val = range.start.val + 1 := by
  have bound : range.end.val ≤ Usize.max := by
    have cap := Usize.max_succ_eq_pow
    have valid := range.end.hmax
    change range.end.val < 2 ^ System.Platform.numBits at valid
    omega
  have fits : range.start.val < UScalar.max .Usize := by
    rw [UScalar.max_USize_eq]
    exact inside.trans_le bound
  refine ⟨Usize.ofNatCore (range.start.val + 1) ((Nat.succ_le_of_lt inside).trans_lt range.end.hmax),?_,?_⟩
  · simp [core.iter.range.IteratorRange.next,core.iter.range.StepUsize,
      core.iter.range.UScalarStep,core.iter.range.UScalarStep.forward_checked,
      core.cmp.impls.PartialOrdUsize.lt,inside,fits]
    apply UScalar.eq_of_val_eq
    rw [UScalar.ofNatCore_val_eq,Usize.ofNatCore_val_eq]
  · rw [Usize.ofNatCore_val_eq]

theorem packed_evaluator_range_done (range : core.ops.range.Range Std.Usize)
    (finished : range.end.val ≤ range.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize range = ok (none,range) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.StepUsize,
    core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,Nat.not_lt.mpr finished]

private def packedRangeLoop {State : Type} (step : State → Std.Usize → Result State)
    (range : core.ops.range.Range Std.Usize) (initial : State) : Result State :=
  loop (fun (iter, state) => do
    let (lane, next) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
    match lane with
    | none => ok (.done state)
    | some index =>
      let updated ← step state index
      ok (.cont (next, updated))) (range, initial)

/-- The half-open Rust range loop executes the lane action in ascending
order and preserves its first failure. -/
theorem packed_evaluator_range_loop {State : Type} (step : State → Std.Usize → Result State)
    (range : core.ops.range.Range Std.Usize) (lanes : List Std.Usize) (initial : State)
    (indices : lanes.map (fun lane => lane.val) =
      List.range' range.start.val (range.end.val - range.start.val)) :
    packedRangeLoop step range initial = lanes.foldlM step initial := by
  induction lanes generalizing range initial with
  | nil =>
    have size := congrArg List.length indices
    have finished : range.end.val ≤ range.start.val := by
      simp only [List.map_nil,List.length_nil,List.length_range'] at size
      omega
    unfold packedRangeLoop
    rw [loop.eq_def]
    simp only [packed_evaluator_range_done range finished,bind_tc_ok,List.foldlM_nil]
    rfl
  | cons lane rest ih =>
    have size := congrArg List.length indices
    simp only [List.length_map,List.length_cons,List.length_range'] at size
    have inside : range.start.val < range.end.val := by omega
    rw [← size,List.map_cons,List.range'_succ] at indices
    obtain ⟨laneValue,restIndices⟩ := List.cons.inj indices
    have same : lane = range.start := UScalar.eq_of_val_eq laneValue
    subst lane
    obtain ⟨next,advanced,nextValue⟩ := packed_evaluator_range_next range inside
    have following : rest.map (fun lane => lane.val) =
        List.range' next.val (range.end.val - next.val) := by
      rw [nextValue,show range.end.val - (range.start.val + 1) = rest.length by omega]
      exact restIndices
    unfold packedRangeLoop
    rw [loop.eq_def]
    simp only [advanced,bind_tc_ok,List.foldlM_cons]
    cases step initial range.start <;> simp only [bind_tc_ok,bind_tc_fail,bind_tc_div]
    case ok output =>
      exact ih {range with start := next} output following

/-- The native half-open lane range satisfies the evaluator's loop invariant. -/
theorem packed_evaluator_lane_range (width : Std.Usize) :
    (encoderLanes width).map (fun lane => lane.val) = List.range' 0 width.val ∧
      ∀ lane ∈ encoderLanes width, lane.val < width.val := by
  have order := encoder_lanes_indices width
  refine ⟨order.trans List.range_eq_range',?_⟩
  intro lane member
  apply List.mem_range.mp
  rw [← order]
  exact List.mem_map.mpr ⟨lane,member,rfl⟩


private def packedMaximumStep (lengths : Slice Std.Usize) (maximum : Option Std.Usize)
    (index : Std.Usize) : Result (Option Std.Usize) := do
  let arity ← Slice.index_usize lengths index
  match maximum with
  | none => ok (some arity)
  | some prior =>
    let value ← core.cmp.max core.cmp.OrdUsize prior arity
    ok (some value)

private def packedMaximumValue (value : Option Std.Usize) : Nat :=
  (value.map (fun word => word.val)).getD 0

private theorem packed_maximum_step_exact (lengths : Slice Std.Usize)
    (maximum : Option Std.Usize) (index : Std.Usize) (inside : index.val < lengths.val.length) :
    ∃ updated, packedMaximumStep lengths maximum index = ok (some updated) ∧
      updated.val = max (packedMaximumValue maximum) (lengths.val[index.val]'inside).val := by
  obtain ⟨arity,loaded,word⟩ := WP.spec_imp_exists (Slice.index_usize_spec lengths index inside)
  cases maximum with
  | none =>
    refine ⟨arity,?_,?_⟩
    · simp only [packedMaximumStep,loaded,bind_tc_ok]
    · simp [packedMaximumValue,word]
  | some prior =>
    have compare : core.cmp.max core.cmp.OrdUsize prior arity =
        ok (if prior.val < arity.val then arity else prior) := by
      change ok (core.cmp.impls.OrdUsize.max prior arity) = _
      rfl
    refine ⟨if prior.val < arity.val then arity else prior,?_,?_⟩
    · simp only [packedMaximumStep,loaded,bind_tc_ok,compare]
    · rw [← word]
      by_cases less : prior.val < arity.val
      · simp [less,packedMaximumValue,max_eq_right (Nat.le_of_lt less)]
      · simp [less,packedMaximumValue,max_eq_left (Nat.le_of_not_gt less)]

/-- The extracted maximum reduction follows the same native range and
index order as the lane iterator. -/
theorem packed_evaluator_maximum_loop_exact (lengths : Slice Std.Usize) :
    statement.packed_evaluator_maximum lengths =
      (encoderLanes lengths.len).foldlM (packedMaximumStep lengths) none := by
  unfold statement.packed_evaluator_maximum statement.packed_evaluator_maximum_loop
  trans packedRangeLoop (packedMaximumStep lengths) {start := 0#usize, «end» := lengths.len} none
  · unfold packedRangeLoop
    dsimp only
    congr 1
    funext state
    obtain ⟨range,maximum⟩ := state
    unfold statement.packed_evaluator_maximum_loop.body
    congr 1
    funext next
    obtain ⟨lane,iter⟩ := next
    cases lane with
    | none => rfl
    | some index =>
      dsimp only
      unfold packedMaximumStep
      rw [bind_assoc]
      congr 1
      funext arity
      cases maximum with
      | none => rfl
      | some prior => simp only [bind_assoc,bind_tc_ok]
  · apply packed_evaluator_range_loop
    exact (packed_evaluator_lane_range lengths.len).1

private def packedLengthAt (lengths : Slice Std.Usize) (index : Nat) : Nat :=
  ((lengths.val[index]?).map (fun word => word.val)).getD 0

private theorem packed_maximum_scan_exact (lengths : Slice Std.Usize) (lanes : List Std.Usize)
    (inside : ∀ lane ∈ lanes, lane.val < lengths.val.length) (initial : Option Std.Usize) :
    ∃ result, lanes.foldlM (packedMaximumStep lengths) initial = ok result ∧
      packedMaximumValue result =
        (lanes.map (fun lane => packedLengthAt lengths lane.val)).foldl max (packedMaximumValue initial) := by
  induction lanes generalizing initial with
  | nil => exact ⟨initial,rfl,rfl⟩
  | cons lane rest ih =>
    have valid := inside lane List.mem_cons_self
    obtain ⟨updated,ran,value⟩ := packed_maximum_step_exact lengths initial lane valid
    obtain ⟨result,later,maximum⟩ :=
      ih (fun item member => inside item (List.mem_cons_of_mem _ member)) (some updated)
    refine ⟨result,by simp only [List.foldlM_cons,ran,bind_tc_ok,later],?_⟩
    rw [maximum]
    simp only [List.map_cons,List.foldl_cons,packedMaximumValue,Option.map_some,Option.getD_some] at *
    rw [value]
    simp only [packedLengthAt,List.getElem?_eq_getElem valid,Option.map_some,Option.getD_some]

/-- The extracted reduction computes the maximum of the represented native
lengths, including the empty case with a zero default. -/
theorem packed_evaluator_maximum_exact (lengths : Slice Std.Usize) :
    ∃ result, statement.packed_evaluator_maximum lengths = ok result ∧
      packedMaximumValue result = (lengths.val.map (fun word => word.val)).foldl max 0 := by
  obtain ⟨_,inside⟩ := packed_evaluator_lane_range lengths.len
  obtain ⟨result,ran,maximum⟩ := packed_maximum_scan_exact lengths (encoderLanes lengths.len)
    (fun lane member => by simpa only [Slice.len_val] using inside lane member) none
  have values : (encoderLanes lengths.len).map (fun lane => packedLengthAt lengths lane.val) =
      lengths.val.map (fun word => word.val) := by
    rw [← show ((encoderLanes lengths.len).map (fun lane => lane.val)).map (packedLengthAt lengths) =
      (encoderLanes lengths.len).map (fun lane => packedLengthAt lengths lane.val) by
        simp only [List.map_map,Function.comp_def]]
    rw [encoder_lanes_indices,Slice.len_val]
    apply List.ext_getElem
    · simp
    · intro index h _
      have valid : index < lengths.val.length := by simpa using h
      simp only [List.getElem_map,List.getElem_range,packedLengthAt,
        List.getElem?_eq_getElem valid,Option.map_some,Option.getD_some]
  refine ⟨result,by rw [packed_evaluator_maximum_loop_exact,ran],?_⟩
  simpa only [values,packedMaximumValue,Option.map_none,Option.getD_none] using maximum

open FormalProof4FHE.HasteBoots in
/-- Run the terminal pipeline using the original 64-bit factor indices and
the native half-open lane range. -/
theorem packed_terminal_native_indices_exact (target : System.Platform.numBits = 64)
    (shape : NativeGoldPackedShape.Shape) (width : Std.Usize) (widthValue : width.val = shape.width.val)
    (factors : Slice (Slice Std.U64)) (rows : List NativeGoldPackedZeroWire.Row)
    (degree : Nat) (validated : NativeGoldPackedShape.validate shape = some degree)
    (dimensions : NativeGoldPackedExpression.dimensions shape rows = true)
    (stored : rows.map Subtype.val = factors.val.map (fun row => row.val.map wireWord))
    (output : Slice Std.U64) (initialized : output.val = List.replicate shape.width.val 0#u64)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (equality expected : Slice Std.U64)
    (equalityWords : equality.val.map wireWord = claim.equality)
    (expectedWords : expected.val.map wireWord = claim.expected) :
    (do let actual ← packedSliceTerms factors (encoderLanes width) packedTermIndices shape.terms.val output
        packedTerminalSliceIdentity actual equality expected) =
      ok (NativeGoldPackedTerminal.check shape claim rows) := by
  obtain ⟨order,within⟩ := packed_evaluator_lane_range width
  rw [widthValue] at order within
  exact packed_terminal_slice_pipeline_exact shape factors rows degree validated dimensions stored
    packedTermIndices (fun term _ => (packed_evaluator_index_words target term).1)
    (fun term _ => (packed_evaluator_index_words target term).2) (encoderLanes width) within order
    output initialized claim equality expected equalityWords expectedWords


private noncomputable def packedNativeTerm (factors : Slice (Slice Std.U64))
    (width : Std.Usize) (indices : List Std.Usize) (coefficient : Std.U64) (output : Slice Std.U64) :
    Result (Slice Std.U64) :=
  packedRangeLoop (fun output lane => do
    let value ← packedSliceProduct factors lane indices coefficient
    packedSliceLaneWrite output lane value) {start := 0#usize, «end» := width} output

/-- Connect the native iterator to the extracted product and slot write
executed in each lane. -/
theorem packed_evaluator_native_term_exact (factors : Slice (Slice Std.U64))
    (width : Std.Usize) (indices : List Std.Usize) (coefficient : Std.U64) (output : Slice Std.U64) :
    packedNativeTerm factors width indices coefficient output =
      packedSliceLanes factors indices coefficient (encoderLanes width) output := by
  have order := (packed_evaluator_lane_range width).1
  unfold packedNativeTerm packedSliceLanes
  apply packed_evaluator_range_loop
  exact order

open FormalProof4FHE.HasteBoots in
private noncomputable def packedNativeTerms (factors : Slice (Slice Std.U64)) (width : Std.Usize)
    (terms : List (NativeFieldRepresentation.GoldWord × List Std.Usize)) (output : Slice Std.U64) : Result (Slice Std.U64) :=
  terms.foldlM (fun output term =>
    packedNativeTerm factors width term.2 ⟨BitVec.ofFin term.1⟩ output) output


open FormalProof4FHE.HasteBoots in
private theorem packed_native_term_pairs (terms : List NativeGoldPackedShape.Term) :
    (terms.map Prod.fst).zip (terms.map (fun term => (packedTermIndices term).map Prod.fst)) =
      terms.map (fun term => (term.1,(packedTermIndices term).map Prod.fst)) := by
  induction terms with
  | nil => rfl
  | cons term rest ih => simp only [List.map_cons,List.zip_cons_cons,ih]

open FormalProof4FHE.HasteBoots in
/-- Successful extracted shape and factor guards establish the preconditions
for the indexed evaluator and terminal comparison. -/
theorem packed_terminal_after_native_guards (target : System.Platform.numBits = 64)
    (shape : NativeGoldPackedShape.Shape) (width factorCount variableCount arity degree : Std.Usize)
    (widthValue : width.val = shape.width.val) (factorValue : factorCount.val = shape.numFactors.val)
    (variableValue : variableCount.val = shape.numVariables.val)
    (arityValue : arity.val = NativeGoldPackedShape.maxArity shape)
    (validated : packedShapeValidate shape width factorCount variableCount arity = ok (some degree))
    (factors : Slice (Slice Std.U64)) (rows : List NativeGoldPackedZeroWire.Row)
    (stored : rows.map Subtype.val = factors.val.map (fun row => row.val.map wireWord))
    (dimensions : packedFactorDimensions factors factorCount width = ok true)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (equality expected : Slice Std.U64)
    (equalityWords : equality.val.map wireWord = claim.equality)
    (expectedWords : expected.val.map wireWord = claim.expected) :
    (do let output ← statement.packed_evaluator_initialize width
        let actual ← packedNativeTerms factors width (shape.terms.val.map (fun term => (term.1,(packedTermIndices term).map Prod.fst))) (alloc.vec.Vec.deref output)
        packedTerminalSliceIdentity actual equality expected) =
      ok (NativeGoldPackedTerminal.check shape claim rows) := by
  have shapeValid := (packed_evaluator_shape_validate_iff target shape width factorCount variableCount arity
    widthValue factorValue variableValue arityValue degree.val).mp ⟨degree,validated,rfl⟩
  have factorValid := packed_evaluator_factor_dimensions_exact shape factors rows factorCount width
    factorValue widthValue stored
  rw [dimensions] at factorValid
  obtain ⟨output,allocated,initialized⟩ := packed_evaluator_initialize_exact width
  rw [allocated,bind_tc_ok]
  have termsExact : packedNativeTerms factors width (shape.terms.val.map (fun term => (term.1,(packedTermIndices term).map Prod.fst))) (alloc.vec.Vec.deref output) =
      packedSliceTerms factors (encoderLanes width) packedTermIndices shape.terms.val (alloc.vec.Vec.deref output) := by
    generalize shape.terms.val = terms
    generalize alloc.vec.Vec.deref output = buffer
    induction terms generalizing buffer with
    | nil => rfl
    | cons term rest ih =>
      simp only [List.map_cons,packedNativeTerms,packedSliceTerms,List.foldlM_cons,packed_evaluator_native_term_exact]
      congr 1
      funext next
      simpa only [packedNativeTerms,packedSliceTerms,packed_evaluator_native_term_exact] using ih next
  rw [termsExact]
  exact packed_terminal_native_indices_exact target shape width widthValue factors rows degree.val
    shapeValid (Result.ok.inj factorValid.symm) stored (alloc.vec.Vec.deref output)
    (by simpa only [widthValue] using initialized) claim equality expected
    equalityWords expectedWords



open FormalProof4FHE.HasteBoots in
/-- Execute the shape checks, factor checks, allocation, and terminal
comparison in their source order, including the early rejection paths. -/
noncomputable def packedNativeTerminal (shape : NativeGoldPackedShape.Shape)
    (width factorCount variableCount arity : Std.Usize) (factors : Slice (Slice Std.U64))
    (indices : List (List Std.Usize)) (equality expected : Slice Std.U64) : Result Bool := do
  match ← packedShapeValidate shape width factorCount variableCount arity with
  | none => ok false
  | some _ =>
    let dimensions ← packedFactorDimensions factors factorCount width
    if dimensions then
      let output ← statement.packed_evaluator_initialize width
      let actual ← packedNativeTerms factors width ((shape.terms.val.map Prod.fst).zip indices) (alloc.vec.Vec.deref output)
      packedTerminalSliceIdentity actual equality expected
    else ok false

open FormalProof4FHE.HasteBoots in
theorem packed_native_terminal_exact (target : System.Platform.numBits = 64)
    (shape : NativeGoldPackedShape.Shape) (width factorCount variableCount arity : Std.Usize)
    (widthValue : width.val = shape.width.val) (factorValue : factorCount.val = shape.numFactors.val)
    (variableValue : variableCount.val = shape.numVariables.val)
    (arityValue : arity.val = NativeGoldPackedShape.maxArity shape)
    (factors : Slice (Slice Std.U64)) (rows : List NativeGoldPackedZeroWire.Row)
    (stored : rows.map Subtype.val = factors.val.map (fun row => row.val.map wireWord))
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (equality expected : Slice Std.U64)
    (equalityWords : equality.val.map wireWord = claim.equality)
    (expectedWords : expected.val.map wireWord = claim.expected) :
    packedNativeTerminal shape width factorCount variableCount arity factors
      (shape.terms.val.map (fun term => (packedTermIndices term).map Prod.fst)) equality expected =
      ok (NativeGoldPackedTerminal.check shape claim rows) := by
  obtain ⟨result,ran,model⟩ := packed_evaluator_shape_validate_exact target shape width factorCount variableCount arity
    widthValue factorValue variableValue arityValue
  unfold packedNativeTerminal
  rw [ran,bind_tc_ok]
  cases result with
  | none =>
    simp only [NativeGoldPackedTerminal.check,NativeGoldPackedExpression.evaluate,← model,Option.map_none,Option.bind_none]
  | some degree =>
    have dimensions := packed_evaluator_factor_dimensions_exact shape factors rows factorCount width
      factorValue widthValue stored
    cases valid : NativeGoldPackedExpression.dimensions shape rows with
    | false =>
      simp [dimensions,valid,NativeGoldPackedTerminal.check,NativeGoldPackedExpression.evaluate,← model]
    | true =>
      have nativeDimensions : packedFactorDimensions factors factorCount width = ok true :=
        by simpa only [valid] using dimensions
      simp only [nativeDimensions,bind_tc_ok,ite_true,packed_native_term_pairs]
      exact packed_terminal_after_native_guards target shape width factorCount variableCount arity degree
        widthValue factorValue variableValue arityValue ran factors rows stored nativeDimensions claim equality
        expected equalityWords expectedWords



open FormalProof4FHE.HasteBoots in
/-- Supply the terminal validator with the maximum computed from the native
term lengths, preserving each source term's contribution. -/
theorem packed_native_terminal_from_term_slices (target : System.Platform.numBits = 64)
    (shape : NativeGoldPackedShape.Shape) (width factorCount variableCount : Std.Usize)
    (widthValue : width.val = shape.width.val) (factorValue : factorCount.val = shape.numFactors.val)
    (variableValue : variableCount.val = shape.numVariables.val) (terms : Slice (Slice Std.Usize))
    (represented : terms.val.map (fun indices => indices.val.map (fun word => word.val)) =
      shape.terms.val.map (fun term => term.2.val.map (fun index => index.val)))
    (factors : Slice (Slice Std.U64)) (rows : List NativeGoldPackedZeroWire.Row)
    (stored : rows.map Subtype.val = factors.val.map (fun row => row.val.map wireWord))
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (equality expected : Slice Std.U64)
    (equalityWords : equality.val.map wireWord = claim.equality)
    (expectedWords : expected.val.map wireWord = claim.expected) :
    (do let maximum ← statement.packed_evaluator_maximum (packedArityLengthSlice terms)
        packedNativeTerminal shape width factorCount variableCount (maximum.getD 0#usize)
          factors (terms.val.map (fun indices => indices.val)) equality expected) = ok (NativeGoldPackedTerminal.check shape claim rows) := by
  obtain ⟨maximum,ran,value⟩ := packed_evaluator_maximum_exact (packedArityLengthSlice terms)
  have arity : (maximum.getD 0#usize).val = NativeGoldPackedShape.maxArity shape := by
    have representedMaximum : (maximum.getD 0#usize).val = packedMaximumValue maximum := by
      cases maximum <;> rfl
    exact representedMaximum.trans (value.trans (packed_evaluator_arity_from_lengths shape
      (packedArityLengthSlice terms).val (packed_evaluator_term_slice_lengths shape terms represented)))
  rw [ran,bind_tc_ok,packed_evaluator_term_slice_indices target shape terms represented]
  exact packed_native_terminal_exact target shape width factorCount variableCount (maximum.getD 0#usize)
    widthValue factorValue variableValue arity factors rows stored claim equality expected equalityWords expectedWords



private def packedKeySwitchFactorSlice (value mask targetRow : Slice Std.U64) : Slice (Slice Std.U64) :=
  ⟨[value,mask,targetRow],by simp only [List.length_cons,List.length_nil]; scalar_tac⟩

open FormalProof4FHE.HasteBoots in
/-- The final key-switch check borrows the extraction value, mask, and
target in the order required by the pinned call site. -/
theorem packed_key_switch_factor_slice_words
    (value mask targetRow : NativeGoldPackedZeroWire.Row)
    (nativeValue nativeMask nativeTarget : Slice Std.U64)
    (valueWords : nativeValue.val.map wireWord = value.val)
    (maskWords : nativeMask.val.map wireWord = mask.val)
    (targetWords : nativeTarget.val.map wireWord = targetRow.val) :
    [value,mask,targetRow].map Subtype.val =
      (packedKeySwitchFactorSlice nativeValue nativeMask nativeTarget).val.map
        (fun row => row.val.map wireWord) := by
  simp only [packedKeySwitchFactorSlice,List.map_cons,List.map_nil,valueWords,maskWords,targetWords]

open FormalProof4FHE.HasteBoots in
private noncomputable def calibratedKeySwitchSlicePrepare
    (ctx : NativeGoldKeySwitchExtraction.Context)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (width factorCount variableCount : Std.Usize) (terms : Slice (Slice Std.Usize))
    (factors : NativeGoldPackedZeroWire.Row → NativeGoldPackedZeroWire.Row → Slice (Slice Std.U64))
    (equality expected : Slice Std.U64) : Option NativeGoldKeySwitchExtraction.Terminal :=
  calibratedKeySwitchPrepareWith ctx tables claim (fun mask targetRow => do
    let maximum ← statement.packed_evaluator_maximum (packedArityLengthSlice terms)
    packedNativeTerminal (NativeGoldKeySwitchExtraction.shape ctx) width factorCount variableCount
      (maximum.getD 0#usize) (factors mask targetRow) (terms.val.map (fun indices => indices.val))
      equality expected)

open FormalProof4FHE.HasteBoots in
/-- When the three factor buffers represent the extraction value and the
two evaluated table rows, the native terminal verdict selects exactly the
modeled final coefficient opening. -/
theorem calibrated_key_switch_prepare_from_slices (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchExtraction.Context)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (width factorCount variableCount : Std.Usize)
    (widthValue : width.val = (NativeGoldKeySwitchExtraction.shape ctx).width.val)
    (factorValue : factorCount.val = (NativeGoldKeySwitchExtraction.shape ctx).numFactors.val)
    (variableValue : variableCount.val = (NativeGoldKeySwitchExtraction.shape ctx).numVariables.val)
    (terms : Slice (Slice Std.Usize))
    (represented : terms.val.map (fun indices => indices.val.map (fun word => word.val)) =
      (NativeGoldKeySwitchExtraction.shape ctx).terms.val.map (fun term => term.2.val.map (fun index => index.val)))
    (factors : NativeGoldPackedZeroWire.Row → NativeGoldPackedZeroWire.Row → Slice (Slice Std.U64))
    (stored : ∀ mask targetRow,
      [ctx.input.proof.extraction.value,mask,targetRow].map Subtype.val =
        (factors mask targetRow).val.map (fun row => row.val.map wireWord))
    (equality expected : Slice Std.U64)
    (equalityWords : equality.val.map wireWord = claim.equality)
    (expectedWords : expected.val.map wireWord = claim.expected) :
    calibratedKeySwitchSlicePrepare ctx tables claim width factorCount variableCount terms factors equality expected =
      NativeGoldKeySwitchExtraction.prepare ctx tables claim := by
  apply calibrated_key_switch_prepare_with_exact
  intro mask targetRow
  exact packed_native_terminal_from_term_slices target (NativeGoldKeySwitchExtraction.shape ctx)
    width factorCount variableCount widthValue factorValue variableValue terms represented
    (factors mask targetRow) [ctx.input.proof.extraction.value,mask,targetRow] (stored mask targetRow)
    claim equality expected equalityWords expectedWords



open FormalProof4FHE.HasteBoots in
/-- Both constructed extraction tables inherit the same checked geometry
from the coefficient-opening parameters. -/
theorem calibrated_key_switch_table_geometry (ctx : NativeGoldKeySwitchWire.Input)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (built : calibratedKeySwitchExtractionTables ctx = some tables) :
    ∀ table ∈ [tables.1,tables.2], table.numVars = (ctx.parameters 0).numVariables.val ∧
      table.width = (ctx.parameters 0).width.val ∧ NativeGoldPackedFold.validate table = true := by
  rw [calibrated_key_switch_extraction_tables_exact] at built
  unfold NativeGoldKeySwitchTables.extraction at built
  dsimp only at built
  split at built
  · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨mask,maskAt,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨targetRow,targetAt,rfl⟩ := Option.map_eq_some_iff.mp rest
    have maskFacts := NativeGoldKeySwitchTables.checked_spec _ _ _ mask maskAt
    have targetFacts := NativeGoldKeySwitchTables.checked_spec _ _ _ targetRow targetAt
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ⟨maskFacts.1,maskFacts.2.1,maskFacts.2.2.2⟩
    · exact ⟨targetFacts.1,targetFacts.2.1,targetFacts.2.2.2⟩
  · contradiction

open FormalProof4FHE.HasteBoots in
/-- The initialized single ZeroCheck supplies the length and matrix checks
needed to fold both final key-switch tables. -/
theorem calibrated_key_switch_extraction_query_shape (ctx : NativeGoldKeySwitchExtraction.Context)
    (world : InputIndexedOracle.World) (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (finished : (NativeGoldSingleZeroVerifier.execute (NativeGoldKeySwitchExtraction.shape ctx)
      ctx.input.proof.extraction.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial ctx.parent (NativeGoldKeySwitchExtraction.shape ctx)
        ctx.input.proof.extraction.zero) world).1.inner.control = .finished [claim]) :
    claim.query.length = (ctx.input.parameters 0).numVariables.val ∧
      ∀ pair ∈ claim.query, NativeGoldMatrix.validate pair.zero (ctx.input.parameters 0).width.val = true ∧
        NativeGoldMatrix.validate pair.one (ctx.input.parameters 0).width.val = true := by
  let shape := NativeGoldKeySwitchExtraction.shape ctx
  obtain ⟨geometry,first,contract,valid⟩ := NativeGoldSingleZeroReturned.query_valid ctx.parent shape
    ctx.input.proof.extraction.zero ctx.zeroFuel world [claim] finished
  obtain ⟨query,arity,_,_⟩ := contract.dimensions claim List.mem_cons_self
  have firstAt : geometry.first = shape := Option.some.inj geometry.head.symm
  refine ⟨?_,?_⟩
  · rw [firstAt] at arity
    exact arity
  · rw [query]
    exact valid

open FormalProof4FHE.HasteBoots in
/-- The initialized zero check and the constructed table geometry imply
that both native key-switch folds finish. -/
theorem calibrated_key_switch_evaluated_buffers (ctx : NativeGoldKeySwitchExtraction.Context)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (built : calibratedKeySwitchExtractionTables ctx.input = some tables)
    (world : InputIndexedOracle.World) (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (finished : (NativeGoldSingleZeroVerifier.execute (NativeGoldKeySwitchExtraction.shape ctx)
      ctx.input.proof.extraction.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial ctx.parent (NativeGoldKeySwitchExtraction.shape ctx)
        ctx.input.proof.extraction.zero) world).1.inner.control = .finished [claim])
    (c : core.marker.Copy Std.U64) (width : Std.Usize)
    (w : width.val = (ctx.input.parameters 0).width.val)
    (coefficients : List (List Std.U64 × List Std.U64))
    (pairs : coefficients.map (packedRawPair width) = claim.query)
    (maskInput targetInput : Slice Std.U64)
    (maskStored : maskInput.val.map wireWord = tables.1.values)
    (targetStored : targetInput.val.map wireWord = tables.2.values) :
    ∃ mask targetRow,
      packedBufferSuffix c width maskInput coefficients = ok mask ∧
      packedBufferSuffix c width targetInput coefficients = ok targetRow ∧
      NativeGoldPackedFold.evaluate tables.1 claim.query = some (mask.val.map wireWord) ∧
      NativeGoldPackedFold.evaluate tables.2 claim.query = some (targetRow.val.map wireWord) := by
  have geometry := calibrated_key_switch_table_geometry ctx.input tables built
  obtain ⟨arity,matrices⟩ := calibrated_key_switch_extraction_query_shape ctx world claim finished
  have foldTable (table : NativeGoldPackedFold.Table) (member : table ∈ [tables.1,tables.2])
      (input : Slice Std.U64) (stored : input.val.map wireWord = table.values) :
      ∃ output, packedBufferSuffix c width input coefficients = ok output ∧
        NativeGoldPackedFold.evaluate table claim.query = some (output.val.map wireWord) := by
    obtain ⟨vars,tableWidth,valid⟩ := geometry table member
    exact packed_buffer_evaluate_checked table claim.query valid (arity.trans vars.symm)
      (by simpa only [tableWidth] using matrices) c width (w.trans tableWidth.symm)
      coefficients pairs input stored
  obtain ⟨mask,maskRan,maskAt⟩ := foldTable tables.1 List.mem_cons_self maskInput maskStored
  obtain ⟨targetRow,targetRan,targetAt⟩ := foldTable tables.2 (by simp) targetInput targetStored
  exact ⟨mask,targetRow,maskRan,targetRan,maskAt,targetAt⟩

open FormalProof4FHE.HasteBoots in
/-- The extracted table evaluations supply the final key-switch check,
which rejects or dispatches the same coefficient opening as the model. -/
theorem calibrated_key_switch_opening_from_table_buffers {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchExtraction.Context)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (built : calibratedKeySwitchExtractionTables ctx.input = some tables)
    (world : InputIndexedOracle.World) (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (machine : NativeGoldSingleZeroVerifier.Machine)
    (executed : machine = (NativeGoldSingleZeroVerifier.execute (NativeGoldKeySwitchExtraction.shape ctx)
      ctx.input.proof.extraction.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial ctx.parent (NativeGoldKeySwitchExtraction.shape ctx)
        ctx.input.proof.extraction.zero) world).1)
    (finished : machine.inner.control = .finished [claim])
    (c : core.marker.Copy Std.U64) (width factorCount variableCount : Std.Usize)
    (widthValue : width.val = (NativeGoldKeySwitchExtraction.shape ctx).width.val)
    (factorValue : factorCount.val = (NativeGoldKeySwitchExtraction.shape ctx).numFactors.val)
    (variableValue : variableCount.val = (NativeGoldKeySwitchExtraction.shape ctx).numVariables.val)
    (coefficients : List (List Std.U64 × List Std.U64))
    (pairs : coefficients.map (packedRawPair width) = claim.query)
    (maskInput targetInput extraction : Slice Std.U64)
    (maskStored : maskInput.val.map wireWord = tables.1.values)
    (targetStored : targetInput.val.map wireWord = tables.2.values)
    (extractionWords : extraction.val.map wireWord = ctx.input.proof.extraction.value.val)
    (terms : Slice (Slice Std.Usize))
    (represented : terms.val.map (fun indices => indices.val.map (fun word => word.val)) =
      (NativeGoldKeySwitchExtraction.shape ctx).terms.val.map (fun term => term.2.val.map (fun index => index.val)))
    (equality expected : Slice Std.U64)
    (equalityWords : equality.val.map wireWord = claim.equality)
    (expectedWords : expected.val.map wireWord = claim.expected)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) :
    ∃ nativeMask nativeTarget,
      packedBufferSuffix c width maskInput coefficients = ok nativeMask ∧
      packedBufferSuffix c width targetInput coefficients = ok nativeTarget ∧
      calibratedKeySwitchAfterZeroWith ctx tables machine (fun _ =>
        calibratedKeySwitchSlicePrepare ctx tables claim width factorCount variableCount terms
          (fun _ _ => packedKeySwitchFactorSlice extraction nativeMask nativeTarget) equality expected)
        single memory = NativeGoldKeySwitchExtraction.afterZero ctx tables machine single memory := by
  obtain ⟨nativeMask,nativeTarget,maskRan,targetRan,maskAt,targetAt⟩ :=
    calibrated_key_switch_evaluated_buffers ctx tables built world claim (by rw [← executed]; exact finished) c width widthValue
      coefficients pairs maskInput targetInput maskStored targetStored
  have rowFits (row : Slice Std.U64) : (row.val.map wireWord).length < 2^64 := by
    have cap := Usize.max_succ_eq_pow
    rw [target] at cap
    have size : row.val.length ≤ Usize.max := row.property
    rw [List.length_map]
    omega
  let mask : NativeGoldPackedZeroWire.Row := ⟨nativeMask.val.map wireWord,rowFits nativeMask⟩
  let targetRow : NativeGoldPackedZeroWire.Row := ⟨nativeTarget.val.map wireWord,rowFits nativeTarget⟩
  refine ⟨nativeMask,nativeTarget,maskRan,targetRan,?_⟩
  have prepared :
      calibratedKeySwitchSlicePrepare ctx tables claim width factorCount variableCount terms
        (fun _ _ => packedKeySwitchFactorSlice extraction nativeMask nativeTarget) equality expected =
      NativeGoldKeySwitchExtraction.prepare ctx tables claim := by
    apply calibrated_key_switch_prepare_evaluated ctx tables claim mask targetRow maskAt targetAt
    exact packed_native_terminal_from_term_slices target (NativeGoldKeySwitchExtraction.shape ctx)
      width factorCount variableCount widthValue factorValue variableValue terms represented
      (packedKeySwitchFactorSlice extraction nativeMask nativeTarget) [ctx.input.proof.extraction.value,mask,targetRow]
      (packed_key_switch_factor_slice_words ctx.input.proof.extraction.value mask targetRow extraction
        nativeMask nativeTarget extractionWords rfl rfl)
      claim equality expected equalityWords expectedWords
  simp only [calibratedKeySwitchAfterZeroWith,NativeGoldKeySwitchExtraction.afterZero,finished,prepared]
  cases NativeGoldKeySwitchExtraction.prepare ctx tables claim <;> rfl

open FormalProof4FHE.HasteBoots in
/-- Replay the final opening after the sampled claim's native slice check.
Equality holds for the oracle program, including its rejection branch. -/
theorem calibrated_key_switch_after_zero_from_slices {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchExtraction.Context)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (machine : NativeGoldSingleZeroVerifier.Machine) (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (finished : machine.inner.control = .finished [claim])
    (width factorCount variableCount : Std.Usize)
    (widthValue : width.val = (NativeGoldKeySwitchExtraction.shape ctx).width.val)
    (factorValue : factorCount.val = (NativeGoldKeySwitchExtraction.shape ctx).numFactors.val)
    (variableValue : variableCount.val = (NativeGoldKeySwitchExtraction.shape ctx).numVariables.val)
    (terms : Slice (Slice Std.Usize))
    (represented : terms.val.map (fun indices => indices.val.map (fun word => word.val)) =
      (NativeGoldKeySwitchExtraction.shape ctx).terms.val.map (fun term => term.2.val.map (fun index => index.val)))
    (extraction : Slice Std.U64) (maskBuffer targetBuffer : NativeGoldPackedZeroWire.Row → Slice Std.U64)
    (extractionWords : extraction.val.map wireWord = ctx.input.proof.extraction.value.val)
    (maskWords : ∀ row, (maskBuffer row).val.map wireWord = row.val)
    (targetWords : ∀ row, (targetBuffer row).val.map wireWord = row.val)
    (equality expected : Slice Std.U64)
    (equalityWords : equality.val.map wireWord = claim.equality)
    (expectedWords : expected.val.map wireWord = claim.expected)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) :
    calibratedKeySwitchAfterZeroWith ctx tables machine (fun _ =>
      calibratedKeySwitchSlicePrepare ctx tables claim width factorCount variableCount terms
        (fun mask targetRow => packedKeySwitchFactorSlice extraction (maskBuffer mask) (targetBuffer targetRow))
        equality expected) single memory =
      NativeGoldKeySwitchExtraction.afterZero ctx tables machine single memory := by
  have prepared := calibrated_key_switch_prepare_from_slices target ctx tables claim
    width factorCount variableCount widthValue factorValue variableValue terms represented
    (fun mask targetRow => packedKeySwitchFactorSlice extraction (maskBuffer mask) (targetBuffer targetRow))
    (fun mask targetRow => packed_key_switch_factor_slice_words ctx.input.proof.extraction.value mask targetRow
      extraction (maskBuffer mask) (targetBuffer targetRow) extractionWords (maskWords mask) (targetWords targetRow))
    equality expected equalityWords expectedWords
  simp only [calibratedKeySwitchAfterZeroWith,NativeGoldKeySwitchExtraction.afterZero,finished,prepared]
  cases NativeGoldKeySwitchExtraction.prepare ctx tables claim <;> rfl


open FormalProof4FHE.HasteBoots NativeFields NativeFieldRepresentation in
/-- Compose the calibrated lane executions with the exact native row layout. -/
theorem encode_flat_row_exact (domain : CalibratedNttSize) (eight : Bool) (n : Std.Usize)
    (it : statement.row_chunks.Chunks Std.U64) (copy : core.marker.Copy Std.U64)
    (scratch row : Slice Std.U64) (lanes : List Std.Usize)
    (size : n.val = 2^domain.log)
    (room : it.v.length ≤ 2^domain.log * it.chunk_size.val)
    (initial : scratch.val = List.replicate (2^domain.log) (0#u64))
    (extent : row.length = 2^domain.log * it.chunk_size.val)
    (valid : ∀ lane ∈ lanes, lane.val < it.chunk_size.val)
    (cover : ∀ j < it.chunk_size.val, j ∈ lanes.map (fun lane => lane.val)) :
    ∃ out, encodeFlatLanes (fun lane => encodeFlatLane domain eight n lane it copy scratch) lanes row = ok out ∧
      out.length = row.length ∧ ∀ i : Fin (2^domain.log), ∀ j < it.chunk_size.val,
        (out.val[i.val*it.chunk_size.val+j]?).map wireWord =
          some (ConstructedGoldPbsSetupExists.word (NTTRowCheck.evaluation
            (NTTButterfly.nodes domain.log (NativeNTTRoots.goldilocksRoot domain.log))
            (fun k => goldValue (wireWord (it.v.val[k.val*it.chunk_size.val+j]?.getD 0#u64))) i)) := by
  let expected := fun (i j : Nat) => ConstructedGoldPbsSetupExists.word (NTTRowCheck.evaluation
    (NTTButterfly.nodes domain.log (NativeNTTRoots.goldilocksRoot domain.log))
    (fun k => goldValue (wireWord (it.v.val[k.val*it.chunk_size.val+j]?.getD 0#u64)))
    (Fin.ofNat (2^domain.log) i))
  obtain ⟨out,run,length,read⟩ := encode_flat_lanes_exact wireWord it.chunk_size.val (2^domain.log)
    (fun lane => encodeFlatLane domain eight n lane it copy scratch) expected lanes valid
    (by
      intro lane inside current currentSize
      obtain ⟨next,run,length,read⟩ :=
        encode_flat_lane_exact domain eight n lane it copy scratch current size inside room initial currentSize
      refine ⟨next,run,length,?_⟩
      intro i hi j hj
      by_cases h : j = lane.val
      · simpa [h,expected,Fin.ofNat,Nat.mod_eq_of_lt hi] using read ⟨i,hi⟩ j hj
      · simpa [h] using read ⟨i,hi⟩ j hj)
    row extent
  refine ⟨out,run,length,?_⟩
  intro i j hj
  simpa [cover j hj,expected,Fin.ofNat,Nat.mod_eq_of_lt i.isLt] using read i.val i.isLt j hj

open FormalProof4FHE.HasteBoots NativeFields NativeFieldRepresentation in
/-- Compose the calibrated lane executions with the exact native row layout. -/
theorem encode_flat_row_range_exact (domain : CalibratedNttSize) (eight : Bool) (n : Std.Usize)
    (it : statement.row_chunks.Chunks Std.U64) (copy : core.marker.Copy Std.U64)
    (scratch row : Slice Std.U64)
    (size : n.val = 2^domain.log)
    (room : it.v.length ≤ 2^domain.log * it.chunk_size.val)
    (initial : scratch.val = List.replicate (2^domain.log) (0#u64))
    (extent : row.length = 2^domain.log * it.chunk_size.val) :
    ∃ (lanes : List Std.Usize) (out : Slice Std.U64), lanes.map (fun lane => lane.val) = List.range it.chunk_size.val ∧ encodeFlatLanes (fun lane => encodeFlatLane domain eight n lane it copy scratch) lanes row = ok out ∧
      out.length = row.length ∧ ∀ i : Fin (2^domain.log), ∀ j < it.chunk_size.val,
        (out.val[i.val*it.chunk_size.val+j]?).map wireWord =
          some (ConstructedGoldPbsSetupExists.word (NTTRowCheck.evaluation
            (NTTButterfly.nodes domain.log (NativeNTTRoots.goldilocksRoot domain.log))
            (fun k => goldValue (wireWord (it.v.val[k.val*it.chunk_size.val+j]?.getD 0#u64))) i)) := by
  obtain ⟨lanes,indices,valid,cover⟩ := encoder_lane_range it.chunk_size
  obtain ⟨out,run,length,read⟩ :=
    encode_flat_row_exact domain eight n it copy scratch row lanes size room initial extent valid cover
  exact ⟨lanes,out,indices,run,length,read⟩

open FormalProof4FHE.HasteBoots NativeFields NativeFieldRepresentation in
/-- Feed the collected table row into the calibrated lane encoder. The
returned words are evaluations of the stored table coefficients. -/
theorem encode_read_row_exact (domain : CalibratedNttSize) (eight : Bool)
    (n rowCount width lane bits left block : Std.Usize) (rightCount : Nat)
    (values scratch row : Slice Std.U64) (copy : core.marker.Copy Std.U64)
    (valid : bits.val < UScalarTy.Usize.numBits) (low : left.val < 2^bits.val)
    (shape : rowCount.val = rightCount*2^bits.val)
    (inside : lane.val < width.val) (tableExtent : values.length = rowCount.val*width.val)
    (expected : Fin rightCount → Std.U64)
    (cells : ∀ (right : Fin rightCount) (h : (left.val+right.val*2^bits.val)*width.val+lane.val < values.val.length),
      values.val[(left.val+right.val*2^bits.val)*width.val+lane.val]'h = expected right)
    (size : n.val = 2^domain.log) (room : rightCount ≤ 2^domain.log * block.val)
    (initial : scratch.val = List.replicate (2^domain.log) (0#u64))
    (extent : row.length = 2^domain.log * block.val) :
    let limit := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bits.val)).trans (shape.symm ▸ rowCount.hmax.le)
    ∃ (lanes : List Std.Usize) (out : Slice Std.U64),
      (do let input ← (List.finRange rightCount).mapM (fun right =>
            statement.encoder_read copy values width left
              (Usize.ofNatCore right.val (right.isLt.trans_le limit)) bits lane)
          if fit : input.length ≤ Usize.max then
            encodeFlatLanes (fun component => encodeFlatLane domain eight n component
              ⟨⟨input,fit⟩,block⟩ copy scratch) lanes row
          else fail .arrayOutOfBounds) = ok out ∧
      lanes.map (fun x => x.val) = List.range block.val ∧ out.length = row.length ∧
      ∀ i : Fin (2^domain.log), ∀ j < block.val,
        (out.val[i.val*block.val+j]?).map wireWord =
          some (ConstructedGoldPbsSetupExists.word (NTTRowCheck.evaluation
            (NTTButterfly.nodes domain.log (NativeNTTRoots.goldilocksRoot domain.log))
            (fun k => goldValue (wireWord ((List.ofFn expected)[k.val*block.val+j]?.getD 0#u64))) i)) := by
  have fit : (List.ofFn expected).length ≤ Usize.max := by
    rw [List.length_ofFn]
    have cap : rowCount.val ≤ Usize.max := by scalar_tac
    exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bits.val)).trans (shape.symm ▸ cap)
  let it : statement.row_chunks.Chunks Std.U64 := ⟨⟨List.ofFn expected,fit⟩,block⟩
  obtain ⟨lanes,out,indices,run,length,words⟩ :=
    encode_flat_row_range_exact domain eight n it copy scratch row size
      (by simpa only [it,Slice.length,List.length_ofFn] using room) initial extent
  have read := encoder_native_row_read values rowCount width lane bits left rightCount
    valid low shape inside tableExtent expected cells
  refine ⟨lanes,out,?_,indices,length,words⟩
  rw [readEncoderRow_extracted copy values width lane bits left rightCount
    ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bits.val)).trans (shape.symm ▸ rowCount.hmax.le))]
  simp only [read,bind_tc_ok,dite_eq_left fit]
  exact run

/-- A completed parallel row schedule restores each encoder output to its
assigned slot, independent of the chronological callback order. -/
theorem scheduled_encoded_rows {T : Type} {count : Nat} (jobs : List (Fin count))
    (coverage : jobs.Perm (List.finRange count))
    (output : Fin count → List T) (initial : Fin count → List T) :
    jobs.foldl (fun rows i j => if j = i then output i else rows j) initial = output := by
  have cell (schedule : List (Fin count)) (rows : Fin count → List T) (j : Fin count) :
      schedule.foldl (fun acc i k => if k = i then output i else acc k) rows j =
        if j ∈ schedule then output j else rows j := by
    induction schedule generalizing rows with
    | nil => simp
    | cons i rest ih =>
      rw [List.foldl_cons,ih]
      by_cases same : j = i
      · subst j
        simp
      · simp [same]
  funext j
  rw [cell,ite_eq_left (coverage.mem_iff.mpr (List.mem_finRange j))]

/-- Updating one row in the flat allocation changes precisely that row's
words. Disjoint rows retain their original words. -/
theorem encoded_row_write_read {T : Type} (buffer : Slice T) (row : List T)
    (stride target r offset : Nat) (width : row.length = stride)
    (inside : offset < stride) (bound : r*stride+offset < buffer.length) :
    let next := buffer.setSlice! (target*stride) row
    next.val[r*stride+offset]? =
      if r = target then row[offset]? else buffer.val[r*stride+offset]? := by
  dsimp only
  have after : r*stride+offset < (buffer.setSlice! (target*stride) row).length := by simpa using bound
  rw [List.getElem?_eq_getElem after]
  rcases lt_trichotomy r target with prior | same | later
  · have endRow := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt prior)
    rw [Nat.succ_mul] at endRow
    have before : r*stride+offset < target*stride := by omega
    rw [ite_eq_right prior.ne,List.getElem?_eq_getElem bound]
    exact congrArg some (Slice.setSlice!_getElem_prefix buffer row _ _ ⟨before,bound⟩)
  · subst target
    rw [ite_eq_left rfl,List.getElem?_eq_getElem (width ▸ inside)]
    have read := Slice.setSlice!_getElem_middle buffer row (r*stride) (r*stride+offset)
      ⟨by omega,by rw [Nat.add_sub_cancel_left,width]; exact inside,bound⟩
    simp only [Nat.add_sub_cancel_left] at read
    exact congrArg some read
  · have start := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt later)
    rw [Nat.succ_mul] at start
    have past : target*stride+row.length ≤ r*stride+offset := by omega
    rw [ite_eq_right later.ne.symm,List.getElem?_eq_getElem bound]
    exact congrArg some (Slice.setSlice!_getElem_suffix buffer row _ _ ⟨past,bound⟩)

/-- After the scheduled flat writes, a completed row can be read at
its physical address, independent of the other callbacks' order. -/
theorem scheduled_flat_row_read {T : Type} {count : Nat} (jobs : List (Fin count))
    (output : Fin count → List T) (stride : Nat)
    (width : ∀ i, (output i).length = stride)
    (initial : Slice T) (r : Fin count) (offset : Nat) (inside : offset < stride)
    (bound : r.val*stride+offset < initial.length) :
    (jobs.foldl (fun buf i => buf.setSlice! (i.val*stride) (output i)) initial).val[r.val*stride+offset]? =
      if r ∈ jobs then (output r)[offset]? else initial.val[r.val*stride+offset]? := by
  induction jobs generalizing initial with
  | nil => simp
  | cons i rest ih =>
    rw [List.foldl_cons,ih _ (by simpa using bound),encoded_row_write_read initial (output i) stride
      i.val r.val offset (width i) inside bound]
    by_cases same : r = i
    · subst i
      simp
    · have distinct : r.val ≠ i.val := fun eq => same (Fin.ext eq)
      simp [same,distinct]

/-- Reassembling fixed-width encoded rows preserves the exact word at
the row-major address used by the commitment's column gather. -/
theorem encoded_rows_flat_read {T : Type} (rows : List (List T)) (stride : Nat)
    (uniform : ∀ row ∈ rows, row.length = stride)
    (r : Nat) (hr : r < rows.length) (offset : Nat) (inside : offset < stride) :
    rows.flatten[r*stride+offset]? = (rows[r]'hr)[offset]? := by
  induction rows generalizing r with
  | nil => simp at hr
  | cons row rest ih =>
    have width := uniform row List.mem_cons_self
    cases r with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.flatten_cons,List.getElem_cons_zero]
      exact List.getElem?_append_left (width ▸ inside)
    | succ r =>
      have address : r.succ*stride+offset = row.length+(r*stride+offset) := by
        rw [width,Nat.succ_mul]
        omega
      simp only [address,List.flatten_cons,List.getElem_cons_succ,
        List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      exact ih (fun a ha => uniform a (List.mem_cons_of_mem _ ha)) r (by simpa using hr)

open FormalProof4FHE.HasteBoots in
/-- Symbol and lane reads determine the complete flat output row in
physical order. -/
theorem encoded_row_eq_of_reads {T W : Type} (row : List T) (project : T → W)
    (symbols width : Nat) (size : row.length = symbols*width)
    (expected : Fin symbols → Fin width → W)
    (read : ∀ (i : Fin symbols) (j : Fin width),
      (row[i.val*width+j.val]?).map project = some (expected i j)) :
    row.map project =
      List.ofFn (fun k : Fin (symbols*width) => expected (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
  apply List.ext_getElem?
  intro address
  by_cases inside : address < symbols*width
  · let k : Fin (symbols*width) := ⟨address,inside⟩
    let pair := (finProdFinEquiv.symm k : Fin symbols × Fin width)
    have atPair : pair.1.val*width+pair.2.val = address :=
      (RowLayout.address pair.1 pair.2).symm.trans (congrArg Fin.val (finProdFinEquiv.apply_symm_apply k))
    have cell := read pair.1 pair.2
    rw [atPair] at cell
    simpa only [List.getElem?_map,List.getElem?_ofFn,dite_eq_left inside] using cell
  · have outside : row.length ≤ address := by omega
    simp [List.getElem?_eq_none outside,inside]

open FormalProof4FHE.HasteBoots NativeFields NativeFieldRepresentation in
/-- The calibrated full-row encoder produces the complete canonical
word list in symbol-major, lane-minor order. -/
theorem encode_flat_row_words (domain : CalibratedNttSize) (eight : Bool) (n : Std.Usize)
    (it : statement.row_chunks.Chunks Std.U64) (copy : core.marker.Copy Std.U64)
    (scratch row : Slice Std.U64) (size : n.val = 2^domain.log)
    (room : it.v.length ≤ 2^domain.log * it.chunk_size.val)
    (initial : scratch.val = List.replicate (2^domain.log) (0#u64))
    (extent : row.length = 2^domain.log * it.chunk_size.val) :
    let expected := fun (i : Fin (2^domain.log)) (j : Fin it.chunk_size.val) =>
      ConstructedGoldPbsSetupExists.word (NTTRowCheck.evaluation
        (NTTButterfly.nodes domain.log (NativeNTTRoots.goldilocksRoot domain.log))
        (fun k => goldValue (wireWord (it.v.val[k.val*it.chunk_size.val+j.val]?.getD 0#u64))) i)
    ∃ (lanes : List Std.Usize) (out : Slice Std.U64),
      lanes.map (fun lane => lane.val) = List.range it.chunk_size.val ∧
      encodeFlatLanes (fun lane => encodeFlatLane domain eight n lane it copy scratch) lanes row = ok out ∧
      out.length = row.length ∧ out.val.map wireWord =
        List.ofFn (fun k : Fin (2^domain.log*it.chunk_size.val) =>
          expected (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
  intro expected
  obtain ⟨lanes,out,indices,run,length,read⟩ :=
    encode_flat_row_range_exact domain eight n it copy scratch row size room initial extent
  refine ⟨lanes,out,indices,run,length,?_⟩
  exact encoded_row_eq_of_reads out.val wireWord (2^domain.log) it.chunk_size.val
    (length.trans extent) expected (fun i j => read i j.val j.isLt)

open FormalProof4FHE.HasteBoots NativeFields NativeFieldRepresentation in
/-- The complete encoder result in the raw scalar representation consumed by
the extracted mutable-slice callback. -/
theorem encode_flat_row_raw_words (domain : CalibratedNttSize) (eight : Bool) (n : Std.Usize)
    (it : statement.row_chunks.Chunks Std.U64) (copy : core.marker.Copy Std.U64)
    (scratch row : Slice Std.U64) (size : n.val = 2^domain.log)
    (room : it.v.length ≤ 2^domain.log * it.chunk_size.val)
    (initial : scratch.val = List.replicate (2^domain.log) (0#u64))
    (extent : row.length = 2^domain.log * it.chunk_size.val) :
    let expected := fun (i : Fin (2^domain.log)) (j : Fin it.chunk_size.val) =>
      ConstructedGoldPbsSetupExists.word (NTTRowCheck.evaluation
        (NTTButterfly.nodes domain.log (NativeNTTRoots.goldilocksRoot domain.log))
        (fun k => goldValue (wireWord (it.v.val[k.val*it.chunk_size.val+j.val]?.getD 0#u64))) i)
    ∃ (lanes : List Std.Usize) (out : Slice Std.U64),
      lanes.map (fun lane => lane.val) = List.range it.chunk_size.val ∧
      encodeFlatLanes (fun lane => encodeFlatLane domain eight n lane it copy scratch) lanes row = ok out ∧
      out.length = row.length ∧ out.val =
        List.ofFn (fun k : Fin (2^domain.log*it.chunk_size.val) =>
          let word := expected (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
          U64.ofNatCore word.val (by exact word.isLt)) := by
  intro expected
  obtain ⟨lanes,out,indices,run,length,words⟩ :=
    encode_flat_row_words domain eight n it copy scratch row size room initial extent
  refine ⟨lanes,out,indices,run,length,?_⟩
  have injective : Function.Injective wireWord := fun _ _ eq =>
    UScalar.eq_of_val_eq (congrArg Fin.val eq)
  apply (List.map_injective_iff.mpr injective)
  rw [words,List.map_ofFn]
  congr 1

open FormalProof4FHE.HasteBoots NativeFields NativeFieldRepresentation in
/-- The extracted row reads followed by calibrated encoding produce the
raw scalar list written by the encoder callback. -/
theorem encode_read_row_raw_words (domain : CalibratedNttSize) (eight : Bool)
    (n rowCount width lane bits left block : Std.Usize) (rightCount : Nat)
    (values scratch row : Slice Std.U64) (copy : core.marker.Copy Std.U64)
    (valid : bits.val < UScalarTy.Usize.numBits) (low : left.val < 2^bits.val)
    (shape : rowCount.val = rightCount*2^bits.val)
    (inside : lane.val < width.val) (tableExtent : values.length = rowCount.val*width.val)
    (expected : Fin rightCount → Std.U64)
    (cells : ∀ (right : Fin rightCount) (h : (left.val+right.val*2^bits.val)*width.val+lane.val < values.val.length),
      values.val[(left.val+right.val*2^bits.val)*width.val+lane.val]'h = expected right)
    (size : n.val = 2^domain.log) (room : rightCount ≤ 2^domain.log * block.val)
    (initial : scratch.val = List.replicate (2^domain.log) (0#u64))
    (extent : row.length = 2^domain.log * block.val) :
    let limit := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bits.val)).trans (shape.symm ▸ rowCount.hmax.le)
    ∃ out : Slice Std.U64,
      (do let input ← (List.finRange rightCount).mapM (fun right =>
            statement.encoder_read copy values width left
              (Usize.ofNatCore right.val (right.isLt.trans_le limit)) bits lane)
          if fit : input.length ≤ Usize.max then
            encodeFlatLanes (fun component => encodeFlatLane domain eight n component
              ⟨⟨input,fit⟩,block⟩ copy scratch) (encoderLanes block) row
          else fail .arrayOutOfBounds) = ok out ∧
      out.length = row.length ∧
      out.val = List.ofFn (fun k : Fin (2^domain.log*block.val) =>
        let coordinate := finProdFinEquiv.symm k
        let word := ConstructedGoldPbsSetupExists.word (NTTRowCheck.evaluation
          (NTTButterfly.nodes domain.log (NativeNTTRoots.goldilocksRoot domain.log))
          (fun l => goldValue (wireWord ((List.ofFn expected)[l.val*block.val+coordinate.2.val]?.getD 0#u64))) coordinate.1)
        U64.ofNatCore word.val (by exact word.isLt)) := by
  have fit : (List.ofFn expected).length ≤ Usize.max := by
    rw [List.length_ofFn]
    have cap : rowCount.val ≤ Usize.max := by scalar_tac
    exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bits.val)).trans (shape.symm ▸ cap)
  let it : statement.row_chunks.Chunks Std.U64 := ⟨⟨List.ofFn expected,fit⟩,block⟩
  obtain ⟨lanes,out,indices,run,length,words⟩ :=
    encode_flat_row_raw_words domain eight n it copy scratch row size
      (by simpa only [it,Slice.length,List.length_ofFn] using room) initial extent
  have read := encoder_native_row_read values rowCount width lane bits left rightCount
    valid low shape inside tableExtent expected cells
  have injective : Function.Injective (fun lane : Std.Usize => lane.val) :=
    fun _ _ eq => UScalar.eq_of_val_eq eq
  have same : lanes = encoderLanes block :=
    List.map_injective_iff.mpr injective (indices.trans (encoder_lanes_indices block).symm)
  subst lanes
  refine ⟨out,?_,length,words⟩
  rw [readEncoderRow_extracted copy values width lane bits left rightCount
    ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bits.val)).trans (shape.symm ▸ rowCount.hmax.le))]
  simp only [read,bind_tc_ok,dite_eq_left fit]
  exact run

open FormalProof4FHE.HasteBoots NativeFields NativeFieldRepresentation in
/-- A flattened scheduler row selects the input coefficients and writes exactly
the calibrated evaluation list at that row. -/
theorem encode_indexed_row_raw_words (domain : CalibratedNttSize) (eight : Bool)
    (n index rowCount width bits block : Std.Usize) (rightCount : Nat)
    (values scratch row : Slice Std.U64) (copy : core.marker.Copy Std.U64)
    (valid : bits.val < UScalarTy.Usize.numBits) (inRow : index.val < 2^bits.val*width.val)
    (shape : rowCount.val = rightCount*2^bits.val) (tableExtent : values.length = rowCount.val*width.val)
    (table : Fin (2^bits.val) → Fin rightCount → Fin width.val → Std.U64)
    (cells : ∀ (left : Fin (2^bits.val)) (right : Fin rightCount) (lane : Fin width.val)
      (h : (left.val+right.val*2^bits.val)*width.val+lane.val < values.val.length),
      values.val[(left.val+right.val*2^bits.val)*width.val+lane.val]'h = table left right lane)
    (size : n.val = 2^domain.log) (room : rightCount ≤ 2^domain.log * block.val)
    (initial : scratch.val = List.replicate (2^domain.log) (0#u64))
    (extent : row.length = 2^domain.log * block.val) :
    let limit := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bits.val)).trans (shape.symm ▸ rowCount.hmax.le)
    ∃ (left : Fin (2^bits.val)) (lane : Fin width.val) (out : Slice Std.U64),
      index.val = left.val*width.val+lane.val ∧
      (do let (l,c) ← statement.encoder_coordinates index width
          let input ← (List.finRange rightCount).mapM (fun right =>
            statement.encoder_read copy values width l
              (Usize.ofNatCore right.val (right.isLt.trans_le limit)) bits c)
          if fit : input.length ≤ Usize.max then
            encodeFlatLanes (fun component => encodeFlatLane domain eight n component
              ⟨⟨input,fit⟩,block⟩ copy scratch) (encoderLanes block) row
          else fail .arrayOutOfBounds) = ok out ∧
      out.length = row.length ∧
      out.val = List.ofFn (fun k : Fin (2^domain.log*block.val) =>
        let coordinate := finProdFinEquiv.symm k
        let input := List.ofFn (fun right => table left right lane)
        let word := ConstructedGoldPbsSetupExists.word (NTTRowCheck.evaluation
          (NTTButterfly.nodes domain.log (NativeNTTRoots.goldilocksRoot domain.log))
          (fun l => goldValue (wireWord (input[l.val*block.val+coordinate.2.val]?.getD 0#u64))) coordinate.1)
        U64.ofNatCore word.val (by exact word.isLt)) := by
  obtain ⟨l,c,coords,low,inside,address⟩ :=
    extracted_encoder_coordinates_exact index width (2^bits.val) inRow
  obtain ⟨out,run,length,words⟩ :=
    encode_read_row_raw_words domain eight n rowCount width c bits l block rightCount values scratch row copy
      valid low shape inside tableExtent (fun r => table ⟨l.val,low⟩ r ⟨c.val,inside⟩)
      (cells ⟨l.val,low⟩ · ⟨c.val,inside⟩) size room initial extent
  refine ⟨⟨l.val,low⟩,⟨c.val,inside⟩,out,address,?_,length,words⟩
  dsimp only
  rw [coords,bind_tc_ok]
  exact run

/-- Flatten the strided column slices into the same row-major finite index
used by the modeled payload. The encoder obligation is local to one cell. -/
theorem gathered_column_payload {T : Type} (raw : List T) (rows stride offset block : Nat)
    (extent : raw.length = rows * stride) (within : offset + block ≤ stride)
    (payload : Fin (rows * block) → T)
    (cell : ∀ (r : Fin rows) (c : Fin block) (src : r.val*stride+offset+c.val < raw.length)
      (dst : r.val*block+c.val < rows*block),
      raw[r.val*stride+offset+c.val]'src = payload ⟨r.val*block+c.val,dst⟩) :
    (List.range rows).flatMap (fun r => (raw.drop (r*stride+offset)).take block) =
      List.ofFn payload := by
  rw [List.ofFn_mul,List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simp
  · intro r hr hs
    simp only [List.length_map,List.length_range] at hr
    have endRow := Nat.mul_le_mul_right stride (show r+1 ≤ rows from hr)
    rw [Nat.succ_mul] at endRow
    have enough : r*stride+offset+block ≤ raw.length := by omega
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    apply List.ext_getElem
    · simp [List.length_take,List.length_drop,Nat.min_eq_left (show block ≤ raw.length-(r*stride+offset) by omega)]
    · intro c hc hd
      have bound : c < block := by simpa using hd
      simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn]
      exact cell ⟨r,hr⟩ ⟨c,bound⟩ _ _

/-- The tiled worker copies the very same contiguous block into column-major
scratch space. Both source and destination bounds are allocation bounds. -/
theorem tile_block_write {T : Type} (c : core.marker.Copy T) (scratch encoded : Slice T)
    (row stride first block column cells : Std.Usize)
    (srcFits : row.val*stride.val + (first.val+column.val)*block.val + block.val ≤ encoded.length)
    (dstFits : column.val*cells.val + row.val*block.val + block.val ≤ scratch.length) :
    let src := row.val*stride.val + (first.val+column.val)*block.val
    let dst := column.val*cells.val + row.val*block.val
    statement.tile_block c scratch encoded row stride first block column cells =
      ok (scratch.setSlice! dst (encoded.val.slice src (src+block.val))) := by
  have ec : encoded.length ≤ Usize.max := encoded.length_ineq
  have sc : scratch.length ≤ Usize.max := scratch.length_ineq
  rw [Nat.add_mul] at srcFits
  obtain ⟨base,m0,v0⟩ := WP.spec_imp_exists (Usize.mul_spec (x := row) (y := stride) (by omega))
  obtain ⟨firstOff,m1,v1⟩ := WP.spec_imp_exists (Usize.mul_spec (x := first) (y := block) (by omega))
  obtain ⟨start,a0,v2⟩ := WP.spec_imp_exists (Usize.add_spec (x := base) (y := firstOff) (by omega))
  obtain ⟨off,m2,v3⟩ := WP.spec_imp_exists (Usize.mul_spec (x := column) (y := block) (by omega))
  obtain ⟨src,a1,vs⟩ := WP.spec_imp_exists (Usize.add_spec (x := start) (y := off) (by omega))
  obtain ⟨colOff,m3,v4⟩ := WP.spec_imp_exists (Usize.mul_spec (x := column) (y := cells) (by omega))
  obtain ⟨rowOff,m4,v5⟩ := WP.spec_imp_exists (Usize.mul_spec (x := row) (y := block) (by omega))
  obtain ⟨dst,a2,vd⟩ := WP.spec_imp_exists (Usize.add_spec (x := colOff) (y := rowOff) (by omega))
  obtain ⟨de,a3,ve⟩ := WP.spec_imp_exists (Usize.add_spec (x := dst) (y := block) (by omega))
  obtain ⟨se,a4,vf⟩ := WP.spec_imp_exists (Usize.add_spec (x := src) (y := block) (by omega))
  obtain ⟨part,get,data,size⟩ := WP.spec_imp_exists
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec {start := src, «end» := se} encoded
      (by change src.val ≤ se.val; omega) (by change se.val ≤ encoded.length; omega))
  have read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T)
      encoded {start := src, «end» := se} = ok part := get
  change part.length = se.val - src.val at size
  change part.val = encoded.val.slice src.val se.val at data
  obtain ⟨buf,back,borrow,copy,put⟩ := borrow_copy c scratch part dst de (by omega) (by omega) (by omega)
  simp only [statement.tile_block,m0,m1,a0,m2,a1,m3,m4,a2,a3,borrow,a4,read,copy,put,bind_tc_ok]
  simp [data,vf,vs,vd,v2,v0,v1,v3,v4,v5,Nat.add_mul,Nat.add_assoc]

/-- Iteration order of the two native loops for one tile. The final tile
uses its actual number of columns. -/
def tileJobs (rows count : Nat) : List (Nat × Nat) :=
  (List.range rows).flatMap fun row => (List.range count).map fun col => (row,col)

theorem tile_jobs_exact (rows count : Nat) :
    (tileJobs rows count).Nodup ∧ ∀ row col,
      (row,col) ∈ tileJobs rows count ↔ row < rows ∧ col < count := by
  refine ⟨List.Nodup.product List.nodup_range List.nodup_range,?_⟩
  intro row col
  change (row,col) ∈ List.range rows ×ˢ List.range count ↔ _
  rw [List.mem_product, List.mem_range, List.mem_range]

/-- Materialize the row and local-column indices as native words. Both
conversions fit because the respective loop bounds are already native words. -/
def tileWordJobs (rows count : Std.Usize) : List (Std.Usize × Std.Usize) :=
  (tileJobs rows.val count.val).attach.map fun job =>
    let bounds := ((tile_jobs_exact rows.val count.val).2 job.val.1 job.val.2).mp job.property
    (Usize.ofNatCore job.val.1 (bounds.1.trans rows.hmax),
     Usize.ofNatCore job.val.2 (bounds.2.trans count.hmax))

theorem tile_word_jobs_order (rows count : Std.Usize) :
    (tileWordJobs rows count).map (fun job => (job.1.val,job.2.val)) = tileJobs rows.val count.val := by
  simp [tileWordJobs,List.map_map,Function.comp_def,Usize.ofNatCore_val_eq]
  exact List.attach_map_subtype_val _

/-- Every other iteration leaves a selected word outside its destination.
This is the disjointness condition required by the extracted copy loop. -/
theorem tile_jobs_disjoint (rows count block row col otherRow otherCol component : Nat)
    (first : (row,col) ∈ tileJobs rows count) (other : (otherRow,otherCol) ∈ tileJobs rows count)
    (different : (row,col) ≠ (otherRow,otherCol)) (valid : component < block) :
    let selected := col*(rows*block) + row*block + component
    let dst := otherCol*(rows*block) + otherRow*block
    selected < dst ∨ dst + block ≤ selected := by
  obtain ⟨r,_⟩ := ((tile_jobs_exact rows count).2 _ _).mp first
  obtain ⟨s,_⟩ := ((tile_jobs_exact rows count).2 _ _).mp other
  have order (a b x y : Nat) (xIn : x < rows) (lt : a < b) :
      a*rows+x < b*rows+y := by
    have upper := Nat.mul_le_mul_right rows lt
    rw [Nat.succ_mul] at upper
    omega
  have unequal : col*rows+row ≠ otherCol*rows+otherRow := by
    rcases lt_trichotomy col otherCol with h | h | h
    · exact Nat.ne_of_lt (order _ _ _ _ r h)
    · subst otherCol
      intro eq
      apply different
      have : row = otherRow := by omega
      simp [this]
    · exact Nat.ne_of_gt (order _ _ _ _ s h)
  dsimp only
  simp only [← Nat.mul_assoc, ← Nat.add_mul]
  rcases lt_or_gt_of_ne unequal with h | h
  · left
    have bound := Nat.mul_le_mul_right block h
    rw [Nat.succ_mul] at bound
    omega
  · right
    have bound := Nat.mul_le_mul_right block h
    rw [Nat.succ_mul] at bound
    omega

/-- Execute the extracted block copy in the supplied row and column order. -/
def tileCopies {T : Type} (c : core.marker.Copy T) (encoded : Slice T)
    (stride first block cells : Std.Usize) (scratch : Slice T) :
    List (Std.Usize × Std.Usize) → Result (Slice T)
  | [] => ok scratch
  | (row,column) :: rest => do
    let next ← statement.tile_block c scratch encoded row stride first block column cells
    tileCopies c encoded stride first block cells next rest

/-- Later block copies retain an already written word outside all their
destination ranges, including when the word is in a different column. -/
theorem tile_copies_preserve {T : Type} [Inhabited T] (c : core.marker.Copy T)
    (encoded : Slice T) (stride first block cells : Std.Usize) (scratch : Slice T)
    (jobs : List (Std.Usize × Std.Usize)) (j : Nat)
    (ranges : ∀ job ∈ jobs,
      let src := job.1.val*stride.val + (first.val+job.2.val)*block.val
      let dst := job.2.val*cells.val + job.1.val*block.val
      src + block.val ≤ encoded.length ∧ dst + block.val ≤ scratch.length ∧
        (j < dst ∨ dst + block.val ≤ j)) :
    ∃ out, tileCopies c encoded stride first block cells scratch jobs = ok out ∧
      out.length = scratch.length ∧ out[j]! = scratch[j]! := by
  induction jobs generalizing scratch with
  | nil => exact ⟨scratch,rfl,rfl,rfl⟩
  | cons job rest ih =>
    obtain ⟨row,column⟩ := job
    obtain ⟨srcFit,dstFit,apart⟩ := ranges (row,column) List.mem_cons_self
    have copied := tile_block_write c scratch encoded row stride first block column cells srcFit dstFit
    dsimp only at copied
    let src := row.val*stride.val + (first.val+column.val)*block.val
    let dst := column.val*cells.val + row.val*block.val
    let part := encoded.val.slice src (src+block.val)
    let next := scratch.setSlice! dst part
    have size : next.length = scratch.length := Slice.setSlice!_length ..
    have same : next[j]! = scratch[j]! := by
      rcases apart with before | after
      · exact Slice.setSlice!_getElem!_prefix _ _ _ _ before
      · apply Slice.setSlice!_getElem!_suffix
        have small : part.length ≤ block.val := by simp [part,List.slice_length]
        change dst + block.val ≤ j at after
        omega
    obtain ⟨out,run,len,keep⟩ := ih next (fun pair mem => by
      rw [size]; exact ranges pair (List.mem_cons_of_mem _ mem))
    exact ⟨out,by simp only [tileCopies,copied,bind_tc_ok]; exact run,len.trans size,keep.trans same⟩

/-- A selected block may occur anywhere in the worker traversal. Earlier
copies can have arbitrary contents; the selected copy sets the word and
every later copy preserves it. -/
theorem tile_copies_read {T : Type} [Inhabited T] (c : core.marker.Copy T)
    (encoded : Slice T) (stride first block cells : Std.Usize) (scratch : Slice T)
    (jobs : List (Std.Usize × Std.Usize)) (selected : Std.Usize × Std.Usize)
    (component : Fin block.val) (visited : selected ∈ jobs) (unique : jobs.Nodup)
    (ranges : ∀ job ∈ jobs,
      let src := job.1.val*stride.val + (first.val+job.2.val)*block.val
      let dst := job.2.val*cells.val + job.1.val*block.val
      src + block.val ≤ encoded.length ∧ dst + block.val ≤ scratch.length)
    (apart : ∀ job ∈ jobs, job ≠ selected →
      let j := selected.2.val*cells.val + selected.1.val*block.val + component.val
      let dst := job.2.val*cells.val + job.1.val*block.val
      j < dst ∨ dst + block.val ≤ j) :
    ∃ out, tileCopies c encoded stride first block cells scratch jobs = ok out ∧
      out[selected.2.val*cells.val + selected.1.val*block.val + component.val]! =
        encoded.val[selected.1.val*stride.val + (first.val+selected.2.val)*block.val + component.val]! := by
  induction jobs generalizing scratch with
  | nil => simp at visited
  | cons job rest ih =>
    obtain ⟨row,column⟩ := job
    obtain ⟨srcFit,dstFit⟩ := ranges _ List.mem_cons_self
    let src := row.val*stride.val + (first.val+column.val)*block.val
    let dst := column.val*cells.val + row.val*block.val
    let part := encoded.val.slice src (src+block.val)
    let next := scratch.setSlice! dst part
    have step : statement.tile_block c scratch encoded row stride first block column cells = ok next :=
      tile_block_write c scratch encoded row stride first block column cells srcFit dstFit
    have size : next.length = scratch.length := Slice.setSlice!_length ..
    have tailRange := fun job (mem : job ∈ rest) => ranges job (List.mem_cons_of_mem _ mem)
    by_cases hit : (row,column) = selected
    · subst selected
      obtain ⟨out,run,_,keep⟩ := tile_copies_preserve c encoded stride first block cells next rest
        (dst+component.val) (fun job mem => by
          obtain ⟨a,b⟩ := tailRange job mem
          exact ⟨a,size ▸ b,apart job (List.mem_cons_of_mem _ mem)
            (fun eq => (List.nodup_cons.mp unique).1 (eq ▸ mem))⟩)
      refine ⟨out,by simp only [tileCopies,step,bind_tc_ok]; exact run,keep.trans ?_⟩
      have hi := component.isLt
      change src + block.val ≤ encoded.val.length at srcFit
      change dst + block.val ≤ scratch.length at dstFit
      have partLen : part.length = block.val := by simp [part,List.slice_length]; omega
      rw [show next[dst+component.val]! = part[component.val]! by
        rw [show next = scratch.setSlice! dst part from rfl,
          Slice.setSlice!_getElem!_middle _ _ _ _ (by omega),Nat.add_sub_cancel_left]]
      exact List.getElem!_slice _ _ _ _ (by omega)
    · obtain ⟨out,run,read⟩ := ih next (List.mem_cons.mp visited |>.resolve_left (Ne.symm hit))
        (List.nodup_cons.mp unique).2 (fun job mem => by rw [size]; exact tailRange job mem)
        (fun job mem => apart job (List.mem_cons_of_mem _ mem))
      exact ⟨out,by simp only [tileCopies,step,bind_tc_ok]; exact run,read⟩

/-- The final hash slice of a completed worker is the complete column in
row/component order. All coordinates refer to the same returned buffer. -/
theorem tile_column_slice {T : Type} [Inhabited T] (c : core.marker.Copy T)
    (encoded scratch out : Slice T) (rows stride first block cells column : Std.Usize) (count : Nat)
    (jobs : List (Std.Usize × Std.Usize))
    (order : jobs.map (fun job => (job.1.val,job.2.val)) = tileJobs rows.val count)
    (colIn : column.val < count) (width : cells.val = rows.val*block.val)
    (positive : 0 < block.val)
    (ranges : ∀ job ∈ jobs,
      job.1.val*stride.val + (first.val+job.2.val)*block.val + block.val ≤ encoded.length ∧
      job.2.val*cells.val + job.1.val*block.val + block.val ≤ scratch.length)
    (run : tileCopies c encoded stride first block cells scratch jobs = ok out)
    (fits : column.val*cells.val + cells.val ≤ out.val.length) :
    out.val.slice (column.val*cells.val) (column.val*cells.val + cells.val) =
      List.ofFn (fun i : Fin cells.val =>
        encoded.val[(i.val/block.val)*stride.val + (first.val+column.val)*block.val + i.val%block.val]!) := by
  have unique := (tile_jobs_exact rows.val count).1
  rw [← order] at unique
  apply List.ext_getElem
  · simp [List.slice_length]; omega
  intro j hj _
  have small : j < cells.val := by simp [List.slice_length] at hj; omega
  have r : j/block.val < rows.val := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm,← width]; exact small)
  have visit := ((tile_jobs_exact rows.val count).2 _ _).mpr ⟨r,colIn⟩
  rw [← order] at visit
  obtain ⟨⟨row,col⟩,member,eq⟩ := List.mem_map.mp visit
  have rv := congrArg Prod.fst eq
  have cv := congrArg Prod.snd eq
  change row.val = j/block.val at rv
  change col.val = column.val at cv
  have pos : row.val*block.val + j%block.val = j := by rw [rv,Nat.div_add_mod']
  have inj (a b : Std.Usize × Std.Usize) (h : (a.1.val,a.2.val) = (b.1.val,b.2.val)) : a = b :=
    Prod.ext (UScalar.eq_of_val_eq (congrArg Prod.fst h)) (UScalar.eq_of_val_eq (congrArg Prod.snd h))
  obtain ⟨result,computed,read⟩ := tile_copies_read c encoded stride first block cells scratch jobs (row,col)
    ⟨j%block.val,Nat.mod_lt _ positive⟩ member (List.Nodup.of_map _ unique) ranges (by
      intro job mem different
      have other : (job.1.val,job.2.val) ∈ tileJobs rows.val count := order ▸ List.mem_map_of_mem mem
      have here : (row.val,col.val) ∈ tileJobs rows.val count := order ▸ List.mem_map_of_mem member
      simpa only [width] using tile_jobs_disjoint _ _ block.val _ _ _ _ _ here other
        (fun h => different (inj _ _ h.symm)) (Nat.mod_lt j positive))
  have same : result = out := Result.ok.inj (computed.symm.trans run)
  subst result
  dsimp only at read
  rw [Nat.add_assoc,pos,cv,rv] at read
  rw [List.getElem_slice _ _ _ _ (by omega),List.getElem_ofFn]
  rw [Slice.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem (show column.val*cells.val+j < out.val.length by omega)] at read
  exact read

/-- For the encoded allocation and the worker's actual tile allocation,
the copy sequence succeeds and every column is ready to hash. -/
theorem tile_worker_columns {T : Type} [Inhabited T] (c : core.marker.Copy T)
    (encoded scratch : Slice T) (rows stride first block cells count : Std.Usize) (length : Nat)
    (tileIn : first.val + count.val ≤ length) (strideSize : stride.val = length * block.val)
    (width : cells.val = rows.val * block.val) (positive : 0 < block.val)
    (encodedSize : encoded.length = rows.val * stride.val)
    (scratchSize : scratch.length = count.val * cells.val) :
    ∃ out, tileCopies c encoded stride first block cells scratch (tileWordJobs rows count) = ok out ∧
      ∀ column : Std.Usize, column.val < count.val →
        out.val.slice (column.val*cells.val) (column.val*cells.val + cells.val) =
          List.ofFn (fun i : Fin cells.val => encoded.val[(i.val/block.val)*stride.val +
            (first.val+column.val)*block.val + i.val%block.val]!) := by
  let jobs := tileWordJobs rows count
  have order := tile_word_jobs_order rows count
  have ranges (job : Std.Usize × Std.Usize) (mem : job ∈ jobs) :
      job.1.val*stride.val + (first.val+job.2.val)*block.val + block.val ≤ encoded.length ∧
      job.2.val*cells.val + job.1.val*block.val + block.val ≤ scratch.length := by
    have visited : (job.1.val,job.2.val) ∈ tileJobs rows.val count.val := order ▸ List.mem_map_of_mem mem
    obtain ⟨rowIn,colIn⟩ := ((tile_jobs_exact _ _).2 _ _).mp visited
    obtain ⟨addr,src,_,dst,endBound⟩ := column_hash_copy_bounds _ _ block.val _ _ _ _ rowIn colIn tileIn
    rw [addr] at src
    rw [encodedSize,scratchSize,strideSize,width]
    exact ⟨src,dst.trans endBound⟩
  obtain ⟨out,run,size,_⟩ := tile_copies_preserve c encoded stride first block cells scratch jobs
    scratch.length (fun job mem => by
      obtain ⟨src,dst⟩ := ranges job mem
      exact ⟨src,dst,Or.inr dst⟩)
  refine ⟨out,run,fun column colIn => tile_column_slice c encoded scratch out rows stride first block cells
    column count.val jobs order colIn width positive ranges run ?_⟩
  change _ ≤ out.length
  rw [size,scratchSize, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ colIn

/-- Select the chunk containing a global leaf, and allocate exactly the scratch
words required by that chunk. Its size fits because it is at most the size
of the already allocated encoded array. -/
theorem tile_worker_at_leaf {T : Type} [Inhabited T] (c : core.marker.Copy T) (zero : T)
    (encoded : Slice T) (rows stride block cells length tile : Std.Usize) (leaf : Fin length.val)
    (tilePositive : 0 < tile.val) (blockPositive : 0 < block.val)
    (strideSize : stride.val = length.val * block.val) (width : cells.val = rows.val * block.val)
    (encodedSize : encoded.length = rows.val * stride.val) :
    ∃ (first count : Std.Usize) (scratch out : Slice T),
      first.val = leaf.val / tile.val * tile.val ∧
      count.val = min tile.val (length.val-first.val) ∧
      scratch.val = List.replicate (count.val*cells.val) zero ∧
      tileCopies c encoded stride first block cells scratch (tileWordJobs rows count) = ok out ∧
      let localCol := leaf.val % tile.val
      out.val.slice (localCol*cells.val) (localCol*cells.val + cells.val) =
        List.ofFn (fun i : Fin cells.val => encoded.val[(i.val/block.val)*stride.val +
          leaf.val*block.val + i.val%block.val]!) := by
  let start := leaf.val / tile.val * tile.val
  let n := min tile.val (length.val-start)
  have split : start + leaf.val % tile.val = leaf.val := Nat.div_add_mod' _ _
  have inside := leaf.isLt
  have small := Nat.mod_lt leaf.val tilePositive
  have chunk : start + n ≤ length.val := by dsimp [n]; omega
  have localIn : leaf.val % tile.val < n := by dsimp [n]; omega
  let first := Usize.ofNatCore start (by have := length.hmax; omega)
  let count := Usize.ofNatCore n (by have := length.hmax; omega)
  let col := Usize.ofNatCore (leaf.val % tile.val) (small.trans tile.hmax)
  have fv : first.val = start := Usize.ofNatCore_val_eq _
  have cv : count.val = n := Usize.ofNatCore_val_eq _
  have lv : col.val = leaf.val % tile.val := Usize.ofNatCore_val_eq _
  have cap : count.val*cells.val ≤ Usize.max := by
    calc
      _ ≤ length.val*cells.val := Nat.mul_le_mul_right _ (by omega)
      _ = encoded.length := by rw [encodedSize,width,strideSize]; ring
      _ ≤ _ := encoded.length_ineq
  let scratch : Slice T := ⟨List.replicate (count.val*cells.val) zero,by simpa using cap⟩
  have alloc : scratch.length = count.val*cells.val := List.length_replicate
  obtain ⟨out,run,atCol⟩ := tile_worker_columns c encoded scratch rows stride first block cells count length.val
    (by omega) strideSize width blockPositive encodedSize alloc
  refine ⟨first,count,scratch,out,fv,by rw [fv,cv],rfl,run,?_⟩
  simpa only [lv,fv,split] using atCol col (by omega)

/-- For any tile containing a global column, both native branches supply the
same raw words, component by component, at that column's row offset. -/
theorem column_workers_agree {T : Type} [Inhabited T] (c : core.marker.Copy T)
    (scratch encoded : Slice T) (row stride first block column cells globalCol : Std.Usize)
    (col : globalCol.val = first.val + column.val) (positive : 0 < block.val)
    (srcFits : row.val*stride.val + globalCol.val*block.val + block.val ≤ encoded.length)
    (dstFits : column.val*cells.val + row.val*block.val + block.val ≤ scratch.length) :
    ∃ part out, statement.column_block encoded row stride globalCol block = ok part ∧
      statement.tile_block c scratch encoded row stride first block column cells = ok out ∧
      ∀ i : Fin block.val,
        let dst := column.val*cells.val + row.val*block.val
        let src := row.val*stride.val + globalCol.val*block.val
        out[dst+i.val]! = part.val[i.val]! ∧ part.val[i.val]! = encoded.val[src+i.val]! := by
  obtain ⟨part,single,data,size⟩ := column_block_read encoded row stride globalCol block positive srcFits
  have tile := tile_block_write c scratch encoded row stride first block column cells (col ▸ srcFits) dstFits
  dsimp only at tile
  rw [← col,← data] at tile
  refine ⟨part,_,single,tile,?_⟩
  intro i
  have hi := i.isLt
  change part.val.length = block.val at size
  constructor
  · rw [Slice.setSlice!_getElem!_middle _ _ _ _ (by omega),Nat.add_sub_cancel_left]
  · rw [data,List.getElem!_slice _ _ _ _ (by change _ ≤ encoded.length ∧ _ < _; omega)]

open FormalProof4FHE.HasteBoots
open NativeBrakedownContext (Parameters)
open NativeGoldBlockCode (Stored logSize)
open ConstructedGoldPbsSetupExists (encodedPayload encodedCell word)

open FormalProof4FHE.HasteBoots NativeFields NativeFieldRepresentation in
/-- Canonical storage words for a complete calibrated transform row. -/
def calibratedRowWords (height block : Nat) (raw : List Std.U64) : List Std.U64 :=
  List.ofFn (fun k : Fin (2^height*block) =>
    let coordinate := finProdFinEquiv.symm k
    let w := word (NTTRowCheck.evaluation
      (NTTButterfly.nodes height (NativeNTTRoots.goldilocksRoot height))
      (fun i => goldValue (wireWord (raw[i.val*block+coordinate.2.val]?.getD 0#u64)))
      coordinate.1)
    U64.ofNatCore w.val (by exact w.isLt))

open FormalProof4FHE.HasteBoots NativeFields NativeFieldRepresentation in
/-- The stored encoder row exposes the prescribed word at the physical symbol
and block-component address expected by the column gather. -/
theorem calibrated_raw_row_cell (p : Parameters Stored)
    (table : Fin (2^p.leftVariables.val) → Fin p.code.messageLength.val → Fin p.width.val → Goldilocks)
    (left : Fin (2^p.leftVariables.val)) (lane : Fin p.width.val)
    (raw output : List Std.U64)
    (stored : (raw.map wireWord).map goldValue = List.ofFn (fun i => table left i lane))
    (fits : p.code.messageLength.val ≤ p.code.messageBlocks.val*p.code.blockWidth.val)
    (enough : p.code.messageBlocks.val ≤ 2^logSize p.code)
    (primitive : IsPrimitiveRoot (goldValue p.code.domainRoot) (2^(logSize p.code+1)))
    (root : goldValue p.code.domainRoot = NativeNTTRoots.goldilocksRoot (logSize p.code))
    (words : output = calibratedRowWords (logSize p.code) p.code.blockWidth.val raw)
    (pos : Fin (2^logSize p.code)) (component : Fin p.code.blockWidth.val) :
    (output[pos.val*p.code.blockWidth.val+component.val]?).map wireWord =
      some (word (encodedCell p table pos left.val lane.val component.val)) := by
  let address := finProdFinEquiv (pos,component)
  have atAddress : address.val = pos.val*p.code.blockWidth.val+component.val :=
    RowLayout.address pos component
  have decode (i : Fin (2^logSize p.code)) :
      wireWord (raw[i.val*p.code.blockWidth.val+component.val]?.getD 0#u64) =
        ((raw.map wireWord)[i.val*p.code.blockWidth.val+component.val]?).getD 0 := by
    rw [List.getElem?_map]
    cases raw[i.val*p.code.blockWidth.val+component.val]? <;> rfl
  have evaluated := ConstructedGoldPbsSetupExists.encodedCell_stored p table left lane pos component
    (raw.map wireWord) stored fits enough primitive
  rw [← atAddress,words,calibratedRowWords,List.getElem?_ofFn,dite_eq_left address.isLt]
  simp only [address,finProdFinEquiv.symm_apply_apply,Option.map_some]
  change some (word (NTTRowCheck.evaluation
    (NTTButterfly.nodes (logSize p.code) (NativeNTTRoots.goldilocksRoot (logSize p.code)))
    (fun i => goldValue (wireWord (raw[i.val*p.code.blockWidth.val+component.val]?.getD 0#u64))) pos)) = _
  simp only [decode,← root]
  exact congrArg (fun x => some (word x)) evaluated

open FormalProof4FHE.HasteBoots NativeFields NativeFieldRepresentation in
/-- A flat buffer whose physical rows come from the calibrated encoder
meets the word contract used by column commitments. -/
theorem calibrated_encoded_buffer_cells (p : Parameters Stored)
    (table : Fin (2^p.leftVariables.val) → Fin p.code.messageLength.val → Fin p.width.val → Goldilocks)
    (encoded : Slice Std.U64) (stride : Nat)
    (strideSize : stride = 2^logSize p.code*p.code.blockWidth.val)
    (raw output : Fin (2^p.leftVariables.val) → Fin p.width.val → List Std.U64)
    (stored : ∀ left lane, ((raw left lane).map wireWord).map goldValue =
      List.ofFn (fun i => table left i lane))
    (fits : p.code.messageLength.val ≤ p.code.messageBlocks.val*p.code.blockWidth.val)
    (enough : p.code.messageBlocks.val ≤ 2^logSize p.code)
    (primitive : IsPrimitiveRoot (goldValue p.code.domainRoot) (2^(logSize p.code+1)))
    (root : goldValue p.code.domainRoot = NativeNTTRoots.goldilocksRoot (logSize p.code))
    (words : ∀ left lane, output left lane =
      calibratedRowWords (logSize p.code) p.code.blockWidth.val (raw left lane))
    (read : ∀ (left : Fin (2^p.leftVariables.val)) (lane : Fin p.width.val) (offset : Nat), offset < stride →
      encoded.val[(left.val*p.width.val+lane.val)*stride+offset]? = (output left lane)[offset]?) :
    ∀ (pos : Fin (2^logSize p.code)) (r : Fin (2^p.leftVariables.val*p.width.val))
      (c : Fin p.code.blockWidth.val)
      (src : r.val*stride+pos.val*p.code.blockWidth.val+c.val < encoded.length),
      wireWord (encoded.val[r.val*stride+pos.val*p.code.blockWidth.val+c.val]'src) =
        word (encodedCell p table pos (r.val/p.width.val) (r.val%p.width.val) c.val) := by
  intro pos r c src
  obtain ⟨left,lane,address,leftVal,laneVal⟩ :=
    encoder_row_coordinates (2^p.leftVariables.val) p.width.val r
  have endColumn := Nat.mul_le_mul_right p.code.blockWidth.val (Nat.succ_le_of_lt pos.isLt)
  rw [Nat.succ_mul,← strideSize] at endColumn
  have within : pos.val*p.code.blockWidth.val+c.val < stride := by have := c.isLt; omega
  have actual := read left lane (pos.val*p.code.blockWidth.val+c.val) within
  rw [← address,← Nat.add_assoc,List.getElem?_eq_getElem src] at actual
  have cell := calibrated_raw_row_cell p table left lane (raw left lane) (output left lane)
    (stored left lane) fits enough primitive root (words left lane) pos c
  rw [← actual,Option.map_some,leftVal,laneVal] at cell
  exact Option.some.inj cell

open NativeFieldRepresentation NativeFields in
/-- The actual commitment branch returns the complete modeled payload if
the encoder stores the prescribed word at every row and component. -/
theorem calibrated_column_encoded_payload (p : Parameters Stored)
    (fits : 2^p.leftVariables.val*p.width.val*p.code.blockWidth.val < 2^64)
    (table : Fin (2^p.leftVariables.val) → Fin p.code.messageLength.val → Fin p.width.val → Goldilocks)
    (pos : Fin (2^logSize p.code)) (encoded : Slice Std.U64) (rows stride column block : Std.Usize)
    (rowCount : rows.val = 2^p.leftVariables.val*p.width.val)
    (width : block.val = p.code.blockWidth.val) (positive : 0 < block.val) (atColumn : column.val = pos.val)
    (strideSize : stride.val = 2^logSize p.code * block.val) (extent : encoded.length = rows.val * stride.val)
    (cell : ∀ (r : Fin rows.val) (c : Fin block.val) (src : r.val*stride.val+column.val*block.val+c.val < encoded.length),
      wireWord (encoded.val[r.val*stride.val+column.val*block.val+c.val]'src) =
        word (encodedCell p table pos (r.val/p.width.val) (r.val%p.width.val) c.val))
    (tableZero : Bool) :
    let raw := encoded.val.map wireWord
    let guarded := raw.all fun w => decide (w.val < goldilocksModulus ∧ goldValue w = goldValue 0)
    (if tableZero && guarded then ok (List.replicate (rows.val*block.val) (wireWord (0#u64))) else do
      let words ← directColumnReads encoded rows stride column block (List.range rows.val).attach
      ok (words.map wireWord)) = ok (encodedPayload p fits table pos).val := by
  have bound : column.val < 2^logSize p.code := atColumn ▸ pos.isLt
  refine (calibrated_column_hash_words encoded rows stride column block _ bound positive strideSize extent tableZero).trans ?_
  congr 1
  unfold encodedPayload
  simp only [← rowCount,← width]
  apply gathered_column_payload
  · simpa only [List.length_map] using extent
  · rw [strideSize,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ bound
  · intro r c src dst
    have hsrc : r.val*stride.val+column.val*block.val+c.val < encoded.length := by simpa using src
    have rowIndex : (r.val*block.val+c.val)/block.val = r.val := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ positive,Nat.div_eq_of_lt c.isLt,Nat.zero_add]
    simpa [rowIndex,Nat.mod_eq_of_lt c.isLt] using cell r c hsrc

/-- A row of canonical zeros takes the native fill branch. Every output
position of that fill agrees with the modeled encoder, including padding. -/
theorem zero_row_word (p : Parameters Stored)
    (table : Fin (2^p.leftVariables.val) → Fin p.code.messageLength.val → Fin p.width.val → NativeFields.Goldilocks)
    (left : Fin (2^p.leftVariables.val)) (lane : Fin p.width.val)
    (zeroRow : ∀ i, table left i lane = 0) (pos : Fin (2^logSize p.code)) (component : ℕ) :
    wireWord (0#u64) = word (encodedCell p table pos left.val lane.val component) := by
  have cell : encodedCell p table pos left.val lane.val component = 0 := by
    classical
    simp [encodedCell, left.isLt, lane.isLt, BlockEncoder.encode, RowLayout.padded, zeroRow]
  rw [cell]
  decide +kernel

/-- A zero table gives the exact repeated raw word vector hashed once by
the shared-leaf branch, independently of the column index. -/
theorem zero_table_column_words (p : Parameters Stored)
    (fits : 2^p.leftVariables.val*p.width.val*p.code.blockWidth.val < 2^64)
    (table : Fin (2^p.leftVariables.val) → Fin p.code.messageLength.val → Fin p.width.val → NativeFields.Goldilocks)
    (zero : ∀ l i lane, table l i lane = 0) (pos : Fin (2^logSize p.code)) :
    (encodedPayload p fits table pos).val =
      List.replicate (2^p.leftVariables.val*p.width.val*p.code.blockWidth.val) (wireWord (0#u64)) := by
  have cell (l lane c : Nat) : encodedCell p table pos l lane c = 0 := by
    classical
    unfold encodedCell
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> simp [BlockEncoder.encode,RowLayout.padded,zero]
  have wordZero : word 0 = wireWord (0#u64) := by decide +kernel
  simp [encodedPayload,cell,wordZero]

/-- The cell stored by the tiled branch is the exact canonical word in the
modeled Merkle leaf whenever the row encoder produces that raw word. -/
theorem tile_encoded_cell (c : core.marker.Copy Std.U64) (scratch encoded : Slice Std.U64)
    (p : Parameters Stored) (fits : 2^p.leftVariables.val*p.width.val*p.code.blockWidth.val < 2^64)
    (table : Fin (2^p.leftVariables.val) → Fin p.code.messageLength.val → Fin p.width.val → NativeFields.Goldilocks)
    (pos : Fin (2^logSize p.code)) (j : Fin (2^p.leftVariables.val*p.width.val*p.code.blockWidth.val))
    (row stride first block column cells globalCol : Std.Usize)
    (width : block.val = p.code.blockWidth.val) (positive : 0 < block.val)
    (r : row.val = j.val / block.val) (g : globalCol.val = pos.val)
    (col : globalCol.val = first.val + column.val)
    (srcFits : row.val*stride.val + globalCol.val*block.val + block.val ≤ encoded.length)
    (dstFits : column.val*cells.val + row.val*block.val + block.val ≤ scratch.length)
    (encoder : wireWord encoded.val[row.val*stride.val + pos.val*block.val + j.val%block.val]! =
      word (encodedCell p table pos (row.val / p.width.val) (row.val % p.width.val) (j.val % block.val))) :
    ∃ out, statement.tile_block c scratch encoded row stride first block column cells = ok out ∧
      wireWord out[column.val*cells.val+j.val]! =
        (encodedPayload p fits table pos).val[j.val]'(by simp) := by
  obtain ⟨part,out,_,tile,atIndex⟩ := column_workers_agree c scratch encoded row stride first block column cells globalCol
    col positive srcFits dstFits
  obtain ⟨copied,read⟩ := atIndex ⟨j.val%block.val,Nat.mod_lt _ positive⟩
  dsimp only at copied read
  have off : row.val*block.val + j.val%block.val = j.val := by rw [r,Nat.div_add_mod']
  rw [Nat.add_assoc,off] at copied
  rw [g] at read
  refine ⟨out,tile,?_⟩
  rw [copied,read,encoder]
  simp only [encodedPayload,List.getElem_ofFn,r,width]

/-- The native domain update followed by the canonical serialization of
the gathered words produces exactly the modeled SHA-512 input. -/
theorem column_leaf_input (actual expected : NativeLookupRequestWire.Row)
    (length : actual.val.length = expected.val.length)
    (cells : ∀ i (ha : i < actual.val.length) (he : i < expected.val.length),
      actual.val[i]'ha = expected.val[i]'he) :
    columnDomainBytes ++ NativeLookupRequestWire.rowCodec.encode actual =
      NativeGoldColumnAuthentication.leafInput expected := by
  have same : actual = expected := Subtype.ext (List.ext_getElem length cells)
  subst expected
  rfl

end HasteBootsExtractedStatement
