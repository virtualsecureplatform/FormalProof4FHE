namespace HasteBootsExtractedStatement
open FormalProof4FHE.HasteBoots
open Aeneas Aeneas.Std Result

/-- The four Rust slice bounds for an active blind-key row all fit, and
each half receives precisely 1024 consecutive coefficients. -/
theorem blind_row_ranges (row : Std.Usize) (active : row.val < 728) :
    ∃ a ae b be : Std.Usize,
      statement.blind_row_ranges 1024#usize 1048576#usize row = ok (a,ae,b,be) ∧
      a.val = row.val * 1024 ∧ ae.val = a.val + 1024 ∧
      b.val = 1048576 + a.val ∧ be.val = b.val + 1024 := by
  obtain ⟨a,ma,ha⟩ := WP.spec_imp_exists (Usize.mul_spec (x := row) (y := 1024#usize) (by scalar_tac))
  obtain ⟨next,inc,hn⟩ := WP.spec_imp_exists (Usize.add_spec (x := row) (y := 1#usize) (by scalar_tac))
  obtain ⟨ae,me,he⟩ := WP.spec_imp_exists (Usize.mul_spec (x := next) (y := 1024#usize) (by scalar_tac))
  obtain ⟨b,ab,hb⟩ := WP.spec_imp_exists (Usize.add_spec (x := 1048576#usize) (y := a) (by scalar_tac))
  obtain ⟨be,abe,hbe⟩ := WP.spec_imp_exists (Usize.add_spec (x := 1048576#usize) (y := ae) (by scalar_tac))
  refine ⟨a,ae,b,be,?_,?_,?_,?_,?_⟩
  · simp only [statement.blind_row_ranges,ma,inc,me,ab,abe,bind_tc_ok]
  all_goals scalar_tac

private theorem borrow_copy {T : Type} (c : core.marker.Copy T) (v src : Slice T)
    (lo hi : Std.Usize) (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ v.length)
    (length : hi.val - lo.val = src.length) :
    ∃ part back,
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T)
        v {start := lo, «end» := hi} = ok (part,back) ∧
      core.slice.Slice.copy_from_slice c part src = ok src ∧
      back src = v.setSlice! lo.val src.val := by
  obtain ⟨⟨part,back⟩,borrow,_,size,update⟩ := WP.spec_imp_exists
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      {start := lo, «end» := hi} v hlo hhi)
  obtain ⟨result,copy,rfl⟩ := WP.spec_imp_exists
    (core.slice.Slice.copy_from_slice.step_spec c part src (size.trans length))
  exact ⟨part,back,borrow,copy,update _⟩

/-- Executing the two extracted Rust copies updates precisely the specified
subranges of the original allocation, for any coefficient type and contents. -/
theorem blind_row_write {T : Type} (c : core.marker.Copy T) (v a b : Slice T)
    (row : Std.Usize) (active : row.val < 728) (allocated : v.length = 2097152)
    (la : a.length = 1024) (lb : b.length = 1024) :
    statement.blind_copy_row c v 1024#usize 1048576#usize row a b =
      ok ((v.setSlice! (row.val*1024) a.val).setSlice! (1048576+row.val*1024) b.val) := by
  obtain ⟨lo,ma,ha⟩ := WP.spec_imp_exists (Usize.mul_spec (x := row) (y := 1024#usize) (by scalar_tac))
  obtain ⟨next,inc,hn⟩ := WP.spec_imp_exists (Usize.add_spec (x := row) (y := 1#usize) (by scalar_tac))
  obtain ⟨hi,me,he⟩ := WP.spec_imp_exists (Usize.mul_spec (x := next) (y := 1024#usize) (by scalar_tac))
  obtain ⟨blo,ab,hb⟩ := WP.spec_imp_exists (Usize.add_spec (x := 1048576#usize) (y := lo) (by scalar_tac))
  obtain ⟨bhi,abe,hbe⟩ := WP.spec_imp_exists (Usize.add_spec (x := 1048576#usize) (y := hi) (by scalar_tac))
  obtain ⟨pa,ba,ra,ca,ua⟩ := borrow_copy c v a lo hi (by scalar_tac) (by scalar_tac) (by scalar_tac)
  obtain ⟨pb,bb,rb,cb,ub⟩ := borrow_copy c (v.setSlice! lo.val a.val) b blo bhi
    (by scalar_tac) (by rw [Slice.setSlice!_length]; scalar_tac) (by scalar_tac)
  simp only [statement.blind_copy_row,ma,inc,me,ra,ca,ua,ab,abe,rb,cb,ub,bind_tc_ok]
  congr 3
  scalar_tac

/-- Each coefficient addressed by either native copy equals its position
in the modeled blind-key commitment input, for arbitrary transformed rows. -/
theorem blind_copy_coefficients
    (rows : Fin 728 → NativeBlindRotation.Cipher NativeFields.goldilocksModulus 1024)
    (row a ae b be : Std.Usize) (active : row.val < 728)
    (run : statement.blind_row_ranges 1024#usize 1048576#usize row = ok (a,ae,b,be))
    (i : Fin 1024) :
    a.val + i.val < ae.val ∧ b.val + i.val < be.val ∧
    ConstructedGoldPbsBlindSetup.line rows (a.val + i.val) = rows ⟨row.val,active⟩ false i ∧
    ConstructedGoldPbsBlindSetup.line rows (b.val + i.val) = rows ⟨row.val,active⟩ true i := by
  obtain ⟨_,_,_,_,same,ha,he,hb,hbe⟩ := blind_row_ranges row active
  cases Result.ok.inj (run.symm.trans same)
  have hi := i.isLt
  refine ⟨by omega,by omega,?_,?_⟩
  all_goals
    unfold ConstructedGoldPbsBlindSetup.line
    rw [dite_eq_left (by omega)]
    congr 1 <;> simp [Fin.ext_iff] <;> omega

/-- Read the actual post-copy slice at both native destinations. The
source slices may use any word representation with the supplied field view. -/
theorem blind_write_read {T : Type} [Inhabited T] (c : core.marker.Copy T)
    (value : T → NativeFields.Goldilocks) (v a b : Slice T)
    (rows : Fin 728 → NativeBlindRotation.Cipher NativeFields.goldilocksModulus 1024)
    (row : Std.Usize) (active : row.val < 728) (allocated : v.length = 2097152)
    (la : a.length = 1024) (lb : b.length = 1024)
    (inputs : ∀ i : Fin 1024, value a.val[i.val]! = rows ⟨row.val,active⟩ false i ∧
      value b.val[i.val]! = rows ⟨row.val,active⟩ true i) :
    ∃ out, statement.blind_copy_row c v 1024#usize 1048576#usize row a b = ok out ∧
      ∀ i : Fin 1024,
        let j := row.val * 1024 + i.val
        value out[j]! = ConstructedGoldPbsBlindSetup.line rows j ∧
        value out[1048576+j]! = ConstructedGoldPbsBlindSetup.line rows (1048576+j) := by
  refine ⟨_,blind_row_write c v a b row active allocated la lb,?_⟩
  intro i
  dsimp only
  obtain ⟨lo,hi,blo,bhi,run,hlo,_,hblo,_⟩ := blind_row_ranges row active
  obtain ⟨_,_,left,right⟩ := blind_copy_coefficients rows row lo hi blo bhi active run i
  rw [hblo,hlo,Nat.add_assoc] at right
  rw [hlo] at left
  have small := i.isLt
  constructor
  · rw [Slice.setSlice!_getElem!_prefix _ _ _ _ (by omega),
      Slice.setSlice!_getElem!_middle _ _ _ _ (by change _ ≤ _ ∧ _ < a.length ∧ _ < v.length; omega),
      Nat.add_sub_cancel_left,left]
    exact (inputs i).1
  · rw [Slice.setSlice!_getElem!_middle _ _ _ _ (by rw [Slice.setSlice!_length]; change _ ≤ _ ∧ _ < b.length ∧ _ < v.length; omega),
      show 1048576 + (row.val * 1024 + i.val) - (1048576 + row.val * 1024) = i.val by omega,right]
    exact (inputs i).2

/-- The two padding intervals contain zero in the commitment input and
lie outside both native copies for every active row. -/
theorem blind_padding
    (rows : Fin 728 → NativeBlindRotation.Cipher NativeFields.goldilocksModulus 1024)
    (pos : Nat) (padding : 728*1024 ≤ pos ∧ pos < 1048576 ∨
      1048576 + 728*1024 ≤ pos ∧ pos < 2097152)
    (row a ae b be : Std.Usize) (active : row.val < 728)
    (run : statement.blind_row_ranges 1024#usize 1048576#usize row = ok (a,ae,b,be)) :
    (pos < a.val ∨ ae.val ≤ pos) ∧ (pos < b.val ∨ be.val ≤ pos) ∧
    ConstructedGoldPbsBlindSetup.line rows pos = 0 := by
  obtain ⟨_,_,_,_,same,ha,he,hb,hbe⟩ := blind_row_ranges row active
  cases Result.ok.inj (run.symm.trans same)
  refine ⟨by omega,by omega,?_⟩
  unfold ConstructedGoldPbsBlindSetup.line
  exact dite_eq_right (by omega)

theorem blind_write_preserves_padding {T : Type} [Inhabited T] (c : core.marker.Copy T)
    (v a b out : Slice T) (row : Std.Usize) (active : row.val < 728)
    (allocated : v.length = 2097152) (la : a.length = 1024) (lb : b.length = 1024)
    (run : statement.blind_copy_row c v 1024#usize 1048576#usize row a b = ok out)
    (pos : Nat) (padding : 728*1024 ≤ pos ∧ pos < 1048576 ∨
      1048576 + 728*1024 ≤ pos ∧ pos < 2097152) : out[pos]! = v[pos]! := by
  cases Result.ok.inj (run.symm.trans (blind_row_write c v a b row active allocated la lb))
  change a.val.length = 1024 at la
  change b.val.length = 1024 at lb
  rcases padding with low | high
  · rw [Slice.setSlice!_getElem!_prefix _ _ _ _ (by omega),
      Slice.setSlice!_getElem!_suffix _ _ _ _ (by omega)]
  · rw [Slice.setSlice!_getElem!_suffix _ _ _ _ (by omega),
      Slice.setSlice!_getElem!_suffix _ _ _ _ (by omega)]

end HasteBootsExtractedStatement
