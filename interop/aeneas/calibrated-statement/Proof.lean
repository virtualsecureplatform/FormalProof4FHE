namespace HasteBootsExtractedStatement
open Aeneas Aeneas.Std Result

theorem word_at_end (input : Slice Std.U8) (pos : Std.Usize) (past : pos ≥ input.len) :
    statement.word input pos = ok none := by
  simp only [statement.word, past, ↓reduceIte]

/-- The single-byte bincode branch uses the observed byte and advances one byte. -/
theorem word_small (input : Slice Std.U8) (pos next : Std.Usize) (tag : Std.U8)
    (inside : pos < input.len) (read : input.index_usize pos = ok tag)
    (advance : pos + 1#usize = ok next) (small : tag ≤ 250#u8) :
    statement.word input pos = ok (some (core.convert.num.FromU64U8.from tag,next)) := by
  have nonneg : 0#u8 ≤ tag := (UScalar.le_equiv ..).mpr (Nat.zero_le _)
  simp only [statement.word, not_le_of_gt inside, ↓reduceIte, read, bind_tc_ok, advance, nonneg,
    small, lift]

/-- The statement prefix consumes three ciphertexts and returns their end cursor. -/
theorem statement_prefix_iff (input : Slice Std.U8) (parsed : Array (Array Std.U64 728#usize × Std.U64) 3#usize)
    (stop : Std.Usize) :
    statement.statement_prefix input = ok (some (parsed,stop)) ↔
      ∃ left p right q output,
        statement.ciphertext input 0#usize = ok (some (left,p)) ∧
        statement.ciphertext input p = ok (some (right,q)) ∧
        statement.ciphertext input q = ok (some (output,stop)) ∧
        parsed = Array.make 3#usize [left,right,output] := by
  constructor
  · intro h
    unfold statement.statement_prefix at h
    cases first : statement.ciphertext input 0#usize with
    | ok value =>
      cases value with
      | some pair =>
        obtain ⟨left,p⟩ := pair
        cases second : statement.ciphertext input p with
        | ok value =>
          cases value with
          | some pair =>
            obtain ⟨right,q⟩ := pair
            cases third : statement.ciphertext input q with
            | ok value =>
              cases value with
              | some pair =>
                obtain ⟨output,r⟩ := pair
                have fields : Array.make 3#usize [left,right,output] = parsed ∧ r = stop := by
                  simpa [first,second,third] using h
                exact ⟨left,p,right,q,output,rfl,second,fields.2 ▸ third,fields.1.symm⟩
              | none => simp [first,second,third] at h
            | fail _ => simp [first,second,third] at h
            | div => simp [first,second,third] at h
          | none => simp [first,second] at h
        | fail _ => simp [first,second] at h
        | div => simp [first,second] at h
      | none => simp [first] at h
    | fail _ => simp [first] at h
    | div => simp [first] at h
  · rintro ⟨left,p,right,q,output,h₁,h₂,h₃,rfl⟩
    simp [statement.statement_prefix,h₁,h₂,h₃]

/-- Successful parsing consumes the three ciphertexts in order, ending at EOF. -/
theorem statement_iff (input : Slice Std.U8) (parsed : Array (Array Std.U64 728#usize × Std.U64) 3#usize) :
    statement.statement input = ok (some parsed) ↔
      ∃ left p right q output,
        statement.ciphertext input 0#usize = ok (some (left,p)) ∧
        statement.ciphertext input p = ok (some (right,q)) ∧
        statement.ciphertext input q = ok (some (output,Slice.len input)) ∧
        parsed = Array.make 3#usize [left,right,output] := by
  constructor
  · intro h
    unfold statement.statement at h
    cases prefixRun : statement.statement_prefix input with
    | fail _ => simp [prefixRun] at h
    | div => simp [prefixRun] at h
    | ok value =>
      cases value with
      | none => simp [prefixRun] at h
      | some pair =>
        obtain ⟨fields,stop⟩ := pair
        by_cases endPos : stop = input.len
        · subst stop
          have same : fields = parsed := by simpa [prefixRun] using h
          subst fields
          exact (statement_prefix_iff input parsed input.len).mp prefixRun
        · simp [prefixRun,endPos] at h
  · intro fields
    have prefixRun := (statement_prefix_iff input parsed input.len).mpr fields
    simp [statement.statement,prefixRun]

/-- The joined entrypoint splits at the cursor produced by the statement parser. -/
theorem joined_files_prefix (input statementFile proofFile : Slice Std.U8)
    (run : statement.joined_files input = ok (some (statementFile,proofFile))) :
    ∃ fields stop, statement.statement_prefix input = ok (some (fields,stop)) ∧
      statementFile.val ++ proofFile.val = input.val ∧ proofFile.val = input.val.drop stop.val := by
  unfold statement.joined_files at run
  cases prefixRun : statement.statement_prefix input with
  | fail _ => simp [prefixRun] at run
  | div => simp [prefixRun] at run
  | ok value =>
    cases value with
    | none => simp [prefixRun] at run
    | some pair =>
      obtain ⟨fields,stop⟩ := pair
      simp only [prefixRun,bind_tc_ok] at run
      split at run
      · rename_i fits
        have bound : stop.val ≤ input.length :=
          (UScalar.le_equiv ..).mp fits |>.trans_eq (Slice.len_val input)
        obtain ⟨⟨left,right⟩,splitRun,_,_,frontBytes,backBytes⟩ :=
          WP.spec_imp_exists (core.slice.Slice.split_at.spec input stop bound)
        simp only [splitRun,bind_tc_ok,Result.ok.injEq,Option.some.injEq,Prod.mk.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        exact ⟨fields,stop,rfl,by rw [frontBytes,backBytes,List.take_append_drop],backBytes⟩
      · simp at run

/-- The two slices reconstruct the submitted bytes. -/
theorem joined_files_reconstruct (input statementFile proofFile : Slice Std.U8)
    (run : statement.joined_files input = ok (some (statementFile,proofFile))) :
    statementFile.val ++ proofFile.val = input.val := by
  obtain ⟨_,_,_,bytes,_⟩ := joined_files_prefix input statementFile proofFile run
  exact bytes

end HasteBootsExtractedStatement
