namespace HasteBootsExtractedStatement
open Aeneas Aeneas.Std Result

/-- The actual word parser consumed these values consecutively. -/
inductive Reads (input : Slice Std.U8) : Std.Usize → List Std.U64 → Std.Usize → Prop where
  | nil (pos) : Reads input pos [] pos
  | cons {pos value next rest stop} : statement.word input pos = ok (some (value,next)) →
      Reads input next rest stop → Reads input pos (value :: rest) stop

theorem Reads.append {input pos xs mid ys stop} (first : Reads input pos xs mid)
    (last : Reads input mid ys stop) : Reads input pos (xs ++ ys) stop := by
  induction first with
  | nil => exact last
  | cons head _ ih => exact Reads.cons head (ih last)

theorem Reads.split {input pos stop} (xs ys : List Std.U64)
    (reads : Reads input pos (xs ++ ys) stop) :
    ∃ mid, Reads input pos xs mid ∧ Reads input mid ys stop := by
  induction xs generalizing pos with
  | nil => exact ⟨pos,.nil _,reads⟩
  | cons x xs ih =>
    cases reads with
    | cons first rest =>
      obtain ⟨mid,left,right⟩ := ih rest
      exact ⟨mid,.cons first left,right⟩

private theorem take_set_next {α} (xs : List α) (i : Nat) (x : α) (bound : i < xs.length) :
    (xs.set i x).take (i+1) = xs.take i ++ [x] := by
  induction xs generalizing i with
  | nil => simp at bound
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [List.set, List.take, ih i (by simpa using bound)]

private theorem loop_step (input : Slice Std.U8) (pos : Std.Usize) (mask : Array Std.U64 728#usize)
    (index : Std.Usize) (failed : Bool) :
    statement.ciphertext_loop input pos mask index failed =
      match statement.ciphertext_loop.body input pos mask index failed with
      | ok (.cont (p,m,i,f)) => statement.ciphertext_loop input p m i f
      | ok (.done v) => ok v
      | fail e => fail e
      | div => div := by
  unfold statement.ciphertext_loop
  rw [loop]
  dsimp only
  cases stepResult : statement.ciphertext_loop.body input pos mask index failed with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

private theorem failed_loop (input : Slice Std.U8) (pos : Std.Usize) (mask : Array Std.U64 728#usize)
    (i : Std.Usize) : statement.ciphertext_loop input pos mask i true = ok (pos,mask,true) := by
  rw [loop_step]
  by_cases small : i < statement.MASK_WORDS <;> simp [statement.ciphertext_loop.body,small]

theorem loop_reads (input : Slice Std.U8) (pos : Std.Usize) (mask : Array Std.U64 728#usize)
    (i : Std.Usize) (stop : Std.Usize) (out : Array Std.U64 728#usize)
    (run : statement.ciphertext_loop input pos mask i false = ok (stop,out,false)) :
    ∃ words, Reads input pos words stop ∧ out.val = mask.val.take i.val ++ words := by
  rw [loop_step] at run
  by_cases inside : i < statement.MASK_WORDS
  · have bound : i.val < 728 := by simpa [statement.MASK_WORDS] using inside
    obtain ⟨nextIndex,add,advance⟩ := WP.spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    cases h : statement.word input pos with
    | fail e => simp [statement.ciphertext_loop.body,inside,h] at run
    | div => simp [statement.ciphertext_loop.body,inside,h] at run
    | ok result =>
      cases result with
      | none => simp [statement.ciphertext_loop.body,inside,h,failed_loop] at run
      | some pair =>
        obtain ⟨value,next⟩ := pair
        have len : mask.val.length = 728 := mask.property
        obtain ⟨updated,setOk,updatedEq⟩ := WP.spec_imp_exists
          (Array.update_spec mask i value (by simpa only [Array.length] using bound.trans_le len.ge))
        simp only [statement.ciphertext_loop.body,inside,↓reduceIte,Bool.false_eq_true,h,
          bind_tc_ok,setOk,add] at run
        obtain ⟨rest,reads,same⟩ := loop_reads input next updated nextIndex stop out run
        refine ⟨value :: rest,.cons h reads,?_⟩
        rw [same,updatedEq]
        change (mask.val.set i.val value).take nextIndex.val ++ rest = _
        have av : nextIndex.val = i.val + 1 := advance
        rw [av,take_set_next _ _ _ (by omega),List.append_assoc]
        rfl
  · simp [statement.ciphertext_loop.body,inside] at run
    obtain ⟨rfl,rfl⟩ := run
    refine ⟨[],.nil _,?_⟩
    have len : mask.val.length = 728 := mask.property
    have large : 728 ≤ i.val := by
      simpa [statement.MASK_WORDS] using inside
    simp [List.take_of_length_le (by omega : mask.val.length ≤ i.val)]
termination_by 728 - i.val
decreasing_by change nextIndex.val = i.val + 1 at advance; omega

/-- The mask loop reads an entire sequence that fills its remaining slots. -/
theorem loop_of_reads {input pos words stop} (reads : Reads input pos words stop)
    (mask : Array Std.U64 728#usize) (i : Std.Usize) (count : i.val + words.length = 728) :
    ∃ out, statement.ciphertext_loop input pos mask i false = ok (stop,out,false) ∧
      out.val = mask.val.take i.val ++ words := by
  induction reads generalizing mask i with
  | nil pos =>
    have done : ¬ i < statement.MASK_WORDS := by
      simp only [List.length_nil,Nat.add_zero] at count
      simp [statement.MASK_WORDS,count]
    refine ⟨mask,by rw [loop_step]; simp [statement.ciphertext_loop.body,done],?_⟩
    have size : mask.val.length = 728 := mask.property
    rw [List.append_nil,List.take_of_length_le (by simp only [List.length_nil,Nat.add_zero] at count; omega)]
  | @cons pos value next rest stop first reads ih =>
    have bound : i.val < 728 := by simp only [List.length_cons] at count; omega
    have inside : i < statement.MASK_WORDS := by simpa [statement.MASK_WORDS] using bound
    have len : mask.val.length = 728 := mask.property
    obtain ⟨updated,setOk,updatedEq⟩ := WP.spec_imp_exists
      (Array.update_spec mask i value (by simpa only [Array.length] using bound.trans_le len.ge))
    obtain ⟨nextIndex,add,advance⟩ :=
      WP.spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have av : nextIndex.val = i.val + 1 := advance
    obtain ⟨out,run,words⟩ := ih updated nextIndex (by simp only [List.length_cons] at count; omega)
    refine ⟨out,?_,?_⟩
    · rw [loop_step]
      simp only [statement.ciphertext_loop.body,inside,↓reduceIte,Bool.false_eq_true,first,
        bind_tc_ok,setOk,add]
      exact run
    · rw [words,updatedEq]
      change (mask.val.set i.val value).take nextIndex.val ++ rest = _
      rw [av,take_set_next _ _ _ (by omega),List.append_assoc]
      rfl

/-- Every returned ciphertext corresponds to its count, all mask words in order,
and its body in the very next position. -/
theorem ciphertext_reads (input : Slice Std.U8) (pos stop : Std.Usize)
    (mask : Array Std.U64 728#usize) (body : Std.U64)
    (run : statement.ciphertext input pos = ok (some ((mask,body),stop))) :
    Reads input pos (728#u64 :: mask.val ++ [body]) stop := by
  unfold statement.ciphertext at run
  cases first : statement.word input pos with
  | fail _ => simp [first] at run
  | div => simp [first] at run
  | ok value =>
    cases value with
    | none => simp [first] at run
    | some pair =>
      obtain ⟨count,start⟩ := pair
      have cast : UScalar.cast .U64 statement.MASK_WORDS = 728#u64 := by
        apply UScalar.eq_imp
        simp [statement.MASK_WORDS, UScalar.cast_val_eq]
      simp only [first,bind_tc_ok,lift,cast] at run
      split at run
      · simp at run
      rename_i countOk
      have eqCount : count = 728#u64 := by
        apply UScalar.eq_imp
        simpa using countOk
      subst count
      cases sub : input.len - start with
      | fail _ => simp [sub] at run
      | div => simp [sub] at run
      | ok remaining =>
        simp only [sub,bind_tc_ok] at run
        split at run
        · simp at run
        cases loopRun : statement.ciphertext_loop input start (Array.repeat 728#usize 0#u64) 0#usize false with
        | fail _ => simp [loopRun] at run
        | div => simp [loopRun] at run
        | ok triple =>
          obtain ⟨cursor,values,f⟩ := triple
          cases f with
          | true => simp [loopRun] at run
          | false =>
            obtain ⟨words,readWords,eqWords⟩ := loop_reads _ _ _ _ _ _ loopRun
            have sequence : values.val = words := by simpa using eqWords
            cases last : statement.word input cursor with
            | fail _ => simp [loopRun,last] at run
            | div => simp [loopRun,last] at run
            | ok value =>
              cases value with
              | none => simp [loopRun,last] at run
              | some pair =>
                obtain ⟨v,finalPos⟩ := pair
                simp [loopRun,last] at run
                obtain ⟨rfl,rfl,rfl⟩ := run
                apply Reads.cons first
                rw [sequence]
                have bodyRead := Reads.cons last (Reads.nil finalPos)
                exact readWords.append bodyRead

/-- The words of the three returned ciphertexts in their on-wire order. -/
def ciphertextWords (c : Array Std.U64 728#usize × Std.U64) : List Std.U64 :=
  728#u64 :: c.1.val ++ [c.2]

theorem statement_reads (input : Slice Std.U8) (parsed : Array (Array Std.U64 728#usize × Std.U64) 3#usize)
    (run : statement.statement input = ok (some parsed)) :
    Reads input 0#usize (parsed.val.flatMap ciphertextWords) input.len := by
  obtain ⟨l,p,r,q,o,hl,hr,ho,rfl⟩ := (statement_iff input parsed).mp run
  have a := ciphertext_reads input _ _ l.1 l.2 hl
  have b := ciphertext_reads input _ _ r.1 r.2 hr
  have c := ciphertext_reads input _ _ o.1 o.2 ho
  simpa [Array.make, ciphertextWords] using a.append (b.append c)

end HasteBootsExtractedStatement
