namespace HasteBootsExtractedStatement
open Aeneas Aeneas.Std Result

private abbrev GoldIter := core.slice.iter.IterMut Std.U64

private theorem normalizeStep (it : GoldIter) (back : GoldIter → GoldIter) :
    statement.normalize_slice_loop it back =
      match statement.normalize_slice_loop.body it back with
      | ok (.cont (j,f)) => statement.normalize_slice_loop j f
      | ok (.done r) => ok r
      | fail e => fail e
      | div => div := by
  unfold statement.normalize_slice_loop
  rw [loop]
  dsimp only
  cases h : statement.normalize_slice_loop.body it back with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

private theorem normalizeRest (norm : Std.U64 → Std.U64)
    (convert : ∀ x, statement.native_field.Goldilocks.Insts.StatementNative_fieldFieldU64.canonicalized x = ok (norm x))
    (rest pre : List Std.U64) (s : Slice Std.U64) (parts : s.val = pre ++ rest)
    (back : GoldIter → GoldIter) :
    statement.normalize_slice_loop ⟨s,pre.length⟩ back =
      ok (back ⟨⟨pre ++ rest.map norm,by simpa [parts] using s.property⟩,s.val.length⟩) := by
  induction rest generalizing pre back with
  | nil =>
    rw [normalizeStep]
    have endIdx : ¬pre.length < s.len.val := by change ¬pre.length < s.val.length; simp [parts]
    simp only [statement.normalize_slice_loop.body,core.slice.iter.IteratorIterMut.next,
      endIdx,↓reduceDIte,bind_tc_ok,List.map_nil,List.append_nil]
    cases s with
    | mk l prop =>
      change l = pre ++ [] at parts
      simp only [List.append_nil] at parts
      subst pre
      rfl
  | cons x xs ih =>
    rw [normalizeStep]
    have inside : pre.length < s.len.val := by change pre.length < s.val.length; simp [parts]
    have elem : s.val[pre.length]'(by exact inside) = x := by simp [parts]
    have nextParts : s.val = (pre ++ [x]) ++ xs := by simpa using parts
    simp only [statement.normalize_slice_loop.body,core.slice.iter.IteratorIterMut.next,
      inside,↓reduceDIte,bind_tc_ok]
    have read : s[pre.length]'inside = x := elem
    simp only [read,convert,bind_tc_ok]
    let f := fun (im : GoldIter) => back {im with slice := im.slice.setAtNat pre.length (norm x)}
    have step := ih (pre ++ [x]) nextParts f
    simp only [List.length_append,List.length_singleton] at step
    rw [step]
    unfold f
    congr 2
    apply congrArg (fun v : Slice Std.U64 => (⟨v,s.val.length⟩ : GoldIter))
    apply Subtype.ext
    change (((pre ++ [x]) ++ xs.map norm).set pre.length (norm x)) = pre ++ (x::xs).map norm
    simp

/-- Exact in-place traversal of the normalization loop extracted from
ConcreteTable::transform_slice, including restoration of each borrowed word. -/
theorem normalize_slice_exact (s : Slice Std.U64) (norm : Std.U64 → Std.U64)
    (convert : ∀ x, statement.native_field.Goldilocks.Insts.StatementNative_fieldFieldU64.canonicalized x = ok (norm x)) :
    statement.normalize_slice s = ok ⟨s.val.map norm,by simpa using s.property⟩ := by
  have run := normalizeRest norm convert s.val [] s (by simp) (fun x => x)
  simp only [List.length_nil,List.nil_append] at run
  simp only [statement.normalize_slice,core.slice.Slice.iter_mut,bind_tc_ok,run]

end HasteBootsExtractedStatement
