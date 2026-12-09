namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result ControlFlow

/-- The compression callback's successful calls, in transcript order. -/
inductive NttCompressionCalls {T E F : Type}
    (draw : core.ops.function.FnMut F Unit (core.result.Result T E)) : F → List T → F → Prop where
  | done (state) : NttCompressionCalls draw state [] state
  | next {state updated value values final}
      (called : draw.call_mut state () = ok (.Ok value, updated))
      (tail : NttCompressionCalls draw updated values final) :
      NttCompressionCalls draw state (value :: values) final

private theorem ntt_collect_compression_loop_unfold {T E F : Type}
    (draw : core.ops.function.FnMut F Unit (core.result.Result T E))
    (count : Std.Usize) (state : F) (values : alloc.vec.Vec T) (index : Std.Usize) :
    statement.ntt_collect_compression_loop draw count state values index =
      match statement.ntt_collect_compression_loop.body draw count state values index with
      | ok (.cont (updated, appended, next)) =>
          statement.ntt_collect_compression_loop draw count updated appended next
      | ok (.done result) => ok result
      | fail error => fail error
      | div => div := by
  unfold statement.ntt_collect_compression_loop
  rw [loop]
  dsimp only
  cases statement.ntt_collect_compression_loop.body draw count state values index with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- The extracted compression loop returns the values from exactly the specified
sequence of successful stateful draws. -/
theorem ntt_collect_compression_exact {T E F : Type}
    (draw : core.ops.function.FnMut F Unit (core.result.Result T E))
    (count : Std.Usize) (start final : F) (values : List T)
    (calls : NttCompressionCalls draw start values final) (length : values.length = count.val) :
    ∃ returned, statement.ntt_collect_compression draw count start = ok (.Ok returned) ∧
      returned.val = values := by
  have traverse (state : F) (remaining : List T) (ending : F)
      (trace : NttCompressionCalls draw state remaining ending) :
      ∀ (index : Std.Usize) (collected : alloc.vec.Vec T),
        collected.val.length = index.val → index.val + remaining.length = count.val →
        ∃ returned, statement.ntt_collect_compression_loop draw count state collected index =
          ok (.Ok returned) ∧ returned.val = collected.val ++ remaining := by
    induction trace with
    | done state =>
        intro index collected _ extent
        have guard : ¬ index < count := by
          change ¬ index.val < count.val
          simp only [List.length_nil, Nat.add_zero] at extent
          omega
        refine ⟨collected, ?_, (List.append_nil _).symm⟩
        rw [ntt_collect_compression_loop_unfold]
        simp [statement.ntt_collect_compression_loop.body, guard]
    | @next state updated value values final called tail ih =>
        intro index collected size extent
        simp only [List.length_cons] at extent
        have cap : count.val ≤ Usize.max := by scalar_tac
        have inside : index.val < count.val := by omega
        have guard : index < count := inside
        obtain ⟨appended, pushed, appendedAt⟩ := WP.spec_imp_exists
          (alloc.vec.Vec.push_spec collected value (by omega))
        obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by
            change index.val + 1 ≤ Usize.max
            omega))
        change next.val = index.val + 1 at nextAt
        obtain ⟨returned, ran, returnedAt⟩ := ih next appended
          (by simp [appendedAt, size, nextAt]) (by rw [nextAt]; omega)
        refine ⟨returned, ?_, ?_⟩
        · rw [ntt_collect_compression_loop_unfold]
          simp [statement.ntt_collect_compression_loop.body, guard, called, pushed, advanced,
            core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, ran]
        · rw [returnedAt, appendedAt, List.append_assoc, List.singleton_append]
  obtain ⟨out, ran, outAt⟩ := traverse start values final calls 0#usize
    (alloc.vec.Vec.with_capacity T count)
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) (by simpa using length)
  exact ⟨out, ran, by simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using outAt⟩

end HasteBootsExtractedStatement
