namespace HasteBootsExtractedStatement
open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- The extracted shifts, split position and cursor advance for a nonempty
parent layer agree with the flat builder whenever the native window fits. -/
theorem merkle_window_exact (base depth : Std.Usize) (k : ℕ)
    (atDepth : depth.val = k+1) (bits : depth.val < UScalarTy.Usize.numBits)
    (fits : base.val + 2^(k+1) + 2^k ≤ Usize.max) :
    ∃ inputs parents next stop : Std.Usize,
      statement.merkle_window base depth = ok (inputs,parents,next,stop) ∧
      inputs.val = 2^(k+1) ∧ parents.val = 2^k ∧
      next.val = base.val + 2^(k+1) ∧ stop.val = next.val + 2^k := by
  obtain ⟨inputs,shl,valIn,_⟩ := WP.spec_imp_exists
    (UScalar.ShiftLeft_spec (1#usize) depth (2^UScalarTy.Usize.numBits) bits (by simp [Usize.size, Usize.numBits]))
  have noWrap : 2^depth.val < 2^UScalarTy.Usize.numBits := Nat.pow_lt_pow_right (by decide) bits
  change inputs.val = (1 <<< depth.val) % _ at valIn
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt noWrap,atDepth] at valIn
  obtain ⟨parents,shr,valParents,_⟩ := WP.spec_imp_exists
    (Usize.ShiftRight_IScalar_spec inputs (1#i32) (by scalar_tac) (by scalar_tac))
  change parents.val = inputs.val >>> 1 at valParents
  rw [Nat.shiftRight_eq_div_pow,valIn,pow_succ] at valParents
  have count : parents.val = 2^k := by omega
  obtain ⟨next,add,off⟩ := WP.spec_imp_exists (Usize.add_spec (x := base) (y := inputs) (by omega))
  obtain ⟨stop,advance,endAt⟩ := WP.spec_imp_exists (Usize.add_spec (x := next) (y := parents) (by omega))
  refine ⟨inputs,parents,next,stop,?_,valIn,count,by omega,by omega⟩
  simp only [statement.merkle_window,shl,shr,add,advance,bind_tc_ok]

open NativeRootMessage (Digest)
open ConstructedGoldPbsFlatMerkle (build scheduledWrites)

/-- Run the extracted window arithmetic at each descending depth, with the
modeled parent writes between iterations. -/
def traverseWindows (hash : Digest → Digest → Digest) (jobs : ℕ → List ℕ) :
    List Std.Usize → Std.Usize → (ℕ → Digest) → Result ((ℕ → Digest) × ℕ)
  | [], _, mem => ok (mem, 0)
  | depth :: rest, base, mem => do
    let (_, parents, next, _) ← statement.merkle_window base depth
    let layer := jobs parents.val
    let (out, later) ← traverseWindows hash jobs rest next (scheduledWrites hash mem base.val parents.val layer mem)
    ok (out, layer.length + later)

/-- The values visited by the reversed inclusive range from one to h. -/
inductive DescendingDepths : ℕ → List Std.Usize → Prop
  | done : DescendingDepths 0 []
  | step {k : ℕ} {depth : Std.Usize} {rest : List Std.Usize} (value : depth.val = k+1) (tail : DescendingDepths k rest) :
      DescendingDepths (k+1) (depth :: rest)

/-- A single allocation bound suffices for every cursor and shift, and the
traversal yields the same memory as the flat builder at every address. -/
theorem traverse_windows_exact (hash : Digest → Digest → Digest) (jobs : ℕ → List ℕ)
    {h depths} (order : DescendingDepths h depths) (base : Std.Usize) (mem : ℕ → Digest)
    (bits : h < UScalarTy.Usize.numBits) (fits : base.val + (2^(h+1)-1) ≤ Usize.max)
    (covers : ∀ k < h, (jobs (2^k)).Perm (List.range (2^k))) :
    traverseWindows hash jobs depths base mem = ok (build hash h base.val mem, 2^h - 1) := by
  induction order generalizing base mem with
  | done => rfl
  | @step k depth rest value tail ih =>
    have pos := Nat.two_pow_pos k
    have window : base.val + 2^(k+1) + 2^k ≤ Usize.max := by
      simp only [pow_succ] at fits ⊢
      omega
    obtain ⟨inputs, parents, next, stop, run, _, count, advance, _⟩ :=
      merkle_window_exact base depth k value (by omega) window
    have remaining : next.val + (2^(k+1)-1) ≤ Usize.max := by
      rw [advance]
      simp only [pow_succ] at fits ⊢
      omega
    simp only [traverseWindows, run, bind_tc_ok, count]
    have current := covers k (Nat.lt_succ_self k)
    have later : ∀ level < k, (jobs (2^level)).Perm (List.range (2^level)) :=
      fun level inside => covers level (Nat.lt_succ_of_lt inside)
    rw [ih next _ (by omega) remaining later, advance, build,
      ConstructedGoldPbsFlatMerkle.scheduled_layer _ _ _ _ _ current]
    have length := current.length_eq
    simp only [List.length_range] at length
    simp only [bind_tc_ok, length, pow_succ]
    congr 2
    omega

/-- Charge one leaf hash for a reused all-zero column, or one per column
otherwise. The resulting root construction fits the modeled root query count. -/
theorem traversal_root_charge {h depthList} (order : DescendingDepths h depthList)
    (hash : Digest → Digest → Digest) (jobs : ℕ → List ℕ)
    (covers : ∀ n, (jobs n).Perm (List.range n)) (base : Std.Usize) (mem : ℕ → Digest)
    (bits : h < UScalarTy.Usize.numBits) (fits : base.val + (2^(h+1)-1) ≤ Usize.max)
    (reuse : Bool) :
    ∃ out parents, traverseWindows hash jobs depthList base mem = ok (out, parents) ∧
      parents + (if reuse then 1 else 2^h) ≤ 2*2^h-1 := by
  refine ⟨_, _, traverse_windows_exact hash jobs order base mem bits fits (fun k _ => covers (2^k)), ?_⟩
  have pos := Nat.two_pow_pos h
  cases reuse <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- The length passed to the native tree allocation includes every leaf
and internal node. -/
theorem merkle_tree_size_exact (depth : Std.Usize)
    (bits : depth.val + 1 < UScalarTy.Usize.numBits) :
    ∃ size : Std.Usize, statement.merkle_tree_size depth = ok size ∧
      size.val = 2^(depth.val+1)-1 := by
  have room : depth.val + 1 ≤ Usize.max := by
    have widthFits : UScalarTy.Usize.numBits ≤ Usize.max := by
      rw [UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with width | width <;>
        simp [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, width]
    exact (Nat.le_of_lt bits).trans widthFits
  obtain ⟨shift,added,shiftValue⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := depth) (y := 1#usize) room)
  change shift.val = depth.val+1 at shiftValue
  have shiftFits : shift.val < UScalarTy.Usize.numBits := by rw [shiftValue]; exact bits
  obtain ⟨count,shifted,countValue,_⟩ := WP.spec_imp_exists
    (UScalar.ShiftLeft_spec (1#usize) shift (2^UScalarTy.Usize.numBits) shiftFits
      (by simp [Usize.size,Usize.numBits]))
  have noWrap : 2^shift.val < 2^UScalarTy.Usize.numBits :=
    Nat.pow_lt_pow_right (by decide) shiftFits
  change count.val = (1 <<< shift.val) % _ at countValue
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt noWrap,shiftValue] at countValue
  obtain ⟨size,subtracted,sizeValue⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := count) (y := 1#usize) (by
      change 1 ≤ count.val
      rw [countValue]
      exact Nat.two_pow_pos _))
  refine ⟨size,?_,?_⟩
  · simp only [statement.merkle_tree_size,added,shifted,subtracted,bind_tc_ok]
  · rw [← countValue]
    exact sizeValue.1

/-- The pinned Rust root accessor reads the last entry of the tree
allocation. Its checked subtraction succeeds for every nonempty tree. -/
theorem merkle_root_slot_exact {T : Type} (tree : Slice T) (size : Std.Usize)
    (extent : tree.val.length = size.val) (positive : 0 < size.val) :
    statement.merkle_root_slot tree size =
      ok (tree.val[size.val-1]'(by rw [extent]; omega)) := by
  obtain ⟨index,subtracted,value⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := size) (y := 1#usize) (by change 1 ≤ size.val; omega))
  have indexValue : index.val = size.val-1 := value.1
  have inside : index.val < tree.val.length := by rw [indexValue,extent]; omega
  obtain ⟨digest,read,found⟩ := WP.spec_imp_exists (Slice.index_usize_spec tree index inside)
  have selected : tree.val[index.val]? = some digest := by
    rw [List.getElem?_eq_getElem inside,found]
  have finalInside : size.val-1 < tree.val.length := by rw [extent]; omega
  rw [indexValue,List.getElem?_eq_getElem finalInside] at selected
  rw [statement.merkle_root_slot,subtracted,bind_tc_ok,read,← Option.some.inj selected]

open ConstructedGoldPbsExternalSetup InputIndexedOracle NativeGoldColumnAuthentication in
/-- The native window traversal writes the setup root into the last
buffer slot, including the one-leaf case. -/
theorem traverse_windows_setup_root (w : World) {h depths} (order : DescendingDepths h depths)
    (payload : Fin (2^h) → NativeLookupRequestWire.Row) (jobs : Nat → List Nat)
    (covers : ∀ k < h, (jobs (2^k)).Perm (List.range (2^k))) (memory output : Nat → NativeRootMessage.Digest)
    (bits : h < UScalarTy.Usize.numBits) (fits : 2^(h+1)-1 ≤ Usize.max)
    (leaves : ∀ i : Fin (2^h), memory i = sha512 w (leafInput (payload i)))
    (completed : traverseWindows (fun left right => sha512 w (nodeInput left right)) jobs depths
      0#usize memory = ok (output,2^h-1)) :
    output (2^(h+1)-2) = (OracleProgram.run (rootProgram payload) w).run.1 := by
  have ran := traverse_windows_exact (fun left right => sha512 w (nodeInput left right)) jobs
    order 0#usize memory bits (by
      change 0 + (2^(h+1)-1) ≤ Usize.max
      simpa only [Nat.zero_add] using fits) covers
  have same := congrArg Prod.fst (Result.ok.inj (completed.symm.trans ran))
  change output = build (fun left right => sha512 w (nodeInput left right)) h 0 memory at same
  rw [same,root_run]
  exact ConstructedGoldPbsFlatMerkle.commitment w payload memory leaves

end HasteBootsExtractedStatement
