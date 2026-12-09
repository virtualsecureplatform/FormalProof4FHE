namespace HasteBootsExtractedStatement
open FormalProof4FHE.HasteBoots
open Aeneas Aeneas.Std Result

/-- The compiled unsigned comparison and wrapping addition implement
Goldilocks canonicalization for every stored 64-bit word. -/
theorem goldCanonical_compiled_word (word : BitVec 64) :
    (if word.toNat > 18446744069414584320 then (word + 4294967295).toNat else word.toNat) =
      NativeFieldRepresentation.goldCanonical word.toFin := by
  have fits : word.toNat < 18446744073709551616 := word.isLt
  change (if word.toNat > 18446744069414584320 then (word + 4294967295).toNat else word.toNat) =
    if 18446744069414584321 ≤ word.toNat then word.toNat - 18446744069414584321 else word.toNat
  by_cases large : 18446744069414584321 ≤ word.toNat
  · have above : 18446744069414584320 < word.toNat := by omega
    rw [ite_eq_left above, ite_eq_left large, BitVec.toNat_add]
    change (word.toNat + 4294967295) % 18446744073709551616 = _
    have wraps : word.toNat + 4294967295 =
        18446744073709551616 + (word.toNat - 18446744069414584321) := by omega
    rw [wraps, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have below : ¬18446744069414584320 < word.toNat := by omega
    rw [ite_eq_right below, ite_eq_right large]

/-- The final PCS comparison checks equal row lengths and compares the
canonical values of corresponding stored words. -/
theorem gold_compiled_row_match (left right : List (BitVec 64)) :
    (left.length = right.length ∧
      ∀ pair ∈ left.zip right,
        (if pair.1.toNat > 18446744069414584320 then (pair.1 + 4294967295).toNat else pair.1.toNat) =
        (if pair.2.toNat > 18446744069414584320 then (pair.2 + 4294967295).toNat else pair.2.toNat)) ↔
    left.map (fun word => NativeFieldRepresentation.goldValue word.toFin) =
      right.map (fun word => NativeFieldRepresentation.goldValue word.toFin) := by
  simp only [goldCanonical_compiled_word, ← NativeFieldRepresentation.goldValue_eq_iff]
  induction left generalizing right with
  | nil => cases right <;> simp
  | cons first rest ih =>
    cases right with
    | nil => simp
    | cons second tail =>
      simp only [List.length_cons, Nat.succ.injEq, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp,
        List.map_cons, List.cons.injEq]
      rw [← ih tail]
      tauto

/-- The compiled length check and word loop give the same mismatch
result as the extracted PCS claim comparison. -/
theorem gold_compiled_claim_mismatch (finished : alloc.vec.Vec Std.U64) (value : Slice Std.U64) :
    let canonical := fun word : Std.U64 =>
      if word.bv.toNat > 18446744069414584320 then (word.bv + 4294967295).toNat else word.bv.toNat
    claim_compare.mismatch statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks finished value =
      ok (decide (¬ (finished.val.length = value.val.length ∧
        ∀ pair ∈ finished.val.zip value.val, canonical pair.1 = canonical pair.2))) := by
  intro canonical
  have rows := gold_compiled_row_match (finished.val.map (fun word => word.bv))
    (value.val.map (fun word => word.bv))
  have matching : (finished.val.length = value.val.length ∧
      ∀ pair ∈ finished.val.zip value.val, canonical pair.1 = canonical pair.2) ↔
    finished.val.map (fun word => NativeFieldRepresentation.goldValue (wireWord word)) =
      value.val.map (fun word => NativeFieldRepresentation.goldValue (wireWord word)) := by
    simpa only [List.length_map, List.zip_map, List.forall_mem_map, List.map_map, Function.comp_def,
      Prod.map, canonical, wireWord] using rows
  let right : alloc.vec.Vec Std.U64 := ⟨value.val, value.property⟩
  change statement.native_field.folded_row_mismatch finished right = _
  rw [folded_row_mismatch_exact finished right]
  simp only [right, matching]

/-- The opening verifier selects the hash order from the original column
index at each enumerated sibling, including the highest valid shift. -/
theorem merkle_path_mask_exact (index level : Std.Usize) (valid : level.val < System.Platform.numBits) :
    ∃ mask, statement.merkle_path_mask index level = ok mask ∧
      mask.val = index.val / 2 ^ level.val % 2 := by
  obtain ⟨word,shift,hval,_⟩ := WP.spec_imp_exists (UScalar.ShiftRight_spec index level valid)
  refine ⟨word &&& 1#usize,?_,?_⟩
  · simp only [statement.merkle_path_mask,shift,bind_tc_ok]
  · change (word.bv &&& (1#usize).bv).toNat = _
    rw [BitVec.toNat_and]
    change word.val &&& 1 = _
    rw [Nat.and_one_is_mod,hval,Nat.shiftRight_eq_div_pow]

/-- The Rust Merkle iterator supplies each sibling to the hash callback
in the order selected by the original column index. -/
theorem merkle_check_path_step_exact {D F : Type}
    (call : core.ops.function.FnMut F (D × D) D) (index level : Std.Usize)
    (iterator nextIterator : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter D))
    (state : F) (acc sibling : D)
    (next : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter D) iterator = ok (some (level, sibling), nextIterator))
    (valid : level.val < System.Platform.numBits) :
    statement.merkle_check_path_loop.body call index iterator state acc =
      (do let (digest, nextState) ← call.call_mut state
            (if index.val / 2^level.val % 2 = 0 then (acc, sibling) else (sibling, acc))
          ok (ControlFlow.cont (nextIterator, nextState, digest))) := by
  obtain ⟨word, shifted, _, _⟩ :=
    WP.spec_imp_exists (UScalar.ShiftRight_spec index level valid)
  obtain ⟨mask, computed, value⟩ := merkle_path_mask_exact index level valid
  have nativeMask : word &&& 1#usize = mask := by
    simpa only [statement.merkle_path_mask, shifted, bind_tc_ok, Result.ok.injEq] using computed
  simp only [statement.merkle_check_path_loop.body, next, shifted, bind_tc_ok, lift, nativeMask]
  have zero : mask = 0#usize ↔ index.val / 2^level.val % 2 = 0 := by
    rw [← value]
    exact ⟨fun equal => UScalar.val_eq_of_eq equal, fun equal => UScalar.eq_of_val_eq equal⟩
  by_cases first : index.val / 2^level.val % 2 = 0
  · rw [ite_eq_left (zero.mpr first), ite_eq_left first]
  · rw [ite_eq_right (fun equal => first (zero.mp equal)), ite_eq_right first]

private theorem merkle_check_path_loop_unfold {D F : Type}
    (call : core.ops.function.FnMut F (D × D) D) (index : Std.Usize)
    (iterator : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter D)) (state : F) (acc : D) :
    statement.merkle_check_path_loop call iterator index state acc =
      match statement.merkle_check_path_loop.body call index iterator state acc with
      | ok (.cont (next, nextState, digest)) => statement.merkle_check_path_loop call next index nextState digest
      | ok (.done digest) => ok digest
      | fail reason => fail reason
      | div => div := by
  unfold statement.merkle_check_path_loop
  rw [loop]
  dsimp only
  cases statement.merkle_check_path_loop.body call index iterator state acc with
  | ok action =>
    cases action with
    | cont next => obtain ⟨_, _, _⟩ := next; rfl
    | done digest => rfl
  | fail _ | div => rfl

/-- The extracted Merkle iterator computes the full ordered sibling fold
when the node callback implements the shared-world hash. -/
theorem merkle_check_path_loop_exact {D F : Type} [Inhabited D]
    (call : core.ops.function.FnMut F (D × D) D) (index : Std.Usize)
    (iterator : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter D))
    (state : F) (acc : D) (hash : D → D → D)
    (position : iterator.count.val = iterator.iter.i)
    (height : iterator.iter.slice.length ≤ System.Platform.numBits)
    (agrees : ∀ left right, call.call_mut state (left, right) = ok (hash left right, state)) :
    statement.merkle_check_path_loop call iterator index state acc =
      ok ((List.range' iterator.iter.i (iterator.iter.slice.length - iterator.iter.i)).foldl
        (fun current level =>
          let sibling := iterator.iter.slice.val[level]?.getD default
          if index.val / 2^level % 2 = 0 then hash current sibling else hash sibling current) acc) := by
  rw [merkle_check_path_loop_unfold]
  let inst := core.iter.traits.iterator.IteratorSliceIter D
  by_cases pending : iterator.iter.i < iterator.iter.slice.length
  · let tail := { iterator.iter with i := iterator.iter.i + 1 }
    let sibling := iterator.iter.slice[iterator.iter.i]'pending
    have inner : inst.next iterator.iter ⦃ p => p.1 = some sibling ∧ p.2 = tail ⦄ := by
      simp [inst, core.slice.iter.IteratorSliceIter.next, pending, sibling, tail, Slice.getElem_Nat_eq]
      exact Slice.getElem_Nat_eq iterator.iter.slice iterator.iter.i pending
    have fits : iterator.count.val + 1 ≤ Usize.max := by
      have bounded : iterator.iter.slice.length ≤ Usize.max := iterator.iter.slice.length_ineq
      omega
    obtain ⟨⟨item, next⟩, nextRun, itemEq, iteratorEq, countEq⟩ := WP.spec_imp_exists
      (core.iter.adapters.enumerate.IteratorEnumerate.next_some_spec inst iterator sibling tail inner fits)
    subst item
    have nextPos : next.count.val = next.iter.i := by rw [countEq, iteratorEq, position]
    have sameSlice : next.iter.slice = iterator.iter.slice := by rw [iteratorEq]
    have nextIndex : next.iter.i = iterator.iter.i + 1 := by rw [iteratorEq]
    have shift : iterator.count.val < System.Platform.numBits := by omega
    have count : iterator.iter.slice.length - iterator.iter.i =
        (next.iter.slice.length - next.iter.i) + 1 := by rw [sameSlice, nextIndex]; omega
    have siblingValue : sibling = iterator.iter.slice.val[iterator.iter.i]'pending := rfl
    rw [merkle_check_path_step_exact call index iterator.count iterator next state acc sibling nextRun shift,
      count, List.range'_succ, List.foldl_cons]
    simp only [List.getElem?_eq_getElem pending, Option.getD_some, ← siblingValue, position]
    by_cases first : index.val / 2^iterator.iter.i % 2 = 0
    · simp only [ite_eq_left first, agrees, bind_tc_ok]
      simpa only [sameSlice, nextIndex] using merkle_check_path_loop_exact call index next state
        (hash acc sibling) hash nextPos (by rwa [sameSlice]) agrees
    · simp only [ite_eq_right first, agrees, bind_tc_ok]
      simpa only [sameSlice, nextIndex] using merkle_check_path_loop_exact call index next state
        (hash sibling acc) hash nextPos (by rwa [sameSlice]) agrees
  · have inner : inst.next iterator.iter ⦃ p => p.1 = none ∧ p.2 = iterator.iter ⦄ := by
      simp [inst, core.slice.iter.IteratorSliceIter.next, pending]
    obtain ⟨⟨item, next⟩, nextRun, itemEq, _, _⟩ := WP.spec_imp_exists
      (core.iter.adapters.enumerate.IteratorEnumerate.next_none_spec inst iterator iterator.iter inner)
    subst item
    change core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter D) iterator = ok (none, next) at nextRun
    have count : iterator.iter.slice.length - iterator.iter.i = 0 := by omega
    simp only [statement.merkle_check_path_loop.body, nextRun, bind_tc_ok, count, List.range'_zero, List.foldl_nil]
termination_by iterator.iter.slice.length - iterator.iter.i
decreasing_by all_goals rw [sameSlice, nextIndex]; omega

/-- Use the extracted machine-word mask at every sibling. Equality in the
hash monad preserves each hash input and its order, even for repeated digests. -/
theorem merkle_sibling_fold {D : Type} {M : Type → Type} [Monad M]
    (hash : D → D → M D) (onFailure : M D) (index : Std.Usize) (items : List (D × Std.Usize))
    (start : Nat) (leaf : D)
    (enumerated : items.map (fun p => p.2.val) = List.range' start items.length)
    (bounded : start + items.length ≤ System.Platform.numBits) :
    items.foldlM (fun acc p =>
      match statement.merkle_path_mask index p.2 with
      | .ok m => if m.val = 0 then hash acc p.1 else hash p.1 acc
      | _ => onFailure) leaf =
      NativeMerklePathM.loopFrom hash index.val start leaf (items.map Prod.fst) := by
  induction items generalizing start leaf with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at enumerated
    have fits : p.2.val < System.Platform.numBits := by simp only [List.length_cons] at bounded; omega
    obtain ⟨mask,ran,value⟩ := merkle_path_mask_exact index p.2 fits
    simp only [List.foldlM_cons,List.map_cons,NativeMerklePathM.loopFrom,
      NativeMerklePathM.branch,ran,value,enumerated.1]
    apply congrArg (fun k => _ >>= k)
    funext next
    apply ih
    · exact enumerated.2
    · simp only [List.length_cons] at bounded
      omega

open OracleSpec OracleComp

local instance : DecidableEq NativeRootMessage.Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- Compare the root after the extracted path-order decisions. The resulting
oracle computation includes every node request in the typed verifier. -/
theorem merkle_opening_nodes (index : Std.Usize) (height : Nat)
    (leaf root : NativeRootMessage.Digest) (siblings : List.Vector NativeRootMessage.Digest height)
    (items : List (NativeRootMessage.Digest × Std.Usize))
    (ordered : items.map Prod.fst = siblings.toList)
    (enumerated : items.map (fun p => p.2.val) = List.range' 0 items.length)
    (bounded : height ≤ System.Platform.numBits) :
    (do let computed ← items.foldlM (fun acc p =>
          match statement.merkle_path_mask index p.2 with
          | .ok m => if m.val = 0 then NativeMerkleVerifier.nodeHash NativeGoldColumnAuthentication.encoding acc p.1
                     else NativeMerkleVerifier.nodeHash NativeGoldColumnAuthentication.encoding p.1 acc
          | _ => pure leaf) leaf
        pure (computed == root)) =
      NativeMerkleVerifier.verifyNodes NativeGoldColumnAuthentication.encoding height index.val leaf root siblings := by
  have length : items.length = height := by simpa using congrArg List.length ordered
  have fold := merkle_sibling_fold (NativeMerkleVerifier.nodeHash NativeGoldColumnAuthentication.encoding)
    (pure leaf) index items 0 leaf enumerated (by omega)
  rw [fold,ordered]
  rfl

theorem merkle_path_parts_exact {T : Type} (path : Slice T) (leaf : T) (tail : List T)
    (contents : path.val = leaf :: tail) :
    ∃ rest, statement.merkle_path_parts path = ok (leaf,rest) ∧ rest.val = tail := by
  have nonempty : 0 < path.val.length := by simp [contents]
  obtain ⟨head,read,headVal⟩ := WP.spec_imp_exists (Slice.index_usize_spec path 0#usize nonempty)
  obtain ⟨rest,split,restVal,_⟩ := WP.spec_imp_exists
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨1#usize⟩ path
      (by change 1 ≤ path.val.length; omega))
  have headEq : head = leaf := by simpa [contents] using headVal
  refine ⟨rest,?_,?_⟩
  · unfold statement.merkle_path_parts
    rw [read]
    change (do let xs ← core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨1#usize⟩ path
               ok (head,xs)) = _
    rw [split,headEq]
    rfl
  · simpa [contents] using restVal

/-- The Rust Merkle check compares the computed root after consuming
the complete path slice in the original enumeration order. -/
theorem merkle_check_path_exact {D F : Type} [Inhabited D]
    (copy : core.marker.Copy D) (cmp : core.cmp.PartialEq D D)
    (call : core.ops.function.FnMut F (D × D) D)
    (root : D) (index : Std.Usize) (path : Slice D) (state : F)
    (leaf : D) (siblings : List D) (contents : path.val = leaf :: siblings)
    (height : siblings.length ≤ System.Platform.numBits) (hash : D → D → D)
    (agrees : ∀ left right, call.call_mut state (left, right) = ok (hash left right, state)) :
    statement.merkle_check_path copy cmp call root index path state =
      cmp.eq ((List.range' 0 siblings.length).foldl (fun current level =>
        let sibling := siblings[level]?.getD default
        if index.val / 2^level % 2 = 0 then hash current sibling else hash sibling current) leaf) root := by
  obtain ⟨rest, parts, restValues⟩ := merkle_path_parts_exact path leaf siblings contents
  let iterator : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter D) :=
    { iter := ⟨rest, 0⟩, count := 0#usize }
  have restHeight : iterator.iter.slice.length ≤ System.Platform.numBits := by
    change rest.val.length ≤ System.Platform.numBits
    rwa [restValues]
  have fold := merkle_check_path_loop_exact call index iterator state leaf hash rfl restHeight agrees
  have run : statement.merkle_check_path copy cmp call root index path state =
      (do let (first, remaining) ← statement.merkle_path_parts path
          let inner ← core.slice.Slice.iter remaining
          let enumerated ← core.slice.iter.IteratorSliceIter.enumerate inner
          let digest ← statement.merkle_check_path_loop call enumerated index state first
          cmp.eq digest root) := by
    simp only [statement.merkle_check_path, statement.merkle_path_parts, bind_assoc, bind_tc_ok]
  rw [run, parts]
  simp only [bind_tc_ok, core.slice.Slice.iter, core.slice.iter.IteratorSliceIter.enumerate]
  change (do let digest ← statement.merkle_check_path_loop call iterator index state leaf
             cmp.eq digest root) = _
  rw [fold, bind_tc_ok]
  change cmp.eq ((List.range' 0 (rest.val.length - 0)).foldl (fun current level =>
    let sibling := rest.val[level]?.getD default
    if index.val / 2^level % 2 = 0 then hash current sibling else hash sibling current) leaf) root = _
  simp only [restValues, Nat.sub_zero]

private def pathLevels {D : Type} (start : Nat) : List D → List (D × Std.Usize)
  | [] => []
  | d :: ds => (d,⟨BitVec.ofNat _ start⟩) :: pathLevels (start+1) ds

private theorem pathLevels_spec {D : Type} (start : Nat) (ds : List D)
    (fits : start + ds.length ≤ System.Platform.numBits) :
    (pathLevels start ds).map Prod.fst = ds ∧
      (pathLevels start ds).map (fun p => p.2.val) = List.range' start ds.length := by
  induction ds generalizing start with
  | nil => exact ⟨rfl,rfl⟩
  | cons d ds ih =>
    simp only [List.length_cons] at fits
    obtain ⟨heads,levels⟩ := ih (start+1) (by omega)
    have small : start < 2^UScalarTy.Usize.numBits :=
      Nat.lt_trans (by change start < System.Platform.numBits; omega) Nat.lt_two_pow_self
    simp only [pathLevels,List.map_cons,List.length_cons,List.range'_succ,heads,levels]
    change _ ∧ start % 2^UScalarTy.Usize.numBits :: _ = start :: _
    rw [Nat.mod_eq_of_lt small]
    exact ⟨trivial,rfl⟩

private def openedPathNodes (index : Std.Usize) (leaf root : NativeRootMessage.Digest)
    (tail : List NativeRootMessage.Digest) :
    OracleComp (InputIndexedOracle.Input →ₒ NativeRootMessage.Digest) Bool := do
  let computed ← (pathLevels 0 tail).foldlM (fun acc p =>
    match statement.merkle_path_mask index p.2 with
    | .ok m => if m.val = 0 then NativeMerkleVerifier.nodeHash NativeGoldColumnAuthentication.encoding acc p.1
               else NativeMerkleVerifier.nodeHash NativeGoldColumnAuthentication.encoding p.1 acc
    | _ => pure leaf) leaf
  pure (computed == root)

private theorem merkle_world_fold (world : InputIndexedOracle.World) (index level : Nat)
    (leaf : NativeRootMessage.Digest) (siblings : List NativeRootMessage.Digest) :
    (simulateQ (NativeHashOracleBridge.implementation world)
      (NativeMerklePathM.loopFrom
        (NativeMerkleVerifier.nodeHash NativeGoldColumnAuthentication.encoding) index level leaf siblings)).run.1 =
      (siblings.zipIdx level).foldl (fun digest item =>
        let (sibling, level) := item
        InputIndexedOracle.sha512 world (if index / 2^level % 2 = 0 then
          NativeGoldColumnAuthentication.nodeInput digest sibling
        else NativeGoldColumnAuthentication.nodeInput sibling digest)) leaf := by
  induction siblings generalizing level leaf with
  | nil => rfl
  | cons sibling rest ih =>
    simp only [List.zipIdx_cons, List.foldl_cons, NativeMerklePathM.loopFrom, NativeMerklePathM.branch]
    by_cases before : index / 2^level % 2 = 0 <;>
      simp only [before, ite_true, ite_false, NativeMerkleVerifier.nodeHash, simulateQ_bind,
        simulateQ_spec_query, NativeHashOracleBridge.implementation, ObservationReplay.run_bind,
        ObservationReplay.hash, WriterT.run_mk] <;> exact ih _ _

/-- The extracted Rust path check obtains the modeled root decision
when the supplied digest operation uses the shared world. -/
theorem merkle_check_path_world_exact {F : Type}
    (copy : core.marker.Copy NativeRootMessage.Digest)
    (cmp : core.cmp.PartialEq NativeRootMessage.Digest NativeRootMessage.Digest)
    (call : core.ops.function.FnMut F (NativeRootMessage.Digest × NativeRootMessage.Digest)
      NativeRootMessage.Digest)
    (index : Std.Usize) (leaf root : NativeRootMessage.Digest)
    (siblings : List NativeRootMessage.Digest) (path : Slice NativeRootMessage.Digest)
    (state : F) (world : InputIndexedOracle.World)
    (contents : path.val = leaf :: siblings) (height : siblings.length ≤ System.Platform.numBits)
    (compares : ∀ digest, cmp.eq digest root = ok (digest == root))
    (hashes : ∀ left right, call.call_mut state (left, right) =
      ok (InputIndexedOracle.sha512 world (NativeGoldColumnAuthentication.nodeInput left right), state)) :
    statement.merkle_check_path copy cmp call root index path state =
      ok (simulateQ (NativeHashOracleBridge.implementation world)
        (openedPathNodes index leaf root siblings)).run.1 := by
  rw [merkle_check_path_exact copy cmp call root index path state leaf siblings contents height _ hashes,
    compares]
  have enumerated : (List.range' 0 siblings.length).map
      (fun level => (siblings[level]?.getD default, level)) = siblings.zipIdx 0 := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range', List.length_zipIdx]
    · intro n _ within
      have inside : n < siblings.length := by simpa only [List.length_zipIdx] using within
      simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, List.getElem_zipIdx,
        List.getElem?_eq_getElem inside, Option.getD_some]
  have fold := merkle_world_fold world index.val 0 leaf siblings
  rw [← enumerated, List.foldl_map] at fold
  have aligned : openedPathNodes index leaf root siblings =
      NativeMerkleVerifier.verifyNodes NativeGoldColumnAuthentication.encoding siblings.length index.val
        leaf root ⟨siblings, rfl⟩ := by
    obtain ⟨order, levels⟩ := pathLevels_spec 0 siblings (by simpa only [Nat.zero_add] using height)
    have length : (pathLevels 0 siblings).length = siblings.length := by
      simpa only [List.length_map] using congrArg List.length order
    exact merkle_opening_nodes index siblings.length leaf root ⟨siblings, rfl⟩ (pathLevels 0 siblings)
      order (by simpa only [length] using levels) height
  rw [aligned]
  simp only [NativeMerkleVerifier.verifyNodes, simulateQ_bind, ObservationReplay.run_bind,
    simulateQ_pure, CanonicalTranscriptSampler.run_pure]
  change _ = ok ((simulateQ (NativeHashOracleBridge.implementation world)
    (NativeMerklePathM.loopFrom
      (NativeMerkleVerifier.nodeHash NativeGoldColumnAuthentication.encoding) index.val 0 leaf siblings)).run.1 == root)
  rw [fold]
  simp only [apply_ite]

def openedPathAuthentication (index : Std.Usize) (height : Nat) (root : NativeRootMessage.Digest)
    (column : NativeGoldColumnAuthentication.Column) :
    OracleComp (InputIndexedOracle.Input →ₒ NativeRootMessage.Digest) Bool :=
  match column.path.val with
  | [] => pure false
  | leaf :: tail => do
    if tail.length ≠ height then return false
    let observed ← liftM ((InputIndexedOracle.Input →ₒ NativeRootMessage.Digest).query
      (columnDomainBytes ++ NativeLookupRequestWire.rowCodec.encode column.values))
    if observed = leaf then openedPathNodes index leaf root tail else pure false

/-- The extracted leaf comparison and Merkle check agree with the model.
The digest arguments use the same framed leaf input and ordered node inputs. -/
theorem single_column_authentication_world_exact {F : Type}
    (copy : core.marker.Copy NativeRootMessage.Digest)
    (cmp : core.cmp.PartialEq NativeRootMessage.Digest NativeRootMessage.Digest)
    (call : core.ops.function.FnMut F (NativeRootMessage.Digest × NativeRootMessage.Digest)
      NativeRootMessage.Digest)
    (index : Std.Usize) (leaf root : NativeRootMessage.Digest)
    (column : NativeGoldColumnAuthentication.Column) (siblings : List NativeRootMessage.Digest)
    (path : Slice NativeRootMessage.Digest) (state : F) (world : InputIndexedOracle.World)
    (contents : path.val = leaf :: siblings) (columnPath : column.path.val = leaf :: siblings)
    (height : siblings.length ≤ System.Platform.numBits)
    (compares : ∀ digest, cmp.eq digest root = ok (digest == root))
    (leafCompares : ∀ digest, cmp.ne leaf digest = ok (decide (digest ≠ leaf)))
    (hashes : ∀ left right, call.call_mut state (left, right) =
      ok (InputIndexedOracle.sha512 world (NativeGoldColumnAuthentication.nodeInput left right), state)) :
    let observed := InputIndexedOracle.sha512 world
      (columnDomainBytes ++ NativeLookupRequestWire.rowCodec.encode column.values)
    statement.single_column_authenticated copy cmp call observed root index path state =
      ok (simulateQ (NativeHashOracleBridge.implementation world)
        (openedPathAuthentication index siblings.length root column)).run.1 := by
  intro observed
  have nonempty : 0 < path.val.length := by simp [contents]
  obtain ⟨read, leafRun, leafVal⟩ := WP.spec_imp_exists (Slice.index_usize_spec path 0#usize nonempty)
  have readLeaf : read = leaf := by simpa [contents] using leafVal
  have nodes := merkle_check_path_world_exact copy cmp call index leaf root siblings path state world
    contents height compares hashes
  simp only [statement.single_column_authenticated, leafRun, readLeaf, leafCompares, bind_tc_ok,
    openedPathAuthentication, columnPath, ne_eq, not_true_eq_false, reduceIte, simulateQ_bind,
    simulateQ_spec_query, NativeHashOracleBridge.implementation, ObservationReplay.hash,
    ObservationReplay.run_bind, WriterT.run_mk]
  change (if decide (observed ≠ leaf) then ok false else _) =
    ok (simulateQ (NativeHashOracleBridge.implementation world)
      (if observed = leaf then openedPathNodes index leaf root siblings else pure false)).run.1
  by_cases same : observed = leaf
  · simp only [same, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
      ite_true, nodes, bind_tc_ok]
    generalize (simulateQ (NativeHashOracleBridge.implementation world)
      (openedPathNodes index leaf root siblings)).run.1 = verdict
    cases verdict <;> rfl
  · simp only [same, ne_eq, not_false_eq_true, decide_true, ite_true, ite_false]
    rfl

theorem opened_path_authentication (index : Std.Usize) (height : Nat) (root : NativeRootMessage.Digest)
    (column : NativeGoldColumnAuthentication.Column) (bounded : height ≤ System.Platform.numBits) :
    openedPathAuthentication index height root column =
      NativeGoldColumnWorker.authentication height index.val root column := by
  cases path : column.path.val with
  | nil => simp [openedPathAuthentication,NativeGoldColumnWorker.authentication,
      NativeGoldColumnAuthentication.decodePath,path]
  | cons leaf tail =>
    by_cases len : tail.length = height
    · obtain ⟨order,levels⟩ := pathLevels_spec 0 tail (by omega)
      have size : (pathLevels 0 tail).length = tail.length := by simpa using congrArg List.length order
      have nodes := merkle_opening_nodes index height leaf root ⟨tail,len⟩ (pathLevels 0 tail)
        order (by simpa only [size] using levels) bounded
      change openedPathNodes index leaf root tail = _ at nodes
      simp only [openedPathAuthentication,NativeGoldColumnWorker.authentication,
        NativeGoldColumnAuthentication.decodePath,path,len,ne_eq,not_true_eq_false,
        reduceIte,reduceDIte,NativeMerkleVerifier.verifyPayload,nodes]
      rfl
    · simp [openedPathAuthentication,NativeGoldColumnWorker.authentication,
        NativeGoldColumnAuthentication.decodePath,path,len]

/-- A path accepted by the dimension guard supplies its leaf and every
sibling directly from the two native slice reads. -/
theorem authentication_from_slice (index : Std.Usize) (height : Nat) (root : NativeRootMessage.Digest)
    (column : NativeGoldColumnAuthentication.Column) (path : Slice NativeRootMessage.Digest)
    (contents : path.val = column.path.val) (size : path.val.length = height+1)
    (bounded : height ≤ System.Platform.numBits) :
    ∃ leaf rest, statement.merkle_path_parts path = ok (leaf,rest) ∧
      (do let observed ← liftM ((InputIndexedOracle.Input →ₒ NativeRootMessage.Digest).query
            (columnDomainBytes ++ NativeLookupRequestWire.rowCodec.encode column.values))
          if observed = leaf then openedPathNodes index leaf root rest.val else pure false) =
        NativeGoldColumnWorker.authentication height index.val root column := by
  cases parsed : column.path.val with
  | nil => simp [contents,parsed] at size
  | cons leaf tail =>
    have len : tail.length = height := by simpa [contents,parsed] using size
    obtain ⟨rest,read,body⟩ := merkle_path_parts_exact path leaf tail (contents.trans parsed)
    refine ⟨leaf,rest,read,?_⟩
    rw [← opened_path_authentication index height root column bounded]
    simp [openedPathAuthentication,parsed,len,body]

theorem checked_opening_authentication {C : Type} (description : NativeBrakedownParameters.Description C)
    (params : NativeBrakedownContext.Parameters C) (g : NativeBrakedownParameters.Geometry)
    (built : NativeBrakedownParameters.build description params = some g)
    (opening : NativeGoldPcsOpening.Opening) (checked : NativeGoldPcsOpening.check g params.queries opening = true)
    (column : NativeGoldColumnAuthentication.Column) (member : column ∈ opening.columns.val)
    (index : Std.Usize) (root : NativeRootMessage.Digest) (path : Slice NativeRootMessage.Digest)
    (contents : path.val = column.path.val) (target : System.Platform.numBits = 64) :
    ∃ leaf rest, statement.merkle_path_parts path = ok (leaf,rest) ∧
      (do let observed ← liftM ((InputIndexedOracle.Input →ₒ NativeRootMessage.Digest).query
            (columnDomainBytes ++ NativeLookupRequestWire.rowCodec.encode column.values))
          if observed = leaf then openedPathNodes index leaf root rest.val else pure false) =
        NativeGoldColumnWorker.authentication g.height index.val root column := by
  apply authentication_from_slice index g.height root column path contents
  · rw [contents]
    exact (((NativeGoldPcsOpening.check_iff _ _ _).mp checked).columns column member).2
  · rw [target,(NativeBrakedownParameters.build_spec _ _ _ built).computed]
    exact NativeBrakedownParameters.height_minimal _ _ (description.row.blocks params.code).isLt.le

/-- Batch preparation fixes the path length and bounds the number of index bits used by the native fold. -/
theorem prepared_batch_path_shape (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (slot : Fin work.jobs.length) :
    (work.jobs.get slot).column.path.val.length = work.geometry.height + 1 ∧
      work.geometry.height ≤ System.Platform.numBits := by
  obtain ⟨geometry,binding,state,weights,sample,planRoot,test,evaluations,jobs,prior,_,_,_,attached,rfl⟩ :=
    NativeGoldBatchPcsProgram.prepared_origin ctx world work prepared
  obtain ⟨next,prelude,_,_,_⟩ :=
    NativeGoldBatchColumns.columns_origin NativeGoldBlockCode.description ctx.parameters ctx.parent ctx.root
      ctx.queries ctx.values ctx.opening ctx.fieldFuel world geometry binding state weights sample prior
  obtain ⟨built,_,openingShape,_⟩ :=
    NativeGoldBatchPrelude.sampling_origin NativeGoldBlockCode.description ctx.parameters ctx.parent ctx.root
      ctx.queries ctx.values ctx.opening ctx.fieldFuel world geometry binding (.finished state next) prelude
  have paired := NativeGoldPcsWorkers.attach_spec sample.indices ctx.opening.columns.val jobs attached
  have member : (jobs.get slot).column ∈ ctx.opening.columns.val := by
    rw [← paired.2]
    exact List.mem_map.mpr ⟨jobs.get slot,List.get_mem _ _,rfl⟩
  refine ⟨((NativeGoldBatchOpening.check_iff _ _ _ _).mp openingShape).columns _ member |>.2, ?_⟩
  rw [target,(NativeBrakedownParameters.build_spec _ _ _ built).computed]
  exact NativeBrakedownParameters.height_minimal _ _
    (NativeGoldBlockCode.description.row.blocks ctx.parameters.code).isLt.le

/-- The batch preparation guard ensures that the Rust leaf and sibling
slice reads refine the authentication of every scheduled column. -/
theorem prepared_batch_path_authentication (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (slot : Fin work.jobs.length) (index : Std.Usize)
    (indexValue : index.val = (work.jobs.get slot).index)
    (path : Slice NativeRootMessage.Digest) (contents : path.val = (work.jobs.get slot).column.path.val) :
    ∃ leaf rest, statement.merkle_path_parts path = ok (leaf,rest) ∧
      (do let observed ← liftM ((InputIndexedOracle.Input →ₒ NativeRootMessage.Digest).query
            (columnDomainBytes ++ NativeLookupRequestWire.rowCodec.encode (work.jobs.get slot).column.values))
          if observed = leaf then openedPathNodes index leaf work.root rest.val else pure false) =
        NativeGoldColumnWorker.authentication work.geometry.height (work.jobs.get slot).index
          work.root (work.jobs.get slot).column := by
  obtain ⟨size, bounded⟩ := prepared_batch_path_shape target ctx world work prepared slot
  rw [← indexValue]
  exact authentication_from_slice index work.geometry.height work.root (work.jobs.get slot).column
    path contents (by rw [contents, size]) bounded

theorem single_worker_from_path_and_arrays (g : NativeBrakedownParameters.Geometry)
    (index : Std.Usize) (width : Nat) (root : NativeRootMessage.Digest)
    (column : NativeGoldColumnAuthentication.Column)
    (random structured test evaluation values : List Std.U64)
    (payload : column.values.val = values.map wireWord)
    (shape : NativeGoldColumnChecks.Shape g width index.val (random.map wireWord)
      (structured.map wireWord) (test.map wireWord) (evaluation.map wireWord) (values.map wireWord))
    (bounded : g.height ≤ System.Platform.numBits) :
    (do let auth ← openedPathAuthentication index g.height root column
        if auth then pure ((List.range width).allM (fun lane => (List.range g.blockWidth).allM
          (singleCoordinate g random structured test evaluation values index.val lane)))
        else pure (ok false)) =
      (do let result ← NativeGoldColumnWorker.worker g width (random.map wireWord)
            (structured.map wireWord) (test.map wireWord) (evaluation.map wireWord) root index.val column
          pure (ok result)) := by
  rw [opened_path_authentication _ _ _ _ bounded,NativeGoldColumnWorker.worker,bind_assoc]
  apply congrArg (fun k => _ >>= k)
  funext auth
  cases auth <;> simp [single_column_checks_from_arrays g random structured test evaluation values width index.val shape,payload]

private def rawWords (words : List NativeFieldRepresentation.GoldWord) : List Std.U64 :=
  words.map (fun w => ⟨BitVec.ofFin w⟩)

private theorem rawWords_roundtrip (words : List NativeFieldRepresentation.GoldWord) :
    (rawWords words).map wireWord = words := by
  induction words with
  | nil => rfl
  | cons a rest ih => exact congrArg (a :: ·) ih

private def openingCoefficients (query : NativeGoldPcsWire.Query) (left : Nat) :=
  (query.val.drop left).map (fun pair => (rawWords pair.1.values.val,rawWords pair.2.values.val))

private theorem opening_coefficients_exact (query : NativeGoldPcsWire.Query) (left : Nat) (width : Std.Usize)
    (valid : NativeGoldMatrixWeights.QueryValid width.val query.models) :
    (openingCoefficients query left).map (packedRawPair width) = query.models.drop left := by
  unfold openingCoefficients NativeGoldPcsWire.Query.models
  rw [List.map_map,← List.map_drop]
  apply List.map_congr_left
  intro pair member
  have checked := valid (NativeGoldPcsWire.pairModel pair) (List.mem_map_of_mem (List.mem_of_mem_drop member))
  have z := ((NativeGoldMatrix.validate_iff _ _).mp checked.1).2.1
  have o := ((NativeGoldMatrix.validate_iff _ _).mp checked.2).2.1
  change pair.1.width.val = width.val at z
  change pair.2.width.val = width.val at o
  simp [packedRawPair,NativeGoldPcsWire.pairModel,NativeGoldPcsWire.Matrix.model,
    rawWords_roundtrip,z,o]

def preparedOpeningMismatch {C : Type} (params : NativeBrakedownContext.Parameters C)
    (query : NativeGoldPcsWire.Query) (c : core.marker.Copy Std.U64) (response value : Slice Std.U64) :
    Result Bool := do
  let width : Std.Usize := ⟨BitVec.ofNat _ params.width.val⟩
  let cols : Std.Usize := ⟨BitVec.ofNat _ (2^(params.numVariables.val-params.leftVariables.val))⟩
  let initial ← packedResponseBuffer c response width cols
  let out ← packedBufferSuffix c width initial (openingCoefficients query params.leftVariables.val)
  claim_compare.mismatch statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks ⟨out.val,out.property⟩ value

/-- Reaching the checked worker pool guarantees that the suffix fold finishes
and supplies its matrix dimensions, response length and coefficient words. -/
theorem prepared_opening_mismatch (tables : NativeGoldBlockCode.Tables)
    (params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) (transcript : NativeTranscript.Transcript)
    (root : NativeRootMessage.Digest) (query : NativeGoldPcsWire.Query) (values : NativeLookupRequestWire.Row)
    (opening : NativeGoldPcsOpening.Opening) (fuel : Nat) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run (NativeGoldPcsWorkers.protocol tables params transcript root query values opening
      fuel) world).run.1 = .prepared work)
    (target : System.Platform.numBits = 64) (c : core.marker.Copy Std.U64) (response value : Slice Std.U64)
    (payload : opening.evaluation.val = response.val.map wireWord) (claimed : values.val = value.val.map wireWord) :
    preparedOpeningMismatch params query c response value =
      ok (decide (NativeGoldPcsClaim.verify params query opening.evaluation.val values ≠ .ok ())) := by
  obtain ⟨valid,result,finished⟩ := NativeGoldPcsFinishComplete.prepared_finish _ _ _ _ _ _ _ _ _ _ prepared
  have read := finished
  unfold NativeGoldPcsArithmetic.finish at read
  split at read
  next dimensions =>
    dsimp only at read
    split at read
    next size =>
      let width : Std.Usize := ⟨BitVec.ofNat _ params.width.val⟩
      let cols : Std.Usize := ⟨BitVec.ofNat _ (2^(params.numVariables.val-params.leftVariables.val))⟩
      have ww : width.val = params.width.val := by
        apply Nat.mod_eq_of_lt
        change params.width.val < 2^System.Platform.numBits
        rw [target]
        exact params.width.isLt
      have cc : cols.val = 2^(params.numVariables.val-params.leftVariables.val) := by
        apply Nat.mod_eq_of_lt
        change 2^_ < 2^System.Platform.numBits
        rw [target]
        exact Nat.pow_lt_pow_right (by decide) (lt_of_le_of_lt (Nat.sub_le _ _) dimensions.1)
      rw [payload,List.length_map] at size
      rw [payload] at finished ⊢
      apply packed_response_claim_verdict params query response value values c width cols ww cc
        (by change response.val.length = _; rwa [ww,cc]) _ _ claimed result finished
      exact opening_coefficients_exact _ _ _ (ww.symm ▸ valid)
    next => contradiction
  next => contradiction

private theorem single_check_lane_unfold {F : Type} (call : core.ops.function.FnMut F
    (Std.Usize × Std.Usize) Bool) (range : core.ops.range.Range Std.Usize)
    (lane : Std.Usize) (check : F) :
    statement.single_check_lane_loop call range lane check =
      match statement.single_check_lane_loop.body call lane range check with
      | ok (.cont (next, state)) => statement.single_check_lane_loop call next lane state
      | ok (.done result) => ok result
      | fail error => fail error
      | div => div := by
  unfold statement.single_check_lane_loop
  rw [loop]
  dsimp only
  cases statement.single_check_lane_loop.body call lane range check with
  | ok action =>
    cases action with
    | cont state => cases state; rfl
    | done result => rfl
  | fail _ | div => rfl

/-- The extracted inner loop tests each coordinate in the range until
the first rejection and preserves the immutable column operands. -/
theorem single_check_lane_range_exact {F : Type}
    (call : core.ops.function.FnMut F (Std.Usize × Std.Usize) Bool)
    (range : core.ops.range.Range Std.Usize) (lane : Std.Usize) (check : F) (valid : Nat → Bool)
    (agrees : ∀ coordinate : Std.Usize, range.start.val ≤ coordinate.val → coordinate.val < range.end.val →
      call.call_mut check (lane, coordinate) = ok (valid coordinate.val, check)) :
    ∃ verdict, statement.single_check_lane_loop call range lane check = ok (verdict, check) ∧
      (verdict = true ↔ ∀ coordinate, range.start.val ≤ coordinate → coordinate < range.end.val →
        valid coordinate = true) := by
  rw [single_check_lane_unfold]
  by_cases nonempty : range.start.val < range.end.val
  · obtain ⟨⟨coordinate, next⟩, fetched, coordinateEq, startEq, endEq⟩ :=
      WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec range nonempty)
    subst coordinate
    simp only [statement.single_check_lane_loop.body, fetched, bind_tc_ok,
      agrees range.start (Nat.le_refl _) nonempty]
    cases tested : valid range.start.val with
    | false =>
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      exact fun all => Bool.false_ne_true (tested.symm.trans (all _ (Nat.le_refl _) nonempty))
    | true =>
      have later : ∀ coordinate : Std.Usize, next.start.val ≤ coordinate.val →
          coordinate.val < next.end.val →
          call.call_mut check (lane, coordinate) = ok (valid coordinate.val, check) := by
        intro coordinate after before
        exact agrees coordinate (by omega) (by rwa [← endEq])
      obtain ⟨verdict, executed, correct⟩ := single_check_lane_range_exact call next lane check valid later
      refine ⟨verdict, executed, correct.trans ?_⟩
      constructor
      · intro tail coordinate after before
        by_cases first : coordinate = range.start.val
        · simpa only [first] using tested
        · exact tail coordinate (by omega) (by rwa [endEq])
      · intro all coordinate after before
        exact all coordinate (by omega) (by rwa [← endEq])
  · obtain ⟨⟨coordinate, next⟩, exhausted, coordinateEq, _⟩ :=
      WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec range (Nat.le_of_not_gt nonempty))
    subst coordinate
    simp only [statement.single_check_lane_loop.body, exhausted, bind_tc_ok]
    exact ⟨true, rfl, ⟨fun _ _ after before => (nonempty (after.trans_lt before)).elim, fun _ => rfl⟩⟩
termination_by range.end.val - range.start.val
decreasing_by rw [endEq, startEq]; omega

private theorem single_check_coordinates_unfold {E F : Type}
    (call : core.ops.function.FnMut F (Std.Usize × Std.Usize) Bool)
    (range : core.ops.range.Range Std.Usize) (block : Std.Usize) (check : F) (error : E) :
    statement.single_check_coordinates_loop call range block check error =
      match statement.single_check_coordinates_loop.body call block error range check with
      | ok (.cont (next, state)) => statement.single_check_coordinates_loop call next block state error
      | ok (.done result) => ok result
      | fail reason => fail reason
      | div => div := by
  unfold statement.single_check_coordinates_loop
  rw [loop]
  dsimp only
  cases statement.single_check_coordinates_loop.body call block error range check with
  | ok action =>
    cases action with
    | cont state => cases state; rfl
    | done result => rfl
  | fail _ | div => rfl

/-- Both extracted ranges succeed exactly when every lane and coordinate
in the selected rectangle passes its callback. -/
theorem single_check_coordinates_range_exact {E F : Type}
    (call : core.ops.function.FnMut F (Std.Usize × Std.Usize) Bool)
    (range : core.ops.range.Range Std.Usize) (block : Std.Usize) (check : F) (error : E)
    (valid : Nat → Nat → Bool)
    (agrees : ∀ lane coordinate : Std.Usize, range.start.val ≤ lane.val → lane.val < range.end.val →
      coordinate.val < block.val → call.call_mut check (lane, coordinate) =
        ok (valid lane.val coordinate.val, check)) :
    statement.single_check_coordinates_loop call range block check error = ok (.Ok ()) ↔
      ∀ lane, range.start.val ≤ lane → lane < range.end.val →
        ∀ coordinate, coordinate < block.val → valid lane coordinate = true := by
  rw [single_check_coordinates_unfold]
  by_cases nonempty : range.start.val < range.end.val
  · obtain ⟨⟨lane, next⟩, fetched, laneEq, startEq, endEq⟩ :=
      WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec range nonempty)
    subst lane
    obtain ⟨verdict, executed, correct⟩ := single_check_lane_range_exact call
      ⟨0#usize, block⟩ range.start check (valid range.start.val)
      (fun coordinate _ before => agrees range.start coordinate (Nat.le_refl _) nonempty before)
    simp only [statement.single_check_coordinates_loop.body, fetched, bind_tc_ok,
      statement.single_check_lane, executed]
    cases verdict with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Result.ok.injEq, reduceCtorEq, false_iff]
      intro all
      have accepted := correct.mpr (fun coordinate _ before =>
        all _ (Nat.le_refl _) nonempty coordinate before)
      exact Bool.false_ne_true accepted
    | true =>
      have first := correct.mp rfl
      have later : ∀ lane coordinate : Std.Usize, next.start.val ≤ lane.val → lane.val < next.end.val →
          coordinate.val < block.val → call.call_mut check (lane, coordinate) =
            ok (valid lane.val coordinate.val, check) := by
        intro lane coordinate after before bounded
        exact agrees lane coordinate (by omega) (by rwa [← endEq]) bounded
      simp only [ite_true]
      rw [single_check_coordinates_range_exact call next block check error valid later]
      constructor
      · intro tail lane after before coordinate bounded
        by_cases atFirst : lane = range.start.val
        · simpa only [atFirst] using first coordinate (Nat.zero_le _) bounded
        · exact tail lane (by omega) (by rwa [endEq]) coordinate bounded
      · intro all lane after before coordinate bounded
        exact all lane (by omega) (by rwa [← endEq]) coordinate bounded
  · obtain ⟨⟨lane, next⟩, exhausted, laneEq, _⟩ :=
      WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec range (Nat.le_of_not_gt nonempty))
    subst lane
    simp only [statement.single_check_coordinates_loop.body, exhausted, bind_tc_ok, eq_self, true_iff]
    exact fun _ after before => (nonempty (after.trans_lt before)).elim
termination_by range.end.val - range.start.val
decreasing_by rw [endEq, startEq]; omega

/-- For a checked column, instantiating the two extracted ranges with
the extracted field tests gives the modeled column verdict. -/
theorem single_check_coordinates_from_arrays {E F : Type}
    (call : core.ops.function.FnMut F (Std.Usize × Std.Usize) Bool)
    (g : NativeBrakedownParameters.Geometry)
    (random structured test evaluation values : List Std.U64)
    (width block : Std.Usize) (index : Nat) (check : F) (error : E)
    (blockSize : block.val = g.blockWidth)
    (shape : NativeGoldColumnChecks.Shape g width.val index (random.map wireWord)
      (structured.map wireWord) (test.map wireWord) (evaluation.map wireWord) (values.map wireWord))
    (agrees : ∀ lane coordinate : Std.Usize, lane.val < width.val → coordinate.val < block.val →
      call.call_mut check (lane, coordinate) = (do
        let verdict ← singleCoordinate g random structured test evaluation values index lane.val coordinate.val
        ok (verdict, check))) :
    statement.single_check_coordinates call width block check error = ok (.Ok ()) ↔
      NativeGoldColumnChecks.check g width.val (random.map wireWord) (structured.map wireWord)
        (test.map wireWord) (evaluation.map wireWord) (values.map wireWord) index = true := by
  obtain ⟨layout, bound, hr, hs, ht, he, hv⟩ := shape
  simp only [List.length_map] at hr hs ht he hv
  let valid := NativeGoldColumnChecks.coordinate g (random.map wireWord) (structured.map wireWord)
    (test.map wireWord) (evaluation.map wireWord) (values.map wireWord) index
  have callback (lane coordinate : Std.Usize) (_ : (0#usize : Std.Usize).val ≤ lane.val)
      (within : lane.val < width.val) (inside : coordinate.val < block.val) :
      call.call_mut check (lane, coordinate) = ok (valid lane.val coordinate.val, check) := by
    rw [agrees lane coordinate within inside,
      single_coordinate_from_arrays g random structured test evaluation values width.val index lane.val
        coordinate.val layout bound within (blockSize ▸ inside) hr hs ht he hv, bind_tc_ok]
  have traversal := single_check_coordinates_range_exact call ⟨0#usize, width⟩ block check error valid callback
  change statement.single_check_coordinates call width block check error = ok (.Ok ()) ↔
    (∀ lane, 0 ≤ lane → lane < width.val → ∀ coordinate, coordinate < block.val →
      valid lane coordinate = true) at traversal
  simpa only [Nat.zero_le, true_implies, blockSize, NativeGoldColumnChecks.check,
    List.all_eq_true, List.mem_range, valid] using traversal

/-- The extracted callback rejects failed authentication before testing
coordinates and otherwise returns the verdict of the checked arrays. -/
theorem single_check_authenticated_from_arrays {E F : Type}
    (call : core.ops.function.FnMut F (Std.Usize × Std.Usize) Bool)
    (g : NativeBrakedownParameters.Geometry)
    (random structured test evaluation values : List Std.U64)
    (width block : Std.Usize) (index : Nat) (check : F) (authError coordinateError : E)
    (authenticated : Bool) (blockSize : block.val = g.blockWidth)
    (shape : NativeGoldColumnChecks.Shape g width.val index (random.map wireWord)
      (structured.map wireWord) (test.map wireWord) (evaluation.map wireWord) (values.map wireWord))
    (agrees : authenticated = true → ∀ lane coordinate : Std.Usize, lane.val < width.val →
      coordinate.val < block.val → call.call_mut check (lane, coordinate) = (do
        let verdict ← singleCoordinate g random structured test evaluation values index lane.val coordinate.val
        ok (verdict, check))) :
    statement.single_check_authenticated call authenticated width block check authError coordinateError = ok (.Ok ()) ↔
      authenticated = true ∧ NativeGoldColumnChecks.check g width.val (random.map wireWord)
        (structured.map wireWord) (test.map wireWord) (evaluation.map wireWord) (values.map wireWord) index = true := by
  cases authenticated with
  | false => simp [statement.single_check_authenticated]
  | true =>
    simpa only [statement.single_check_authenticated, ite_true, eq_self, true_and] using
      single_check_coordinates_from_arrays call g random structured test evaluation values
        width block index check coordinateError blockSize shape (agrees rfl)

/-- The authenticated worker with its extracted coordinate closure
computes the modeled column verdict using the checked slices. -/
theorem single_authenticated_worker_from_extracted_arrays {E S : Type}
    (copy : core.marker.Copy S)
    (stepCall : core.ops.function.FnMut S (Std.U64 × Std.U64 × Std.U64) Std.U64)
    (stepState : S) (g : NativeBrakedownParameters.Geometry)
    (random structured test evaluation values : Slice Std.U64)
    (width rows stride index block : Std.Usize) (authenticated : Bool) (authError coordinateError : E)
    (rowsEq : rows.val = g.rows) (strideEq : stride.val = g.stride) (blockEq : block.val = g.blockWidth)
    (shape : NativeGoldColumnChecks.Shape g width.val index.val (random.val.map wireWord)
      (structured.val.map wireWord) (test.val.map wireWord) (evaluation.val.map wireWord)
      (values.val.map wireWord))
    (step : ∀ state acc weight value, stepCall.call_mut state (acc, weight, value) = do
      let result ← singleDotStep acc weight value
      ok (result, state)) :
    statement.single_authenticated_worker copy stepCall authenticated random structured test evaluation values
        width rows stride index block stepState authError coordinateError = ok (.Ok ()) ↔
      authenticated = true ∧ NativeGoldColumnChecks.check g width.val (random.val.map wireWord)
        (structured.val.map wireWord) (test.val.map wireWord) (evaluation.val.map wireWord)
        (values.val.map wireWord) index.val = true := by
  let call := statement.single_authenticated_worker.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeUsizeBool
    E copy stepCall
  let captured : statement.single_authenticated_worker.closure E S :=
    (random, structured, test, evaluation, values, rows, stride, index, block, stepState)
  have agrees (_ : authenticated = true) (lane coordinate : Std.Usize)
      (laneBound : lane.val < width.val) (coordinateBound : coordinate.val < block.val) :
      call.call_mut captured (lane, coordinate) = (do
        let verdict ← singleCoordinate g random.val structured.val test.val evaluation.val values.val
          index.val lane.val coordinate.val
        ok (verdict, captured)) := by
    obtain ⟨layout, inColumn, randomSize, structuredSize, testSize, evalSize, valuesSize⟩ := shape
    simp only [List.length_map] at randomSize structuredSize testSize evalSize valuesSize
    have guard := single_coordinate_from_extracted_folds copy stepCall stepState g random structured
      test evaluation values width rows lane stride index block coordinate rowsEq strideEq blockEq layout
      laneBound inColumn coordinateBound (by simpa only [rowsEq] using randomSize)
      (by simpa only [rowsEq] using structuredSize) testSize (evalSize.trans testSize.symm)
      (by simpa only [rowsEq, blockEq] using valuesSize) step
    change (do
      let verdict ← statement.single_coordinate_worker copy stepCall random structured test evaluation values
        lane rows stride index block coordinate stepState
      ok (verdict, captured)) = _
    rw [guard]
  exact single_check_authenticated_from_arrays call g random.val structured.val test.val evaluation.val values.val
    width block index.val captured authError coordinateError authenticated blockEq shape agrees

/-- The concrete Goldilocks callback needs no external arithmetic
callback agreement once the column shape has been checked. -/
theorem single_gold_authenticated_worker_exact {E : Type}
    (g : NativeBrakedownParameters.Geometry)
    (random structured test evaluation values : Slice Std.U64)
    (width rows stride index block : Std.Usize) (authenticated : Bool) (authError coordinateError : E)
    (rowsEq : rows.val = g.rows) (strideEq : stride.val = g.stride) (blockEq : block.val = g.blockWidth)
    (shape : NativeGoldColumnChecks.Shape g width.val index.val (random.val.map wireWord)
      (structured.val.map wireWord) (test.val.map wireWord) (evaluation.val.map wireWord)
      (values.val.map wireWord)) :
    statement.single_gold_authenticated_worker authenticated random structured test evaluation values
        width rows stride index block authError coordinateError = ok (.Ok ()) ↔
      authenticated = true ∧ NativeGoldColumnChecks.check g width.val (random.val.map wireWord)
        (structured.val.map wireWord) (test.val.map wireWord) (evaluation.val.map wireWord)
        (values.val.map wireWord) index.val = true := by
  let call := statement.single_gold_authenticated_worker.closure.Insts.CoreOpsFunctionFnMutTupleTupleU64U64U64U64 E
  have scalar (state : statement.single_gold_authenticated_worker.closure E) (acc weight value : Std.U64) :
      call.call_mut state (acc, weight, value) = (do
        let result ← singleDotStep acc weight value
        ok (result, state)) := by
    change (do let result ← statement.single_gold_dot_step (acc, weight, value)
               ok (result, state)) = _
    rw [single_gold_dot_step_extracted_exact]
  exact single_authenticated_worker_from_extracted_arrays _ call () g random structured test evaluation
    values width rows stride index block authenticated authError coordinateError rowsEq strideEq blockEq shape scalar

private def preparedCoordinates (work : NativeGoldPcsWorkers.Prepared) (job : NativeGoldColumnWorker.Job)
    (index : Std.Usize) : Result Bool :=
  (List.range work.width).allM (fun lane => (List.range work.geometry.blockWidth).allM
    (singleCoordinate work.geometry (rawWords work.random) (rawWords work.structured)
      (rawWords work.test) (rawWords work.evaluation) (rawWords job.column.values.val) index.val lane))

/-- Interpret a prepared worker using the extracted field operations and
path decisions. A failed arithmetic operation rejects the column. -/
def preparedColumnWorker (work : NativeGoldPcsWorkers.Prepared) (job : NativeGoldColumnWorker.Job) :
    OracleComp (InputIndexedOracle.Input →ₒ NativeRootMessage.Digest) Bool := do
  let index : Std.Usize := ⟨BitVec.ofNat _ job.index⟩
  let auth ← openedPathAuthentication index work.geometry.height work.root job.column
  if auth then
    pure (match preparedCoordinates work job index with | .ok b => b | _ => false)
  else pure false

/-- Run the extracted Rust return branches on a prepared worker's tests. -/
def preparedWorkerResult {E : Type} (work : NativeGoldPcsWorkers.Prepared)
    (job : NativeGoldColumnWorker.Job) (world : InputIndexedOracle.World)
    (authError coordinateError : E) : Result (core.result.Result Unit E) :=
  let index : Std.Usize := ⟨BitVec.ofNat _ job.index⟩
  let auth := (simulateQ (NativeHashOracleBridge.implementation world)
    (openedPathAuthentication index work.geometry.height work.root job.column)).run.1
  let consistent := match preparedCoordinates work job index with
    | .ok b => b
    | _ => false
  statement.single_worker_result auth consistent authError coordinateError

theorem prepared_worker_result_success {E : Type} (work : NativeGoldPcsWorkers.Prepared)
    (job : NativeGoldColumnWorker.Job) (world : InputIndexedOracle.World)
    (authError coordinateError : E) :
    preparedWorkerResult work job world authError coordinateError = ok (.Ok ()) ↔
      (simulateQ (NativeHashOracleBridge.implementation world)
        (preparedColumnWorker work job)).run.1 = true := by
  let index : Std.Usize := ⟨BitVec.ofNat _ job.index⟩
  let auth := (simulateQ (NativeHashOracleBridge.implementation world)
    (openedPathAuthentication index work.geometry.height work.root job.column)).run.1
  let consistent := match preparedCoordinates work job index with
    | .ok b => b
    | _ => false
  unfold preparedWorkerResult preparedColumnWorker
  rw [simulateQ_bind, ObservationReplay.run_bind]
  change statement.single_worker_result auth consistent authError coordinateError = ok (.Ok ()) ↔
    (simulateQ (NativeHashOracleBridge.implementation world)
      (if auth then pure consistent else pure false)).run.1 = true
  cases auth <;> cases consistent <;> simp [statement.single_worker_result]
  all_goals decide

/-- The extracted authentication branch and coordinate traversal
compute the prepared worker verdict when their primitive callbacks agree. -/
theorem prepared_authenticated_worker_success {E F : Type}
    (call : core.ops.function.FnMut F (Std.Usize × Std.Usize) Bool)
    (work : NativeGoldPcsWorkers.Prepared) (job : NativeGoldColumnWorker.Job) (world : InputIndexedOracle.World)
    (width block : Std.Usize) (check : F) (authError coordinateError : E)
    (widthEq : width.val = work.width) (blockEq : block.val = work.geometry.blockWidth)
    (shape : NativeGoldColumnChecks.Shape work.geometry work.width job.index work.random work.structured
      work.test work.evaluation job.column.values.val)
    (blocks : work.geometry.blocks ≤ 2^System.Platform.numBits) :
    let index : Std.Usize := ⟨BitVec.ofNat _ job.index⟩
    let auth := (simulateQ (NativeHashOracleBridge.implementation world)
      (openedPathAuthentication index work.geometry.height work.root job.column)).run.1
    (∀ lane coordinate : Std.Usize, auth = true → lane.val < width.val → coordinate.val < block.val →
      call.call_mut check (lane, coordinate) = (do
        let verdict ← singleCoordinate work.geometry (rawWords work.random) (rawWords work.structured)
          (rawWords work.test) (rawWords work.evaluation) (rawWords job.column.values.val)
          index.val lane.val coordinate.val
        ok (verdict, check))) →
    (statement.single_check_authenticated call auth width block check authError coordinateError = ok (.Ok ()) ↔
      (simulateQ (NativeHashOracleBridge.implementation world)
        (preparedColumnWorker work job)).run.1 = true) := by
  intro index auth agrees
  have indexEq : index.val = job.index := Nat.mod_eq_of_lt (shape.2.1.trans_le blocks)
  have rawShape : NativeGoldColumnChecks.Shape work.geometry width.val index.val
      ((rawWords work.random).map wireWord) ((rawWords work.structured).map wireWord)
      ((rawWords work.test).map wireWord) ((rawWords work.evaluation).map wireWord)
      ((rawWords job.column.values.val).map wireWord) := by
    simpa only [widthEq, indexEq, rawWords_roundtrip] using shape
  let checked := NativeGoldColumnChecks.check work.geometry width.val ((rawWords work.random).map wireWord)
    ((rawWords work.structured).map wireWord) ((rawWords work.test).map wireWord)
    ((rawWords work.evaluation).map wireWord) ((rawWords job.column.values.val).map wireWord) index.val
  have fieldChecks : preparedCoordinates work job index = ok checked := by
    simpa only [preparedCoordinates, checked, widthEq] using
      single_column_checks_from_arrays work.geometry _ _ _ _ _ width.val index.val rawShape
  have native := single_check_authenticated_from_arrays call work.geometry _ _ _ _ _
    width block index.val check authError coordinateError auth blockEq rawShape
    (fun tested lane coordinate => agrees lane coordinate tested)
  change statement.single_check_authenticated call auth width block check authError coordinateError =
    ok (.Ok ()) ↔ auth = true ∧ checked = true at native
  have worker := prepared_worker_result_success work job world authError coordinateError
  change statement.single_worker_result auth (match preparedCoordinates work job index with
    | .ok verdict => verdict | _ => false) authError coordinateError = ok (.Ok ()) ↔ _ at worker
  rw [fieldChecks] at worker
  rw [native, ← worker]
  cases auth <;> cases checked <;> simp [statement.single_worker_result]

/-- An authenticated worker's extracted Rust result is consumed by
Rayon with the same success verdict as its modeled worker. -/
theorem prepared_authenticated_worker_flow {E F : Type}
    (call : core.ops.function.FnMut F (Std.Usize × Std.Usize) Bool)
    (work : NativeGoldPcsWorkers.Prepared) (job : NativeGoldColumnWorker.Job) (world : InputIndexedOracle.World)
    (width block : Std.Usize) (check : F) (authError coordinateError : E)
    (widthEq : width.val = work.width) (blockEq : block.val = work.geometry.blockWidth)
    (shape : NativeGoldColumnChecks.Shape work.geometry work.width job.index work.random work.structured
      work.test work.evaluation job.column.values.val)
    (blocks : work.geometry.blocks ≤ 2^System.Platform.numBits)
    (result : core.result.Result Unit E) (flow : statement.rayon_control.Flow E)
    (branched : statement.rayon_control.result_branch result = ok flow) :
    let index : Std.Usize := ⟨BitVec.ofNat _ job.index⟩
    let auth := (simulateQ (NativeHashOracleBridge.implementation world)
      (openedPathAuthentication index work.geometry.height work.root job.column)).run.1
    (∀ lane coordinate : Std.Usize, auth = true → lane.val < width.val → coordinate.val < block.val →
      call.call_mut check (lane, coordinate) = (do
        let verdict ← singleCoordinate work.geometry (rawWords work.random) (rawWords work.structured)
          (rawWords work.test) (rawWords work.evaluation) (rawWords job.column.values.val)
          index.val lane.val coordinate.val
        ok (verdict, check))) →
    statement.single_check_authenticated call auth width block check authError coordinateError = ok result →
    (flow = .Continue () ↔ (simulateQ (NativeHashOracleBridge.implementation world)
      (preparedColumnWorker work job)).run.1 = true) := by
  intro index auth agrees returned
  have success := prepared_authenticated_worker_success call work job world width block check
    authError coordinateError widthEq blockEq shape blocks agrees
  change statement.single_check_authenticated call auth width block check authError coordinateError =
    ok (.Ok ()) ↔ _ at success
  rw [returned, Result.ok.injEq] at success
  exact (rayon_callback_result_success result flow branched).trans success

/-- With the checked native slices, the concrete Goldilocks worker
returns the modeled verdict, including authentication and coordinate rejection. -/
theorem prepared_gold_worker_result_success {E : Type} (work : NativeGoldPcsWorkers.Prepared)
    (job : NativeGoldColumnWorker.Job) (world : InputIndexedOracle.World)
    (random structured test evaluation values : Slice Std.U64)
    (width rows stride index block : Std.Usize) (authError coordinateError : E)
    (widthEq : width.val = work.width) (rowsEq : rows.val = work.geometry.rows)
    (strideEq : stride.val = work.geometry.stride) (indexEq : index.val = job.index)
    (blockEq : block.val = work.geometry.blockWidth)
    (randomWords : random.val.map wireWord = work.random)
    (structuredWords : structured.val.map wireWord = work.structured)
    (testWords : test.val.map wireWord = work.test) (evaluationWords : evaluation.val.map wireWord = work.evaluation)
    (columnWords : values.val.map wireWord = job.column.values.val)
    (shape : NativeGoldColumnChecks.Shape work.geometry work.width job.index work.random work.structured
      work.test work.evaluation job.column.values.val) :
    let auth := (simulateQ (NativeHashOracleBridge.implementation world)
      (openedPathAuthentication index work.geometry.height work.root job.column)).run.1
    statement.single_gold_authenticated_worker auth random structured test evaluation values
        width rows stride index block authError coordinateError = ok (.Ok ()) ↔
      (simulateQ (NativeHashOracleBridge.implementation world)
        (preparedColumnWorker work job)).run.1 = true := by
  intro auth
  have checkedShape : NativeGoldColumnChecks.Shape work.geometry width.val index.val (random.val.map wireWord)
      (structured.val.map wireWord) (test.val.map wireWord) (evaluation.val.map wireWord)
      (values.val.map wireWord) := by
    simpa only [widthEq, indexEq, randomWords, structuredWords, testWords, evaluationWords, columnWords] using shape
  have returned := single_gold_authenticated_worker_exact work.geometry random structured test evaluation values
    width rows stride index block auth authError coordinateError rowsEq strideEq blockEq checkedShape
  let verdict := NativeGoldColumnChecks.check work.geometry work.width work.random work.structured
    work.test work.evaluation job.column.values.val job.index
  have returnedModel : statement.single_gold_authenticated_worker auth random structured test evaluation values
      width rows stride index block authError coordinateError = ok (.Ok ()) ↔
        auth = true ∧ verdict = true := by
    simpa only [widthEq, indexEq, randomWords, structuredWords, testWords, evaluationWords,
      columnWords, verdict] using returned
  have modeledIndex : (⟨BitVec.ofNat _ job.index⟩ : Std.Usize) = index := by
    have fits : job.index < 2^System.Platform.numBits := by rw [← indexEq]; exact index.bv.isLt
    exact UScalar.eq_of_val_eq ((Nat.mod_eq_of_lt fits).trans indexEq.symm)
  have rawShape : NativeGoldColumnChecks.Shape work.geometry work.width index.val
      ((rawWords work.random).map wireWord) ((rawWords work.structured).map wireWord)
      ((rawWords work.test).map wireWord) ((rawWords work.evaluation).map wireWord)
      ((rawWords job.column.values.val).map wireWord) := by
    simpa only [indexEq, rawWords_roundtrip] using shape
  have coordinateChecks : preparedCoordinates work job index = ok verdict := by
    unfold preparedCoordinates
    simpa only [rawWords_roundtrip, indexEq, verdict] using
      single_column_checks_from_arrays work.geometry _ _ _ _ _ work.width index.val rawShape
  rw [returnedModel]
  unfold preparedColumnWorker
  simp only [modeledIndex, simulateQ_bind, ObservationReplay.run_bind, coordinateChecks]
  change (auth = true ∧ verdict = true) ↔ (simulateQ (NativeHashOracleBridge.implementation world)
    (if auth then pure verdict else pure false)).run.1 = true
  cases auth <;> cases verdict <;> simp [simulateQ_pure]
  all_goals rfl

/-- The composed Rust column worker uses the checked path and checked
Goldilocks slices to return the prepared worker verdict. -/
theorem prepared_gold_column_worker_exact {E F : Type}
    (copy : core.marker.Copy NativeRootMessage.Digest)
    (cmp : core.cmp.PartialEq NativeRootMessage.Digest NativeRootMessage.Digest)
    (node : core.ops.function.FnMut F (NativeRootMessage.Digest × NativeRootMessage.Digest)
      NativeRootMessage.Digest)
    (work : NativeGoldPcsWorkers.Prepared) (job : NativeGoldColumnWorker.Job) (world : InputIndexedOracle.World)
    (leaf : NativeRootMessage.Digest) (siblings : List NativeRootMessage.Digest)
    (path : Slice NativeRootMessage.Digest) (hashState : F)
    (pathContents : path.val = leaf :: siblings)
    (columnPath : job.column.path.val = leaf :: siblings)
    (pathHeight : siblings.length = work.geometry.height) (height : siblings.length ≤ System.Platform.numBits)
    (compares : ∀ digest, cmp.eq digest work.root = ok (digest == work.root))
    (leafCompares : ∀ digest, cmp.ne leaf digest = ok (decide (digest ≠ leaf)))
    (hashes : ∀ left right, node.call_mut hashState (left, right) =
      ok (InputIndexedOracle.sha512 world (NativeGoldColumnAuthentication.nodeInput left right), hashState))
    (random structured test evaluation values : Slice Std.U64)
    (width rows stride index block : Std.Usize) (authError coordinateError : E)
    (widthEq : width.val = work.width) (rowsEq : rows.val = work.geometry.rows)
    (strideEq : stride.val = work.geometry.stride) (indexEq : index.val = job.index)
    (blockEq : block.val = work.geometry.blockWidth)
    (randomWords : random.val.map wireWord = work.random)
    (structuredWords : structured.val.map wireWord = work.structured)
    (testWords : test.val.map wireWord = work.test) (evaluationWords : evaluation.val.map wireWord = work.evaluation)
    (columnWords : values.val.map wireWord = job.column.values.val)
    (shape : NativeGoldColumnChecks.Shape work.geometry work.width job.index work.random work.structured
      work.test work.evaluation job.column.values.val) :
    let observed := InputIndexedOracle.sha512 world
      (columnDomainBytes ++ NativeLookupRequestWire.rowCodec.encode job.column.values)
    statement.single_gold_column_worker copy cmp node observed work.root path hashState random structured
        test evaluation values width rows stride index block authError coordinateError = ok (.Ok ()) ↔
      (simulateQ (NativeHashOracleBridge.implementation world)
        (preparedColumnWorker work job)).run.1 = true := by
  intro observed
  have authentication := single_column_authentication_world_exact copy cmp node index leaf work.root
    job.column siblings path hashState world pathContents columnPath height compares leafCompares hashes
  dsimp only at authentication
  rw [pathHeight] at authentication
  unfold statement.single_gold_column_worker
  rw [authentication, bind_tc_ok]
  exact prepared_gold_worker_result_success work job world random structured test evaluation values
    width rows stride index block authError coordinateError widthEq rowsEq strideEq indexEq blockEq
    randomWords structuredWords testWords evaluationWords columnWords shape

/-- The operands and result consumed by Rayon for one checked column. -/
structure GoldColumnCallback {E F : Type} (work : NativeGoldPcsWorkers.Prepared)
    (job : NativeGoldColumnWorker.Job) (world : InputIndexedOracle.World)
    (flow : statement.rayon_control.Flow E) where
  copy : core.marker.Copy NativeRootMessage.Digest
  compare : core.cmp.PartialEq NativeRootMessage.Digest NativeRootMessage.Digest
  node : core.ops.function.FnMut F (NativeRootMessage.Digest × NativeRootMessage.Digest)
    NativeRootMessage.Digest
  hashState : F
  leaf : NativeRootMessage.Digest
  siblings : List NativeRootMessage.Digest
  path : Slice NativeRootMessage.Digest
  pathContents : path.val = leaf :: siblings
  columnPath : job.column.path.val = leaf :: siblings
  pathHeight : siblings.length = work.geometry.height
  compares : ∀ digest, compare.eq digest work.root = ok (digest == work.root)
  leafCompares : ∀ digest, compare.ne leaf digest = ok (decide (digest ≠ leaf))
  hashes : ∀ left right, node.call_mut hashState (left, right) =
    ok (InputIndexedOracle.sha512 world (NativeGoldColumnAuthentication.nodeInput left right), hashState)
  random : Slice Std.U64
  structured : Slice Std.U64
  test : Slice Std.U64
  evaluation : Slice Std.U64
  values : Slice Std.U64
  width : Std.Usize
  rows : Std.Usize
  stride : Std.Usize
  index : Std.Usize
  block : Std.Usize
  widthEq : width.val = work.width
  rowsEq : rows.val = work.geometry.rows
  strideEq : stride.val = work.geometry.stride
  indexEq : index.val = job.index
  blockEq : block.val = work.geometry.blockWidth
  randomWords : random.val.map wireWord = work.random
  structuredWords : structured.val.map wireWord = work.structured
  testWords : test.val.map wireWord = work.test
  evaluationWords : evaluation.val.map wireWord = work.evaluation
  columnWords : values.val.map wireWord = job.column.values.val
  authError : E
  coordinateError : E
  result : core.result.Result Unit E
  returned :
    statement.single_gold_column_worker copy compare node
      (InputIndexedOracle.sha512 world (columnDomainBytes ++ NativeLookupRequestWire.rowCodec.encode job.column.values))
      work.root path hashState random structured test evaluation values width rows stride index block
      authError coordinateError = ok result
  branched : statement.rayon_control.result_branch result = ok flow

/-- An authenticated single-opening callback reads the sampled index and
proof column assigned to its producer slot, including the column path. -/
theorem prepared_gold_callback_zip_operands {E F : Type} (ctx : NativeGoldPcsExecution.Context)
    (world : InputIndexedOracle.World) (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work) :
    ∃ geometry state weights sample planRoot test evaluation,
      (OracleProgram.run (NativeGoldPcsEncoding.protocol ctx.tables ctx.parameters ctx.transcript
        ctx.root ctx.query ctx.claimed ctx.opening ctx.fieldFuel) world).run.1 =
        .encoded geometry state weights sample planRoot test evaluation ∧
      ∀ (slot : Fin work.jobs.length) (flow : statement.rayon_control.Flow E)
        (callback : GoldColumnCallback (F := F) work (work.jobs.get slot) world flow),
        sample.indices[slot.val]? = some callback.index.val ∧
        ∃ column, ctx.opening.columns.val[slot.val]? = some column ∧
          callback.values.val.map wireWord = column.values.val ∧ callback.path.val = column.path.val := by
  obtain ⟨geometry, state, weights, sample, planRoot, test, evaluation, encoded, slots⟩ :=
    prepared_single_zip_slots ctx world work prepared
  refine ⟨geometry, state, weights, sample, planRoot, test, evaluation, encoded, ?_⟩
  intro slot flow callback
  obtain ⟨column, index⟩ := slots slot
  rw [callback.indexEq]
  exact ⟨index, (work.jobs.get slot).column, column, callback.columnWords,
    callback.pathContents.trans callback.columnPath.symm⟩

theorem GoldColumnCallback.flow_correct {E F : Type} {work : NativeGoldPcsWorkers.Prepared}
    {job : NativeGoldColumnWorker.Job} {world : InputIndexedOracle.World}
    {flow : statement.rayon_control.Flow E} (callback : GoldColumnCallback (F := F) work job world flow)
    (height : work.geometry.height ≤ System.Platform.numBits)
    (shape : NativeGoldColumnChecks.Shape work.geometry work.width job.index work.random work.structured
      work.test work.evaluation job.column.values.val) :
    flow = .Continue () ↔ (simulateQ (NativeHashOracleBridge.implementation world)
      (preparedColumnWorker work job)).run.1 = true := by
  have verdict := prepared_gold_column_worker_exact callback.copy callback.compare callback.node work job world
    callback.leaf callback.siblings callback.path callback.hashState callback.pathContents callback.columnPath
    callback.pathHeight (by rwa [callback.pathHeight]) callback.compares callback.leafCompares callback.hashes
    callback.random callback.structured callback.test callback.evaluation callback.values callback.width callback.rows
    callback.stride callback.index callback.block callback.authError callback.coordinateError callback.widthEq
    callback.rowsEq callback.strideEq callback.indexEq callback.blockEq callback.randomWords callback.structuredWords
    callback.testWords callback.evaluationWords callback.columnWords shape
  dsimp only at verdict
  rw [callback.returned, Result.ok.injEq] at verdict
  exact (rayon_callback_result_success callback.result flow callback.branched).trans verdict

theorem prepared_column_worker_exact (work : NativeGoldPcsWorkers.Prepared) (job : NativeGoldColumnWorker.Job)
    (shape : NativeGoldColumnChecks.Shape work.geometry work.width job.index work.random work.structured
      work.test work.evaluation job.column.values.val)
    (blocks : work.geometry.blocks ≤ 2^System.Platform.numBits)
    (height : work.geometry.height ≤ System.Platform.numBits) :
    preparedColumnWorker work job = NativeGoldColumnWorker.worker work.geometry work.width
      work.random work.structured work.test work.evaluation work.root job.index job.column := by
  let idx : Std.Usize := ⟨BitVec.ofNat _ job.index⟩
  have small := shape.2.1.trans_le blocks
  have val : idx.val = job.index := Nat.mod_eq_of_lt small
  have rawShape : NativeGoldColumnChecks.Shape work.geometry work.width idx.val
      ((rawWords work.random).map wireWord) ((rawWords work.structured).map wireWord)
      ((rawWords work.test).map wireWord) ((rawWords work.evaluation).map wireWord)
      ((rawWords job.column.values.val).map wireWord) := by simpa only [rawWords_roundtrip,val] using shape
  have checks := single_column_checks_from_arrays work.geometry _ _ _ _ _ work.width idx.val rawShape
  simp only [rawWords_roundtrip,val] at checks
  unfold preparedColumnWorker NativeGoldColumnWorker.worker
  dsimp only
  rw [opened_path_authentication idx _ _ _ height, preparedCoordinates, val, checks]


theorem prepared_column_pool_exact {Cfg Memory : Type} (work : NativeGoldPcsWorkers.Prepared)
    (shapes : ∀ job ∈ work.jobs, NativeGoldColumnChecks.Shape work.geometry work.width job.index
      work.random work.structured work.test work.evaluation job.column.values.val)
    (blocks : work.geometry.blocks ≤ 2^System.Platform.numBits)
    (height : work.geometry.height ≤ System.Platform.numBits)
    (choose : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length → Memory →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg InputIndexedOracle.Input NativeRootMessage.Digest)
        (Option (Fin work.jobs.length) × Memory)) (fuel : Nat) (memory : Memory) :
    HashWorkerPool.program choose fuel (fun i => preparedColumnWorker work (work.jobs.get i)) memory =
      NativeGoldColumnWorker.program work.geometry work.width work.random work.structured work.test work.evaluation
        work.root work.jobs choose fuel memory := by
  have workers : (fun i => preparedColumnWorker work (work.jobs.get i)) =
      NativeGoldColumnWorker.workers work.geometry work.width work.random work.structured work.test work.evaluation
        work.root work.jobs := by
    funext i
    exact prepared_column_worker_exact work _ (shapes _ (List.get_mem _ _)) blocks height
  rw [workers]
  rfl

private theorem checked_column_worker_bounds (tables : NativeGoldBlockCode.Tables)
    (params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) (transcript : NativeTranscript.Transcript)
    (root : NativeRootMessage.Digest) (query : NativeGoldPcsWire.Query) (values : NativeLookupRequestWire.Row)
    (opening : NativeGoldPcsOpening.Opening) (prefixFuel : Nat) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run (NativeGoldPcsWorkers.protocol tables params transcript root query values opening
      prefixFuel) world).run.1 = .prepared work)
    (target : System.Platform.numBits = 64) :
    work.geometry.blocks ≤ 2^System.Platform.numBits ∧
      work.geometry.height ≤ System.Platform.numBits := by
  obtain ⟨geometry,state,weights,sample,planRoot,test,evaluation,jobs,encoded,_,rfl⟩ :=
    NativeGoldPcsWorkers.prepared_origin _ _ _ _ _ _ _ _ _ _ prepared
  have original := (NativeGoldPcsEncoding.encoded_origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ encoded).1
  obtain ⟨next,prior,_,_,_⟩ := NativeGoldPcsColumns.columns_origin _ _ _ _ _ _ _ _ _ _ _ _ _ original
  have built := (NativeGoldPcsPrelude.sampling_origin _ _ _ _ _ _ _ _ _ _ _ prior).1
  have sizes := NativeBrakedownParameters.computed_sizes _ _ _ built
  rw [target]
  constructor
  · exact sizes.2.1 ▸ (NativeGoldBlockCode.description.row.blocks params.code).isLt.le
  · change geometry.height ≤ 64
    rw [sizes.2.2.2.2.2.2.2.1,sizes.2.1]
    exact NativeBrakedownParameters.height_minimal _ _ (NativeGoldBlockCode.description.row.blocks params.code).isLt.le

theorem checked_column_workers_exact (tables : NativeGoldBlockCode.Tables)
    (params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) (transcript : NativeTranscript.Transcript)
    (root : NativeRootMessage.Digest) (query : NativeGoldPcsWire.Query) (values : NativeLookupRequestWire.Row)
    (opening : NativeGoldPcsOpening.Opening) (prefixFuel : Nat) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run (NativeGoldPcsWorkers.protocol tables params transcript root query values opening
      prefixFuel) world).run.1 = .prepared work) (constructorTables : NativeGoldBlockCode.Tables)
    (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok params.code)
    (target : System.Platform.numBits = 64) :
    (fun i => preparedColumnWorker work (work.jobs.get i)) = NativeGoldPcsProgram.workers work := by
  have shapes := NativeGoldPcsWorkers.prepared_shape _ _ _ _ _ _ _ _ _ _ prepared _ _ _ _ constructed
  obtain ⟨blocks, height⟩ := checked_column_worker_bounds tables params transcript root query values opening
    prefixFuel world work prepared target
  funext i
  exact prepared_column_worker_exact work _ (shapes _ (List.get_mem _ _)) blocks height

/-- A completed callback from the checked opening prefix has the modeled
slot verdict when the native coordinate operations and return are reproduced. -/
theorem checked_column_callback_flow {E F : Type}
    (ctx : NativeGoldPcsExecution.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work)
    (constructorTables : NativeGoldBlockCode.Tables) (message messageBlock blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message messageBlock blowup = .ok ctx.parameters.code)
    (target : System.Platform.numBits = 64) (slot : Fin work.jobs.length)
    (call : core.ops.function.FnMut F (Std.Usize × Std.Usize) Bool)
    (width block : Std.Usize) (check : F) (authError coordinateError : E)
    (widthEq : width.val = work.width) (blockEq : block.val = work.geometry.blockWidth)
    (result : core.result.Result Unit E) (flow : statement.rayon_control.Flow E)
    (branched : statement.rayon_control.result_branch result = ok flow) :
    let job := work.jobs.get slot
    let index : Std.Usize := ⟨BitVec.ofNat _ job.index⟩
    let auth := (simulateQ (NativeHashOracleBridge.implementation world)
      (openedPathAuthentication index work.geometry.height work.root job.column)).run.1
    (∀ lane coordinate : Std.Usize, auth = true → lane.val < width.val → coordinate.val < block.val →
      call.call_mut check (lane, coordinate) = (do
        let verdict ← singleCoordinate work.geometry (rawWords work.random) (rawWords work.structured)
          (rawWords work.test) (rawWords work.evaluation) (rawWords job.column.values.val)
          index.val lane.val coordinate.val
        ok (verdict, check))) →
    statement.single_check_authenticated call auth width block check authError coordinateError = ok result →
    (flow = .Continue () ↔ (simulateQ (NativeHashOracleBridge.implementation world)
      (preparedColumnWorker work job)).run.1 = true) := by
  intro job index auth agrees returned
  have shapes := NativeGoldPcsWorkers.prepared_shape _ _ _ _ _ _ _ _ _ _ prepared
    constructorTables message messageBlock blowup constructed
  have bounds := checked_column_worker_bounds _ _ _ _ _ _ _ _ world work prepared target
  exact prepared_authenticated_worker_flow call work job world width block check authError coordinateError
    widthEq blockEq (shapes job (List.get_mem _ _)) bounds.1 result flow branched agrees returned

/-- A concrete checked-column Rust result gives the modeled Rayon flow.
The prepared prefix supplies the array shape for the selected slot. -/
theorem checked_gold_column_callback_flow {E : Type}
    (ctx : NativeGoldPcsExecution.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared) (slot : Fin work.jobs.length)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work)
    (constructorTables : NativeGoldBlockCode.Tables) (message messageBlock blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message messageBlock blowup = .ok ctx.parameters.code)
    (random structured test evaluation values : Slice Std.U64)
    (width rows stride index block : Std.Usize) (authError coordinateError : E)
    (widthEq : width.val = work.width) (rowsEq : rows.val = work.geometry.rows)
    (strideEq : stride.val = work.geometry.stride) (indexEq : index.val = (work.jobs.get slot).index)
    (blockEq : block.val = work.geometry.blockWidth)
    (randomWords : random.val.map wireWord = work.random)
    (structuredWords : structured.val.map wireWord = work.structured)
    (testWords : test.val.map wireWord = work.test) (evaluationWords : evaluation.val.map wireWord = work.evaluation)
    (columnWords : values.val.map wireWord = (work.jobs.get slot).column.values.val)
    (result : core.result.Result Unit E) (flow : statement.rayon_control.Flow E)
    (branched : statement.rayon_control.result_branch result = ok flow) :
    let job := work.jobs.get slot
    let auth := (simulateQ (NativeHashOracleBridge.implementation world)
      (openedPathAuthentication index work.geometry.height work.root job.column)).run.1
    statement.single_gold_authenticated_worker auth random structured test evaluation values
        width rows stride index block authError coordinateError = ok result →
    (flow = .Continue () ↔ (simulateQ (NativeHashOracleBridge.implementation world)
      (preparedColumnWorker work job)).run.1 = true) := by
  intro job auth returned
  have shapes := NativeGoldPcsWorkers.prepared_shape _ _ _ _ _ _ _ _ _ _ prepared
    constructorTables message messageBlock blowup constructed
  have verdict := prepared_gold_worker_result_success work job world random structured test evaluation values
    width rows stride index block authError coordinateError widthEq rowsEq strideEq indexEq blockEq
    randomWords structuredWords testWords evaluationWords columnWords (shapes job (List.get_mem _ _))
  change statement.single_gold_authenticated_worker auth random structured test evaluation values
      width rows stride index block authError coordinateError = ok (.Ok ()) ↔ _ at verdict
  rw [returned, Result.ok.injEq] at verdict
  exact (rayon_callback_result_success result flow branched).trans verdict

theorem checked_column_pool_exact {Cfg Memory : Type} (tables : NativeGoldBlockCode.Tables)
    (params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) (transcript : NativeTranscript.Transcript)
    (root : NativeRootMessage.Digest) (query : NativeGoldPcsWire.Query) (values : NativeLookupRequestWire.Row)
    (opening : NativeGoldPcsOpening.Opening) (prefixFuel : Nat) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run (NativeGoldPcsWorkers.protocol tables params transcript root query values opening
      prefixFuel) world).run.1 = .prepared work) (constructorTables : NativeGoldBlockCode.Tables)
    (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok params.code)
    (target : System.Platform.numBits = 64)
    (choose : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length → Memory →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg InputIndexedOracle.Input NativeRootMessage.Digest)
        (Option (Fin work.jobs.length) × Memory)) (fuel : Nat) (memory : Memory) :
    HashWorkerPool.program choose fuel (fun i => preparedColumnWorker work (work.jobs.get i)) memory =
      NativeGoldColumnWorker.program work.geometry work.width work.random work.structured work.test work.evaluation
        work.root work.jobs choose fuel memory := by
  have workers := checked_column_workers_exact tables params transcript root query values opening prefixFuel world
    work prepared constructorTables message block blowup constructed target
  rw [workers]
  rfl

private noncomputable def singlePoolStatus {Memory : Type} (ctx : NativeGoldPcsExecution.Context)
    (c : core.marker.Copy Std.U64) (response value : Slice Std.U64) (work : NativeGoldPcsWorkers.Prepared)
    (pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest Memory work.jobs.length) :
    NativeGoldPcsAcceptance.Status :=
  if HashWorkerPool.allAccepted pool.workers then
    match preparedOpeningMismatch ctx.parameters ctx.query c response value with
    | ok false => .accepted work.transcript
    | ok true => .claim .claim
    | _ => .claim .finish
  else if NativeGoldPcsAcceptance.anyRejected pool.workers then .columns else .suspended

private def openingLength (n : Nat) : Std.Usize := ⟨BitVec.ofNat _ n⟩

private theorem opening_length_val (target : System.Platform.numBits = 64) (n : Nat) (bound : n < 2^64) :
    (openingLength n).val = n := by
  apply Nat.mod_eq_of_lt
  change n < 2^System.Platform.numBits
  rwa [target]

def openingDimensionsPass (g : NativeBrakedownParameters.Geometry) (queries : NativeUsizeMessage.Usize)
    (opening : NativeGoldPcsOpening.Opening) : Result Bool := do
  let header ← statement.opening_header_bad (openingLength opening.test.val.length)
    (openingLength opening.evaluation.val.length) (openingLength g.responseWords) opening.columns.val.isEmpty
    (openingLength opening.columns.val.length) (openingLength (min queries.val g.blocks))
  if header then ok false else
    opening.columns.val.allM (fun col => do
      let bad ← statement.opening_column_bad (openingLength col.values.val.length) (openingLength g.columnWords)
        (openingLength col.path.val.length) (openingLength (g.height+1))
      ok (!bad))

private theorem opening_eq (a b : Std.Usize) : a = b ↔ a.val = b.val :=
  ⟨UScalar.val_eq_of_eq,UScalar.eq_of_val_eq⟩

private theorem opening_column_result (v want p path : Std.Usize) :
    (do let bad ← statement.opening_column_bad v want p path
        ok (!bad)) = ok (decide (v.val = want.val) && decide (p.val = path.val)) := by
  by_cases hv : v = want <;> by_cases hp : p = path <;>
    simp_all [statement.opening_column_bad,← opening_eq]

private theorem opening_header_result (t e want n limit : Std.Usize) (empty : Bool) :
    statement.opening_header_bad t e want empty n limit =
      ok (!(decide (t.val = want.val) && decide (e.val = want.val) && !empty && decide (n.val ≤ limit.val))) := by
  by_cases ht : t = want <;> by_cases he : e = want <;> cases empty <;>
    simp_all [statement.opening_header_bad,← opening_eq,UScalar.lt_equiv]

private theorem opening_dimensions_pass (ctx : NativeGoldPcsExecution.Context) (g : NativeBrakedownParameters.Geometry)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description ctx.parameters = some g)
    (target : System.Platform.numBits = 64) :
    openingDimensionsPass g ctx.parameters.queries ctx.opening = ok (NativeGoldPcsOpening.check g ctx.parameters.queries ctx.opening) := by
  have spec := NativeBrakedownParameters.build_spec _ _ _ built
  obtain ⟨cols,blocks,block,rows,_,words,response,height,_⟩ := NativeBrakedownParameters.computed_sizes _ _ _ built
  have respFits : g.responseWords < 2^64 := by
    rw [response,cols,Nat.mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))) spec.allocations.1
  have colFits : g.columnWords < 2^64 := by
    have nonzero := spec.code.2.2.2.1
    rw [words,rows,block]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero nonzero))) spec.allocations.2.2.2.1
  have pathFits : g.height+1 < 2^64 := by
    rw [height,blocks]
    have h := NativeBrakedownParameters.height_minimal _ 64 (NativeGoldBlockCode.description.row.blocks ctx.parameters.code).isLt.le
    omega
  have allCols := single_all_exact ctx.opening.columns.val
    (fun col => do
      let bad ← statement.opening_column_bad (openingLength col.values.val.length) (openingLength g.columnWords)
        (openingLength col.path.val.length) (openingLength (g.height+1))
      ok (!bad))
    (fun col => decide (col.values.val.length = g.columnWords) && decide (col.path.val.length = g.height+1))
    (by
      intro col _
      rw [opening_column_result,opening_length_val target _ col.values.property,opening_length_val target _ colFits,
        opening_length_val target _ col.path.property,opening_length_val target _ pathFits])
  have limitFits := lt_of_le_of_lt (Nat.min_le_left ctx.parameters.queries.val g.blocks) ctx.parameters.queries.isLt
  unfold openingDimensionsPass NativeGoldPcsOpening.check
  rw [opening_header_result,opening_length_val target _ ctx.opening.test.property,
    opening_length_val target _ ctx.opening.evaluation.property,opening_length_val target _ ctx.opening.columns.property,
    opening_length_val target _ respFits,opening_length_val target _ limitFits,bind_tc_ok]
  rw [show (!ctx.opening.columns.val.isEmpty) = decide (ctx.opening.columns.val ≠ []) by cases ctx.opening.columns.val <;> rfl,allCols]
  cases (decide (ctx.opening.test.val.length = g.responseWords) &&
    decide (ctx.opening.evaluation.val.length = g.responseWords) && decide (ctx.opening.columns.val ≠ []) &&
    decide (ctx.opening.columns.val.length ≤ min ctx.parameters.queries.val g.blocks)) <;> rfl

private def bindingMatrixPass (width : Std.Usize) (matrix : NativeGoldPcsWire.Matrix) : Result Bool := do
  let bad ← statement.binding_matrix_bad width (openingLength matrix.width.val) (openingLength matrix.values.val.length)
  ok (!bad)

private theorem binding_matrix_pass (width : Std.Usize) (matrix : NativeGoldPcsWire.Matrix)
    (target : System.Platform.numBits = 64) :
    bindingMatrixPass width matrix = ok (NativeGoldMatrix.validate matrix.model width.val) := by
  have stored := opening_length_val target _ matrix.width.isLt
  have count := opening_length_val target _ matrix.values.property
  have maxVal : Usize.max + 1 = 2^64 := by rw [Usize.max_succ_eq_pow,target]
  have mul := Usize.checked_mul_bv_spec width width
  have valid := NativeGoldMatrix.validate_iff matrix.model width.val
  change _ ↔ width.val ≠ 0 ∧ matrix.width.val = width.val ∧
    width.val * width.val < 2^64 ∧ matrix.values.val.length = width.val * width.val at valid
  unfold bindingMatrixPass statement.binding_matrix_bad
  by_cases zero : width = 0#usize
  · subst width
    have rejected : NativeGoldMatrix.validate matrix.model (0#usize).val = false :=
      Bool.eq_false_iff.mpr (fun pass => (valid.mp pass).1 rfl)
    rw [rejected]
    rfl
  · have nonzero : width.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    simp only [zero,ite_false,bne_iff_ne]
    split
    next mismatch =>
      have rejected : NativeGoldMatrix.validate matrix.model width.val = false := Bool.eq_false_iff.mpr
        (fun pass => mismatch (UScalar.eq_of_val_eq (stored.trans (valid.mp pass).2.1)))
      simp [rejected]
    next same =>
      have sameWidth : matrix.width.val = width.val :=
        stored.symm.trans (UScalar.val_eq_of_eq (not_ne_iff.mp same))
      cases h : Usize.checked_mul width width with
      | none =>
        rw [h] at mul
        have rejected : NativeGoldMatrix.validate matrix.model width.val = false := Bool.eq_false_iff.mpr
          (fun pass => by have := (valid.mp pass).2.2.1; omega)
        simp [lift,rejected]
      | some product =>
        rw [h] at mul
        have fits : width.val*width.val < 2^64 := by omega
        by_cases exactSize : product = openingLength matrix.values.val.length
        · have len := UScalar.val_eq_of_eq exactSize
          rw [mul.2.1,count] at len
          have accepted := valid.mpr ⟨nonzero,sameWidth,fits,len.symm⟩
          simp [lift,exactSize,accepted]
        · have rejected : NativeGoldMatrix.validate matrix.model width.val = false := Bool.eq_false_iff.mpr
            (fun pass => exactSize (UScalar.eq_of_val_eq
              (mul.2.1.trans ((valid.mp pass).2.2.2.symm.trans count.symm))))
          simp [lift,exactSize,rejected]


private def singleBindingCheck (ctx : NativeGoldPcsExecution.Context) : Result Bool := do
  let width := openingLength ctx.parameters.width.val
  let bad ← statement.binding_lengths_bad (openingLength ctx.query.val.length) (openingLength ctx.parameters.numVariables.val)
    (openingLength ctx.claimed.val.length) width
  if bad then ok false else
    ctx.query.val.allM (fun pair => do
      let zero ← bindingMatrixPass width pair.1
      if zero then bindingMatrixPass width pair.2 else ok false)

private theorem single_binding_check (ctx : NativeGoldPcsExecution.Context) (target : System.Platform.numBits = 64) :
    singleBindingCheck ctx = ok (NativeGoldPcsBinding.check ctx.parameters ctx.query ctx.claimed) := by
  let width := openingLength ctx.parameters.width.val
  have w : width.val = ctx.parameters.width.val := opening_length_val target _ ctx.parameters.width.isLt
  have pairs := single_all_exact ctx.query.val
    (fun pair => do let z ← bindingMatrixPass width pair.1; if z then bindingMatrixPass width pair.2 else ok false)
    (fun pair => NativeGoldMatrix.validate pair.1.model ctx.parameters.width.val &&
      NativeGoldMatrix.validate pair.2.model ctx.parameters.width.val)
    (by
      intro pair _
      rw [binding_matrix_pass width pair.1 target,bind_tc_ok,w]
      cases NativeGoldMatrix.validate pair.1.model ctx.parameters.width.val
      · rfl
      · simpa only [Bool.true_and,ite_true,w] using binding_matrix_pass width pair.2 target)
  have sizes (q vars v wid : Std.Usize) : statement.binding_lengths_bad q vars v wid =
      ok (!(decide (q.val = vars.val) && decide (v.val = wid.val))) := by
    by_cases a : q = vars <;> by_cases b : v = wid <;> simp_all [statement.binding_lengths_bad,← opening_eq]
  unfold singleBindingCheck NativeGoldPcsBinding.check
  dsimp only
  rw [sizes,bind_tc_ok,opening_length_val target _ ctx.query.property,opening_length_val target _ ctx.parameters.numVariables.isLt,
    opening_length_val target _ ctx.claimed.property,opening_length_val target _ ctx.parameters.width.isLt]
  change (if _ then ok false else _) = _
  rw [pairs]
  cases (decide (ctx.query.val.length = ctx.parameters.numVariables.val) &&
    decide (ctx.claimed.val.length = ctx.parameters.width.val)) <;> rfl

private def singleBindingProgram (ctx : NativeGoldPcsExecution.Context) : OracleProgram.Program (Option NativeTranscript.Transcript) :=
  match singleBindingCheck ctx with
  | ok true => OracleProgram.bind (singleContextProgram singleCodeDescription.row ctx.parameters)
      (fun digest => match digest with
        | none => .pure none
        | some context => .pure (some (singleBindingFrames ctx.transcript context ctx.root ctx.query ctx.claimed)))
  | _ => .pure none

private theorem single_binding_program_exact (ctx : NativeGoldPcsExecution.Context) (target : System.Platform.numBits = 64) :
    singleBindingProgram ctx = NativeGoldPcsBinding.protocol NativeGoldBlockCode.description.row ctx.parameters
      ctx.transcript ctx.root ctx.query ctx.claimed := by
  unfold singleBindingProgram NativeGoldPcsBinding.protocol
  simp only [single_binding_check ctx target,single_binding_frames_exact,single_code_description_exact,single_context_program_exact]
  cases NativeGoldPcsBinding.check ctx.parameters ctx.query ctx.claimed <;> rfl

private def singleOpeningPrelude (ctx : NativeGoldPcsExecution.Context) : OracleProgram.Program NativeGoldPcsPrelude.Outcome :=
  match NativeBrakedownParameters.build singleCodeDescription ctx.parameters with
  | none => .pure (.rejected .parameters)
  | some g =>
    match openingDimensionsPass g ctx.parameters.queries ctx.opening with
    | ok true =>
      OracleProgram.bind (singleBindingProgram ctx) (fun bound =>
          match bound with
          | none => .pure (.rejected .binding)
          | some boundTranscript => OracleProgram.bind (NativeGoldPcsPrelude.sample g ctx.fieldFuel boundTranscript)
              (fun field => .pure (.sampling g field)))
    | _ => .pure (.rejected .proofShape)

private def singleOpeningPrefix (ctx : NativeGoldPcsExecution.Context) : OracleProgram.Program NativeGoldPcsWorkers.Outcome :=
  let columns := OracleProgram.bind (singleOpeningPrelude ctx)
    (NativeGoldPcsColumns.continuePrelude singleCodeDescription ctx.parameters ctx.query ctx.opening)
  let encoded := OracleProgram.bind columns (fun prior => .pure (NativeGoldPcsEncoding.continueColumns
    ctx.tables ctx.parameters ctx.opening prior))
  OracleProgram.bind encoded (fun prior => .pure (NativeGoldPcsWorkers.advance ctx.parameters.width.val
    ctx.root ctx.opening prior))

private theorem single_opening_prefix_exact (ctx : NativeGoldPcsExecution.Context) (target : System.Platform.numBits = 64) :
    singleOpeningPrefix ctx = ctx.prefix := by
  have prelude : singleOpeningPrelude ctx = NativeGoldPcsPrelude.protocol NativeGoldBlockCode.description
      ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed ctx.opening ctx.fieldFuel := by
    unfold singleOpeningPrelude NativeGoldPcsPrelude.protocol
    rw [single_code_description_exact]
    cases built : NativeBrakedownParameters.build NativeGoldBlockCode.description ctx.parameters with
    | none => rfl
    | some g =>
      simp only [opening_dimensions_pass ctx g built target,single_binding_program_exact ctx target]
      cases NativeGoldPcsOpening.check g ctx.parameters.queries ctx.opening <;> rfl
  simp only [singleOpeningPrefix,prelude,single_code_description_exact]
  rfl

/-- Run the checked prefix, interleave the extracted column computations and
compare the claim only after every worker has accepted. -/
noncomputable def singleOpeningProgram {Memory : Type} (ctx : NativeGoldPcsExecution.Context)
    (c : core.marker.Copy Std.U64) (response value : Slice Std.U64) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (fuel : Nat) (memory : Memory) : OracleProgram.Program (NativeGoldPcsProgram.Outcome Memory) :=
  OracleProgram.bind (singleOpeningPrefix ctx) (fun prior => match prior with
    | .prepared work => OracleProgram.bind (CausalHashWorkerPool.program (choose work) fuel
        (fun i => preparedColumnWorker work (work.jobs.get i)) memory) (fun pool =>
        .pure (.completed work ⟨pool,singlePoolStatus ctx c response value work pool⟩))
    | prior => .pure (.prefix prior))

theorem single_opening_program_exact {Memory : Type} (ctx : NativeGoldPcsExecution.Context)
    (c : core.marker.Copy Std.U64) (response value : Slice Std.U64)
    (payload : ctx.opening.evaluation.val = response.val.map wireWord) (claimed : ctx.claimed.val = value.val.map wireWord)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok ctx.parameters.code)
    (target : System.Platform.numBits = 64) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (fuel : Nat) (memory : Memory) (world : InputIndexedOracle.World) :
    (OracleProgram.run (singleOpeningProgram ctx c response value choose fuel memory) world).run =
      (OracleProgram.run (NativeGoldPcsProgram.program ctx choose fuel memory) world).run := by
  simp only [singleOpeningProgram,single_opening_prefix_exact ctx target,NativeGoldPcsProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind]
  cases prior : (OracleProgram.run ctx.prefix world).run.1 with
  | «prefix» _ => rfl
  | pairingUnavailable => rfl
  | prepared work =>
    have workers := checked_column_workers_exact _ _ _ _ _ _ _ _ world work prior _ _ _ _ constructed target
    simp only [workers]
    have finish (pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest Memory work.jobs.length) :
        singlePoolStatus ctx c response value work pool =
          NativeGoldPcsAcceptance.finish ctx.parameters ctx.query ctx.opening ctx.claimed work pool := by
      unfold singlePoolStatus NativeGoldPcsAcceptance.finish
      split
      · rw [prepared_opening_mismatch _ _ _ _ _ _ _ _ world work prior target c response value payload claimed]
        have noError := NativeGoldPcsAcceptanceSoundness.prepared_no_finish_error _ _ _ _ _ _ _ _ world work prior
        cases verdict : NativeGoldPcsClaim.verify ctx.parameters ctx.query ctx.opening.evaluation.val ctx.claimed with
        | ok answer => cases answer; rfl
        | error reason => cases reason with
          | claim => rfl
          | finish => exact (noError verdict).elim
      · rfl
    simp only [finish]

/-- The extracted worker replays from the common verifier history with
the same Boolean result as its completed causal worker. -/
theorem prepared_single_finished_worker_replay {M : Type} (ctx : NativeGoldPcsExecution.Context)
    (choose : NativeGoldPcsProgram.Scheduler M) (fuel : Nat) (memory : M) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (completion : NativeGoldPcsAcceptance.Completion M work.jobs.length)
    (executed : (OracleProgram.run (NativeGoldPcsProgram.program ctx choose fuel memory) world).run.1 =
      .completed work completion)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok ctx.parameters.code)
    (target : System.Platform.numBits = 64)
    (history : List NativeTranscript.Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (OracleProgram.run (NativeGoldPcsProgram.program ctx choose fuel memory) world).run.2.Sublist history)
    (slot : Fin work.jobs.length) (verdict : Bool)
    (finished : completion.pool.workers slot = pure verdict) :
    simulateQ (JointHashCache.project history).cache.toPartialImpl
      (preparedColumnWorker work (work.jobs.get slot)) = some verdict := by
  have origin := NativeGoldPcsProgram.completed_origin ctx choose fuel memory world work completion executed
  let cache := (JointHashCache.project history).cache
  have known : CausalHashWorkerPool.Known cache
      (OracleProgram.run (CausalHashWorkerPool.program (choose work) fuel (NativeGoldPcsProgram.workers work)
        memory) world).run.2 := by
    intro input digest member
    apply NativeHashOracleBridge.cache_known world _ truthful input digest
    apply observed.subset
    rw [origin.log]
    exact List.mem_append_right _ member
  have replay := CausalHashWorkerPool.program_replays (choose work) fuel
    (NativeGoldPcsProgram.workers work) memory world cache known slot
  rw [← origin.pool, finished, simulateQ_pure] at replay
  have workers := checked_column_workers_exact _ _ _ _ _ _ _ _ world work origin.prepared
    constructorTables message block blowup constructed target
  exact (congrArg (fun worker => simulateQ cache.toPartialImpl (worker slot)) workers).trans replay

/-- A callback that returns the extracted worker's result in the shared
world agrees with the completed causal worker using the modeled log. -/
theorem single_callback_from_world {M E : Type} (ctx : NativeGoldPcsExecution.Context)
    (choose : NativeGoldPcsProgram.Scheduler M) (fuel : Nat) (memory : M) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (completion : NativeGoldPcsAcceptance.Completion M work.jobs.length)
    (executed : (OracleProgram.run (NativeGoldPcsProgram.program ctx choose fuel memory) world).run.1 =
      .completed work completion)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok ctx.parameters.code)
    (target : System.Platform.numBits = 64)
    (history : List NativeTranscript.Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (OracleProgram.run (NativeGoldPcsProgram.program ctx choose fuel memory) world).run.2.Sublist history)
    (slot : Fin work.jobs.length) (verdict : Bool) (flow : statement.rayon_control.Flow E)
    (finished : completion.pool.workers slot = pure verdict)
    (callback : flow = .Continue () ↔ (simulateQ (NativeHashOracleBridge.implementation world)
      (preparedColumnWorker work (work.jobs.get slot))).run.1 = true) :
    flow = .Continue () ↔ verdict = true := by
  have modeled := prepared_single_finished_worker_replay ctx choose fuel memory world work completion executed
    constructorTables message block blowup constructed target history truthful observed slot verdict finished
  rw [callback, NativeHashOracleBridge.value_of_replay _ world _
    (JointHashCache.project_valid world history truthful).2 verdict modeled]

/-- A completed Rayon callback whose verdict is the extracted column
check's replay has the verdict required by the single-opening reduction. -/
theorem single_callback_flow_exact {M E : Type} (ctx : NativeGoldPcsExecution.Context)
    (choose : NativeGoldPcsProgram.Scheduler M) (fuel : Nat) (memory : M) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (completion : NativeGoldPcsAcceptance.Completion M work.jobs.length)
    (executed : (OracleProgram.run (NativeGoldPcsProgram.program ctx choose fuel memory) world).run.1 =
      .completed work completion)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok ctx.parameters.code)
    (target : System.Platform.numBits = 64)
    (history : List NativeTranscript.Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (OracleProgram.run (NativeGoldPcsProgram.program ctx choose fuel memory) world).run.2.Sublist history)
    (slot : Fin work.jobs.length) (verdict : Bool) (flow : statement.rayon_control.Flow E)
    (finished : completion.pool.workers slot = pure verdict)
    (callback : flow = .Continue () ↔
      simulateQ (JointHashCache.project history).cache.toPartialImpl
        (preparedColumnWorker work (work.jobs.get slot)) = some true) :
    flow = .Continue () ↔ completion.pool.workers slot = pure true := by
  have replay := prepared_single_finished_worker_replay ctx choose fuel memory world work completion executed
    constructorTables message block blowup constructed target history truthful observed slot verdict finished
  rw [callback, replay, Option.some.injEq, finished]
  constructor
  · exact congrArg (fun value : Bool => pure value)
  · intro equal
    have simulated := congrArg (simulateQ (JointHashCache.project history).cache.toPartialImpl) equal
    simp only [simulateQ_pure] at simulated
    exact Option.some.inj simulated

open OracleSpec OracleComp in
/-- Rayon success gates the extracted single-opening comparison in the
same way as the modeled column-worker result. -/
theorem rayon_single_opening_verdict {M E : Type}
    (ctx : NativeGoldPcsExecution.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work)
    (pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest M work.jobs.length)
    (drive : RayonDrive (Fin work.jobs.length) E)
    (flag : Bool) (run : RayonRun (List.finRange work.jobs.length) flag drive)
    (finished : drive.finished flag)
    (refines : ∀ slot flow, (slot,flow) ∈ drive.completed →
      (flow = .Continue () ↔ pool.workers slot = pure true))
    (target : System.Platform.numBits = 64) (c : core.marker.Copy Std.U64)
    (response value : Slice Std.U64)
    (payload : ctx.opening.evaluation.val = response.val.map wireWord)
    (claimed : ctx.claimed.val = value.val.map wireWord) :
    (drive.reduction.run >>= fun
      | .Continue _ => do
          let mismatch ← preparedOpeningMismatch ctx.parameters ctx.query c response value
          ok (!mismatch)
      | .Break _ => ok false) = ok true ↔
      NativeGoldPcsAcceptance.finish ctx.parameters ctx.query ctx.opening ctx.claimed work pool =
        .accepted work.transcript := by
  have gate := rayon_batch_reduction_verdict drive pool.workers flag run finished refines
  rw [NativeGoldPcsAcceptance.accepted_iff]
  simp only [eq_self, and_true]
  by_cases success : drive.reduction.run = ok (.Continue ())
  · have ready := gate.mp success
    rw [success, bind_tc_ok, prepared_opening_mismatch _ _ _ _ _ _ _ _ world work prepared
      target c response value payload claimed]
    simp [ready]
  · have unavailable : HashWorkerPool.allAccepted pool.workers ≠ true :=
      fun ready => success (gate.mpr ready)
    have rejects : ¬ (HashWorkerPool.allAccepted pool.workers = true ∧
        NativeGoldPcsClaim.verify ctx.parameters ctx.query ctx.opening.evaluation.val ctx.claimed = .ok ()) :=
      fun accepted => unavailable accepted.1
    rw [iff_false_intro rejects]
    cases result : drive.reduction.run with
    | fail error => simp
    | div => simp
    | ok flow =>
      cases flow with
      | Continue value =>
        cases value
        exact False.elim (success result)
      | Break error => simp

open OracleSpec OracleComp in
/-- An observed single-opening worker order determines both the trace and,
with callback agreement, the verdict of the extracted Rayon reduction. -/
theorem recorded_single_rayon_verdict {E : Type}
    (ctx : NativeGoldPcsExecution.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work)
    {final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length}
    {slots : List (Fin work.jobs.length)} {log : List NativeTranscript.Observation}
    (trace : RecordedBatchHashTrace world (NativeGoldPcsProgram.workers work) slots log final)
    (drive : RayonDrive (Fin work.jobs.length) E)
    (flag : Bool) (run : RayonRun (List.finRange work.jobs.length) flag drive)
    (finished : drive.finished flag)
    (refines : ∀ slot flow, (slot,flow) ∈ drive.completed →
      (flow = .Continue () ↔ final slot = pure true))
    (target : System.Platform.numBits = 64) (c : core.marker.Copy Std.U64)
    (response value : Slice Std.U64)
    (payload : ctx.opening.evaluation.val = response.val.map wireWord)
    (claimed : ctx.claimed.val = value.val.map wireWord) :
    let result := (OracleProgram.run
      (NativeGoldPcsProgram.program ctx recordedSingleScheduler slots.length slots) world).run
    (drive.reduction.run >>= fun
      | .Continue _ => do
          let mismatch ← preparedOpeningMismatch ctx.parameters ctx.query c response value
          ok (!mismatch)
      | .Break _ => ok false) = ok true ↔
      (match result.1 with
       | .completed _ completion => completion.status = .accepted work.transcript
       | .prefix _ => False) := by
  dsimp only
  rw [recorded_single_program_exact ctx world work prepared trace]
  exact rayon_single_opening_verdict ctx world work prepared ⟨final,[]⟩ drive flag run finished refines
    target c response value payload claimed

open OracleSpec OracleComp in
/-- A checked Rayon drive with one hash per completed callback transfers
both its verdict and its ordered hash observations to the opening model. -/
theorem recorded_single_rayon_one_hash {E : Type}
    (ctx : NativeGoldPcsExecution.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work)
    (drive : RayonDrive (Fin work.jobs.length) E)
    (flag : Bool) (run : RayonRun (List.finRange work.jobs.length) flag drive)
    (finished : drive.finished flag)
    (slots : List (Fin work.jobs.length)) (order : drive.CallbackOrder slots)
    (value : Fin work.jobs.length → Bool) (input digest : Fin work.jobs.length → InputIndexedOracle.Input)
    (observed : ∀ slot ∈ slots, (OracleProgram.run
      (NativeHashOracleBridge.compile (NativeGoldPcsProgram.workers work slot)) world).run =
        (value slot, [.hash (input slot) (digest slot)]))
    (refines : ∀ slot flow, (slot, flow) ∈ drive.completed → (flow = .Continue () ↔ value slot = true))
    (target : System.Platform.numBits = 64) (c : core.marker.Copy Std.U64)
    (response claimedValue : Slice Std.U64)
    (payload : ctx.opening.evaluation.val = response.val.map wireWord)
    (claimed : ctx.claimed.val = claimedValue.val.map wireWord) :
    let execution := (OracleProgram.run
      (NativeGoldPcsProgram.program ctx recordedSingleScheduler slots.length slots) world).run
    ((drive.reduction.run >>= fun
      | .Continue _ => do
          let mismatch ← preparedOpeningMismatch ctx.parameters ctx.query c response claimedValue
          ok (!mismatch)
      | .Break _ => ok false) = ok true ↔
      (match execution.1 with
       | .completed _ completion => completion.status = .accepted work.transcript
       | .prefix _ => False)) ∧
    execution.2 = (OracleProgram.run ctx.prefix world).run.2 ++
      slots.map (fun slot => .hash (input slot) (digest slot)) := by
  classical
  dsimp only
  have perm := rayon_callback_order_completed order
  have distinct := perm.nodup_iff.mpr
    ((List.nodup_finRange work.jobs.length).sublist (rayon_run_completed_sublist drive run))
  have trace := recorded_single_hash_trace world (NativeGoldPcsProgram.workers work) slots
    distinct value input digest observed
  refine ⟨?_, ?_⟩
  · apply recorded_single_rayon_verdict ctx world work prepared trace drive flag run finished
      _ target c response claimedValue payload claimed
    intro slot flow member
    have inSlots := perm.mem_iff.mpr (List.mem_map.mpr ⟨(slot, flow), member, rfl⟩)
    rw [ite_eq_left inSlots, refines slot flow member]
    constructor
    · intro accepted
      rw [accepted]
    · intro accepted
      cases flag : value slot
      · rw [flag] at accepted
        cases accepted
      · rfl
  · rw [recorded_single_program_exact ctx world work prepared trace]

open OracleSpec OracleComp in
/-- A checked Rayon drive transfers its verdict and interleaved worker hashes
when the observed local prefixes agree with the workers and every completed
callback has exhausted its local trace. -/
theorem recorded_single_rayon_interleaved_hashes {E : Type}
    (ctx : NativeGoldPcsExecution.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work)
    (drive : RayonDrive (Fin work.jobs.length) E)
    (flag : Bool) (run : RayonRun (List.finRange work.jobs.length) flag drive)
    (finished : drive.finished flag)
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (value : Fin work.jobs.length → Bool) (remaining : Fin work.jobs.length → List NativeTranscript.Observation)
    (observed : ∀ slot, (OracleProgram.run
      (NativeHashOracleBridge.compile (NativeGoldPcsProgram.workers work slot)) world).run =
        (value slot, (events.filterMap (fun event => if event.1 = slot then some event.2 else none)) ++ remaining slot))
    (refines : ∀ slot flow, (slot, flow) ∈ drive.completed →
      remaining slot = [] ∧ (flow = .Continue () ↔ value slot = true))
    (target : System.Platform.numBits = 64) (c : core.marker.Copy Std.U64)
    (response claimedValue : Slice Std.U64)
    (payload : ctx.opening.evaluation.val = response.val.map wireWord)
    (claimed : ctx.claimed.val = claimedValue.val.map wireWord) :
    let execution := (OracleProgram.run
      (NativeGoldPcsProgram.program ctx recordedSingleScheduler events.length (events.map Prod.fst)) world).run
    ((drive.reduction.run >>= fun
      | .Continue _ => do
          let mismatch ← preparedOpeningMismatch ctx.parameters ctx.query c response claimedValue
          ok (!mismatch)
      | .Break _ => ok false) = ok true ↔
      (match execution.1 with
       | .completed _ completion => completion.status = .accepted work.transcript
       | .prefix _ => False)) ∧
    execution.2 = (OracleProgram.run ctx.prefix world).run.2 ++
      events.map Prod.snd := by
  dsimp only
  obtain ⟨final, trace, residual⟩ := recorded_interleaved_hash_prefixes world
    (NativeGoldPcsProgram.workers work) events value remaining observed
  have callbacks : ∀ slot flow, (slot, flow) ∈ drive.completed →
      (flow = .Continue () ↔ final slot = pure true) := by
    intro slot flow member
    obtain ⟨exhausted, agrees⟩ := refines slot flow member
    have localResult := residual slot
    rw [exhausted] at localResult
    rw [recorded_worker_finished (final slot) world (value slot) localResult, agrees]
    cases determined : value slot
    · constructor
      · intro impossible
        cases impossible
      · intro impossible
        cases impossible
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  have transferred := recorded_single_rayon_verdict ctx world work prepared trace drive flag run finished
    callbacks target c response claimedValue payload claimed
  have execution := recorded_single_program_exact ctx world work prepared trace
  simp only [List.length_map] at transferred execution
  exact ⟨transferred, congrArg (fun result :
    NativeGoldPcsProgram.Outcome (List (Fin work.jobs.length)) × List NativeTranscript.Observation =>
      result.2) execution⟩

open OracleSpec OracleComp in
/-- Checked Rayon bridge events determine the opening verdict and the hash
observations when the worker trace and callback checks agree. -/
theorem checked_single_rayon_interleaved_hashes {E : Type}
    (ctx : NativeGoldPcsExecution.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work)
    (drive : RayonDrive (Fin work.jobs.length) E)
    (flag : Bool) (minimum maximum len threads : Std.Usize)
    (bridge : List (List Bool × RayonBridgeEvent (Fin work.jobs.length) E))
    (checked : replayRayonBridgeEvents (List.finRange work.jobs.length) minimum maximum len threads
      bridge = some (flag, drive))
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (value : Fin work.jobs.length → Bool) (remaining : Fin work.jobs.length → List NativeTranscript.Observation)
    (observed : ∀ slot, (OracleProgram.run
      (NativeHashOracleBridge.compile (NativeGoldPcsProgram.workers work slot)) world).run =
        (value slot, (events.filterMap (fun event => if event.1 = slot then some event.2 else none)) ++ remaining slot))
    (refines : ∀ slot flow, (slot, flow) ∈ drive.completed →
      remaining slot = [] ∧ (flow = .Continue () ↔ value slot = true))
    (target : System.Platform.numBits = 64) (c : core.marker.Copy Std.U64)
    (response claimedValue : Slice Std.U64)
    (payload : ctx.opening.evaluation.val = response.val.map wireWord)
    (claimed : ctx.claimed.val = claimedValue.val.map wireWord) :
    let execution := (OracleProgram.run
      (NativeGoldPcsProgram.program ctx recordedSingleScheduler events.length (events.map Prod.fst)) world).run
    ((drive.reduction.returned >>= fun
      | .Ok _ => do
          let mismatch ← preparedOpeningMismatch ctx.parameters ctx.query c response claimedValue
          ok (!mismatch)
      | .Err _ => ok false) = ok true ↔
      (match execution.1 with
       | .completed _ completion => completion.status = .accepted work.transcript
       | .prefix _ => False)) ∧
    execution.2 = (OracleProgram.run ctx.prefix world).run.2 ++
      events.map Prod.snd := by
  obtain ⟨run, finished⟩ := replayRayonBridgeEvents_sound (List.finRange work.jobs.length)
    minimum maximum len threads bridge flag drive checked
  dsimp only
  rw [rayon_reduction_returned_gate]
  exact recorded_single_rayon_interleaved_hashes ctx world work prepared drive flag run finished
    events value remaining observed refines target c response claimedValue payload claimed

open OracleSpec OracleComp in
/-- The checked joined Rust result gates the next relation opening and
preserves the current opening’s observations under transcript-keyed replay. -/
theorem checked_relation_opening_advances {E : Type}
    (ctx : NativeGoldPcsExecution.Context) (world : InputIndexedOracle.World)
    (call : NativeGoldRelationOpenings.Call) (tables : NativeGoldBlockCode.Tables)
    (fieldFuel workerFuel : Nat) (before : NativeGoldRelationOpenings.Progress RecordedOpeningSchedules)
    (context : ctx = call.context tables fieldFuel before.parent)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work)
    (drive : RayonDrive (Fin work.jobs.length) E)
    (flag : Bool) (minimum maximum len threads : Std.Usize)
    (bridge : List (List Bool × RayonBridgeEvent (Fin work.jobs.length) E))
    (checked : replayRayonBridgeEvents (List.finRange work.jobs.length) minimum maximum len threads
      bridge = some (flag, drive))
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (value : Fin work.jobs.length → Bool) (remaining : Fin work.jobs.length → List NativeTranscript.Observation)
    (observed : ∀ slot, (OracleProgram.run
      (NativeHashOracleBridge.compile (NativeGoldPcsProgram.workers work slot)) world).run =
        (value slot, (events.filterMap (fun event => if event.1 = slot then some event.2 else none)) ++ remaining slot))
    (refines : ∀ slot flow, (slot, flow) ∈ drive.completed →
      remaining slot = [] ∧ (flow = .Continue () ↔ value slot = true))
    (enough : events.length ≤ workerFuel)
    (pending : before.memory (recordedOpeningScheduleKey work) = events.map (fun event => event.1.val))
    (target : System.Platform.numBits = 64) (c : core.marker.Copy Std.U64)
    (response claimedValue : Slice Std.U64)
    (payload : ctx.opening.evaluation.val = response.val.map wireWord)
    (claimed : ctx.claimed.val = claimedValue.val.map wireWord) :
    let execution := (OracleProgram.run
      (NativeGoldPcsProgram.program ctx recordedOpeningScheduler workerFuel before.memory) world).run
    ((drive.reduction.returned >>= fun
      | .Ok _ => do
          let mismatch ← preparedOpeningMismatch ctx.parameters ctx.query c response claimedValue
          ok (!mismatch)
      | .Err _ => ok false) = ok true ↔
      (NativeGoldRelationOpenings.advance before call execution.1).isSome = true) ∧
    execution.2 = (OracleProgram.run ctx.prefix world).run.2 ++
      events.map Prod.snd := by
  subst ctx
  dsimp only
  let ctx := call.context tables fieldFuel before.parent
  obtain ⟨final, trace, _⟩ := recorded_interleaved_hash_prefixes world
    (NativeGoldPcsProgram.workers work) events value remaining observed
  have size : (events.map Prod.fst).length ≤ workerFuel := by simpa only [List.length_map] using enough
  have memory : before.memory (recordedOpeningScheduleKey work) = (events.map Prod.fst).map Fin.val := by
    simpa only [List.map_map, Function.comp_def] using pending
  have advances := recorded_relation_opening_advances call tables fieldFuel workerFuel world
    before work trace size memory prepared
  have verdict := checked_single_rayon_interleaved_hashes ctx world work prepared drive flag minimum maximum len threads
    bridge checked events value remaining observed refines target c response claimedValue payload claimed
  have replay := recorded_opening_program_exact ctx world work prepared trace
    (workerFuel - (events.map Prod.fst).length) before.memory memory
  rw [Nat.sub_add_cancel size] at replay
  simp only [List.length_map] at advances
  refine ⟨verdict.1.trans advances.symm, ?_⟩
  exact congrArg (fun result :
    NativeGoldPcsProgram.Outcome RecordedOpeningSchedules × List NativeTranscript.Observation => result.2) replay

open OracleSpec OracleComp in
/-- Prepared Rust callbacks supply both the local hash traces and the
column verdicts needed for the checked opening reduction. -/
theorem prepared_single_rayon_interleaved_hashes {E : Type}
    (ctx : NativeGoldPcsExecution.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work)
    (drive : RayonDrive (Fin work.jobs.length) E)
    (flag : Bool) (minimum maximum len threads : Std.Usize)
    (bridge : List (List Bool × RayonBridgeEvent (Fin work.jobs.length) E))
    (checked : replayRayonBridgeEvents (List.finRange work.jobs.length) minimum maximum len threads
      bridge = some (flag, drive))
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (value : Fin work.jobs.length → Bool) (remaining : Fin work.jobs.length → List NativeTranscript.Observation)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok ctx.parameters.code)
    (observed : ∀ slot, (simulateQ (NativeHashOracleBridge.implementation world)
      (preparedColumnWorker work (work.jobs.get slot))).run =
        (value slot, (events.filterMap (fun event => if event.1 = slot then some event.2 else none)) ++ remaining slot))
    (authError coordinateError : E)
    (callbacks : ∀ slot flow, (slot, flow) ∈ drive.completed →
      remaining slot = [] ∧ ∃ result,
        preparedWorkerResult work (work.jobs.get slot) world authError coordinateError = ok result ∧
        statement.rayon_control.result_branch result = ok flow)
    (target : System.Platform.numBits = 64) (c : core.marker.Copy Std.U64)
    (response claimedValue : Slice Std.U64)
    (payload : ctx.opening.evaluation.val = response.val.map wireWord)
    (claimed : ctx.claimed.val = claimedValue.val.map wireWord) :
    let execution := (OracleProgram.run
      (NativeGoldPcsProgram.program ctx recordedSingleScheduler events.length (events.map Prod.fst)) world).run
    ((drive.reduction.returned >>= fun
      | .Ok _ => do
          let mismatch ← preparedOpeningMismatch ctx.parameters ctx.query c response claimedValue
          ok (!mismatch)
      | .Err _ => ok false) = ok true ↔
      (match execution.1 with
       | .completed _ completion => completion.status = .accepted work.transcript
       | .prefix _ => False)) ∧
    execution.2 = (OracleProgram.run ctx.prefix world).run.2 ++
      events.map Prod.snd := by
  have workers := checked_column_workers_exact _ _ _ _ _ _ _ _ world work prepared
    constructorTables message block blowup constructed target
  apply checked_single_rayon_interleaved_hashes ctx world work prepared drive flag minimum maximum len threads
    bridge checked events value remaining _ _ target c response claimedValue payload claimed
  · intro slot
    rw [← congrFun workers slot, NativeHashOracleBridge.run_compile]
    exact observed slot
  · intro slot flow member
    obtain ⟨exhausted, result, returned, branched⟩ := callbacks slot flow member
    refine ⟨exhausted, ?_⟩
    have success := prepared_worker_result_success work (work.jobs.get slot) world authError coordinateError
    rw [returned, Result.ok.injEq, observed slot] at success
    exact (rayon_callback_result_success result flow branched).trans success

/-- A completed single opening and a Rayon drive over its exact job
slots have the same accepting verdict when the callback replays agree. -/
theorem rayon_single_opening_completed_verdict {M E : Type}
    (ctx : NativeGoldPcsExecution.Context) (choose : NativeGoldPcsProgram.Scheduler M)
    (fuel : Nat) (memory : M) (world : InputIndexedOracle.World) (work : NativeGoldPcsWorkers.Prepared)
    (completion : NativeGoldPcsAcceptance.Completion M work.jobs.length)
    (executed : (OracleProgram.run (NativeGoldPcsProgram.program ctx choose fuel memory) world).run.1 =
      .completed work completion)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok ctx.parameters.code)
    (target : System.Platform.numBits = 64)
    (history : List NativeTranscript.Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (OracleProgram.run (NativeGoldPcsProgram.program ctx choose fuel memory) world).run.2.Sublist history)
    (drive : RayonDrive (Fin work.jobs.length) E)
    (flag : Bool) (run : RayonRun (List.finRange work.jobs.length) flag drive)
    (finished : drive.finished flag)
    (callbacks : ∀ slot flow, (slot, flow) ∈ drive.completed →
      (∃ verdict, completion.pool.workers slot = pure verdict) ∧
      (flow = .Continue () ↔ simulateQ (JointHashCache.project history).cache.toPartialImpl
        (preparedColumnWorker work (work.jobs.get slot)) = some true))
    (c : core.marker.Copy Std.U64) (response value : Slice Std.U64)
    (payload : ctx.opening.evaluation.val = response.val.map wireWord)
    (claimed : ctx.claimed.val = value.val.map wireWord) :
    (drive.reduction.run >>= fun
      | .Continue _ => do
          let mismatch ← preparedOpeningMismatch ctx.parameters ctx.query c response value
          ok (!mismatch)
      | .Break _ => ok false) = ok true ↔ completion.status = .accepted work.transcript := by
  have origin := NativeGoldPcsProgram.completed_origin ctx choose fuel memory world work completion executed
  rw [origin.status]
  apply rayon_single_opening_verdict ctx world work origin.prepared completion.pool drive flag run finished
    _ target c response value payload claimed
  intro slot flow member
  obtain ⟨⟨verdict, ended⟩, callback⟩ := callbacks slot flow member
  exact single_callback_flow_exact ctx choose fuel memory world work completion executed
    constructorTables message block blowup constructed target history truthful observed slot verdict flow ended callback

/-- The PCS replay built from extracted operations accepts exactly when
preparation, the column workers and the final value comparison succeed. -/
theorem single_opening_replay_acceptance {M : Type} (ctx : NativeGoldPcsExecution.Context)
    (c : core.marker.Copy Std.U64) (response value : Slice Std.U64)
    (payload : ctx.opening.evaluation.val = response.val.map wireWord)
    (claimed : ctx.claimed.val = value.val.map wireWord)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok ctx.parameters.code)
    (target : System.Platform.numBits = 64) (choose : NativeGoldPcsProgram.Scheduler M)
    (fuel : Nat) (memory : M) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared) (next : NativeTranscript.Transcript) :
    (∃ completion,
      (OracleProgram.run (singleOpeningProgram ctx c response value choose fuel memory) world).run.1 =
        .completed work completion ∧ completion.status = .accepted next) ↔
    (OracleProgram.run ctx.prefix world).run.1 = .prepared work ∧
      HashWorkerPool.allAccepted
        (OracleProgram.run (CausalHashWorkerPool.program (choose work) fuel
          (NativeGoldPcsProgram.workers work) memory) world).run.1.workers = true ∧
      NativeGoldPcsClaim.verify ctx.parameters ctx.query ctx.opening.evaluation.val ctx.claimed = .ok () ∧
      next = work.transcript := by
  rw [single_opening_program_exact ctx c response value payload claimed constructorTables message block
    blowup constructed target choose fuel memory world]
  exact NativeGoldPcsProgram.accepted_iff ctx choose fuel memory world work next

/-- For a prepared final opening, both acceptance and rejection use the
result of the extracted PCS call and preserve its complete observation log. -/
theorem key_switch_final_opening_execution_exact {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchExtraction.Context) (work : NativeGoldKeySwitchExtraction.Work)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (c : core.marker.Copy Std.U64)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup =
      .ok work.terminal.source.parameters.code) :
    let before : NativeGoldRelationOpenings.Progress M := ⟨work.machine.inner.state.transcript,memory,[]⟩
    let call : NativeGoldRelationOpenings.Call := ⟨0, work.terminal.source, work.terminal.query,
      ctx.input.proof.extraction.value, ctx.input.proof.extraction.opening⟩
    let opening := call.context ctx.tables ctx.fieldFuel before.parent
    let replay := (OracleProgram.run (singleOpeningProgram opening c
      (batchNativeRow target opening.opening.evaluation) (batchNativeRow target opening.claimed)
      single ctx.workerFuel memory) world).run
    (OracleProgram.run (NativeGoldKeySwitchExtraction.openings ctx work single memory) world).run =
      ((match NativeGoldRelationOpenings.advance before call replay.1 with
        | none => .stopped before call replay.1
        | some after => .done after), replay.2) := by
  intro before call opening replay
  have read := single_opening_program_exact opening c
    (batchNativeRow target opening.opening.evaluation) (batchNativeRow target opening.claimed)
    (batchNativeWords _).symm (batchNativeWords _).symm constructorTables message block blowup constructed
    target single ctx.workerFuel memory world
  dsimp only [replay]
  rw [read]
  change (OracleProgram.run (OracleProgram.bind
    (NativeGoldPcsProgram.program opening single ctx.workerFuel memory) (fun outcome =>
      match NativeGoldRelationOpenings.advance before call outcome with
      | none => .pure (NativeGoldRelationOpenings.Result.stopped before call outcome)
      | some after => .pure (NativeGoldRelationOpenings.Result.done after))) world).run = _
  rw [OracleProgram.run_bind, ObservationReplay.run_bind]
  cases advanced : NativeGoldRelationOpenings.advance before call
    (OracleProgram.run (NativeGoldPcsProgram.program opening single ctx.workerFuel memory) world).run.1 <;>
    simp only [OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

private theorem key_switch_terminal_runs_opening {M : Type}
    (ctx : NativeGoldKeySwitchExtraction.Context) (work : NativeGoldKeySwitchExtraction.Work)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (finished : work.machine.inner.control = .finished [work.claim])
    (prepared : calibratedKeySwitchPrepare ctx work.tables work.claim = some work.terminal) :
    (OracleProgram.run (calibratedKeySwitchAfterZero ctx work.tables work.machine single memory) world).run =
      (.verification work (OracleProgram.run (NativeGoldKeySwitchExtraction.openings ctx work single memory) world).run.1,
        (OracleProgram.run (NativeGoldKeySwitchExtraction.openings ctx work single memory) world).run.2) := by
  cases work
  dsimp only at finished prepared ⊢
  unfold calibratedKeySwitchAfterZero calibratedKeySwitchAfterZeroWith
  rw [finished]
  simp only [prepared, OracleProgram.run_bind, ObservationReplay.run_bind, OracleProgram.run,
    CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- With a prepared terminal, the key-switch continuation returns the
extracted PCS verdict and preserves its log for both outcomes. -/
theorem key_switch_terminal_execution_exact {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchExtraction.Context) (work : NativeGoldKeySwitchExtraction.Work)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (c : core.marker.Copy Std.U64)
    (finished : work.machine.inner.control = .finished [work.claim])
    (prepared : calibratedKeySwitchPrepare ctx work.tables work.claim = some work.terminal)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup =
      .ok work.terminal.source.parameters.code) :
    let before : NativeGoldRelationOpenings.Progress M := ⟨work.machine.inner.state.transcript,memory,[]⟩
    let call : NativeGoldRelationOpenings.Call := ⟨0, work.terminal.source, work.terminal.query,
      ctx.input.proof.extraction.value, ctx.input.proof.extraction.opening⟩
    let opening := call.context ctx.tables ctx.fieldFuel before.parent
    let replay := (OracleProgram.run (singleOpeningProgram opening c
      (batchNativeRow target opening.opening.evaluation) (batchNativeRow target opening.claimed)
      single ctx.workerFuel memory) world).run
    (OracleProgram.run (calibratedKeySwitchAfterZero ctx work.tables work.machine single memory) world).run =
      (.verification work (match NativeGoldRelationOpenings.advance before call replay.1 with
        | none => .stopped before call replay.1
        | some after => .done after), replay.2) := by
  have opening := key_switch_final_opening_execution_exact target ctx work single memory world c
    constructorTables message block blowup constructed
  rw [key_switch_terminal_runs_opening ctx work single memory world finished prepared, opening]

/-- The prepared key-switch terminal completes exactly when the replay
accepts its final opening. -/
theorem key_switch_terminal_accepted_iff {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchExtraction.Context) (work : NativeGoldKeySwitchExtraction.Work)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (c : core.marker.Copy Std.U64)
    (finished : work.machine.inner.control = .finished [work.claim])
    (prepared : calibratedKeySwitchPrepare ctx work.tables work.claim = some work.terminal)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup =
      .ok work.terminal.source.parameters.code) :
    let before : NativeGoldRelationOpenings.Progress M := ⟨work.machine.inner.state.transcript,memory,[]⟩
    let call : NativeGoldRelationOpenings.Call := ⟨0, work.terminal.source, work.terminal.query,
      ctx.input.proof.extraction.value, ctx.input.proof.extraction.opening⟩
    let opening := call.context ctx.tables ctx.fieldFuel before.parent
    let replay := (OracleProgram.run (singleOpeningProgram opening c
      (batchNativeRow target opening.opening.evaluation) (batchNativeRow target opening.claimed)
      single ctx.workerFuel memory) world).run.1
    (∃ progress, (OracleProgram.run
      (calibratedKeySwitchAfterZero ctx work.tables work.machine single memory) world).run.1 =
        .verification work (.done progress)) ↔
    ∃ work completion next, replay = .completed work completion ∧ completion.status = .accepted next := by
  intro before call opening replay
  rw [key_switch_terminal_execution_exact target ctx work single memory world c
    finished prepared constructorTables message block blowup constructed]
  change (∃ progress, NativeGoldKeySwitchExtraction.Outcome.verification work
    (match NativeGoldRelationOpenings.advance before call replay with
      | none => .stopped before call replay
      | some after => .done after) = .verification work (.done progress)) ↔ _
  constructor
  · rintro ⟨progress, reached⟩
    cases advanced : NativeGoldRelationOpenings.advance before call replay with
    | none => simp [advanced] at reached
    | some after =>
      obtain ⟨job, completion, next, replayed, accepted, _⟩ :=
        NativeGoldRelationOpenings.advance_spec before call replay after advanced
      exact ⟨job, completion, next, replayed, accepted⟩
  · rintro ⟨job, completion, next, replayed, accepted⟩
    rw [replayed]
    simp [NativeGoldRelationOpenings.advance, accepted]

/-- The terminal succeeds exactly when the final opening is prepared,
every scheduled column check succeeds, and the value claim checks. -/
theorem key_switch_terminal_checks_iff {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchExtraction.Context) (work : NativeGoldKeySwitchExtraction.Work)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (c : core.marker.Copy Std.U64)
    (finished : work.machine.inner.control = .finished [work.claim])
    (prepared : calibratedKeySwitchPrepare ctx work.tables work.claim = some work.terminal)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup =
      .ok work.terminal.source.parameters.code) :
    let call : NativeGoldRelationOpenings.Call := ⟨0, work.terminal.source, work.terminal.query,
      ctx.input.proof.extraction.value, ctx.input.proof.extraction.opening⟩
    let opening := call.context ctx.tables ctx.fieldFuel work.machine.inner.state.transcript
    (∃ progress, (OracleProgram.run
      (calibratedKeySwitchAfterZero ctx work.tables work.machine single memory) world).run.1 =
        .verification work (.done progress)) ↔
    ∃ job : NativeGoldPcsWorkers.Prepared,
      (OracleProgram.run opening.prefix world).run.1 = .prepared job ∧
      HashWorkerPool.allAccepted
        (OracleProgram.run (CausalHashWorkerPool.program (single job) ctx.workerFuel
          (NativeGoldPcsProgram.workers job) memory) world).run.1.workers = true ∧
      NativeGoldPcsClaim.verify opening.parameters opening.query
        opening.opening.evaluation.val opening.claimed = .ok () := by
  intro call opening
  have terminal := key_switch_terminal_accepted_iff target ctx work single memory world c
    finished prepared constructorTables message block blowup constructed
  dsimp only at terminal
  rw [terminal]
  have openingChecks (job : NativeGoldPcsWorkers.Prepared) (next : NativeTranscript.Transcript) :=
    single_opening_replay_acceptance opening c (batchNativeRow target opening.opening.evaluation)
      (batchNativeRow target opening.claimed) (batchNativeWords _).symm (batchNativeWords _).symm
      constructorTables message block blowup constructed target single ctx.workerFuel memory world job next
  constructor
  · rintro ⟨job, completion, next, executed, accepted⟩
    obtain ⟨ready, columns, claim, _⟩ := (openingChecks job next).mp ⟨completion, executed, accepted⟩
    exact ⟨job, ready, columns, claim⟩
  · rintro ⟨job, ready, columns, claim⟩
    obtain ⟨completion, executed, accepted⟩ :=
      (openingChecks job job.transcript).mpr ⟨ready, columns, claim, rfl⟩
    exact ⟨job, completion, job.transcript, executed, accepted⟩

/-- At a prepared terminal, the extracted final call succeeds exactly
when the key-switch continuation finishes, given callback correspondence. -/
theorem classical_key_switch_terminal_return_iff {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (ctx : NativeGoldKeySwitchExtraction.Context) (work : NativeGoldKeySwitchExtraction.Work)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (represents : F → List NativeGoldRelationOpenings.Item → NativeGoldRelationOpenings.Progress M → Prop)
    (agree : PcsOpeningCallbackAgreement call ctx.tables work.terminal.query ctx.fieldFuel
      single ctx.workerFuel world represents) (native : F)
    (finished : work.machine.inner.control = .finished [work.claim])
    (prepared : calibratedKeySwitchPrepare ctx work.tables work.claim = some work.terminal)
    (related : represents native (NativeGoldKeySwitchExtraction.items ctx work)
      ⟨work.machine.inner.state.transcript, memory, []⟩) :
    ((do
      let (result, _) ← call.call_mut native 0#usize
      ok result) = ok (.Ok ())) ↔
    ∃ progress, (OracleProgram.run
      (calibratedKeySwitchAfterZero ctx work.tables work.machine single memory) world).run.1 =
        .verification work (.done progress) := by
  have modelPrepared := (calibrated_key_switch_prepare_exact _ _ _).symm.trans prepared
  have callback := (classical_key_switch_output_opening_acceptance call ctx work single memory world
    represents agree native modelPrepared related).2
  have transition := congrArg Prod.fst
    (key_switch_terminal_runs_opening ctx work single memory world finished prepared)
  simpa only [transition, NativeGoldKeySwitchExtraction.Outcome.verification.injEq, eq_self, true_and] using callback

open InputIndexedOracle (Input World) in
open NativeRootMessage (Digest) in
/-- Once all residuals have returned, the acceptance flag depends only
on the original worker programs and the shared world. -/
theorem completed_pool_accepts_iff {Memory : Type} {count : ℕ}
    (choose : HashWorkerPool.Workers Input Digest count → Memory → OracleProgram.Program (Option (Fin count) × Memory))
    (fuel : ℕ) (workers : HashWorkerPool.Workers Input Digest count) (memory : Memory) (world : World)
    (finished : ∀ slot, ∃ verdict,
      (OracleProgram.run (CausalHashWorkerPool.program choose fuel workers memory) world).run.1.workers slot = pure verdict) :
    HashWorkerPool.allAccepted (OracleProgram.run (CausalHashWorkerPool.program choose fuel workers memory) world).run.1.workers = true ↔
      ∀ slot, (simulateQ (NativeHashOracleBridge.implementation world) (workers slot)).run.1 = true := by
  constructor
  · intro accepted slot
    have value := CausalHashWorkerPool.program_preserves_worker_value choose fuel workers memory world slot
    rw [HashWorkerPool.allAccepted_sound _ accepted slot] at value
    exact value.symm
  · intro all
    have flags : ∀ slot, HashWorkerPool.done
        ((OracleProgram.run (CausalHashWorkerPool.program choose fuel workers memory) world).run.1.workers slot) = true := by
      intro slot
      obtain ⟨verdict, ended⟩ := finished slot
      have value := CausalHashWorkerPool.program_preserves_worker_value choose fuel workers memory world slot
      rw [ended] at value
      change verdict = _ at value
      rw [ended, value.trans (all slot)]
      rfl
    simpa only [HashWorkerPool.allAccepted, List.all_eq_true, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, id_eq] using flags

/-- At a prepared terminal, any two schedulers that finish all the
column workers give the same key-switch acceptance decision. -/
theorem key_switch_terminal_scheduler_iff {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchExtraction.Context) (work : NativeGoldKeySwitchExtraction.Work)
    (first second : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (c : core.marker.Copy Std.U64)
    (finished : work.machine.inner.control = .finished [work.claim])
    (prepared : calibratedKeySwitchPrepare ctx work.tables work.claim = some work.terminal)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup =
      .ok work.terminal.source.parameters.code)
    (job : NativeGoldPcsWorkers.Prepared)
    (leftFinished : ∀ slot, ∃ verdict, (OracleProgram.run (CausalHashWorkerPool.program
      (first job) ctx.workerFuel (NativeGoldPcsProgram.workers job) memory) world).run.1.workers slot = pure verdict)
    (rightFinished : ∀ slot, ∃ verdict, (OracleProgram.run (CausalHashWorkerPool.program
      (second job) ctx.workerFuel (NativeGoldPcsProgram.workers job) memory) world).run.1.workers slot = pure verdict) :
    let call : NativeGoldRelationOpenings.Call := ⟨0, work.terminal.source, work.terminal.query,
      ctx.input.proof.extraction.value, ctx.input.proof.extraction.opening⟩
    let opening := call.context ctx.tables ctx.fieldFuel work.machine.inner.state.transcript
    (OracleProgram.run opening.prefix world).run.1 = .prepared job →
    ((∃ progress, (OracleProgram.run
      (calibratedKeySwitchAfterZero ctx work.tables work.machine first memory) world).run.1 =
        .verification work (.done progress)) ↔
     (∃ progress, (OracleProgram.run
      (calibratedKeySwitchAfterZero ctx work.tables work.machine second memory) world).run.1 =
        .verification work (.done progress))) := by
  intro call opening preparedOpening
  have firstChecks := key_switch_terminal_checks_iff target ctx work first memory world c finished prepared
    constructorTables message block blowup constructed
  have secondChecks := key_switch_terminal_checks_iff target ctx work second memory world c finished prepared
    constructorTables message block blowup constructed
  dsimp only at firstChecks secondChecks
  rw [firstChecks, secondChecks]
  have left := completed_pool_accepts_iff (first job) ctx.workerFuel
    (NativeGoldPcsProgram.workers job) memory world leftFinished
  have right := completed_pool_accepts_iff (second job) ctx.workerFuel
    (NativeGoldPcsProgram.workers job) memory world rightFinished
  constructor
  · rintro ⟨other, ready, checked, claim⟩
    have same := NativeGoldPcsWorkers.Outcome.prepared.inj (ready.symm.trans preparedOpening)
    subst other
    exact ⟨job, ready, right.mpr (left.mp checked), claim⟩
  · rintro ⟨other, ready, checked, claim⟩
    have same := NativeGoldPcsWorkers.Outcome.prepared.inj (ready.symm.trans preparedOpening)
    subst other
    exact ⟨job, ready, left.mpr (right.mp checked), claim⟩

open OracleSpec OracleComp in
/-- For a completed final opening, the extracted Rayon reduction and
claim comparison determine both outcomes of the key-switch terminal. -/
theorem rayon_key_switch_terminal_verdict {M E : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchExtraction.Context) (work : NativeGoldKeySwitchExtraction.Work)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (c : core.marker.Copy Std.U64)
    (finished : work.machine.inner.control = .finished [work.claim])
    (prepared : calibratedKeySwitchPrepare ctx work.tables work.claim = some work.terminal)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup =
      .ok work.terminal.source.parameters.code)
    (job : NativeGoldPcsWorkers.Prepared) (completion : NativeGoldPcsAcceptance.Completion M job.jobs.length)
    (drive : RayonDrive (Fin job.jobs.length) E) (flag : Bool)
    (run : RayonRun (List.finRange job.jobs.length) flag drive) (done : drive.finished flag)
    (callbacks : ∀ slot flow, (slot, flow) ∈ drive.completed →
      (∃ verdict, completion.pool.workers slot = pure verdict) ∧
      (flow = .Continue () ↔ (simulateQ (NativeHashOracleBridge.implementation world)
        (preparedColumnWorker job (job.jobs.get slot))).run.1 = true)) :
    let call : NativeGoldRelationOpenings.Call := ⟨0, work.terminal.source, work.terminal.query,
      ctx.input.proof.extraction.value, ctx.input.proof.extraction.opening⟩
    let opening := call.context ctx.tables ctx.fieldFuel work.machine.inner.state.transcript
    let executed := (OracleProgram.run (NativeGoldPcsProgram.program opening
      single ctx.workerFuel memory) world).run
    executed.1 = .completed job completion →
    ((drive.reduction.run >>= fun
      | .Continue _ => do
          let mismatch ← preparedOpeningMismatch opening.parameters opening.query c
            (batchNativeRow target opening.opening.evaluation) (batchNativeRow target opening.claimed)
          ok (!mismatch)
      | .Break _ => ok false) = ok true ↔
      ∃ progress, (OracleProgram.run
        (calibratedKeySwitchAfterZero ctx work.tables work.machine single memory) world).run.1 =
          .verification work (.done progress)) := by
  intro call opening executed completed
  have truthful : ObservationReplay.Agrees world executed.2 :=
    (OracleProgram.run_replay (NativeGoldPcsProgram.program opening single ctx.workerFuel memory)).truthful world
  have observed : executed.2.Sublist executed.2 := List.Sublist.refl _
  have callbackReplays : ∀ slot flow, (slot, flow) ∈ drive.completed →
      (∃ verdict, completion.pool.workers slot = pure verdict) ∧
      (flow = .Continue () ↔ simulateQ (JointHashCache.project executed.2).cache.toPartialImpl
        (preparedColumnWorker job (job.jobs.get slot)) = some true) := by
    intro slot flow member
    obtain ⟨⟨answer, finishedWorker⟩, nativeFlow⟩ := callbacks slot flow member
    refine ⟨⟨answer, finishedWorker⟩, ?_⟩
    have agrees := single_callback_from_world opening single ctx.workerFuel memory world
      job completion completed constructorTables message block blowup constructed target
      executed.2 truthful observed slot answer flow finishedWorker nativeFlow
    have replay := prepared_single_finished_worker_replay opening single ctx.workerFuel memory
      world job completion completed constructorTables message block blowup constructed target
      executed.2 truthful observed slot answer finishedWorker
    simpa only [replay, Option.some.injEq] using agrees
  have verdict := rayon_single_opening_completed_verdict opening single ctx.workerFuel memory world
    job completion completed constructorTables message block blowup constructed target executed.2
    truthful observed drive flag run done callbackReplays c (batchNativeRow target opening.opening.evaluation)
    (batchNativeRow target opening.claimed) (batchNativeWords _).symm (batchNativeWords _).symm
  have replay := single_opening_program_exact opening c (batchNativeRow target opening.opening.evaluation)
    (batchNativeRow target opening.claimed) (batchNativeWords _).symm (batchNativeWords _).symm
    constructorTables message block blowup constructed target single ctx.workerFuel memory world
  have extracted : (OracleProgram.run (singleOpeningProgram opening c
      (batchNativeRow target opening.opening.evaluation) (batchNativeRow target opening.claimed)
      single ctx.workerFuel memory) world).run.1 = .completed job completion :=
    (congrArg Prod.fst replay).trans completed
  have terminal := key_switch_terminal_accepted_iff target ctx work single memory world c
    finished prepared constructorTables message block blowup constructed
  dsimp only at terminal
  rw [verdict, terminal, extracted]
  constructor
  · intro accepted
    exact ⟨job, completion, job.transcript, rfl, accepted⟩
  · rintro ⟨otherJob, otherCompletion, next, equal, accepted⟩
    cases equal
    have transcript := (NativeGoldPcsProgram.accepted_flags opening single ctx.workerFuel memory
      world job completion completed next accepted).2.2
    simpa only [transcript] using accepted

/-- The final claim runs only after the worker reduction succeeds. -/
theorem single_finish_with_workers_exact {E F : Type}
    (compare : core.ops.function.FnMut F Unit (core.result.Result Bool E))
    (workers : core.result.Result Unit E) (state : F) (incorrect : E) :
    claim_compare.finish_with_workers compare workers state incorrect =
      (match workers with
      | .Err error => ok (.Err error)
      | .Ok () => do
        let (checked, _) ← compare.call_mut state ()
        match checked with
        | .Err error => ok (.Err error)
        | .Ok mismatch => ok (if mismatch then .Err incorrect else .Ok ())) := by
  cases workers with
  | Err error => rfl
  | Ok success =>
    cases success
    cases executed : compare.call_mut state () with
    | fail error => simp [claim_compare.finish_with_workers, executed,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | div => simp [claim_compare.finish_with_workers, executed,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | ok pair =>
      obtain ⟨checked, updated⟩ := pair
      cases checked with
      | Err error => simp [claim_compare.finish_with_workers, executed,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Ok mismatch => cases mismatch <;> simp [claim_compare.finish_with_workers, executed,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- After a successful suffix, compare the finished vector with the
borrowed claim using the same extracted field equality as the Rust verifier. -/
def finishedClaimComparison {T E F : Type} (eq : core.cmp.PartialEq T T)
    (finish : core.ops.function.FnMut F Unit (core.result.Result (alloc.vec.Vec T) E))
    (value : Slice T) : core.ops.function.FnMut F Unit (core.result.Result Bool E) where
  FnOnceInst := ⟨fun state input => do
    let result ← finish.FnOnceInst.call_once state input
    match result with
    | .Err error => ok (.Err error)
    | .Ok output => do
      let different ← claim_compare.mismatch eq output value
      ok (.Ok different)⟩
  call_mut state input := do
    let (result, updated) ← finish.call_mut state input
    match result with
    | .Err error => ok (.Err error, updated)
    | .Ok output => do
      let different ← claim_compare.mismatch eq output value
      ok (.Ok different, updated)

/-- The source-derived suffix wrapper implements the existing comparison
contract, preserving both worker and suffix errors. -/
theorem single_finish_claim_exact {T E F : Type} (eq : core.cmp.PartialEq T T)
    (finish : core.ops.function.FnMut F Unit (core.result.Result (alloc.vec.Vec T) E))
    (workers : core.result.Result Unit E) (state : F) (value : Slice T) (incorrect : E) :
    claim_compare.finish_claim eq finish workers state value incorrect =
      claim_compare.finish_with_workers (finishedClaimComparison eq finish value) workers state incorrect := by
  rw [single_finish_with_workers_exact]
  cases workers with
  | Err error => rfl
  | Ok success =>
    cases success
    cases evaluated : finish.call_mut state () with
    | fail error => simp [claim_compare.finish_claim, finishedClaimComparison, evaluated,
        core.result.Result.Insts.CoreOpsTry.branch]
    | div => simp [claim_compare.finish_claim, finishedClaimComparison, evaluated,
        core.result.Result.Insts.CoreOpsTry.branch]
    | ok pair =>
      obtain ⟨result, updated⟩ := pair
      cases result with
      | Err error => simp [claim_compare.finish_claim, finishedClaimComparison, evaluated,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Ok output =>
        simp only [claim_compare.finish_claim, finishedClaimComparison, evaluated,
          core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, claim_compare.mismatch]
        cases claim_compare.alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne Global eq output value with
        | fail error => rfl
        | div => rfl
        | ok different => cases different <;> rfl

/-- Compose the extracted Rayon result conversion with the extracted
claim check, retaining errors from either worker reduction or claim evaluation. -/
theorem single_rayon_finish_exact {E F : Type}
    (reduction : Result (statement.rayon_control.Flow E))
    (compare : core.ops.function.FnMut F Unit (core.result.Result Bool E)) (state : F) (incorrect : E) :
    (do
      let flow ← reduction
      let workers ← statement.rayon_control.result_finish flow
      claim_compare.finish_with_workers compare workers state incorrect) =
    (reduction >>= fun
      | .Break error => ok (.Err error)
      | .Continue () => do
        let (checked, _) ← compare.call_mut state ()
        match checked with
        | .Err error => ok (.Err error)
        | .Ok mismatch => ok (if mismatch then .Err incorrect else .Ok ())) := by
  simp only [single_finish_with_workers_exact]
  cases reduction with
  | fail error => rfl
  | div => rfl
  | ok flow =>
    cases flow with
    | Break error => rfl
    | Continue success => cases success; rfl

/-- Relate the extracted Rust result to the Boolean verdict of the final
opening. A comparison error counts as rejection. -/
theorem single_rayon_finish_acceptance {E F : Type}
    (reduction : Result (statement.rayon_control.Flow E))
    (compare : core.ops.function.FnMut F Unit (core.result.Result Bool E)) (state : F) (incorrect : E)
    (mismatch : Result Bool)
    (checked : reduction = ok (.Continue ()) → (do
      let (result, _) ← compare.call_mut state ()
      ok (match result with | .Ok different => different | .Err _ => true)) = mismatch) :
    (do
      let flow ← reduction
      let workers ← statement.rayon_control.result_finish flow
      claim_compare.finish_with_workers compare workers state incorrect) = ok (.Ok ()) ↔
    (do
      let flow ← reduction
      let workers ← statement.rayon_control.result_finish flow
      match workers with
      | .Ok () => do
        let different ← mismatch
        ok (!different)
      | .Err _ => ok false) = ok true := by
  rw [single_rayon_finish_exact, rayon_result_finish_success_path]
  cases reduction with
  | fail error => simp
  | div => simp
  | ok flow =>
    cases flow with
    | Break error => simp
    | Continue success =>
      cases success
      rw [← checked rfl]
      cases compare.call_mut state () with
      | fail error => simp
      | div => simp
      | ok pair =>
        obtain ⟨result, updated⟩ := pair
        cases result with
        | Err error => simp
        | Ok different => cases different <;> simp

/-- At the stated fuel bound, the final key-switch verdict requires only
the native callback results and the completed reduction. -/
theorem rayon_key_switch_terminal_drained_verdict {M E F : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchExtraction.Context) (work : NativeGoldKeySwitchExtraction.Work)
    (memory : M) (world : InputIndexedOracle.World) (c : core.marker.Copy Std.U64)
    (finished : work.machine.inner.control = .finished [work.claim])
    (prepared : calibratedKeySwitchPrepare ctx work.tables work.claim = some work.terminal)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup =
      .ok work.terminal.source.parameters.code)
    (job : NativeGoldPcsWorkers.Prepared) (enough : job.jobs.length * (job.geometry.height + 1) ≤ ctx.workerFuel)
    (drive : RayonDrive (Fin job.jobs.length) E) (flag : Bool)
    (run : RayonRun (List.finRange job.jobs.length) flag drive) (done : drive.finished flag)
    (callbacks : ∀ slot flow, (slot, flow) ∈ drive.completed →
      Nonempty (GoldColumnCallback (F := F) job (job.jobs.get slot) world flow)) :
    let call : NativeGoldRelationOpenings.Call := ⟨0, work.terminal.source, work.terminal.query,
      ctx.input.proof.extraction.value, ctx.input.proof.extraction.opening⟩
    let opening := call.context ctx.tables ctx.fieldFuel work.machine.inner.state.transcript
    (OracleProgram.run opening.prefix world).run.1 = .prepared job →
    ((do let flow ← drive.reduction.run
         let returned ← statement.rayon_control.result_finish flow
         match returned with
         | .Ok () => do
             let mismatch ← preparedOpeningMismatch opening.parameters opening.query c
               (batchNativeRow target opening.opening.evaluation) (batchNativeRow target opening.claimed)
             ok (!mismatch)
         | .Err _ => ok false) = ok true ↔
      ∃ progress, (OracleProgram.run (calibratedKeySwitchAfterZero ctx work.tables work.machine
        (fun _ => CausalHashWorkerPool.drain) memory) world).run.1 = .verification work (.done progress)) := by
  intro call opening prefixPrepared
  rw [rayon_result_finish_success_path]
  obtain ⟨completion, executed, completedWorkers⟩ :=
    NativeGoldColumnWorkerCost.single_prepared_drain_completes opening world job ctx.workerFuel memory prefixPrepared enough
  have shapes := NativeGoldPcsWorkers.prepared_shape _ _ _ _ _ _ _ _ _ _ prefixPrepared
    constructorTables message block blowup constructed
  have bounds := checked_column_worker_bounds _ _ _ _ _ _ _ _ world job prefixPrepared target
  have agrees : ∀ slot flow, (slot, flow) ∈ drive.completed →
      (flow = .Continue () ↔ (simulateQ (NativeHashOracleBridge.implementation world)
        (preparedColumnWorker job (job.jobs.get slot))).run.1 = true) := by
    intro slot flow member
    obtain ⟨native⟩ := callbacks slot flow member
    exact native.flow_correct bounds.2 (shapes _ (List.get_mem _ _))
  exact rayon_key_switch_terminal_verdict target ctx work (fun _ => CausalHashWorkerPool.drain)
    memory world c finished prepared constructorTables message block blowup constructed job completion
    drive flag run done (fun slot flow member => ⟨completedWorkers slot, agrees slot flow member⟩) executed

open OracleSpec OracleComp in
/-- A replayed native single opening advances the parent with the sampled
transcript, worker memory, and receipt exactly when Rust returns success. -/
theorem rayon_single_opening_handoff {M E F C : Type}
    (target : System.Platform.numBits = 64)
    (tables : NativeGoldBlockCode.Tables) (fieldFuel workerFuel : Nat)
    (call : NativeGoldRelationOpenings.Call) (before : NativeGoldRelationOpenings.Progress M)
    (choose : NativeGoldPcsProgram.Scheduler M) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (completion : NativeGoldPcsAcceptance.Completion M work.jobs.length)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup =
      .ok call.source.parameters.code)
    (drive : RayonDrive (Fin work.jobs.length) E) (flag : Bool)
    (events : List (List Bool × NativeRayonObservation (Fin work.jobs.length) E))
    (replayed : replayNativeRayonTimeline (List.finRange work.jobs.length) events = some (flag, drive))
    (callbacks : ∀ slot flow, (slot, flow) ∈ drive.completed →
      (∃ verdict, completion.pool.workers slot = pure verdict) ∧
      Nonempty (GoldColumnCallback (F := F) work (work.jobs.get slot) world flow))
    (c : core.marker.Copy Std.U64)
    (compare : core.ops.function.FnMut C Unit (core.result.Result Bool E))
    (compareState : C) (incorrect : E) :
    let ctx := call.context tables fieldFuel before.parent
    let execution := (OracleProgram.run (NativeGoldPcsProgram.program ctx choose
      workerFuel before.memory) world).run
    let mismatch := preparedOpeningMismatch ctx.parameters ctx.query c
      (batchNativeRow target ctx.opening.evaluation) (batchNativeRow target ctx.claimed)
    execution.1 = .completed work completion →
    (flag = false → (do
      let (checked, _) ← compare.call_mut compareState ()
      ok (match checked with | .Ok different => different | .Err _ => true)) = mismatch) →
    ((do
      let flow ← drive.reduction.run
      let workers ← statement.rayon_control.result_finish flow
      claim_compare.finish_with_workers compare workers compareState incorrect) = ok (.Ok ()) ↔
      NativeGoldRelationOpenings.advance before call execution.1 =
        some ⟨work.transcript, completion.pool.memory,
          before.receipts ++ [⟨call, before.parent, before.memory, work, completion, work.transcript⟩]⟩) := by
  intro ctx execution mismatch executed compared
  obtain ⟨run, done⟩ := replayNativeRayonTimeline_sound _ events flag drive replayed
  have truthful : ObservationReplay.Agrees world execution.2 :=
    (OracleProgram.run_replay (NativeGoldPcsProgram.program ctx choose workerFuel before.memory)).truthful world
  have observed : execution.2.Sublist execution.2 := List.Sublist.refl _
  have ready := (NativeGoldPcsProgram.completed_origin ctx choose workerFuel before.memory
    world work completion executed).prepared
  have shapes := NativeGoldPcsWorkers.prepared_shape _ _ _ _ _ _ _ _ _ _ ready
    constructorTables message block blowup constructed
  have bounds := checked_column_worker_bounds _ _ _ _ _ _ _ _ world work ready target
  have callbackReplays : ∀ slot flow, (slot, flow) ∈ drive.completed →
      (∃ verdict, completion.pool.workers slot = pure verdict) ∧
      (flow = .Continue () ↔ simulateQ (JointHashCache.project execution.2).cache.toPartialImpl
        (preparedColumnWorker work (work.jobs.get slot)) = some true) := by
    intro slot flow member
    obtain ⟨⟨answer, finishedWorker⟩, ⟨native⟩⟩ := callbacks slot flow member
    have nativeFlow := native.flow_correct bounds.2 (shapes _ (List.get_mem _ _))
    refine ⟨⟨answer, finishedWorker⟩, ?_⟩
    have agrees := single_callback_from_world ctx choose workerFuel before.memory world work completion executed
      constructorTables message block blowup constructed target execution.2 truthful observed
      slot answer flow finishedWorker nativeFlow
    have replay := prepared_single_finished_worker_replay ctx choose workerFuel before.memory world
      work completion executed constructorTables message block blowup constructed target execution.2 truthful
      observed slot answer finishedWorker
    simpa only [replay, Option.some.injEq] using agrees
  have status := rayon_single_opening_completed_verdict ctx choose workerFuel before.memory world work completion
    executed constructorTables message block blowup constructed target execution.2 truthful observed drive flag
    run done callbackReplays c (batchNativeRow target ctx.opening.evaluation) (batchNativeRow target ctx.claimed)
    (batchNativeWords _).symm (batchNativeWords _).symm
  have clear := (rayon_timeline_success_iff_clear _ events flag drive replayed).1
  have finish := single_rayon_finish_acceptance drive.reduction.run compare compareState incorrect mismatch
    (fun accepted => compared (clear.mp accepted))
  rw [rayon_result_finish_success_path] at finish
  have statusExact : (drive.reduction.run >>= fun
      | .Continue () => do
        let different ← mismatch
        ok (!different)
      | .Break _ => ok false) = ok true ↔
      completion.status = .accepted work.transcript := by
    cases reduced : drive.reduction.run with
    | fail error => simpa only [reduced, bind_tc_fail] using status
    | div => simpa only [reduced, bind_tc_div] using status
    | ok flow =>
      cases flow with
      | Continue value =>
        cases value
        simpa only [reduced, mismatch, bind_tc_ok] using status
      | Break error => simpa only [reduced, bind_tc_ok] using status
  rw [finish, statusExact, executed]
  constructor
  · intro accepted
    simp only [NativeGoldRelationOpenings.advance, accepted]
  · intro advanced
    obtain ⟨other, returned, parent, same, accepted, _⟩ :=
      NativeGoldRelationOpenings.advance_spec _ _ _ _ advanced
    cases same
    have transcript := (NativeGoldPcsProgram.accepted_flags ctx choose workerFuel before.memory
      world work completion executed parent accepted).2.2
    simpa only [transcript] using accepted

/-- The hash budget supplies the completed modeled workers and preserves
the caller's memory across a prepared native single opening. -/
theorem rayon_single_opening_drained_handoff {M E F C : Type}
    (target : System.Platform.numBits = 64)
    (tables : NativeGoldBlockCode.Tables) (fieldFuel workerFuel : Nat)
    (call : NativeGoldRelationOpenings.Call) (before : NativeGoldRelationOpenings.Progress M)
    (world : InputIndexedOracle.World) (work : NativeGoldPcsWorkers.Prepared)
    (enough : work.jobs.length * (work.geometry.height + 1) ≤ workerFuel)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup =
      .ok call.source.parameters.code)
    (drive : RayonDrive (Fin work.jobs.length) E) (flag : Bool)
    (events : List (List Bool × NativeRayonObservation (Fin work.jobs.length) E))
    (replayed : replayNativeRayonTimeline (List.finRange work.jobs.length) events = some (flag, drive))
    (callbacks : ∀ slot flow, (slot, flow) ∈ drive.completed →
      Nonempty (GoldColumnCallback (F := F) work (work.jobs.get slot) world flow))
    (c : core.marker.Copy Std.U64)
    (compare : core.ops.function.FnMut C Unit (core.result.Result Bool E))
    (compareState : C) (incorrect : E) :
    let ctx := call.context tables fieldFuel before.parent
    let choose : NativeGoldPcsProgram.Scheduler M := fun _ => CausalHashWorkerPool.drain
    let execution := (OracleProgram.run (NativeGoldPcsProgram.program ctx choose workerFuel before.memory) world).run
    let mismatch := preparedOpeningMismatch ctx.parameters ctx.query c
      (batchNativeRow target ctx.opening.evaluation) (batchNativeRow target ctx.claimed)
    (OracleProgram.run ctx.prefix world).run.1 = .prepared work →
    (flag = false → (do
      let (checked, _) ← compare.call_mut compareState ()
      ok (match checked with | .Ok different => different | .Err _ => true)) = mismatch) →
    ∃ completion : NativeGoldPcsAcceptance.Completion M work.jobs.length,
      execution.1 = .completed work completion ∧ completion.pool.memory = before.memory ∧
      ((do
        let flow ← drive.reduction.run
        let workers ← statement.rayon_control.result_finish flow
        claim_compare.finish_with_workers compare workers compareState incorrect) = ok (.Ok ()) ↔
        NativeGoldRelationOpenings.advance before call execution.1 =
          some ⟨work.transcript, before.memory,
            before.receipts ++ [⟨call, before.parent, before.memory, work, completion, work.transcript⟩]⟩) := by
  intro ctx choose execution mismatch ready compared
  obtain ⟨completion, executed, workers⟩ :=
    NativeGoldColumnWorkerCost.single_prepared_drain_completes ctx world work workerFuel
      before.memory ready enough
  have origin := NativeGoldPcsProgram.completed_origin ctx choose workerFuel before.memory
    world work completion executed
  have retained : completion.pool.memory = before.memory := by
    rw [origin.pool]
    exact CausalHashWorkerPool.drain_preserves_memory workerFuel _ before.memory world
  refine ⟨completion, executed, retained, ?_⟩
  have handoff := rayon_single_opening_handoff target tables fieldFuel workerFuel call before choose world
    work completion constructorTables message block blowup constructed drive flag events replayed
      (fun slot flow member => ⟨workers slot, callbacks slot flow member⟩)
    c compare compareState incorrect executed compared
  simpa only [retained] using handoff

open NativeGoldRelationOpenings in
/-- A successful ordered list of single openings keeps the initial
memory when each opening uses the draining scheduler. -/
theorem drained_single_openings_preserve_memory {M : Type}
    (tables : NativeGoldBlockCode.Tables) (query : NativeGoldPcsWire.Query)
    (fieldFuel workerFuel index : Nat) (items : List Item)
    (before after : Progress M) (world : InputIndexedOracle.World)
    (accepted : (OracleProgram.run (loop tables query fieldFuel (fun _ => CausalHashWorkerPool.drain)
      workerFuel index items before) world).run.1 = .done after) :
    after.memory = before.memory := by
  have preserved {i remaining} {start : Progress M} {result log}
      (trace : Trace tables query fieldFuel (fun _ => CausalHashWorkerPool.drain)
        workerFuel world i remaining start result log) :
      ∀ final, result = .done final → final.memory = start.memory := by
    induction trace with
    | done index before =>
      intro final same
      cases same
      rfl
    | stopped =>
      intro final impossible
      cases impossible
    | passed index item rest before after outcome observed result later executed advanced tail ih =>
      intro final same
      obtain ⟨work, completion, _, completed, _, afterAt⟩ := advance_spec before _ outcome after advanced
      have ran := (congrArg Prod.fst executed).trans completed
      have origin := NativeGoldPcsProgram.completed_origin _ (fun _ => CausalHashWorkerPool.drain)
        workerFuel before.memory world work completion ran
      have retained : completion.pool.memory = before.memory := by
        rw [origin.pool]
        exact CausalHashWorkerPool.drain_preserves_memory workerFuel _ before.memory world
      calc
        final.memory = after.memory := ih final same
        _ = before.memory := by simpa only [afterAt] using retained
  exact preserved (loop_trace tables query fieldFuel (fun _ => CausalHashWorkerPool.drain)
    workerFuel index items before world) after accepted

/-- The extracted child returns the checked worker result followed by
the final comparison, with the public coefficient root preserved. -/
def KeySwitchChildReturnMatches {M E S C : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchExtraction.Context) (work : NativeGoldKeySwitchExtraction.Work)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (c : core.marker.Copy Std.U64) (job : NativeGoldPcsWorkers.Prepared)
    (drive : RayonDrive (Fin job.jobs.length) E) (flag : Bool)
    (child : core.ops.function.FnMut S Std.Usize (core.result.Result Unit E)) (native : S)
    (compare : core.ops.function.FnMut C Unit (core.result.Result Bool E))
    (compareState : C) (incorrect : E) :
    Prop :=
    let call : NativeGoldRelationOpenings.Call := ⟨0, work.terminal.source, work.terminal.query,
      ctx.input.proof.extraction.value, ctx.input.proof.extraction.opening⟩
    let opening := call.context ctx.tables ctx.fieldFuel work.machine.inner.state.transcript
    let mismatch := preparedOpeningMismatch opening.parameters opening.query c
      (batchNativeRow target opening.opening.evaluation) (batchNativeRow target opening.claimed)
    let pcsReturn : Result (core.result.Result Unit E) := do
      let workers ← drive.reduction.returned
      claim_compare.finish_with_workers compare workers compareState incorrect
    let verdict : Result Bool := do
      let flow ← drive.reduction.run
      let returned ← statement.rayon_control.result_finish flow
      match returned with
      | .Ok () => do
          let different ← mismatch
          ok (!different)
      | .Err _ => ok false
    (OracleProgram.run opening.prefix world).run.1 = .prepared job →
    (flag = false → (do
      let (checked, _) ← compare.call_mut compareState ()
      ok (match checked with | .Ok different => different | .Err _ => true)) = mismatch) →
    (do let (returned, _) ← child.call_mut native 0#usize
        ok returned) = pcsReturn →
    ctx.input.proof.coefficients.val[ctx.digits.val]? = some work.terminal.source.root ∧
      (statement.classical_child_calls child native 1#usize = ok (.Ok ()) ↔
        ∃ progress, (OracleProgram.run (calibratedKeySwitchAfterZero ctx work.tables work.machine
          single memory) world).run.1 = .verification work (.done progress))
/-- The comparison runs the prepared suffix and returns its mismatch bit. -/
def openingMismatchCallback {E : Type} (mismatch : Result Bool) :
    core.ops.function.FnMut Unit Unit (core.result.Result Bool E) where
  FnOnceInst := ⟨fun _ _ => do
    let different ← mismatch
    ok (.Ok different)⟩
  call_mut _ _ := do
    let different ← mismatch
    ok (.Ok different, ())

private theorem openingMismatchCallback_exact {E : Type} (mismatch : Result Bool) :
    (do
      let (checked, _) ← (openingMismatchCallback (E := E) mismatch).call_mut () ()
      ok (match checked with | .Ok different => different | .Err _ => true)) = mismatch := by
  cases mismatch <;> rfl

/-- A completed suffix provides the vector that the extracted wrapper
compares against the borrowed claim. -/
def preparedOpeningOutput {C : Type} (params : NativeBrakedownContext.Parameters C)
    (query : NativeGoldPcsWire.Query) (c : core.marker.Copy Std.U64) (response : Slice Std.U64) :
    Result (alloc.vec.Vec statement.native_field.Goldilocks) := do
  let width : Std.Usize := ⟨BitVec.ofNat _ params.width.val⟩
  let cols : Std.Usize := ⟨BitVec.ofNat _ (2^(params.numVariables.val-params.leftVariables.val))⟩
  let initial ← packedResponseBuffer c response width cols
  let out ← packedBufferSuffix c width initial (openingCoefficients query params.leftVariables.val)
  ok ⟨out.val,out.property⟩

private def openingOutputCallback {T E : Type} (output : Result (alloc.vec.Vec T)) :
    core.ops.function.FnMut Unit Unit (core.result.Result (alloc.vec.Vec T) E) where
  FnOnceInst := ⟨fun _ _ => do
    let finished ← output
    ok (.Ok finished)⟩
  call_mut _ _ := do
    let finished ← output
    ok (.Ok finished, ())

private theorem finish_claim_with_computed_output {T E : Type} (eq : core.cmp.PartialEq T T)
    (output : Result (alloc.vec.Vec T)) (workers : core.result.Result Unit E)
    (value : Slice T) (incorrect : E) :
    claim_compare.finish_claim eq (openingOutputCallback output) workers () value incorrect =
      claim_compare.finish_with_workers
        (openingMismatchCallback (do let finished ← output; claim_compare.mismatch eq finished value))
        workers () incorrect := by
  rw [single_finish_claim_exact, single_finish_with_workers_exact, single_finish_with_workers_exact]
  cases workers with
  | Err error => rfl
  | Ok success =>
    cases success
    simp only [finishedClaimComparison, openingOutputCallback, openingMismatchCallback]
    cases output with
    | fail error => rfl
    | div => rfl
    | ok finished => simp only [bind_tc_ok]

/-- Feed the packed-table finish result and the claimed row directly
into the source-derived post-Rayon wrapper. -/
theorem prepared_opening_finish_claim_exact {C E : Type}
    (params : NativeBrakedownContext.Parameters C) (query : NativeGoldPcsWire.Query)
    (c : core.marker.Copy Std.U64) (response value : Slice Std.U64)
    (workers : core.result.Result Unit E) (incorrect : E) :
    claim_compare.finish_claim statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
      (openingOutputCallback (preparedOpeningOutput params query c response)) workers () value incorrect =
      claim_compare.finish_with_workers
        (openingMismatchCallback (preparedOpeningMismatch params query c response value))
        workers () incorrect := by
  rw [finish_claim_with_computed_output]
  simp only [preparedOpeningOutput, preparedOpeningMismatch, bind_assoc]
  rfl

/-- A child whose return matches the extracted post-Rayon wrapper
can use the prepared packed-table computation for its final claim. -/
theorem key_switch_child_of_prepared_comparison {M E S : Type}
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchExtraction.Context) (work : NativeGoldKeySwitchExtraction.Work)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (c : core.marker.Copy Std.U64) (job : NativeGoldPcsWorkers.Prepared)
    (drive : RayonDrive (Fin job.jobs.length) E) (flag : Bool)
    (child : core.ops.function.FnMut S Std.Usize (core.result.Result Unit E)) (native : S)
    (incorrect : E) :
    let call : NativeGoldRelationOpenings.Call := ⟨0, work.terminal.source, work.terminal.query,
      ctx.input.proof.extraction.value, ctx.input.proof.extraction.opening⟩
    let opening := call.context ctx.tables ctx.fieldFuel work.machine.inner.state.transcript
    let mismatch := preparedOpeningMismatch opening.parameters opening.query c
      (batchNativeRow target opening.opening.evaluation) (batchNativeRow target opening.claimed)
    let compare := openingMismatchCallback (E := E) mismatch
    KeySwitchChildReturnMatches target ctx work single memory world c job drive flag child native
      compare () incorrect →
    (OracleProgram.run opening.prefix world).run.1 = .prepared job →
    (do let (returned, _) ← child.call_mut native 0#usize
        ok returned) = (do
          let workers ← drive.reduction.returned
          claim_compare.finish_claim statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
            (openingOutputCallback (preparedOpeningOutput opening.parameters opening.query c
              (batchNativeRow target opening.opening.evaluation)))
            workers () (batchNativeRow target opening.claimed) incorrect) →
    ctx.input.proof.coefficients.val[ctx.digits.val]? = some work.terminal.source.root ∧
      (statement.classical_child_calls child native 1#usize = ok (.Ok ()) ↔
        ∃ progress, (OracleProgram.run (calibratedKeySwitchAfterZero ctx work.tables work.machine
          single memory) world).run.1 = .verification work (.done progress)) := by
  intro call opening mismatch compare correspondence prepared returned
  simp only [prepared_opening_finish_claim_exact] at returned
  exact correspondence prepared (fun _ => openingMismatchCallback_exact (E := E) mismatch) returned

/-- The actual single child call at the key-switch output returns the
modeled terminal verdict when its Rust reduction is replayed. -/
theorem rayon_key_switch_child_return_verdict {M E F S C : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchExtraction.Context) (work : NativeGoldKeySwitchExtraction.Work)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (c : core.marker.Copy Std.U64)
    (finished : work.machine.inner.control = .finished [work.claim])
    (prepared : calibratedKeySwitchPrepare ctx work.tables work.claim = some work.terminal)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup =
      .ok work.terminal.source.parameters.code)
    (job : NativeGoldPcsWorkers.Prepared) (enough : job.jobs.length * (job.geometry.height + 1) ≤ ctx.workerFuel)
    (completedWorkers : ∀ slot, ∃ verdict, (OracleProgram.run (CausalHashWorkerPool.program
      (single job) ctx.workerFuel (NativeGoldPcsProgram.workers job) memory) world).run.1.workers slot = pure verdict)
    (drive : RayonDrive (Fin job.jobs.length) E) (flag : Bool)
    (nativeEvents : List (List Bool × NativeRayonObservation (Fin job.jobs.length) E))
    (nativeReplay : replayNativeRayonTimeline (List.finRange job.jobs.length) nativeEvents =
      some (flag, drive))
    (callbacks : ∀ slot flow, (slot, flow) ∈ drive.completed →
      Nonempty (GoldColumnCallback (F := F) job (job.jobs.get slot) world flow))
    (child : core.ops.function.FnMut S Std.Usize (core.result.Result Unit E)) (native : S)
    (compare : core.ops.function.FnMut C Unit (core.result.Result Bool E))
    (compareState : C) (incorrect : E) :
    KeySwitchChildReturnMatches target ctx work single memory world c job drive flag child native
      compare compareState incorrect := by
  unfold KeySwitchChildReturnMatches
  intro call opening mismatch pcsReturn verdict preparedOpening compared returned
  have preparedModel := (calibrated_key_switch_prepare_exact _ _ _).symm.trans prepared
  have terminal := NativeGoldKeySwitchExtraction.prepare_spec ctx work.tables work.claim work.terminal preparedModel
  refine ⟨terminal.2.2.2.2.2, ?_⟩
  obtain ⟨run, done⟩ := replayNativeRayonTimeline_sound _ nativeEvents flag drive nativeReplay
  have drained := rayon_key_switch_terminal_drained_verdict target ctx work memory world c finished prepared
    constructorTables message block blowup constructed job enough drive flag run done callbacks preparedOpening
  have drainFinished := CausalHashWorkerPool.drain_finishes ctx.workerFuel (NativeGoldPcsProgram.workers job)
    memory world ((NativeGoldColumnWorkerCost.single_pool_remaining_queries world job.geometry job.width
      job.random job.structured job.test job.evaluation job.root job.jobs).trans enough)
  have scheduler := key_switch_terminal_scheduler_iff target ctx work (fun _ => CausalHashWorkerPool.drain)
    single memory world c finished prepared constructorTables message block blowup constructed job
    drainFinished completedWorkers preparedOpening
  change verdict = ok true ↔ _ at drained
  have workers := (rayon_timeline_success_iff_clear _ nativeEvents flag drive nativeReplay).1
  have finish := single_rayon_finish_acceptance drive.reduction.run compare compareState incorrect mismatch
    (fun accepted => compared (workers.mp accepted))
  have joined : pcsReturn = (do
      let flow ← drive.reduction.run
      let workers ← statement.rayon_control.result_finish flow
      claim_compare.finish_with_workers compare workers compareState incorrect) := by
    simp only [pcsReturn, rayon_reduction_returned_exact, bind_assoc]
  rw [← joined] at finish
  change pcsReturn = ok (.Ok ()) ↔ verdict = ok true at finish
  rw [← scheduler, ← drained, ← finish, ← returned, classical_child_calls_one_exact]

/-- Complete bridge observations supply the key-switch child's native
reduction evidence, including branch decisions and cancellation loads. -/
theorem rayon_bridge_key_switch_child_return_verdict {M E F S C : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchExtraction.Context) (work : NativeGoldKeySwitchExtraction.Work)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (c : core.marker.Copy Std.U64)
    (finished : work.machine.inner.control = .finished [work.claim])
    (prepared : calibratedKeySwitchPrepare ctx work.tables work.claim = some work.terminal)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup =
      .ok work.terminal.source.parameters.code)
    (job : NativeGoldPcsWorkers.Prepared) (enough : job.jobs.length * (job.geometry.height + 1) ≤ ctx.workerFuel)
    (completedWorkers : ∀ slot, ∃ verdict, (OracleProgram.run (CausalHashWorkerPool.program
      (single job) ctx.workerFuel (NativeGoldPcsProgram.workers job) memory) world).run.1.workers slot = pure verdict)
    (drive : RayonDrive (Fin job.jobs.length) E) (flag : Bool)
    (minimum maximum len threads : Std.Usize)
    (events : List (List Bool × RayonBridgeEvent (Fin job.jobs.length) E))
    (bridgeReplay : replayRayonBridgeEvents (List.finRange job.jobs.length) minimum maximum len threads events =
      some (flag, drive))
    (callbacks : ∀ slot flow, (slot, flow) ∈ drive.completed →
      Nonempty (GoldColumnCallback (F := F) job (job.jobs.get slot) world flow))
    (child : core.ops.function.FnMut S Std.Usize (core.result.Result Unit E)) (native : S)
    (compare : core.ops.function.FnMut C Unit (core.result.Result Bool E))
    (compareState : C) (incorrect : E) :
    KeySwitchChildReturnMatches target ctx work single memory world c job drive flag child native
      compare compareState incorrect := by
  obtain ⟨_, _, timeline, _, _, nativeReplay⟩ :=
    replayRayonBridgeEvents_refines (List.finRange job.jobs.length) minimum maximum len threads events
      flag drive bridgeReplay
  exact rayon_key_switch_child_return_verdict target ctx work single memory world c finished prepared
    constructorTables message block blowup constructed job enough completedWorkers drive flag timeline nativeReplay
    callbacks child native compare compareState incorrect

/-- At the worker fuel bound and the slice producer's defaults, the final
key-switch return needs no separate completion premise for the drain scheduler. -/
theorem rayon_slice_key_switch_child_return_verdict {M E F S C : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchExtraction.Context) (work : NativeGoldKeySwitchExtraction.Work)
    (memory : M) (world : InputIndexedOracle.World)
    (c : core.marker.Copy Std.U64)
    (finished : work.machine.inner.control = .finished [work.claim])
    (prepared : calibratedKeySwitchPrepare ctx work.tables work.claim = some work.terminal)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup =
      .ok work.terminal.source.parameters.code)
    (job : NativeGoldPcsWorkers.Prepared) (enough : job.jobs.length * (job.geometry.height + 1) ≤ ctx.workerFuel)
    (drive : RayonDrive (Fin job.jobs.length) E) (flag : Bool)
    (maximum len threads : Std.Usize)
    (covers : len.val ≤ maximum.val) (workers : 0 < threads.val)
    (events : List (List Bool × RayonBridgeEvent (Fin job.jobs.length) E))
    (bridgeReplay : replayRayonBridgeEvents (List.finRange job.jobs.length) 1#usize maximum len threads events =
      some (flag, drive))
    (callbacks : ∀ slot flow, (slot, flow) ∈ drive.completed →
      Nonempty (GoldColumnCallback (F := F) job (job.jobs.get slot) world flow))
    (child : core.ops.function.FnMut S Std.Usize (core.result.Result Unit E)) (native : S)
    (compare : core.ops.function.FnMut C Unit (core.result.Result Bool E))
    (compareState : C) (incorrect : E) :
    KeySwitchChildReturnMatches target ctx work (fun _ => CausalHashWorkerPool.drain) memory world c job drive flag child native
      compare compareState incorrect := by
  have replayed : replayRayonBridgeEvents (List.finRange job.jobs.length) 1#usize len len threads events =
      some (flag, drive) := by
    rwa [← replayRayonSliceBridgeEvents_eq _ maximum len threads events covers workers]
  have completed := CausalHashWorkerPool.drain_finishes ctx.workerFuel (NativeGoldPcsProgram.workers job)
    memory world ((NativeGoldColumnWorkerCost.single_pool_remaining_queries world job.geometry job.width
      job.random job.structured job.test job.evaluation job.root job.jobs).trans enough)
  exact rayon_bridge_key_switch_child_return_verdict target ctx work (fun _ => CausalHashWorkerPool.drain)
    memory world c finished prepared constructorTables message block blowup constructed job enough completed
    drive flag 1#usize len len threads events replayed callbacks child native compare compareState incorrect

/-- The slice replay and extracted finish establish the final key-switch
verdict from the child's actual return and the completed callback evidence. -/
theorem rayon_slice_key_switch_finished_claim_verdict {M E F S : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchExtraction.Context) (work : NativeGoldKeySwitchExtraction.Work)
    (memory : M) (world : InputIndexedOracle.World)
    (c : core.marker.Copy Std.U64)
    (finished : work.machine.inner.control = .finished [work.claim])
    (prepared : calibratedKeySwitchPrepare ctx work.tables work.claim = some work.terminal)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup =
      .ok work.terminal.source.parameters.code)
    (job : NativeGoldPcsWorkers.Prepared) (enough : job.jobs.length * (job.geometry.height + 1) ≤ ctx.workerFuel)
    (drive : RayonDrive (Fin job.jobs.length) E) (flag : Bool)
    (maximum len threads : Std.Usize)
    (covers : len.val ≤ maximum.val) (workers : 0 < threads.val)
    (events : List (List Bool × RayonBridgeEvent (Fin job.jobs.length) E))
    (bridgeReplay : replayRayonBridgeEvents (List.finRange job.jobs.length) 1#usize maximum len threads events =
      some (flag, drive))
    (callbacks : ∀ slot flow, (slot, flow) ∈ drive.completed →
      Nonempty (GoldColumnCallback (F := F) job (job.jobs.get slot) world flow))
    (child : core.ops.function.FnMut S Std.Usize (core.result.Result Unit E)) (native : S)
    (incorrect : E) :
    let call : NativeGoldRelationOpenings.Call := ⟨0, work.terminal.source, work.terminal.query,
      ctx.input.proof.extraction.value, ctx.input.proof.extraction.opening⟩
    let opening := call.context ctx.tables ctx.fieldFuel work.machine.inner.state.transcript
    (OracleProgram.run opening.prefix world).run.1 = .prepared job →
    (do let (returned, _) ← child.call_mut native 0#usize
        ok returned) = (do
          let workers ← drive.reduction.returned
          claim_compare.finish_claim statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
            (openingOutputCallback (preparedOpeningOutput opening.parameters opening.query c
              (batchNativeRow target opening.opening.evaluation)))
            workers () (batchNativeRow target opening.claimed) incorrect) →
    ctx.input.proof.coefficients.val[ctx.digits.val]? = some work.terminal.source.root ∧
      (statement.classical_child_calls child native 1#usize = ok (.Ok ()) ↔
        ∃ progress, (OracleProgram.run (calibratedKeySwitchAfterZero ctx work.tables work.machine
          (fun _ => CausalHashWorkerPool.drain) memory) world).run.1 = .verification work (.done progress)) := by
  intro call opening preparedOpening returned
  let mismatch := preparedOpeningMismatch opening.parameters opening.query c
    (batchNativeRow target opening.opening.evaluation) (batchNativeRow target opening.claimed)
  have correspondence := rayon_slice_key_switch_child_return_verdict target ctx work memory world c
    finished prepared constructorTables message block blowup constructed job enough drive flag
    maximum len threads covers workers events bridgeReplay callbacks child native
    (openingMismatchCallback (E := E) mismatch) () incorrect
  exact key_switch_child_of_prepared_comparison target ctx work (fun _ => CausalHashWorkerPool.drain)
    memory world c job drive flag child native incorrect correspondence preparedOpening returned

/-- The last key-switch call uses the extracted single-opening worker
and claim comparison, with the original query, value and coefficient root. -/
theorem key_switch_final_opening_replay {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchExtraction.Context) (single : NativeGoldPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (c : core.marker.Copy Std.U64)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress M)
    (computed : (OracleProgram.run (calibratedKeySwitchExtractionProgram ctx single memory) world).run.1 =
      .verification work (.done progress))
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok (ctx.input.parameters 0).code) :
    ∃ receipt : NativeGoldRelationOpenings.Receipt M, progress.receipts = [receipt] ∧
      receipt.call = ⟨0,work.terminal.source,work.terminal.query,ctx.input.proof.extraction.value,
        ctx.input.proof.extraction.opening⟩ ∧
      let opening := receipt.call.context ctx.tables ctx.fieldFuel receipt.before
      let replay := OracleProgram.run (singleOpeningProgram opening c
        (batchNativeRow target opening.opening.evaluation) (batchNativeRow target opening.claimed)
        single ctx.workerFuel receipt.memory) world
      replay.run.1 = .completed receipt.work receipt.completion ∧
      receipt.completion.status = .accepted receipt.after ∧
      replay.run.2 = (OracleProgram.run (NativeGoldPcsProgram.program opening single
        ctx.workerFuel receipt.memory) world).run.2 ∧
      replay.run.2.Sublist (OracleProgram.run (calibratedKeySwitchExtractionProgram ctx single memory) world).run.2 := by
  rw [calibrated_key_switch_extraction_program_exact] at computed ⊢
  obtain ⟨receipt,receipts,call,⟨accepted,verdict⟩,observed⟩ :=
    NativeGoldKeySwitchExtraction.initialized_opening_receipt ctx single memory world work progress computed
  have facts := NativeGoldKeySwitchExtraction.initialized ctx single memory world work progress computed
  let opening := receipt.call.context ctx.tables ctx.fieldFuel receipt.before
  have code : NativeGoldBlockCode.build constructorTables message block blowup = .ok opening.parameters.code := by
    change NativeGoldBlockCode.build constructorTables message block blowup = .ok receipt.call.source.parameters.code
    rw [call]
    change NativeGoldBlockCode.build constructorTables message block blowup = .ok work.terminal.source.parameters.code
    rwa [facts.2.2.1]
  have replay := single_opening_program_exact opening c
    (batchNativeRow target opening.opening.evaluation) (batchNativeRow target opening.claimed)
    (batchNativeWords _).symm (batchNativeWords _).symm constructorTables message block blowup code
    target single ctx.workerFuel receipt.memory world
  refine ⟨receipt,receipts,call,?_⟩
  dsimp only
  rw [replay]
  exact ⟨accepted,verdict,rfl,observed⟩

/-- The extracted final PCS call has the accepting verdict and ordered
observations recorded in the complete standard verifier execution. -/
theorem standard_final_opening_replay {M : Type} (target : System.Platform.numBits = 64)
    (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M)
    (world : InputIndexedOracle.World) (c : core.marker.Copy Std.U64)
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) (reached : NativeGoldKeySwitchProgram.Reached M)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress M)
    (accepted : (OracleProgram.run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup =
      .ok (ConstructedGoldClassicalAccumulatorEntry.parameters
        (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator 11).code) :
    let keySwitch := ConstructedGoldClassicalKeySwitchEntry.nativeContext
      (ConstructedGoldClassicalStandardEntry.original ctx) prior
    let extraction := NativeGoldKeySwitchProgram.extractionContext keySwitch reached
    ∃ receipt : NativeGoldRelationOpenings.Receipt M, progress.receipts = [receipt] ∧
      (let roots := extraction.input.proof.coefficients
       let co : Aeneas.Std.alloc.vec.Vec _ := ⟨roots.val, (parentWireSlice target roots).property⟩
       let d := Usize.ofNatCore extraction.digits.val
         (by simpa only [UScalarTy.Usize_numBits_eq, target] using extraction.digits.isLt)
       statement.key_switch_output_root co d = ok receipt.call.source.root) ∧
      let opening := receipt.call.context extraction.tables extraction.fieldFuel receipt.before
      let replay := OracleProgram.run (singleOpeningProgram opening c
        (batchNativeRow target opening.opening.evaluation) (batchNativeRow target opening.claimed)
        ctx.single extraction.workerFuel receipt.memory) world
      replay.run.1 = .completed receipt.work receipt.completion ∧
      receipt.completion.status = .accepted receipt.after ∧
      replay.run.2.Sublist (OracleProgram.run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2 := by
  intro keySwitch extraction
  have stages := ConstructedGoldClassicalKeySwitchEntry.program_origin
    (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior _ accepted
  have origin := NativeGoldKeySwitchProgram.program_origin keySwitch ctx.single ctx.batch
    prior.progress.memory world reached _ stages.2
  have extracted : (OracleProgram.run
      (calibratedKeySwitchExtractionProgram extraction ctx.single reached.completed.batches.memory) world).run.1 =
        .verification work (.done progress) := by
    rw [calibrated_key_switch_extraction_program_exact]
    exact origin.extraction
  obtain ⟨receipt,receipts,call,replayed,verdict,observed,_⟩ := key_switch_final_opening_replay target extraction
    ctx.single reached.completed.batches.memory world c work progress extracted constructorTables message block blowup constructed
  obtain ⟨full,fullReceipts,_,_,_,_,_,fullObserved⟩ :=
    standard_final_opening_receipt ctx memory world prior reached work progress accepted
  have same := (List.cons.inj (receipts.symm.trans fullReceipts)).1
  subst full
  refine ⟨receipt,receipts,?_,replayed,verdict,?_⟩
  · have final := NativeGoldKeySwitchExtraction.program_origin extraction ctx.single
      reached.completed.batches.memory world work (.done progress) origin.extraction
    have prepared : calibratedKeySwitchPrepare extraction work.tables work.claim = some work.terminal := by
      rw [calibrated_key_switch_prepare_exact]
      exact final.terminal
    dsimp only
    rw [call]
    exact calibrated_key_switch_prepared_output_root target extraction work.tables work.claim work.terminal prepared
  · rw [observed]
    exact fullObserved

open ConstructedGoldPbsExternalSetup ConstructedGoldPbsExternalVerifier in
/-- A successful joined return witnesses an accepting extracted final PCS
call whose observations occur in the decoded request's verifier trace. -/
theorem calibrated_joined_return_final_opening {M : Type} (target : System.Platform.numBits = 64)
    (trusted ctx : ConstructedGoldClassicalStandardEntry.Context M) (key : Key)
    (initial memory : M) (roots : Roots) (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World) (c : core.marker.Copy Std.U64)
    (pinned : roots.id = profileDigest profile)
    (decoded : (deploy trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial) roots).decode
      (input.val.map wireByte) = some (ctx, memory))
    (lengths : Std.Usize × Std.Usize)
    (returned : calibratedJoinedReturn target trusted key initial roots input profile world = ok (some lengths))
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup =
      .ok (ConstructedGoldClassicalAccumulatorEntry.parameters
        (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator 11).code) :
    ∃ (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) (reached : NativeGoldKeySwitchProgram.Reached M)
      (receipt : NativeGoldRelationOpenings.Receipt M),
      let keySwitch := ConstructedGoldClassicalKeySwitchEntry.nativeContext
        (ConstructedGoldClassicalStandardEntry.original ctx) prior
      let extraction := NativeGoldKeySwitchProgram.extractionContext keySwitch reached
      (let commitments := extraction.input.proof.coefficients
       let co : Aeneas.Std.alloc.vec.Vec _ := ⟨commitments.val, (parentWireSlice target commitments).property⟩
       let d := Usize.ofNatCore extraction.digits.val
         (by simpa only [UScalarTy.Usize_numBits_eq, target] using extraction.digits.isLt)
       statement.key_switch_output_root co d = ok receipt.call.source.root) ∧
      let opening := receipt.call.context extraction.tables extraction.fieldFuel receipt.before
      let replay := OracleProgram.run (singleOpeningProgram opening c
        (batchNativeRow target opening.opening.evaluation) (batchNativeRow target opening.claimed)
        ctx.single extraction.workerFuel receipt.memory) world
      replay.run.1 = .completed receipt.work receipt.completion ∧
      receipt.completion.status = .accepted receipt.after ∧
      replay.run.2.Sublist (OracleProgram.run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2 := by
  classical
  have responseAccepted :=
    (calibrated_joined_return_iff target trusted key initial roots input profile world pinned).mp ⟨lengths,returned⟩
  have accepted : ConstructedGoldPbsExperiment.Accepted ctx memory world := by
    simp only [response, decoded] at responseAccepted
    have verified : passes trusted.bundle ctx memory world :=
      @of_decide_eq_true _ (Classical.propDecidable _) responseAccepted
    exact verified.2.2.2
  obtain ⟨prior,reached,work,progress,ran⟩ := accepted
  obtain ⟨receipt,_,commitment,replayed,verdict,observed⟩ := standard_final_opening_replay target ctx memory
    world c prior reached work progress ran constructorTables message block blowup constructed
  exact ⟨prior,reached,receipt,commitment,replayed,verdict,observed⟩

/-- Malformed opening dimensions reject before transcript binding, challenge
sampling or scheduling, so the entire run emits an empty oracle log. -/
theorem single_opening_shape_rejection {Memory : Type} (ctx : NativeGoldPcsExecution.Context)
    (g : NativeBrakedownParameters.Geometry)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description ctx.parameters = some g)
    (target : System.Platform.numBits = 64) (malformed : ¬ NativeGoldPcsOpening.Spec g ctx.parameters.queries ctx.opening)
    (c : core.marker.Copy Std.U64) (response value : Slice Std.U64)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (fuel : Nat) (memory : Memory) (world : InputIndexedOracle.World) :
    (OracleProgram.run (singleOpeningProgram ctx c response value choose fuel memory) world).run =
      (.prefix (.prefix (.prefix (.rejected (.prelude .proofShape)))),[]) := by
  have bad : NativeGoldPcsOpening.check g ctx.parameters.queries ctx.opening = false := Bool.eq_false_iff.mpr (fun pass => malformed ((NativeGoldPcsOpening.check_iff _ _ _).mp pass))
  simp only [singleOpeningProgram,singleOpeningPrefix,singleOpeningPrelude,single_code_description_exact,built,opening_dimensions_pass ctx g built target,bad]
  rfl

/-- A bad query length, value length or matrix rejects before context hashing. -/
theorem single_opening_binding_rejection {Memory : Type} (ctx : NativeGoldPcsExecution.Context)
    (g : NativeBrakedownParameters.Geometry)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description ctx.parameters = some g)
    (target : System.Platform.numBits = 64) (shape : NativeGoldPcsOpening.Spec g ctx.parameters.queries ctx.opening)
    (invalid : NativeGoldPcsBinding.check ctx.parameters ctx.query ctx.claimed = false)
    (c : core.marker.Copy Std.U64) (response value : Slice Std.U64)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (fuel : Nat) (memory : Memory) (world : InputIndexedOracle.World) :
    (OracleProgram.run (singleOpeningProgram ctx c response value choose fuel memory) world).run =
      (.prefix (.prefix (.prefix (.rejected (.prelude .binding)))),[]) := by
  have pass := (NativeGoldPcsOpening.check_iff _ _ _).mpr shape
  simp only [singleOpeningProgram,singleOpeningPrefix,singleOpeningPrelude,single_code_description_exact,built,opening_dimensions_pass ctx g built target,
    pass,singleBindingProgram,single_binding_check ctx target,invalid]
  rfl

/-- The parent callback consumes the two actual digests in chunk order. -/
theorem merkle_children_pair {T : Type} (chunk : Slice T) (left right : T)
    (pair : chunk.val = [left,right]) :
    statement.merkle_children chunk = ok (left,right) := by
  have two : chunk.val.length = 2 := by simp [pair]
  obtain ⟨l,loadL,valL⟩ := WP.spec_imp_exists (Slice.index_usize_spec chunk 0#usize
    (by change 0 < chunk.val.length; omega))
  obtain ⟨r,loadR,valR⟩ := WP.spec_imp_exists (Slice.index_usize_spec chunk 1#usize
    (by change 1 < chunk.val.length; omega))
  have lval : l = left := by simpa [pair] using valL
  have rval : r = right := by simpa [pair] using valR
  simp only [statement.merkle_children,loadL,loadR,lval,rval,bind_tc_ok]

/-- Any completed native layers with the recorded leaves and adjacent
pair callbacks give the modeled setup commitment in the same oracle world. -/
theorem merkle_layer_commitment (w : InputIndexedOracle.World) {h : ℕ}
    (payload : Fin (2^h) → NativeLookupRequestWire.Row) (nodes : ℕ → ℕ → NativeRootMessage.Digest)
    (leaves : ∀ i : Fin (2^h), nodes 0 i = InputIndexedOracle.sha512 w
      (columnDomainBytes ++ NativeLookupRequestWire.rowCodec.encode (payload i)))
    (parents : ∀ k i, (i+1)*2^(k+1) ≤ 2^h →
      ∃ chunk : Slice NativeRootMessage.Digest, chunk.val = [nodes k (2*i),nodes k (2*i+1)] ∧
        (do let (l,r) ← statement.merkle_children chunk
            ok (InputIndexedOracle.sha512 w (NativeGoldColumnAuthentication.nodeInput l r))) =
          ok (nodes (k+1) i)) :
    nodes h 0 = ConstructedGoldPbsSetup.commitment w payload := by
  apply ConstructedGoldPbsMerkleLayers.completed_layers_root w payload nodes
  · exact leaves
  · intro k i valid
    obtain ⟨chunk,pair,hashed⟩ := parents k i valid
    rw [merkle_children_pair _ _ _ pair] at hashed
    exact (Result.ok.inj hashed).symm

private theorem shared_leaf_layer_count (h : Nat) :
    1 + ((List.range h).map (fun k => 2^h / 2^(k+1))).sum = 2^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    have shift (k : Nat) : 2^(h+1) / 2^(k+1+1) = 2^h / 2^(k+1) := by
      rw [pow_succ 2 h,pow_succ 2 (k+1),Nat.mul_div_mul_right _ _ (by decide : 0 < 2)]
    have first : 2^(h+1) / 2 = 2^h := by simp [pow_succ]
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    simp only [Function.comp_def,shift,Nat.zero_add,pow_one,first]
    rw [pow_succ]
    omega

open FormalProof4FHE.HasteBoots ConstructedGoldPbsMerkleLayers InputIndexedOracle in
/-- The shared-leaf branch charges one leaf query plus every internal
parent callback, including repeated inputs at a single level. -/
theorem shared_leaf_hash_count (w : World) (h : Nat) (leaf : NativeRootMessage.Digest)
    (leafEvent : NativeTranscript.Observation) (jobs : Nat → List Nat)
    (covers : ∀ n, (jobs n).Perm (List.range n)) :
    (leafEvent :: parentHistory w (fun _ => leaf) h jobs).length = 2^h := by
  have size (n : Nat) : (jobs n).length = n := (covers n).length_eq.trans List.length_range
  simpa only [List.length_cons,parentHistory,List.length_flatMap,List.map_map,Function.comp_def,
    List.length_map,size,Nat.add_comm 1] using shared_leaf_layer_count h

open FormalProof4FHE.HasteBoots ConstructedGoldPbsMerkleLayers NativeGoldColumnAuthentication
  ConstructedGoldPbsExternalSetup InputIndexedOracle in
/-- A world agreeing with each observed leaf and parent hash replays the
modeled commitment even when the callbacks were scheduled in a different order. -/
theorem scheduled_root_replay (w other : World) {h : Nat} (payload : Fin (2^h) → NativeLookupRequestWire.Row)
    (leafHistory : List NativeTranscript.Observation) (jobs : Nat → List Nat)
    (covers : ∀ n, (jobs n).Perm (List.range n))
    (seen : ∀ i, NativeTranscript.Observation.hash (leafInput (payload i))
      (List.ofFn (sha512 w (leafInput (payload i)))) ∈ leafHistory)
    (leaf : Nat → NativeRootMessage.Digest) (atLeaf : ∀ i : Fin (2^h), leaf i = sha512 w (leafInput (payload i)))
    (consistent : ObservationReplay.Agrees other (leafHistory ++ parentHistory w leaf h jobs)) :
    (OracleProgram.run (rootProgram payload) other).run =
      (OracleProgram.run (rootProgram payload) w).run := by
  apply (OracleProgram.run_replay _).replay w other
  rw [root_run]
  have hashed := scheduled_history_hashed w leafHistory payload leaf jobs covers atLeaf seen
  intro entry member
  obtain ⟨q,visited,rfl⟩ := List.mem_map.mp member
  exact consistent _ (hashed q visited)

open FormalProof4FHE.HasteBoots ConstructedGoldPbsMerkleLayers NativeGoldColumnAuthentication
  ConstructedGoldPbsExternalSetup InputIndexedOracle in
/-- One observed leaf hash suffices to replay the full modeled commitment
when every column has that payload. Parent callbacks may run in any order
within each layer. The native and modeled logs may have different lengths. -/
theorem shared_leaf_root_replay (w other : World) (h : Nat) (row : NativeLookupRequestWire.Row)
    (jobs : Nat → List Nat) (covers : ∀ n, (jobs n).Perm (List.range n))
    (consistent : ObservationReplay.Agrees other
      (.hash (leafInput row) (List.ofFn (sha512 w (leafInput row))) ::
        parentHistory w (fun _ => sha512 w (leafInput row)) h jobs)) :
    let payload := fun _ : Fin (2^h) => row
    (OracleProgram.run (rootProgram payload) other).run =
      (OracleProgram.run (rootProgram payload) w).run := by
  exact scheduled_root_replay w other _ [_] jobs covers (fun _ => List.mem_cons_self)
    (fun _ => sha512 w (leafInput row)) (fun _ => rfl) consistent


open FormalProof4FHE.HasteBoots NativeFieldRepresentation NativeFields in
/-- Gather either commitment branch and serialize the two column hash updates. -/
def gatherColumnLeafInput (encoded : Slice Std.U64) (rows stride column block : Std.Usize)
    (tableZero : Bool) : Result InputIndexedOracle.Input :=
    let raw := encoded.val.map wireWord
    let guarded := raw.all fun w => decide (w.val < goldilocksModulus ∧ goldValue w = goldValue 0)
    let gather :=
      if tableZero && guarded then ok (List.replicate (rows.val*block.val) (wireWord (0#u64))) else do
        let words ← directColumnReads encoded rows stride column block (List.range rows.val).attach
        ok (words.map wireWord)
    (do let gathered ← gather
        if fits : gathered.length < 2^64 then
          ok (NativeFieldWire.columnDomain ++
            (bindingStoredWord ⟨gathered.length,fits⟩ ++ gathered.flatMap bindingStoredWord))
        else fail .arrayOutOfBounds)

open FormalProof4FHE.HasteBoots NativeBrakedownContext NativeGoldBlockCode
  NativeFieldRepresentation NativeFields ConstructedGoldPbsSetupExists in
/-- The native column gather and the two pinned byte updates supply exactly
the verifier's Merkle leaf input. -/
theorem calibrated_column_leaf_input (p : Parameters Stored)
    (capacity : 2^p.leftVariables.val*p.width.val*p.code.blockWidth.val < 2^64)
    (table : Fin (2^p.leftVariables.val) → Fin p.code.messageLength.val → Fin p.width.val → Goldilocks)
    (pos : Fin (2^logSize p.code)) (encoded : Slice Std.U64) (rows stride column block : Std.Usize)
    (rowCount : rows.val = 2^p.leftVariables.val*p.width.val)
    (width : block.val = p.code.blockWidth.val) (positive : 0 < block.val) (atColumn : column.val = pos.val)
    (strideSize : stride.val = 2^logSize p.code * block.val) (extent : encoded.length = rows.val * stride.val)
    (cell : ∀ (r : Fin rows.val) (c : Fin block.val) (src : r.val*stride.val+column.val*block.val+c.val < encoded.length),
      wireWord (encoded.val[r.val*stride.val+column.val*block.val+c.val]'src) =
        word (encodedCell p table pos (r.val/p.width.val) (r.val%p.width.val) c.val))
    (tableZero : Bool) :
    gatherColumnLeafInput encoded rows stride column block tableZero =
      ok (NativeGoldColumnAuthentication.leafInput (encodedPayload p capacity table pos)) := by
  have gathered := calibrated_column_encoded_payload p capacity table pos encoded rows stride column block
    rowCount width positive atColumn strideSize extent cell tableZero
  unfold gatherColumnLeafInput
  dsimp only at gathered ⊢
  rw [gathered,bind_tc_ok,dite_eq_left (encodedPayload p capacity table pos).property]
  exact congrArg Result.ok (column_hash_input_of_payload
    (encodedPayload p capacity table pos) (encodedPayload p capacity table pos) rfl)

open FormalProof4FHE.HasteBoots NativeBrakedownContext NativeGoldBlockCode
  NativeFieldRepresentation NativeFields ConstructedGoldPbsSetupExists in
/-- The tiled worker copies the complete payload and supplies the same
serialized leaf input as the verifier. -/
theorem calibrated_tiled_column_leaf_input (p : Parameters Stored)
    (copy : core.marker.Copy Std.U64) (encoded : Slice Std.U64)
    (rows stride block cells length tile : Std.Usize)
    (capacity : 2^p.leftVariables.val*p.width.val*p.code.blockWidth.val < 2^64)
    (table : Fin (2^p.leftVariables.val) → Fin p.code.messageLength.val → Fin p.width.val → Goldilocks)
    (pos : Fin (2^logSize p.code)) (tilePositive : 0 < tile.val) (blockPositive : 0 < block.val)
    (rowCount : rows.val = 2^p.leftVariables.val*p.width.val)
    (blockSize : block.val = p.code.blockWidth.val) (lengthSize : length.val = 2^logSize p.code)
    (strideSize : stride.val = length.val*block.val) (width : cells.val = rows.val*block.val)
    (encodedSize : encoded.length = rows.val*stride.val)
    (cell : ∀ (r : Fin rows.val) (c : Fin block.val) (src : r.val*stride.val+pos.val*block.val+c.val < encoded.length),
      wireWord (encoded.val[r.val*stride.val+pos.val*block.val+c.val]'src) =
        word (encodedCell p table pos (r.val/p.width.val) (r.val%p.width.val) c.val)) :
    ∃ (first count : Std.Usize) (scratch out : Slice Std.U64) (actual : NativeLookupRequestWire.Row),
      first.val = pos.val / tile.val * tile.val ∧
      count.val = min tile.val (length.val-first.val) ∧
      scratch.val = List.replicate (count.val*cells.val) (0#u64) ∧
      tileCopies copy encoded stride first block cells scratch (tileWordJobs rows count) = ok out ∧
      actual.val = (out.val.slice ((pos.val%tile.val)*cells.val)
        ((pos.val%tile.val)*cells.val+cells.val)).map wireWord ∧
      NativeFieldWire.columnDomain ++
        (bindingStoredWord ⟨actual.val.length,actual.property⟩ ++ actual.val.flatMap bindingStoredWord) =
        NativeGoldColumnAuthentication.leafInput (encodedPayload p capacity table pos) := by
  let leaf : Fin length.val := Fin.cast lengthSize.symm pos
  obtain ⟨first,count,scratch,out,start,countSize,allocated,run,read⟩ :=
    tile_worker_at_leaf copy (0#u64) encoded rows stride block cells length tile leaf tilePositive blockPositive
      strideSize width encodedSize
  let raw := (out.val.slice ((pos.val%tile.val)*cells.val) ((pos.val%tile.val)*cells.val+cells.val)).map wireWord
  have data : raw = List.ofFn (fun i : Fin cells.val => wireWord
      encoded.val[(i.val/block.val)*stride.val+pos.val*block.val+i.val%block.val]!) := by
    simpa only [raw,leaf,Fin.val_cast,List.map_ofFn,Function.comp_def] using congrArg (List.map wireWord) read
  have same : raw = (encodedPayload p capacity table pos).val := by
    rw [data]
    have countEq : cells.val = 2^p.leftVariables.val*p.width.val*p.code.blockWidth.val := by
      rw [width,rowCount,blockSize]
    apply List.ext_getElem
    · simp [countEq]
    · intro i lhs rhs
      have iBound : i < cells.val := by simpa only [List.length_ofFn] using lhs
      have rowIn : i/block.val < rows.val :=
        (Nat.div_lt_iff_lt_mul blockPositive).mpr (width ▸ iBound)
      have laneIn : i%block.val < block.val := Nat.mod_lt _ blockPositive
      have posIn : pos.val < length.val := lengthSize.symm ▸ pos.isLt
      have rowEnd := Nat.mul_le_mul_right stride.val (Nat.succ_le_of_lt rowIn)
      have colEnd := Nat.mul_le_mul_right block.val (Nat.succ_le_of_lt posIn)
      rw [Nat.succ_mul,← encodedSize] at rowEnd
      rw [Nat.succ_mul,← strideSize] at colEnd
      have src : i/block.val*stride.val+pos.val*block.val+i%block.val < encoded.length := by omega
      rw [List.getElem_ofFn,getElem!_pos encoded.val _ src]
      simp only [encodedPayload,Subtype.coe_mk,List.getElem_ofFn]
      simpa only [← blockSize] using cell ⟨i/block.val,rowIn⟩ ⟨i%block.val,laneIn⟩ src
  let actual : NativeLookupRequestWire.Row := ⟨raw,same.symm ▸ (encodedPayload p capacity table pos).property⟩
  refine ⟨first,count,scratch,out,actual,start,countSize,allocated,run,rfl,?_⟩
  exact column_hash_input_of_payload actual (encodedPayload p capacity table pos) same

open FormalProof4FHE.HasteBoots InputIndexedOracle in
/-- The two hash updates observed after the native tile worker copies a column. -/
def TiledColumnInput (copy : core.marker.Copy Std.U64) (encoded : Slice Std.U64)
    (rows stride block cells length tile : Std.Usize) (pos : Nat) (input : Input) : Prop :=
  ∃ (first count : Std.Usize) (scratch out : Slice Std.U64) (actual : NativeLookupRequestWire.Row),
    first.val = pos/tile.val*tile.val ∧
    count.val = min tile.val (length.val-first.val) ∧
    scratch.val = List.replicate (count.val*cells.val) (0#u64) ∧
    tileCopies copy encoded stride first block cells scratch (tileWordJobs rows count) = ok out ∧
    actual.val = (out.val.slice ((pos%tile.val)*cells.val) ((pos%tile.val)*cells.val+cells.val)).map wireWord ∧
    input = NativeFieldWire.columnDomain ++
      (bindingStoredWord ⟨actual.val.length,actual.property⟩ ++ actual.val.flatMap bindingStoredWord)

open FormalProof4FHE.HasteBoots InputIndexedOracle in
theorem tiled_column_input_unique (copy : core.marker.Copy Std.U64) (encoded : Slice Std.U64)
    (rows stride block cells length tile : Std.Usize) (pos : Nat) (input other : Input)
    (seen : TiledColumnInput copy encoded rows stride block cells length tile pos input)
    (again : TiledColumnInput copy encoded rows stride block cells length tile pos other) :
    input = other := by
  obtain ⟨first,count,scratch,out,actual,hFirst,hCount,hScratch,run,hWords,bytes⟩ := seen
  obtain ⟨first',count',scratch',out',actual',hFirst',hCount',hScratch',run',hWords',bytes'⟩ := again
  have sameFirst : first' = first := UScalar.eq_of_val_eq (hFirst'.trans hFirst.symm)
  subst first'
  have sameCount : count' = count := UScalar.eq_of_val_eq (hCount'.trans hCount.symm)
  subst count'
  have sameScratch : scratch' = scratch := Subtype.ext (hScratch'.trans hScratch.symm)
  subst scratch'
  have sameOut : out' = out := Result.ok.inj (run'.symm.trans run)
  subst out'
  have sameRow : actual' = actual := Subtype.ext (hWords'.trans hWords.symm)
  subst actual'
  exact bytes.trans bytes'.symm

open FormalProof4FHE.HasteBoots NativeBrakedownContext NativeGoldBlockCode
  NativeFieldRepresentation NativeFields ConstructedGoldPbsSetupExists InputIndexedOracle in
theorem calibrated_tiled_observed_leaf_input (p : Parameters Stored)
    (copy : core.marker.Copy Std.U64) (encoded : Slice Std.U64)
    (rows stride block cells length tile : Std.Usize)
    (capacity : 2^p.leftVariables.val*p.width.val*p.code.blockWidth.val < 2^64)
    (table : Fin (2^p.leftVariables.val) → Fin p.code.messageLength.val → Fin p.width.val → Goldilocks)
    (pos : Fin (2^logSize p.code)) (tilePositive : 0 < tile.val) (blockPositive : 0 < block.val)
    (rowCount : rows.val = 2^p.leftVariables.val*p.width.val)
    (blockSize : block.val = p.code.blockWidth.val) (lengthSize : length.val = 2^logSize p.code)
    (strideSize : stride.val = length.val*block.val) (width : cells.val = rows.val*block.val)
    (encodedSize : encoded.length = rows.val*stride.val)
    (cell : ∀ (r : Fin rows.val) (c : Fin block.val) (src : r.val*stride.val+pos.val*block.val+c.val < encoded.length),
      wireWord (encoded.val[r.val*stride.val+pos.val*block.val+c.val]'src) =
        word (encodedCell p table pos (r.val/p.width.val) (r.val%p.width.val) c.val))
    (input : Input) (seen : TiledColumnInput copy encoded rows stride block cells length tile pos.val input) :
    input = NativeGoldColumnAuthentication.leafInput (encodedPayload p capacity table pos) := by
  obtain ⟨first,count,scratch,out,actual,start,countSize,allocated,run,words,bytes⟩ :=
    calibrated_tiled_column_leaf_input p copy encoded rows stride block cells length tile capacity table pos
      tilePositive blockPositive rowCount blockSize lengthSize strideSize width encodedSize cell
  exact tiled_column_input_unique copy encoded rows stride block cells length tile pos.val input _ seen
    ⟨first,count,scratch,out,actual,start,countSize,allocated,run,words,bytes.symm⟩

open FormalProof4FHE.HasteBoots ConstructedGoldPbsMerkleLayers NativeGoldColumnAuthentication
  ConstructedGoldPbsExternalSetup InputIndexedOracle in
/-- Hashing each column once in any order supplies every modeled leaf observation. -/
theorem direct_leaf_root_replay (w other : World) {h : Nat}
    (payload : Fin (2^h) → NativeLookupRequestWire.Row) (order : List (Fin (2^h)))
    (each : order.Perm (List.finRange (2^h))) (jobs : Nat → List Nat)
    (covers : ∀ n, (jobs n).Perm (List.range n))
    (leaf : Nat → NativeRootMessage.Digest)
    (atLeaf : ∀ i : Fin (2^h), leaf i = sha512 w (leafInput (payload i)))
    (consistent : ObservationReplay.Agrees other
      (order.map (fun i => .hash (leafInput (payload i)) (List.ofFn (leaf i))) ++
        parentHistory w leaf h jobs)) :
    (OracleProgram.run (rootProgram payload) other).run =
      (OracleProgram.run (rootProgram payload) w).run := by
  apply scheduled_root_replay w other payload _ jobs covers _ leaf atLeaf consistent
  intro i
  exact List.mem_map.mpr ⟨i, each.mem_iff.mpr (List.mem_finRange i), by rw [atLeaf]⟩


open FormalProof4FHE.HasteBoots ConstructedGoldPbsMerkleLayers InputIndexedOracle in
/-- The ordinary column schedule records one hash per leaf and one per internal node. -/
theorem direct_leaf_hash_count (w : World) (h : Nat) (leaf : Nat → NativeRootMessage.Digest)
    (event : Fin (2^h) → NativeTranscript.Observation) (order : List (Fin (2^h)))
    (each : order.Perm (List.finRange (2^h))) (jobs : Nat → List Nat)
    (covers : ∀ n, (jobs n).Perm (List.range n)) :
    (order.map event ++ parentHistory w leaf h jobs).length = 2^(h+1) - 1 := by
  have size (n : Nat) : (jobs n).length = n := (covers n).length_eq.trans List.length_range
  have leaves : order.length = 2^h := by simpa using each.length_eq
  have parents := shared_leaf_layer_count h
  simp only [List.length_append,List.length_map,leaves,parentHistory,List.length_flatMap,
    size,pow_succ 2 h]
  omega


/-- Callback evidence for one completed parallel hash traversal. -/
def CompletedHashDrive {J : Type} (assigned chronological : List J) : Prop :=
  ∃ (flag : Bool) (drive : RayonDrive J Empty), RayonRun assigned flag drive ∧
    drive.finished flag ∧ drive.CallbackOrder chronological

private theorem CompletedHashDrive.perm {J : Type} {assigned chronological : List J}
    (drive : CompletedHashDrive assigned chronological) : chronological.Perm assigned := by
  obtain ⟨_,d,run,done,order⟩ := drive
  apply rayon_callback_order_perm run done _ order
  apply (rayon_reduction_success d.reduction).mpr
  intro item _
  cases item with
  | Continue => rfl
  | Break e => exact e.elim

/-- The pinned ordinary commitment's scratch-size rule, in scalar bytes. -/
def commitmentTileSize (length columnBytes : Nat) : Nat :=
  let limit := min 8 (max 1 (32768/columnBytes))
  if 128 ≤ length then 2^Nat.log2 limit else 1

open FormalProof4FHE.HasteBoots NativeGoldBlockCode NativeBrakedownCalibration
  ClassicalGoldDescriptor ClassicalGoldRoleBundle in
/-- Every retained calibrated role takes the ordinary single-column path
when the shared-zero branch is not selected. -/
theorem calibrated_stage_commitment_tile (bundle : Bundle) (stage : Stage) :
    let p := parameters bundle stage
    commitmentTileSize p.code.blocks.val (2^p.leftVariables.val*p.width.val*p.code.blockWidth.val*8) = 1 := by
  let index := roleIndex stage
  let role := calibrationRole index
  let entry := ClassicalGoldRoleBundle.entry bundle index
  have good := entry_good bundle index
  have built := ConstructedGoldTargets.entry_build entry good
  have code := build_spec _ _ _ _ _ built
  have log := (NativeGoldBlockCodeMeaning.constructor_log _ _ _ _ _ built).2
  have admission := prepared_admitted bundle.specification bundle.plans bundle.prepared bundle.accepted
  have policy := (ConstructedGoldTargets.admitted_iff _ _ _).mp (admitted_at bundle.plans admission index)
  have block : entry.initialized.parameters.code.blockWidth.val = 4 := by
    rw [code.blockEq]
    rw [entry_request bundle index]
    exact policy.block
  have height : logSize entry.initialized.parameters.code = NativeBrakedownCalibration.height .goldilocks role :=
    (target bundle index).compatible.height
  obtain ⟨_,width,left,_⟩ := stage_geometry bundle stage
  change commitmentTileSize entry.initialized.parameters.code.blocks.val
    (2^entry.initialized.parameters.leftVariables.val*entry.initialized.parameters.width.val*
      entry.initialized.parameters.code.blockWidth.val*8) = 1
  rw [log,block,height]
  change commitmentTileSize (2^NativeBrakedownCalibration.height .goldilocks role)
    (2^(parameters bundle stage).leftVariables.val*(parameters bundle stage).width.val*4*8) = 1
  rw [width,left]
  have exactRole (i : Fin 4) : commitmentTileSize (2^NativeBrakedownCalibration.height .goldilocks (calibrationRole i))
      (2^NativeBrakedownCalibration.left .goldilocks (calibrationRole i)*
        testWidth .goldilocks (calibrationRole i)*4*8) = 1 := by
    fin_cases i <;> decide
  exact exactRole index

/-- Global leaf positions hashed sequentially within one tile. -/
def tileLeafIndices (length tile group : Nat) : List Nat :=
  (List.range (min tile (length-group*tile))).map (fun column => group*tile+column)

theorem tile_leaf_prefix (length tile groups : Nat) :
    (List.range groups).flatMap (tileLeafIndices length tile) =
      List.range (min length (groups*tile)) := by
  induction groups with
  | zero => simp
  | succ groups ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,Nat.succ_mul]
    by_cases covered : length ≤ groups*tile
    · have coveredMore : length ≤ groups*tile+tile := by omega
      simp [tileLeafIndices,Nat.min_eq_left covered,Nat.min_eq_left coveredMore,Nat.sub_eq_zero_of_le covered]
    · have before : groups*tile ≤ length := by omega
      have total : min length (groups*tile+tile) = groups*tile+min tile (length-groups*tile) := by omega
      rw [Nat.min_eq_right before,total,List.range_add]
      rfl

/-- Ceiling division used by the native mutable tile iterator. -/
def tileGroupCount (length tile : Nat) : Nat :=
  (length+(tile-1))/tile

theorem tile_group_count_covers (length tile : Nat) (positive : 0 < tile) :
    length ≤ tileGroupCount length tile*tile := by
  have split := Nat.div_add_mod' (length+(tile-1)) tile
  have remainder := Nat.mod_lt (length+(tile-1)) positive
  unfold tileGroupCount
  omega

/-- A completed tile drive supplies a permutation of the physical leaf
positions, even when the final tile is shorter than the tile width. -/
theorem tiled_hash_order_perm {length tile groups : Nat} (covers : length ≤ groups*tile)
    (chronological : List Nat) (drive : CompletedHashDrive (List.range groups) chronological)
    (order : List (Fin length))
    (positions : order.map Fin.val = chronological.flatMap (tileLeafIndices length tile)) :
    order.Perm (List.finRange length) := by
  have indices : (List.finRange length).map Fin.val = List.range length := by
    apply List.ext_getElem
    · simp
    · intros
      simp
  apply (List.map_perm_map_iff (f := Fin.val) Fin.val_injective).mp
  have grouped := tile_leaf_prefix length tile groups
  rw [Nat.min_eq_left covers] at grouped
  rw [positions,indices,← grouped]
  exact drive.perm.flatMap_right (tileLeafIndices length tile)

open ConstructedGoldPbsMerkleLayers InputIndexedOracle in
private theorem completed_parent_schedule (w : World) (h : Nat) (leaf : Nat → NativeRootMessage.Digest)
    (jobs : Nat → List Nat)
    (parents : ∀ k < h, CompletedHashDrive (List.range (2^h / 2^(k+1))) (jobs (2^h / 2^(k+1)))) :
    ∃ schedule : Nat → List Nat, (∀ n, (schedule n).Perm (List.range n)) ∧
      parentHistory w leaf h jobs = parentHistory w leaf h schedule := by
  let widths := (List.range h).map (fun k => 2^h / 2^(k+1))
  let schedule := fun n => if n ∈ widths then jobs n else List.range n
  have covers (n : Nat) : (schedule n).Perm (List.range n) := by
    simp only [schedule]
    split
    next hn =>
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hn
      exact (parents k (List.mem_range.mp hk)).perm
    next => exact .refl _
  have visited : parentHistory w leaf h jobs = parentHistory w leaf h schedule := by
    unfold parentHistory
    simp only [List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro k hk
    have hw : 2^h / 2^(k+1) ∈ widths := List.mem_map.mpr ⟨k,hk,rfl⟩
    simp [schedule,hw]
  exact ⟨schedule,covers,visited⟩

open FormalProof4FHE.HasteBoots ClosedByteMachineRootBudget NativeParentLedgerPools in
private theorem commitment_input_work_of_fixed_size (history : List NativeTranscript.Observation) (bytes : Nat)
    (fixed : ∀ event ∈ history, (inputOf event).length = bytes) :
    inputWork history = history.length*bytes := by
  induction history with
  | nil => simp [inputWork]
  | cons event rest ih =>
    have head := fixed event List.mem_cons_self
    have tail := ih (fun e mem => fixed e (List.mem_cons_of_mem _ mem))
    change (inputOf event).length+inputWork rest = (rest.length+1)*bytes
    rw [head,tail,Nat.succ_mul,Nat.add_comm]

open FormalProof4FHE.HasteBoots ConstructedGoldPbsMerkleLayers InputIndexedOracle in
theorem completed_parent_hash_count (w : World) (h : Nat) (leaf : Nat → NativeRootMessage.Digest)
    (jobs : Nat → List Nat)
    (parents : ∀ k < h, CompletedHashDrive (List.range (2^h / 2^(k+1))) (jobs (2^h / 2^(k+1)))) :
    (parentHistory w leaf h jobs).length = 2^h-1 := by
  obtain ⟨schedule,covers,visited⟩ := completed_parent_schedule w h leaf jobs parents
  have widths (n : Nat) : (schedule n).length = n := (covers n).length_eq.trans List.length_range
  have expected := shared_leaf_layer_count h
  rw [visited]
  simp only [parentHistory,List.length_flatMap,List.length_map,widths]
  omega

open FormalProof4FHE.HasteBoots ConstructedGoldPbsMerkleLayers NativeGoldColumnAuthentication
  InputIndexedOracle ClosedByteMachineRootBudget NativeParentLedgerPools in
/-- The byte charge of any completed commitment uses the actual leaf
preimage lengths and exactly 128 bytes for each internal hash. -/
theorem completed_commitment_input_work (w : World) {J : Type} (order : List J)
    (input : J → Input) (digest : J → NativeRootMessage.Digest)
    (h : Nat) (leaf : Nat → NativeRootMessage.Digest) (jobs : Nat → List Nat)
    (parents : ∀ k < h, CompletedHashDrive (List.range (2^h / 2^(k+1))) (jobs (2^h / 2^(k+1)))) :
    let history := order.map (fun i => NativeTranscript.Observation.hash (input i) (List.ofFn (digest i))) ++
      parentHistory w leaf h jobs
    inputWork history = (order.map fun i => (input i).length).sum + (2^h-1)*128 := by
  obtain ⟨schedule,covers,visited⟩ := completed_parent_schedule w h leaf jobs parents
  have fixed : ∀ event ∈ parentHistory w leaf h schedule, (inputOf event).length = 128 := by
    intro event member
    obtain ⟨k,_,atLayer⟩ := List.mem_flatMap.mp member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp atLayer
    simp [inputOf,nodeInput,NativeRootMessage.Digest]
  have count := completed_parent_hash_count w h leaf jobs parents
  have internal := commitment_input_work_of_fixed_size _ 128 fixed
  rw [← visited,count] at internal
  dsimp only
  rw [inputWork_append,internal]
  simp only [inputWork,List.map_map,Function.comp_def,inputOf]

open FormalProof4FHE.HasteBoots ConstructedGoldPbsMerkleLayers InputIndexedOracle
  ClosedByteMachineRootBudget in
/-- Upper bound for a completed setup commitment, covering both one recorded
shared leaf and the complete ordinary leaf schedule. -/
theorem completed_commitment_volume (w : World) {J : Type} (order : List J)
    (input : J → Input) (digest : J → NativeRootMessage.Digest)
    (h : Nat) (leaf : Nat → NativeRootMessage.Digest) (jobs : Nat → List Nat)
    (parents : ∀ k < h, CompletedHashDrive (List.range (2^h / 2^(k+1))) (jobs (2^h / 2^(k+1))))
    (leafCount : order.length ≤ 2^h) (leafSize : ∀ i ∈ order, (input i).length ≤ 73760) :
    let history := order.map (fun i => NativeTranscript.Observation.hash (input i) (List.ofFn (digest i))) ++
      parentHistory w leaf h jobs
    history.length + inputWork history ≤ 2^h*73761+(2^h-1)*129 := by
  have leafBytes (items : List J) (bounded : ∀ i ∈ items, (input i).length ≤ 73760) :
      (items.map fun i => (input i).length).sum ≤ items.length*73760 := by
    induction items with
    | nil => simp
    | cons item rest ih =>
      have first := bounded item List.mem_cons_self
      have later := ih (fun i hi => bounded i (List.mem_cons_of_mem _ hi))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have bytes := completed_commitment_input_work w order input digest h leaf jobs parents
  have used := leafBytes order leafSize
  dsimp only at bytes ⊢
  rw [bytes,List.length_append,List.length_map,completed_parent_hash_count w h leaf jobs parents]
  omega

open FormalProof4FHE.HasteBoots ClassicalGoldRoleBundle NativeGoldBlockCode
  ConstructedGoldPbsSetupExists ConstructedGoldPbsSetupInputLengths in
/-- Both retained setup roles supply column preimages within the native
commitment volume envelope. -/
theorem retained_setup_leaf_bytes (bundle : Bundle) (stage : Stage)
    (used : stage = .coefficients ∨ stage = .finalCoefficients)
    (capacity : 2^(parameters bundle stage).leftVariables.val*(parameters bundle stage).width.val*
      (parameters bundle stage).code.blockWidth.val < 2^64)
    (table : Fin (2^(parameters bundle stage).leftVariables.val) →
      Fin (parameters bundle stage).code.messageLength.val → Fin (parameters bundle stage).width.val →
        NativeFields.Goldilocks)
    (pos : Fin (2^logSize (parameters bundle stage).code)) :
    (NativeGoldColumnAuthentication.leafInput (encodedPayload (parameters bundle stage) capacity table pos)).length ≤
      73760 := by
  have bytes := leaf_bytes (encodedPayload (parameters bundle stage) capacity table pos)
  rw [encodedPayload_length] at bytes
  have words := column_words bundle stage used
  omega


open ConstructedGoldPbsMerkleLayers NativeGoldColumnAuthentication
  ConstructedGoldPbsExternalSetup InputIndexedOracle in
/-- Successful leaf and parent drives establish replay and the exact ordinary
hash charge. Only widths actually visited by the builder require a drive. -/
private theorem permuted_leaf_root_accounting (w other : World) {h : Nat}
    (payload : Fin (2^h) → NativeLookupRequestWire.Row) (order : List (Fin (2^h)))
    (each : order.Perm (List.finRange (2^h))) (jobs : Nat → List Nat)
    (parents : ∀ k < h, CompletedHashDrive (List.range (2^h / 2^(k+1))) (jobs (2^h / 2^(k+1))))
    (leaf : Nat → NativeRootMessage.Digest)
    (atLeaf : ∀ i : Fin (2^h), leaf i = sha512 w (leafInput (payload i))) :
    let event := fun i => NativeTranscript.Observation.hash (leafInput (payload i)) (List.ofFn (leaf i))
    let history := order.map event ++ parentHistory w leaf h jobs
    history.length = 2^(h+1)-1 ∧ (ObservationReplay.Agrees other history →
      (OracleProgram.run (rootProgram payload) other).run =
      (OracleProgram.run (rootProgram payload) w).run) := by
  obtain ⟨schedule,covers,visited⟩ := completed_parent_schedule w h leaf jobs parents
  dsimp only
  rw [visited]
  exact ⟨direct_leaf_hash_count w h leaf _ order each schedule covers,
    direct_leaf_root_replay w other payload order each schedule covers leaf atLeaf⟩


open ConstructedGoldPbsMerkleLayers NativeGoldColumnAuthentication
  ConstructedGoldPbsExternalSetup InputIndexedOracle in
theorem direct_drive_root_accounting (w other : World) {h : Nat}
    (payload : Fin (2^h) → NativeLookupRequestWire.Row) (order : List (Fin (2^h)))
    (leaves : CompletedHashDrive (List.finRange (2^h)) order) (jobs : Nat → List Nat)
    (parents : ∀ k < h, CompletedHashDrive (List.range (2^h / 2^(k+1))) (jobs (2^h / 2^(k+1))))
    (leaf : Nat → NativeRootMessage.Digest)
    (atLeaf : ∀ i : Fin (2^h), leaf i = sha512 w (leafInput (payload i))) :
    let event := fun i => NativeTranscript.Observation.hash (leafInput (payload i)) (List.ofFn (leaf i))
    let history := order.map event ++ parentHistory w leaf h jobs
    history.length = 2^(h+1)-1 ∧ (ObservationReplay.Agrees other history →
      (OracleProgram.run (rootProgram payload) other).run =
      (OracleProgram.run (rootProgram payload) w).run) :=
  permuted_leaf_root_accounting w other payload order leaves.perm jobs parents leaf atLeaf

open ConstructedGoldPbsMerkleLayers NativeGoldColumnAuthentication
  ConstructedGoldPbsExternalSetup InputIndexedOracle in
/-- A completed tiled leaf drive has the ordinary commitment's exact replay
and charge, after expanding each tile to its increasing global positions. -/
theorem tiled_drive_root_accounting (w other : World) {h tile : Nat}
    (positive : 0 < tile) (payload : Fin (2^h) → NativeLookupRequestWire.Row)
    (chronological : List Nat)
    (tiles : CompletedHashDrive (List.range (tileGroupCount (2^h) tile)) chronological)
    (order : List (Fin (2^h)))
    (positions : order.map Fin.val = chronological.flatMap (tileLeafIndices (2^h) tile))
    (jobs : Nat → List Nat)
    (parents : ∀ k < h, CompletedHashDrive (List.range (2^h / 2^(k+1))) (jobs (2^h / 2^(k+1))))
    (leaf : Nat → NativeRootMessage.Digest)
    (atLeaf : ∀ i : Fin (2^h), leaf i = sha512 w (leafInput (payload i))) :
    let event := fun i => NativeTranscript.Observation.hash (leafInput (payload i)) (List.ofFn (leaf i))
    let history := order.map event ++ parentHistory w leaf h jobs
    history.length = 2^(h+1)-1 ∧ (ObservationReplay.Agrees other history →
      (OracleProgram.run (rootProgram payload) other).run =
      (OracleProgram.run (rootProgram payload) w).run) :=
  permuted_leaf_root_accounting w other payload order
    (tiled_hash_order_perm (tile_group_count_covers (2^h) tile positive) chronological tiles order positions)
    jobs parents leaf atLeaf

open FormalProof4FHE.HasteBoots NativeBrakedownContext NativeGoldBlockCode NativeFields
  NativeFieldRepresentation ConstructedGoldPbsSetupExists ConstructedGoldPbsMerkleLayers
  NativeGoldColumnAuthentication ConstructedGoldPbsExternalSetup InputIndexedOracle in
/-- The observed tiled hash inputs determine the retained commitment root and
the complete leaf and parent hash charge. -/
theorem calibrated_tiled_column_root_accounting (p : Parameters Stored) (w other : World)
    (copy : core.marker.Copy Std.U64) (encoded : Slice Std.U64)
    (rows stride block cells length tile : Std.Usize)
    (capacity : 2^p.leftVariables.val*p.width.val*p.code.blockWidth.val < 2^64)
    (table : Fin (2^p.leftVariables.val) → Fin p.code.messageLength.val → Fin p.width.val → Goldilocks)
    (tilePositive : 0 < tile.val) (blockPositive : 0 < block.val)
    (rowCount : rows.val = 2^p.leftVariables.val*p.width.val)
    (blockSize : block.val = p.code.blockWidth.val) (lengthSize : length.val = 2^logSize p.code)
    (strideSize : stride.val = length.val*block.val) (width : cells.val = rows.val*block.val)
    (encodedSize : encoded.length = rows.val*stride.val)
    (cell : ∀ (pos : Fin (2^logSize p.code)) (r : Fin rows.val) (c : Fin block.val)
        (src : r.val*stride.val+pos.val*block.val+c.val < encoded.length),
      wireWord (encoded.val[r.val*stride.val+pos.val*block.val+c.val]'src) =
        word (encodedCell p table pos (r.val/p.width.val) (r.val%p.width.val) c.val))
    (input : Fin (2^logSize p.code) → Input)
    (seen : ∀ pos, TiledColumnInput copy encoded rows stride block cells length tile pos.val (input pos))
    (chronological : List Nat)
    (tiles : CompletedHashDrive (List.range (tileGroupCount (2^logSize p.code) tile.val)) chronological)
    (order : List (Fin (2^logSize p.code)))
    (positions : order.map Fin.val = chronological.flatMap (tileLeafIndices (2^logSize p.code) tile.val))
    (jobs : Nat → List Nat)
    (parents : ∀ k < logSize p.code,
      CompletedHashDrive (List.range (2^logSize p.code / 2^(k+1))) (jobs (2^logSize p.code / 2^(k+1))))
    (leaf : Nat → NativeRootMessage.Digest)
    (hashed : ∀ pos : Fin (2^logSize p.code), leaf pos = sha512 w (input pos)) :
    let history := order.map (fun i => NativeTranscript.Observation.hash (input i) (List.ofFn (leaf i))) ++
      parentHistory w leaf (logSize p.code) jobs
    history.length = 2^(logSize p.code+1)-1 ∧ (ObservationReplay.Agrees other history →
      (OracleProgram.run (rootProgram (encodedPayload p capacity table)) other).run =
      (OracleProgram.run (rootProgram (encodedPayload p capacity table)) w).run) := by
  have exactInput (pos : Fin (2^logSize p.code)) :
      input pos = leafInput (encodedPayload p capacity table pos) :=
    calibrated_tiled_observed_leaf_input p copy encoded rows stride block cells length tile capacity table pos
      tilePositive blockPositive rowCount blockSize lengthSize strideSize width encodedSize (cell pos) (input pos) (seen pos)
  have exactHash (pos : Fin (2^logSize p.code)) :
      leaf pos = sha512 w (leafInput (encodedPayload p capacity table pos)) :=
    (hashed pos).trans (congrArg (sha512 w) (exactInput pos))
  have same : input = fun pos => leafInput (encodedPayload p capacity table pos) := funext exactInput
  rw [same]
  exact tiled_drive_root_accounting w other tilePositive (encodedPayload p capacity table)
    chronological tiles order positions jobs parents leaf exactHash

open FormalProof4FHE.HasteBoots NativeBrakedownContext NativeGoldBlockCode NativeFieldRepresentation
  NativeFields ConstructedGoldPbsSetupExists ConstructedGoldPbsMerkleLayers
  NativeGoldColumnAuthentication ConstructedGoldPbsExternalSetup InputIndexedOracle in
/-- Replay the exact leaf inputs observed by the ordinary commitment drive,
and account for the leaf and parent hashes in callback order. -/
theorem calibrated_direct_column_root_accounting (p : Parameters Stored) (w other : World)
    (capacity : 2^p.leftVariables.val*p.width.val*p.code.blockWidth.val < 2^64)
    (table : Fin (2^p.leftVariables.val) → Fin p.code.messageLength.val → Fin p.width.val → Goldilocks)
    (encoded : Slice Std.U64) (rows stride block : Std.Usize)
    (rowCount : rows.val = 2^p.leftVariables.val*p.width.val)
    (width : block.val = p.code.blockWidth.val) (positive : 0 < block.val)
    (strideSize : stride.val = 2^logSize p.code * block.val) (extent : encoded.length = rows.val * stride.val)
    (column : Fin (2^logSize p.code) → Std.Usize) (columnVal : ∀ pos, (column pos).val = pos.val)
    (cell : ∀ (pos : Fin (2^logSize p.code)) (r : Fin rows.val) (c : Fin block.val)
        (src : r.val*stride.val+(column pos).val*block.val+c.val < encoded.length),
      wireWord (encoded.val[r.val*stride.val+(column pos).val*block.val+c.val]'src) =
        word (encodedCell p table pos (r.val/p.width.val) (r.val%p.width.val) c.val))
    (input : Fin (2^logSize p.code) → Input)
    (gathered : ∀ pos, gatherColumnLeafInput encoded rows stride (column pos) block false = ok (input pos))
    (order : List (Fin (2^logSize p.code))) (leaves : CompletedHashDrive (List.finRange _) order)
    (jobs : Nat → List Nat)
    (parents : ∀ k < logSize p.code,
      CompletedHashDrive (List.range (2^logSize p.code / 2^(k+1))) (jobs (2^logSize p.code / 2^(k+1))))
    (leaf : Nat → NativeRootMessage.Digest)
    (hashed : ∀ pos : Fin (2^logSize p.code), leaf pos = sha512 w (input pos)) :
    let history := order.map (fun i => NativeTranscript.Observation.hash (input i) (List.ofFn (leaf i))) ++
      parentHistory w leaf (logSize p.code) jobs
    history.length = 2^(logSize p.code+1)-1 ∧ (ObservationReplay.Agrees other history →
      (OracleProgram.run (rootProgram (encodedPayload p capacity table)) other).run =
      (OracleProgram.run (rootProgram (encodedPayload p capacity table)) w).run) := by
  have exactInput : ∀ pos, input pos = leafInput (encodedPayload p capacity table pos) := by
    intro pos
    exact Result.ok.inj ((gathered pos).symm.trans
      (calibrated_column_leaf_input p capacity table pos encoded rows stride (column pos) block
        rowCount width positive (columnVal pos) strideSize extent (cell pos) false))
  have exactHash (pos : Fin (2^logSize p.code)) :
      leaf pos = sha512 w (leafInput (encodedPayload p capacity table pos)) :=
    (hashed pos).trans (congrArg (sha512 w) (exactInput pos))
  have same : input = fun pos => leafInput (encodedPayload p capacity table pos) := funext exactInput
  rw [same]
  exact direct_drive_root_accounting w other (encodedPayload p capacity table) order leaves jobs parents leaf exactHash

open FormalProof4FHE.HasteBoots NativeBrakedownContext NativeGoldBlockCode NativeFields
  NativeFieldRepresentation ConstructedGoldPbsSetupExists ConstructedGoldPbsMerkleLayers
  NativeGoldColumnAuthentication ConstructedGoldPbsExternalSetup InputIndexedOracle in
/-- A completed encoder and ordinary column hash drive replay the retained
commitment and account for the observed hashes. -/
theorem calibrated_encoder_direct_commitment (p : Parameters Stored) (domain : CalibratedNttSize)
    (w other : World) (eight : Bool) (n rowCount rows width bits block stride : Std.Usize) (rightCount : Nat)
    (values scratch buffer encoded : Slice Std.U64) (copy : core.marker.Copy Std.U64)
    (capacity : 2^p.leftVariables.val*p.width.val*p.code.blockWidth.val < 2^64)
    (table : Fin (2^p.leftVariables.val) → Fin p.code.messageLength.val → Fin p.width.val → Goldilocks)
    (height : logSize p.code = domain.log) (leftSize : 2^p.leftVariables.val = 2^bits.val)
    (laneSize : p.width.val = width.val) (messageSize : p.code.messageLength.val = rightCount)
    (blockSize : p.code.blockWidth.val = block.val)
    (rowSize : rows.val = 2^p.leftVariables.val*p.width.val) (positiveBlock : 0 < block.val)
    (native : Fin (2^bits.val) → Fin rightCount → Fin width.val → Std.U64)
    (stored : ∀ l i lane, goldValue (wireWord (native (Fin.cast leftSize l)
        (Fin.cast messageSize i) (Fin.cast laneSize lane))) = table l i lane)
    (fitsCode : p.code.messageLength.val ≤ p.code.messageBlocks.val*p.code.blockWidth.val)
    (enough : p.code.messageBlocks.val ≤ 2^logSize p.code)
    (root : goldValue p.code.domainRoot = NativeNTTRoots.goldilocksRoot domain.log)
    (valid : bits.val < UScalarTy.Usize.numBits)
    (shape : rowCount.val = rightCount*2^bits.val) (tableExtent : values.length = rowCount.val*width.val)
    (cells : ∀ (left : Fin (2^bits.val)) (right : Fin rightCount) (lane : Fin width.val)
      (h : (left.val+right.val*2^bits.val)*width.val+lane.val < values.val.length),
      values.val[(left.val+right.val*2^bits.val)*width.val+lane.val]'h = native left right lane)
    (size : n.val = 2^domain.log) (initial : scratch.val = List.replicate (2^domain.log) (0#u64))
    (rowStride : stride.val = 2^domain.log*block.val)
    (schedule : RayonEncoderSchedule)
    (extent : buffer.length = (2^bits.val*width.val)*stride.val)
    (fits : 2^bits.val*width.val ≤ Usize.max)
    (encodedRun : calibratedEncoderRun domain eight n width bits block stride rightCount values scratch buffer copy
      schedule fits ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bits.val)).trans
        (shape.symm ▸ rowCount.hmax.le)) = ok encoded)
    (column : Fin (2^logSize p.code) → Std.Usize) (columnVal : ∀ pos, (column pos).val = pos.val)
    (input : Fin (2^logSize p.code) → Input)
    (gathered : ∀ pos, gatherColumnLeafInput encoded rows stride (column pos) block false = ok (input pos))
    (order : List (Fin (2^logSize p.code))) (leaves : CompletedHashDrive (List.finRange _) order)
    (jobs : Nat → List Nat)
    (parents : ∀ k < logSize p.code,
      CompletedHashDrive (List.range (2^logSize p.code / 2^(k+1))) (jobs (2^logSize p.code / 2^(k+1))))
    (leaf : Nat → NativeRootMessage.Digest)
    (hashed : ∀ pos : Fin (2^logSize p.code), leaf pos = sha512 w (input pos)) :
    let history := order.map (fun i => NativeTranscript.Observation.hash (input i) (List.ofFn (leaf i))) ++
      parentHistory w leaf (logSize p.code) jobs
    history.length = 2^(logSize p.code+1)-1 ∧ (ObservationReplay.Agrees other history →
      (OracleProgram.run (rootProgram (encodedPayload p capacity table)) other).run =
      (OracleProgram.run (rootProgram (encodedPayload p capacity table)) w).run) := by
  have positiveStride : 0 < stride.val := rowStride.symm ▸ Nat.mul_pos (Nat.two_pow_pos _) positiveBlock
  obtain ⟨out,ran,length,words⟩ := calibrated_native_encoder_run p domain eight n rowCount width bits block
    stride rightCount values scratch buffer copy table height leftSize laneSize messageSize blockSize native stored
    fitsCode enough root valid shape tableExtent cells size initial rowStride positiveStride schedule extent fits
  have same : out = encoded := Result.ok.inj (ran.symm.trans encodedRun)
  subst out
  have strideSize : stride.val = 2^logSize p.code*block.val := height.symm ▸ rowStride
  have physicalSize : encoded.length = rows.val*stride.val := by rw [rowSize,length]
  apply calibrated_direct_column_root_accounting p w other capacity table encoded rows stride block
    rowSize blockSize.symm positiveBlock strideSize physicalSize column columnVal _ input gathered order
    leaves jobs parents leaf hashed
  intro pos r c src
  have read := words pos (Fin.cast rowSize r) (Fin.cast blockSize.symm c)
  simpa only [Fin.val_cast,columnVal,blockSize] using
    read (by simpa only [Fin.val_cast,columnVal,blockSize] using src)

open FormalProof4FHE.HasteBoots NativeBrakedownContext NativeGoldBlockCode NativeFields
  NativeFieldRepresentation ConstructedGoldPbsSetupExists ConstructedGoldPbsMerkleLayers
  NativeGoldColumnAuthentication ConstructedGoldPbsExternalSetup InputIndexedOracle in
/-- A completed encoder and tiled column hash drive replay the retained
commitment and account for the observed hashes. -/
theorem calibrated_encoder_tiled_commitment (p : Parameters Stored) (domain : CalibratedNttSize)
    (w other : World) (eight : Bool) (n rowCount rows width bits block stride : Std.Usize) (rightCount : Nat)
    (tile cellsPerColumn symbols : Std.Usize)
    (values scratch buffer encoded : Slice Std.U64) (copy : core.marker.Copy Std.U64)
    (capacity : 2^p.leftVariables.val*p.width.val*p.code.blockWidth.val < 2^64)
    (table : Fin (2^p.leftVariables.val) → Fin p.code.messageLength.val → Fin p.width.val → Goldilocks)
    (height : logSize p.code = domain.log) (leftSize : 2^p.leftVariables.val = 2^bits.val)
    (laneSize : p.width.val = width.val) (messageSize : p.code.messageLength.val = rightCount)
    (blockSize : p.code.blockWidth.val = block.val)
    (rowSize : rows.val = 2^p.leftVariables.val*p.width.val) (positiveBlock : 0 < block.val)
    (positiveTile : 0 < tile.val) (symbolCount : symbols.val = 2^logSize p.code)
    (columnCells : cellsPerColumn.val = rows.val*block.val)
    (native : Fin (2^bits.val) → Fin rightCount → Fin width.val → Std.U64)
    (stored : ∀ l i lane, goldValue (wireWord (native (Fin.cast leftSize l)
        (Fin.cast messageSize i) (Fin.cast laneSize lane))) = table l i lane)
    (fitsCode : p.code.messageLength.val ≤ p.code.messageBlocks.val*p.code.blockWidth.val)
    (enough : p.code.messageBlocks.val ≤ 2^logSize p.code)
    (root : goldValue p.code.domainRoot = NativeNTTRoots.goldilocksRoot domain.log)
    (valid : bits.val < UScalarTy.Usize.numBits)
    (shape : rowCount.val = rightCount*2^bits.val) (tableExtent : values.length = rowCount.val*width.val)
    (cells : ∀ (left : Fin (2^bits.val)) (right : Fin rightCount) (lane : Fin width.val)
      (h : (left.val+right.val*2^bits.val)*width.val+lane.val < values.val.length),
      values.val[(left.val+right.val*2^bits.val)*width.val+lane.val]'h = native left right lane)
    (size : n.val = 2^domain.log) (initial : scratch.val = List.replicate (2^domain.log) (0#u64))
    (rowStride : stride.val = 2^domain.log*block.val)
    (schedule : RayonEncoderSchedule)
    (extent : buffer.length = (2^bits.val*width.val)*stride.val)
    (fits : 2^bits.val*width.val ≤ Usize.max)
    (encodedRun : calibratedEncoderRun domain eight n width bits block stride rightCount values scratch buffer copy
      schedule fits ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bits.val)).trans
        (shape.symm ▸ rowCount.hmax.le)) = ok encoded)
    (input : Fin (2^logSize p.code) → Input)
    (seen : ∀ pos, TiledColumnInput copy encoded rows stride block cellsPerColumn symbols tile pos.val (input pos))
    (chronological : List Nat)
    (tiles : CompletedHashDrive (List.range (tileGroupCount (2^logSize p.code) tile.val)) chronological)
    (order : List (Fin (2^logSize p.code)))
    (positions : order.map Fin.val = chronological.flatMap (tileLeafIndices (2^logSize p.code) tile.val))
    (jobs : Nat → List Nat)
    (parents : ∀ k < logSize p.code,
      CompletedHashDrive (List.range (2^logSize p.code / 2^(k+1))) (jobs (2^logSize p.code / 2^(k+1))))
    (leaf : Nat → NativeRootMessage.Digest)
    (hashed : ∀ pos : Fin (2^logSize p.code), leaf pos = sha512 w (input pos)) :
    let history := order.map (fun i => NativeTranscript.Observation.hash (input i) (List.ofFn (leaf i))) ++
      parentHistory w leaf (logSize p.code) jobs
    history.length = 2^(logSize p.code+1)-1 ∧ (ObservationReplay.Agrees other history →
      (OracleProgram.run (rootProgram (encodedPayload p capacity table)) other).run =
      (OracleProgram.run (rootProgram (encodedPayload p capacity table)) w).run) := by
  have positiveStride : 0 < stride.val := rowStride.symm ▸ Nat.mul_pos (Nat.two_pow_pos _) positiveBlock
  obtain ⟨out,ran,length,words⟩ := calibrated_native_encoder_run p domain eight n rowCount width bits block
    stride rightCount values scratch buffer copy table height leftSize laneSize messageSize blockSize native stored
    fitsCode enough root valid shape tableExtent cells size initial rowStride positiveStride schedule extent fits
  have same : out = encoded := Result.ok.inj (ran.symm.trans encodedRun)
  subst out
  have strideSize : stride.val = symbols.val*block.val := by rw [symbolCount,height,rowStride]
  have physicalSize : encoded.length = rows.val*stride.val := by rw [rowSize,length]
  apply calibrated_tiled_column_root_accounting p w other copy encoded rows stride block cellsPerColumn symbols tile
    capacity table positiveTile positiveBlock rowSize blockSize.symm symbolCount strideSize columnCells
    physicalSize _ input seen chronological tiles order positions jobs parents leaf hashed
  intro pos r c src
  have read := words pos (Fin.cast rowSize r) (Fin.cast blockSize.symm c)
  simpa only [Fin.val_cast,blockSize] using
    read (by simpa only [Fin.val_cast,blockSize] using src)

open ConstructedGoldPbsMerkleLayers NativeGoldColumnAuthentication
  ConstructedGoldPbsExternalSetup InputIndexedOracle in
/-- The shared-column shortcut only schedules the parents. One leaf hash
and the completed parent drives suffice for both replay and exact work. -/
theorem shared_drive_root_accounting (w other : World) (h : Nat) (row : NativeLookupRequestWire.Row)
    (jobs : Nat → List Nat)
    (parents : ∀ k < h, CompletedHashDrive (List.range (2^h / 2^(k+1))) (jobs (2^h / 2^(k+1)))) :
    let digest := sha512 w (leafInput row)
    let history := NativeTranscript.Observation.hash (leafInput row) (List.ofFn digest) ::
      parentHistory w (fun _ => digest) h jobs
    let payload := fun _ : Fin (2^h) => row
    history.length = 2^h ∧ (ObservationReplay.Agrees other history →
      (OracleProgram.run (rootProgram payload) other).run =
      (OracleProgram.run (rootProgram payload) w).run) := by
  obtain ⟨schedule,covers,visited⟩ :=
    completed_parent_schedule w h (fun _ => sha512 w (leafInput row)) jobs parents
  dsimp only
  rw [visited]
  exact ⟨shared_leaf_hash_count w h _ _ schedule covers,
    shared_leaf_root_replay w other h row schedule covers⟩

open FormalProof4FHE.HasteBoots NativeBrakedownContext NativeGoldBlockCode NativeFields
  ConstructedGoldPbsSetupExists ConstructedGoldPbsMerkleLayers NativeGoldColumnAuthentication
  ConstructedGoldPbsExternalSetup InputIndexedOracle in
/-- The zero-table shortcut hashes one repeated-word column, supplies that
digest to every leaf position, and records only the visited parent hashes. -/
theorem calibrated_shared_column_root_accounting (p : Parameters Stored) (w other : World)
    (capacity : 2^p.leftVariables.val*p.width.val*p.code.blockWidth.val < 2^64)
    (table : Fin (2^p.leftVariables.val) → Fin p.code.messageLength.val → Fin p.width.val → Goldilocks)
    (values encoded : Slice Std.U64)
    (extent : values.length = (p.code.messageLength.val*2^p.leftVariables.val)*p.width.val)
    (stored : ∀ (left : Fin (2^p.leftVariables.val)) (right : Fin p.code.messageLength.val)
      (lane : Fin p.width.val) (atWord : (left.val+right.val*2^p.leftVariables.val)*p.width.val+lane.val < values.length),
      NativeFieldRepresentation.goldValue
        (wireWord (values.val[(left.val+right.val*2^p.leftVariables.val)*p.width.val+lane.val]'atWord)) =
          table left right lane)
    (taken : sharedColumnGuard values encoded = ok true) (jobs : Nat → List Nat)
    (parents : ∀ k < logSize p.code,
      CompletedHashDrive (List.range (2^logSize p.code / 2^(k+1))) (jobs (2^logSize p.code / 2^(k+1)))) :
    let actual : NativeLookupRequestWire.Row :=
      ⟨List.replicate (2^p.leftVariables.val*p.width.val*p.code.blockWidth.val) (wireWord (0#u64)),
        by simpa only [List.length_replicate] using capacity⟩
    let input := NativeFieldWire.columnDomain ++
      (bindingStoredWord ⟨actual.val.length,actual.property⟩ ++ actual.val.flatMap bindingStoredWord)
    let digest := sha512 w input
    let history := NativeTranscript.Observation.hash input (List.ofFn digest) ::
      parentHistory w (fun _ => digest) (logSize p.code) jobs
    history.length = 2^logSize p.code ∧ (ObservationReplay.Agrees other history →
      (OracleProgram.run (rootProgram (encodedPayload p capacity table)) other).run =
      (OracleProgram.run (rootProgram (encodedPayload p capacity table)) w).run) := by
  intro actual input digest history
  have zero := shared_column_guard_table_zero values encoded extent table stored taken
  have allRows : encodedPayload p capacity table = fun _ => actual := by
    funext pos
    exact Subtype.ext (zero_table_column_words p capacity table zero pos)
  have bytes : input = leafInput actual := column_hash_input_of_payload actual actual rfl
  have historyEq : history = NativeTranscript.Observation.hash (leafInput actual)
      (List.ofFn (sha512 w (leafInput actual))) ::
      parentHistory w (fun _ => sha512 w (leafInput actual)) (logSize p.code) jobs := by
    dsimp only [history,digest]
    rw [bytes]
  rw [historyEq,allRows]
  exact shared_drive_root_accounting w other (logSize p.code) actual jobs parents

open FormalProof4FHE.HasteBoots InputIndexedOracle ClosedByteMachineRootBudget in
private theorem setup_commitment_batch_volume {J : Type} (indices : List J)
    (log : J → List NativeTranscript.Observation) (budget : Nat)
    (paid : ∀ i ∈ indices, (log i).length + inputWork (log i) ≤ budget) :
    (indices.flatMap log).length + inputWork (indices.flatMap log) ≤ indices.length*budget := by
  induction indices with
  | nil => simp [inputWork]
  | cons i rest ih =>
    have here := paid i List.mem_cons_self
    have later := ih (fun j member => paid j (List.mem_cons_of_mem _ member))
    simp only [List.flatMap_cons,List.length_append,inputWork_append,List.length_cons,Nat.succ_mul]
    omega

open FormalProof4FHE.HasteBoots ClassicalGoldRoleBundle ConstructedGoldPbsExternalSetup
  ConstructedGoldPbsSetupInputLengths ConstructedGoldClassicalStandardEntry
  ConstructedGoldPbsIncrementSplit InputIndexedOracle ClosedByteMachineRootBudget in
/-- The 29 completed setup commitment histories, followed by the profile and
two parameter-context hashes, pay for setup and replay the complete trusted deployment. -/
theorem calibrated_setup_commitment_ledger {M : Type} (trusted : Context M)
    (key : Key) (decode : Input → Option (Packet M)) (w other : World)
    (blindLog : Fin 16 → List NativeTranscript.Observation)
    (switchLog : Fin 13 → List NativeTranscript.Observation)
    (blindPaid : ∀ i, (blindLog i).length + inputWork (blindLog i) ≤ 512*73761+511*129)
    (switchPaid : ∀ i, (switchLog i).length + inputWork (switchLog i) ≤ 32*73761+31*129)
    (blindReplay : ∀ i, ObservationReplay.Agrees other (blindLog i) →
      (OracleProgram.run (blindFamily trusted.bundle (nttRoot trusted.runtime.tables) key i) other).run =
      (OracleProgram.run (blindFamily trusted.bundle (nttRoot trusted.runtime.tables) key i) w).run)
    (switchReplay : ∀ i, ObservationReplay.Agrees other (switchLog i) →
      (OracleProgram.run (switchRoot trusted.bundle (nttRoot trusted.runtime.tables) (key.switching i)) other).run =
      (OracleProgram.run (switchRoot trusted.bundle (nttRoot trusted.runtime.tables) (key.switching i)) w).run) :
    let bundle := trusted.bundle
    let profile := NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description bundle.specification)
    let blindContext := NativeGoldPbsParameters.contextInput (parameters bundle .coefficients)
    let switchContext := NativeGoldPbsParameters.contextInput (parameters bundle .finalCoefficients)
    let event := fun input => NativeTranscript.Observation.hash input (List.ofFn (sha512 w input))
    let history := (List.finRange 16).flatMap blindLog ++ (List.finRange 13).flatMap switchLog ++
      [event profile,event blindContext,event switchContext]
    history.length + inputWork history ≤ 636044486 ∧ (ObservationReplay.Agrees other history →
      (OracleProgram.run (setup trusted key decode) other).run.1 =
      (OracleProgram.run (setup trusted key decode) w).run.1) := by
  intro bundle profile blindContext switchContext event history
  have blind := setup_commitment_batch_volume (List.finRange 16) blindLog _ (fun i _ => blindPaid i)
  have switched := setup_commitment_batch_volume (List.finRange 13) switchLog _ (fun i _ => switchPaid i)
  have profileBound : profile.length ≤ 2080 := profile_bytes bundle
  have blindBound : blindContext.length ≤ 512 := context_bytes bundle .coefficients
  have switchBound : switchContext.length ≤ 512 := context_bytes bundle .finalCoefficients
  constructor
  · simp only [List.length_finRange] at blind switched
    have overhead : inputWork [event profile,event blindContext,event switchContext] =
        profile.length+blindContext.length+switchContext.length := by
      simp [event,inputWork,NativeParentLedgerPools.inputOf,Nat.add_assoc]
    simp only [history,List.length_append,inputWork_append,overhead,List.length_cons,List.length_nil]
    omega
  · intro agrees
    have blindAgree (i : Fin 16) : ObservationReplay.Agrees other (blindLog i) := by
      intro entry member
      exact agrees entry (by
        apply List.mem_append_left
        apply List.mem_append_left
        exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,member⟩)
    have switchAgree (i : Fin 13) : ObservationReplay.Agrees other (switchLog i) := by
      intro entry member
      exact agrees entry (by
        apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,member⟩)
    have replay {n : Nat} (family : Fin n → OracleProgram.Program NativeRootMessage.Digest)
        (same : ∀ i, (OracleProgram.run (family i) other).run.1 = (OracleProgram.run (family i) w).run.1) :
        (OracleProgram.run (roots n family) other).run.1 = (OracleProgram.run (roots n family) w).run.1 := by
      funext i
      rw [(roots_at n family other i).1,(roots_at n family w i).1,same i]
    let psi := nttRoot trusted.runtime.tables
    have rootsEqual : (OracleProgram.run (keyRoots bundle psi key) other).run.1 =
        (OracleProgram.run (keyRoots bundle psi key) w).run.1 := by
      simp only [keyRoots,OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run,
        CanonicalTranscriptSampler.run_pure,List.append_nil]
      exact Prod.ext (replay _ (fun i => congrArg Prod.fst (blindReplay i (blindAgree i))))
        (replay _ (fun i => congrArg Prod.fst (switchReplay i (switchAgree i))))
    have digestEqual (input : Input) (seen : event input ∈ [event profile,event blindContext,event switchContext]) :
        sha512 other input = sha512 w input :=
      List.ofFn_injective (agrees (event input) (List.mem_append_right _ seen))
    have profileEqual := digestEqual profile (by simp)
    have blindEqual := digestEqual blindContext (by simp)
    have switchEqual := digestEqual switchContext (by simp)
    simp only [setup,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
      OracleProgram.run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,List.append_nil]
    change deploy trusted key decode
      ⟨(OracleProgram.run (keyRoots bundle psi key) other).run.1.1,
        (OracleProgram.run (keyRoots bundle psi key) other).run.1.2,
        sha512 other profile,sha512 other blindContext,sha512 other switchContext⟩ =
      deploy trusted key decode
        ⟨(OracleProgram.run (keyRoots bundle psi key) w).run.1.1,
          (OracleProgram.run (keyRoots bundle psi key) w).run.1.2,
          sha512 w profile,sha512 w blindContext,sha512 w switchContext⟩
    rw [rootsEqual,profileEqual,blindEqual,switchEqual]

open FormalProof4FHE.HasteBoots ConstructedGoldPbsMerkleLayers ConstructedGoldPbsExternalSetup
  NativeGoldColumnAuthentication InputIndexedOracle in
/-- Completed observations for a setup root. A shared leaf may witness
several equal payloads, while ordinary leaves witness their own positions. -/
structure CompletedSetupRoot (w : World) (h : Nat) (program : OracleProgram.Program NativeRootMessage.Digest)
    (history : List NativeTranscript.Observation) where
  payload : Fin (2^h) → NativeLookupRequestWire.Row
  programEq : program = rootProgram payload
  words : ∀ i, (payload i).val.length ≤ 8192
  leafOrder : List (Fin (2^h))
  leafCount : leafOrder.length ≤ 2^h
  leafCoverage : ∀ i, ∃ j ∈ leafOrder, payload i = payload j
  jobs : Nat → List Nat
  parents : ∀ k < h, CompletedHashDrive (List.range (2^h / 2^(k+1))) (jobs (2^h / 2^(k+1)))
  leaf : Nat → NativeRootMessage.Digest
  atLeaf : ∀ i : Fin (2^h), leaf i = sha512 w (leafInput (payload i))
  historyEq : history = leafOrder.map (fun i => NativeTranscript.Observation.hash
      (leafInput (payload i)) (List.ofFn (leaf i))) ++ parentHistory w leaf h jobs

/-- The native flat-buffer traversal that produced one serialized root. -/
def nativeSetupTreeWrites (w : InputIndexedOracle.World) (h : Nat) (jobs : Nat → List Nat)
    (leaf : Nat → NativeRootMessage.Digest) (native : NativeRootMessage.Digest) : Prop :=
  ∃ (depths : List Std.Usize) (memory output : Nat → NativeRootMessage.Digest),
    DescendingDepths h depths ∧ h < UScalarTy.Usize.numBits ∧ 2^(h+1)-1 ≤ Usize.max ∧
    (∀ i : Fin (2^h), memory i = leaf i) ∧
    traverseWindows (fun left right => InputIndexedOracle.sha512 w
      (NativeGoldColumnAuthentication.nodeInput left right)) jobs depths 0#usize memory = ok (output,2^h-1) ∧
    ∃ (tree : Slice NativeRootMessage.Digest) (depth size : Std.Usize),
      depth.val = h ∧ depth.val+1 < UScalarTy.Usize.numBits ∧
      statement.merkle_tree_size depth = ok size ∧ tree.val.length = size.val ∧
      (∀ i, ∀ inside : i < tree.val.length, tree.val[i]'inside = output i) ∧
      statement.merkle_root_slot tree size = ok native

open ConstructedGoldPbsExternalSetup InputIndexedOracle in
private theorem completed_setup_native_root (w : World) (h : Nat)
    (program : OracleProgram.Program NativeRootMessage.Digest) (history : List NativeTranscript.Observation)
    (completed : CompletedSetupRoot w h program history) (native : NativeRootMessage.Digest)
    (written : nativeSetupTreeWrites w h completed.jobs completed.leaf native) :
    native = (OracleProgram.run program w).run.1 := by
  obtain ⟨depths,memory,output,order,bits,fits,leaves,ran,tree,depth,size,depthAt,shiftFits,
    allocated,extent,buffer,readRoot⟩ := written
  obtain ⟨expected,computed,expectedAt⟩ := merkle_tree_size_exact depth shiftFits
  have sizeAt : size.val = 2^(h+1)-1 := by
    rw [Result.ok.inj (allocated.symm.trans computed), expectedAt, depthAt]
  have positive : 0 < size.val := by
    rw [sizeAt,pow_succ]
    have power := Nat.two_pow_pos h
    omega
  have stored : native = output (2^(h+1)-2) := by
    have read := merkle_root_slot_exact tree size extent positive
    rw [readRoot] at read
    have loaded := (Result.ok.inj read).trans (buffer (size.val-1) (by rw [extent]; omega))
    simpa only [sizeAt,Nat.sub_sub] using loaded
  have covers : ∀ k < h, (completed.jobs (2^k)).Perm (List.range (2^k)) := by
    intro k inside
    have visited : h-k-1 < h := by omega
    have depth : h-k-1+1 = h-k := by omega
    have power : (2 : Nat)^h = 2^k * 2^(h-k) := by
      rw [← pow_add,show k+(h-k) = h by omega]
    have count : 2^h / 2^(h-k-1+1) = 2^k := by
      rw [depth,power,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    have covered := (completed.parents (h-k-1) visited).perm
    rw [count] at covered
    exact covered
  rw [stored,completed.programEq]
  exact traverse_windows_setup_root w order completed.payload completed.jobs covers memory output bits fits
    (fun i => (leaves i).trans (completed.atLeaf i)) ran

open ConstructedGoldClassicalStandardEntry ConstructedGoldPbsExternalSetup
  ConstructedGoldPbsIncrementSplit InputIndexedOracle in
/-- The finished native trees determine both ordered root families in
the public setup, in the same oracle world used by the encoder. -/
theorem calibrated_setup_native_root_families {M : Type} (trusted : Context M) (key : Key) (w : World)
    (blindLog : Fin 16 → List NativeTranscript.Observation) (switchLog : Fin 13 → List NativeTranscript.Observation)
    (blind : ∀ i, CompletedSetupRoot w 9 (blindFamily trusted.bundle (nttRoot trusted.runtime.tables) key i) (blindLog i))
    (switch : ∀ i, CompletedSetupRoot w 5 (switchRoot trusted.bundle (nttRoot trusted.runtime.tables) (key.switching i)) (switchLog i))
    (provisioned : Roots)
    (blindWrites : ∀ i, nativeSetupTreeWrites w 9 (blind i).jobs (blind i).leaf (provisioned.blind i))
    (switchWrites : ∀ i, nativeSetupTreeWrites w 5 (switch i).jobs (switch i).leaf (provisioned.switching i)) :
    let modeled := (OracleProgram.run (keyRoots trusted.bundle (nttRoot trusted.runtime.tables) key) w).run.1
    provisioned.blind = modeled.1 ∧ provisioned.switching = modeled.2 := by
  dsimp only [keyRoots]
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run,
    CanonicalTranscriptSampler.run_pure,List.append_nil]
  constructor
  · funext i
    exact (completed_setup_native_root w 9 _ _ (blind i) _ (blindWrites i)).trans
      (roots_at 16 (blindFamily trusted.bundle (nttRoot trusted.runtime.tables) key) w i).1.symm
  · funext i
    exact (completed_setup_native_root w 5 _ _ (switch i) _ (switchWrites i)).trans
      (roots_at 13 (fun j => switchRoot trusted.bundle (nttRoot trusted.runtime.tables)
        (key.switching j)) w i).1.symm

open FormalProof4FHE.HasteBoots ConstructedGoldPbsMerkleLayers ConstructedGoldPbsExternalSetup
  NativeGoldColumnAuthentication InputIndexedOracle in
/-- Every observation required by the setup model appears in the completed
history, even when a single recorded hash serves identical leaf positions. -/
theorem completed_setup_root_observations (w : World) (h : Nat)
    (program : OracleProgram.Program NativeRootMessage.Digest) (history : List NativeTranscript.Observation)
    (completed : CompletedSetupRoot w h program history) :
    (OracleProgram.run program w).run.2 ⊆ history := by
  obtain ⟨schedule,covers,visited⟩ := completed_parent_schedule w h completed.leaf completed.jobs completed.parents
  let event := fun i : Fin (2^h) => NativeTranscript.Observation.hash
    (leafInput (completed.payload i)) (List.ofFn (completed.leaf i))
  have seen (i : Fin (2^h)) : NativeTranscript.Observation.hash (leafInput (completed.payload i))
      (List.ofFn (sha512 w (leafInput (completed.payload i)))) ∈ completed.leafOrder.map event := by
    obtain ⟨j,member,same⟩ := completed.leafCoverage i
    exact List.mem_map.mpr ⟨j,member,by simp only [event,completed.atLeaf j,same]⟩
  have hashed := scheduled_history_hashed w (completed.leafOrder.map event) completed.payload completed.leaf
    schedule covers completed.atLeaf seen
  have ledgerEq : history = completed.leafOrder.map event ++ parentHistory w completed.leaf h schedule :=
    completed.historyEq.trans (congrArg (fun log => completed.leafOrder.map event ++ log) visited)
  rw [completed.programEq,root_run]
  intro entry member
  obtain ⟨q,atNode,rfl⟩ := List.mem_map.mp member
  exact ledgerEq.symm ▸ hashed q atNode

open FormalProof4FHE.HasteBoots ConstructedGoldPbsMerkleLayers ConstructedGoldPbsExternalSetup
  NativeGoldColumnAuthentication InputIndexedOracle in
/-- Build a completed setup root from a fully covered ordinary leaf schedule. -/
def completed_setup_root_of_permutation (w : World) {h : Nat}
    (payload : Fin (2^h) → NativeLookupRequestWire.Row)
    (words : ∀ i, (payload i).val.length ≤ 8192)
    (order : List (Fin (2^h))) (each : order.Perm (List.finRange (2^h)))
    (jobs : Nat → List Nat)
    (parents : ∀ k < h, CompletedHashDrive (List.range (2^h / 2^(k+1))) (jobs (2^h / 2^(k+1))))
    (leaf : Nat → NativeRootMessage.Digest)
    (atLeaf : ∀ i : Fin (2^h), leaf i = sha512 w (leafInput (payload i))) :
    CompletedSetupRoot w h (rootProgram payload)
      (order.map (fun i => NativeTranscript.Observation.hash (leafInput (payload i)) (List.ofFn (leaf i))) ++
        parentHistory w leaf h jobs) :=
  ⟨payload,rfl,words,order,by simpa using each.length_eq.le,
    fun i => ⟨i,each.mem_iff.mpr (List.mem_finRange i),rfl⟩,jobs,parents,leaf,atLeaf,rfl⟩

open FormalProof4FHE.HasteBoots ConstructedGoldPbsMerkleLayers ConstructedGoldPbsExternalSetup
  NativeGoldColumnAuthentication InputIndexedOracle in
/-- Build a completed setup root from the shared hash of one repeated leaf. -/
def completed_setup_root_of_shared (w : World) (h : Nat) (row : NativeLookupRequestWire.Row)
    (words : row.val.length ≤ 8192) (jobs : Nat → List Nat)
    (parents : ∀ k < h, CompletedHashDrive (List.range (2^h / 2^(k+1))) (jobs (2^h / 2^(k+1)))) :
    let digest := sha512 w (leafInput row)
    CompletedSetupRoot w h (rootProgram (fun _ : Fin (2^h) => row))
      (NativeTranscript.Observation.hash (leafInput row) (List.ofFn digest) ::
        parentHistory w (fun _ => digest) h jobs) :=
  ⟨fun _ => row,rfl,fun _ => words,[⟨0,Nat.two_pow_pos h⟩],Nat.two_pow_pos h,
    fun _ => ⟨⟨0,Nat.two_pow_pos h⟩,List.mem_cons_self,rfl⟩,jobs,parents,
    fun _ => sha512 w (leafInput row),fun _ => rfl,rfl⟩

open FormalProof4FHE.HasteBoots ConstructedGoldPbsMerkleLayers ConstructedGoldPbsExternalSetup
  NativeGoldColumnAuthentication ConstructedGoldPbsSetupInputLengths InputIndexedOracle
  ClosedByteMachineRootBudget in
theorem completed_setup_root_ledger (w other : World) (h : Nat)
    (program : OracleProgram.Program NativeRootMessage.Digest) (history : List NativeTranscript.Observation)
    (completed : CompletedSetupRoot w h program history) :
    history.length + inputWork history ≤ 2^h*73761+(2^h-1)*129 ∧
      (ObservationReplay.Agrees other history → (OracleProgram.run program other).run = (OracleProgram.run program w).run) := by
  have size : ∀ i ∈ completed.leafOrder, (leafInput (completed.payload i)).length ≤ 73760 := by
    intro i _
    have bytes := leaf_bytes (completed.payload i)
    have words := completed.words i
    omega
  have paid := completed_commitment_volume w completed.leafOrder (fun i => leafInput (completed.payload i))
    (fun i => completed.leaf i) h completed.leaf completed.jobs completed.parents completed.leafCount size
  refine ⟨completed.historyEq.symm ▸ paid,?_⟩
  intro agrees
  apply (OracleProgram.run_replay program).replay w other
  intro event member
  exact agrees event (completed_setup_root_observations w h program history completed member)


open FormalProof4FHE.HasteBoots ClassicalGoldRoleBundle ConstructedGoldPbsExternalSetup
  ConstructedGoldClassicalStandardEntry ConstructedGoldPbsIncrementSplit InputIndexedOracle
  ClosedByteMachineRootBudget in
/-- One completed history for each retained setup root suffices to replay
deployment and discharge the combined setup charge. -/
theorem calibrated_setup_from_completed_roots {M : Type} (trusted : Context M)
    (key : Key) (decode : Input → Option (Packet M)) (w other : World)
    (blindLog : Fin 16 → List NativeTranscript.Observation)
    (switchLog : Fin 13 → List NativeTranscript.Observation)
    (blind : ∀ i, CompletedSetupRoot w 9 (blindFamily trusted.bundle (nttRoot trusted.runtime.tables) key i) (blindLog i))
    (switch : ∀ i, CompletedSetupRoot w 5 (switchRoot trusted.bundle (nttRoot trusted.runtime.tables) (key.switching i)) (switchLog i)) :
    let bundle := trusted.bundle
    let profile := NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description bundle.specification)
    let blindContext := NativeGoldPbsParameters.contextInput (parameters bundle .coefficients)
    let switchContext := NativeGoldPbsParameters.contextInput (parameters bundle .finalCoefficients)
    let event := fun input => NativeTranscript.Observation.hash input (List.ofFn (sha512 w input))
    let history := (List.finRange 16).flatMap blindLog ++ (List.finRange 13).flatMap switchLog ++
      [event profile,event blindContext,event switchContext]
    history.length + inputWork history ≤ 636044486 ∧ (ObservationReplay.Agrees other history →
      (OracleProgram.run (setup trusted key decode) other).run.1 =
      (OracleProgram.run (setup trusted key decode) w).run.1) :=
  let br := fun i => completed_setup_root_ledger w other 9 _ _ (blind i)
  let ks := fun i => completed_setup_root_ledger w other 5 _ _ (switch i)
  calibrated_setup_commitment_ledger trusted key decode w other blindLog switchLog
    (fun i => (br i).1) (fun i => (ks i).1) (fun i => (br i).2) (fun i => (ks i).2)

open FormalProof4FHE.HasteBoots ConstructedGoldPbsExternalSetup InputIndexedOracle in
private theorem setup_root_family_history (w : World) (n : Nat)
    (family : Fin n → OracleProgram.Program NativeRootMessage.Digest) (logs : Fin n → List NativeTranscript.Observation)
    (covered : ∀ i, (OracleProgram.run (family i) w).run.2 ⊆ logs i) :
    (OracleProgram.run (roots n family) w).run.2 ⊆ (List.finRange n).flatMap logs := by
  induction n with
  | zero =>
    intro entry member
    exact (List.not_mem_nil member).elim
  | succ n ih =>
    intro event member
    simp only [roots,OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run,
      CanonicalTranscriptSampler.run_pure,List.append_nil,List.mem_append] at member
    rcases member with first | later
    · exact List.mem_flatMap.mpr ⟨0,List.mem_finRange 0,covered 0 first⟩
    · obtain ⟨i,_,found⟩ := List.mem_flatMap.mp
        (ih (fun i => family i.succ) (fun i => logs i.succ) (fun i => covered i.succ) later)
      exact List.mem_flatMap.mpr ⟨i.succ,List.mem_finRange i.succ,found⟩

open FormalProof4FHE.HasteBoots ClassicalGoldRoleBundle ConstructedGoldPbsExternalSetup
  ConstructedGoldClassicalStandardEntry ConstructedGoldPbsIncrementSplit InputIndexedOracle in
/-- The recorded setup ledger contains the observations required by the
modeled deployment, even when identical leaves share a recorded hash. -/
theorem calibrated_setup_observations_covered {M : Type} (trusted : Context M)
    (key : Key) (decode : Input → Option (Packet M)) (w : World)
    (blindLog : Fin 16 → List NativeTranscript.Observation)
    (switchLog : Fin 13 → List NativeTranscript.Observation)
    (blind : ∀ i, CompletedSetupRoot w 9 (blindFamily trusted.bundle (nttRoot trusted.runtime.tables) key i) (blindLog i))
    (switch : ∀ i, CompletedSetupRoot w 5 (switchRoot trusted.bundle (nttRoot trusted.runtime.tables) (key.switching i)) (switchLog i)) :
    let bundle := trusted.bundle
    let profile := NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description bundle.specification)
    let blindContext := NativeGoldPbsParameters.contextInput (parameters bundle .coefficients)
    let switchContext := NativeGoldPbsParameters.contextInput (parameters bundle .finalCoefficients)
    let event := fun input => NativeTranscript.Observation.hash input (List.ofFn (sha512 w input))
    (OracleProgram.run (setup trusted key decode) w).run.2 ⊆
      (List.finRange 16).flatMap blindLog ++ (List.finRange 13).flatMap switchLog ++
        [event profile,event blindContext,event switchContext] := by
  intro bundle profile blindContext switchContext event
  have blindCovered := setup_root_family_history w 16 (blindFamily bundle (nttRoot trusted.runtime.tables) key)
    blindLog (fun i => completed_setup_root_observations w 9 _ _ (blind i))
  have switchCovered := setup_root_family_history w 13
    (fun i => switchRoot bundle (nttRoot trusted.runtime.tables) (key.switching i))
    switchLog (fun i => completed_setup_root_observations w 5 _ _ (switch i))
  intro entry member
  simp only [setup,keyRoots,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
    OracleProgram.run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,
    List.append_nil,List.mem_append,List.mem_singleton] at member
  have br : entry ∈ (OracleProgram.run (roots 16
      (blindFamily trusted.bundle (nttRoot trusted.runtime.tables) key)) w).run.2 →
      entry ∈ (List.finRange 16).flatMap blindLog := fun h => blindCovered h
  have ks : entry ∈ (OracleProgram.run (roots 13
      (fun i => switchRoot trusted.bundle (nttRoot trusted.runtime.tables) (key.switching i))) w).run.2 →
      entry ∈ (List.finRange 13).flatMap switchLog := fun h => switchCovered h
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,event,profile,blindContext,switchContext,bundle]
  tauto

open FormalProof4FHE.HasteBoots ClassicalGoldRoleBundle ConstructedGoldPbsExternalSetup
  ConstructedGoldPbsExternalVerifier ConstructedGoldClassicalStandardEntry
  ConstructedGoldPbsIncrementSplit InputIndexedOracle in
/-- The completed setup history authenticates every request decoded by the
replayed deployment. Shared leaf observations suffice for key authentication. -/
theorem calibrated_recorded_setup_authenticated {M : Type} (trusted : Context M)
    (key : Key) (decode : Input → Option (Packet M)) (w other : World)
    (primitive : IsPrimitiveRoot (nttRoot trusted.runtime.tables) (2^(10+1)))
    (blindLog : Fin 16 → List NativeTranscript.Observation)
    (switchLog : Fin 13 → List NativeTranscript.Observation)
    (blind : ∀ i, CompletedSetupRoot w 9 (blindFamily trusted.bundle (nttRoot trusted.runtime.tables) key i) (blindLog i))
    (switch : ∀ i, CompletedSetupRoot w 5 (switchRoot trusted.bundle (nttRoot trusted.runtime.tables) (key.switching i)) (switchLog i)) :
    let bundle := trusted.bundle
    let profile := NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description bundle.specification)
    let blindContext := NativeGoldPbsParameters.contextInput (parameters bundle .coefficients)
    let switchContext := NativeGoldPbsParameters.contextInput (parameters bundle .finalCoefficients)
    let event := fun input => NativeTranscript.Observation.hash input (List.ofFn (sha512 w input))
    let history := (List.finRange 16).flatMap blindLog ++ (List.finRange 13).flatMap switchLog ++
      [event profile,event blindContext,event switchContext]
    let deployment := (OracleProgram.run (setup trusted key decode) other).run.1
    ObservationReplay.Agrees other history →
      ∀ bytes ctx mem, deployment.decode bytes = some (ctx,mem) →
        IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)) ∧
        ConstructedGoldPbsSetup.SetupDecoding (parameters ctx.bundle .finalCoefficients)
          (nttRoot ctx.runtime.tables) w history (ConstructedGoldPbsExperiment.publicFields ctx)
          (reference deployment ctx) ∧
        ConstructedGoldPbsBlindSetup.blindCommitted (parameters ctx.bundle .coefficients)
          (nttRoot ctx.runtime.tables) w history ctx.binary.roots.val deployment.key := by
  intro bundle profile blindContext switchContext event history deployment agrees bytes ctx mem decoded
  have subset : (OracleProgram.run (setup trusted key decode) w).run.2 ⊆ history :=
    calibrated_setup_observations_covered trusted key decode w blindLog switchLog blind switch
  have same : deployment = (OracleProgram.run (setup trusted key decode) w).run.1 :=
    (calibrated_setup_from_completed_roots trusted key decode w other blindLog switchLog blind switch).2 agrees
  rw [same] at decoded ⊢
  obtain ⟨root,switching,bootstrapping⟩ := authenticated trusted key decode primitive w bytes ctx mem decoded
  exact ⟨root,ConstructedGoldPbsForged.setupDecoding_mono _ _ w _ _ subset _ _ switching,
    ConstructedGoldPbsForged.blindCommitted_mono _ _ w _ _ subset _ _ bootstrapping⟩

open FormalProof4FHE.HasteBoots ClassicalGoldRoleBundle ConstructedGoldPbsExternalSetup
  ConstructedGoldPbsExternalVerifier ConstructedGoldClassicalStandardEntry
  ConstructedGoldPbsIncrementSplit InputIndexedOracle in
/-- Replay a service verdict from the completed setup ledger and the
observations of the decoded verifier run. Decode rejection needs no verifier observations. -/
theorem calibrated_recorded_response_replay {M : Type} (trusted : Context M)
    (key : Key) (decode : Input → Option (Packet M)) (w other : World)
    (blindLog : Fin 16 → List NativeTranscript.Observation)
    (switchLog : Fin 13 → List NativeTranscript.Observation)
    (blind : ∀ i, CompletedSetupRoot w 9 (blindFamily trusted.bundle (nttRoot trusted.runtime.tables) key i) (blindLog i))
    (switch : ∀ i, CompletedSetupRoot w 5 (switchRoot trusted.bundle (nttRoot trusted.runtime.tables) (key.switching i)) (switchLog i))
    (bytes : Input) :
    let bundle := trusted.bundle
    let profile := NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description bundle.specification)
    let blindContext := NativeGoldPbsParameters.contextInput (parameters bundle .coefficients)
    let switchContext := NativeGoldPbsParameters.contextInput (parameters bundle .finalCoefficients)
    let event := fun input => NativeTranscript.Observation.hash input (List.ofFn (sha512 w input))
    let history := (List.finRange 16).flatMap blindLog ++ (List.finRange 13).flatMap switchLog ++
      [event profile,event blindContext,event switchContext]
    let deployment := (OracleProgram.run (setup trusted key decode) w).run.1
    ObservationReplay.Agrees other history →
    (∀ ctx mem, deployment.decode bytes = some (ctx,mem) →
      ObservationReplay.Agrees other (OracleProgram.run (program ctx mem) w).run.2) →
    response bundle (OracleProgram.run (setup trusted key decode) other).run.1 bytes other =
      response bundle deployment bytes w := by
  intro bundle profile blindContext switchContext event history deployment setupAgrees verifyAgrees
  have same : (OracleProgram.run (setup trusted key decode) other).run.1 = deployment :=
    (calibrated_setup_from_completed_roots trusted key decode w other blindLog switchLog blind switch).2 setupAgrees
  rw [same]
  unfold response
  cases decoded : deployment.decode bytes with
  | none => rfl
  | some pair =>
    obtain ⟨ctx,mem⟩ := pair
    have verifier := (OracleProgram.run_replay (program ctx mem)).replay w other (verifyAgrees ctx mem decoded)
    have accepted : ConstructedGoldPbsExperiment.Accepted ctx mem other ↔
        ConstructedGoldPbsExperiment.Accepted ctx mem w := by
      simp only [ConstructedGoldPbsExperiment.Accepted,verifier]
    classical
    apply Bool.decide_congr
    simp only [passes,accepted]

open FormalProof4FHE.HasteBoots ConstructedGoldPbsExternalSetup ConstructedGoldPbsExternalVerifier
  ConstructedGoldClassicalStandardEntry ConstructedGoldPbsIncrementSplit InputIndexedOracle in
/-- A comparison-machine horizon containing the recorded setup ledger and the
ordered verifier log supplies the replay premise of the adaptive proof. -/
theorem calibrated_recorded_comparison_replay {M : Type} (trusted ctx : Context M)
    (key : Key) (decode : Input → Option (Packet M)) (mem : M)
    (comparison : ConstructedGoldPbsMachineHistory.Adversary M) (e : PrivateCoinReplay.Tape × World)
    (blindLog : Fin 16 → List NativeTranscript.Observation)
    (switchLog : Fin 13 → List NativeTranscript.Observation)
    (blind : ∀ i, CompletedSetupRoot e.2 9 (blindFamily trusted.bundle (nttRoot trusted.runtime.tables) key i) (blindLog i))
    (switch : ∀ i, CompletedSetupRoot e.2 5
      (switchRoot trusted.bundle (nttRoot trusted.runtime.tables) (key.switching i)) (switchLog i))
    (fuel : Nat) :
    let bundle := trusted.bundle
    let profile := NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description bundle.specification)
    let blindContext := NativeGoldPbsParameters.contextInput (ClassicalGoldRoleBundle.parameters bundle .coefficients)
    let switchContext := NativeGoldPbsParameters.contextInput (ClassicalGoldRoleBundle.parameters bundle .finalCoefficients)
    let event := fun input => NativeTranscript.Observation.hash input (List.ofFn (sha512 e.2 input))
    let history := (List.finRange 16).flatMap blindLog ++ (List.finRange 13).flatMap switchLog ++
      [event profile,event blindContext,event switchContext]
    let log := (ConstructedGoldPbsMachineHistory.result comparison fuel e).2
    history ⊆ log → (OracleProgram.run (program ctx mem) e.2).run.2.Sublist log →
      Replay (setup trusted key decode) comparison e ctx mem := by
  intro bundle profile blindContext switchContext event history log setupSeen verifySeen
  have covered : (OracleProgram.run (setup trusted key decode) e.2).run.2 ⊆ history :=
    calibrated_setup_observations_covered trusted key decode e.2 blindLog switchLog blind switch
  exact ⟨fuel,List.Subset.trans covered setupSeen,verifySeen⟩

open FormalProof4FHE.HasteBoots ClassicalGoldRoleBundle ConstructedGoldPbsExternalSetup
  ConstructedGoldClassicalStandardEntry ConstructedGoldPbsIncrementSplit InputIndexedOracle in
set_option maxHeartbeats 3000000 in
/-- A complete canonical public-file comparison supplies the entrypoint's
public bytes once the provisioned fields agree with the recorded setup. -/
theorem recorded_setup_public_bytes {M : Type} (trusted : Context M) (key : Key)
    (decode : Input → Option (Packet M)) (w other : World)
    (blindLog : Fin 16 → List NativeTranscript.Observation)
    (switchLog : Fin 13 → List NativeTranscript.Observation)
    (blind : ∀ i, CompletedSetupRoot w 9 (blindFamily trusted.bundle (nttRoot trusted.runtime.tables) key i) (blindLog i))
    (switch : ∀ i, CompletedSetupRoot w 5
      (switchRoot trusted.bundle (nttRoot trusted.runtime.tables) (key.switching i)) (switchLog i))
    (file : Slice Std.U8) (chunks : List (Slice Std.U8)) (stop : Std.Usize)
    (writes : matchChunks file 0#usize chunks = ok (some stop))
    (complete : statement.matched_file file stop = ok true)
    (provisioned : Roots) (parsed : decodePublicSetup (file.val.map wireByte) = some provisioned)
    (blindWrites : ∀ i, nativeSetupTreeWrites w 9 (blind i).jobs (blind i).leaf (provisioned.blind i))
    (switchWrites : ∀ i, nativeSetupTreeWrites w 5 (switch i).jobs (switch i).leaf (provisioned.switching i))
    (profileId : provisioned.id = sha512 w
      (NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description trusted.bundle.specification)))
    (blindId : provisioned.blindContext =
      sha512 w (NativeGoldPbsParameters.contextInput (parameters trusted.bundle .coefficients)))
    (switchId : provisioned.switchingContext =
      sha512 w (NativeGoldPbsParameters.contextInput (parameters trusted.bundle .finalCoefficients))) :
    let bundle := trusted.bundle
    let profile := NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description bundle.specification)
    let blindContext := NativeGoldPbsParameters.contextInput (parameters bundle .coefficients)
    let switchContext := NativeGoldPbsParameters.contextInput (parameters bundle .finalCoefficients)
    let event := fun input => NativeTranscript.Observation.hash input (List.ofFn (sha512 w input))
    let history := (List.finRange 16).flatMap blindLog ++ (List.finRange 13).flatMap switchLog ++
      [event profile,event blindContext,event switchContext]
    ObservationReplay.Agrees other history →
      file.val.map wireByte = (OracleProgram.run (setup trusted key decode) other).run.1.publicData := by
  intro bundle profile blindContext switchContext event history agrees
  have replay := (calibrated_setup_from_completed_roots trusted key decode w other blindLog switchLog blind switch).2 agrees
  rw [replay]
  obtain ⟨blindRoots,switchRoots⟩ := calibrated_setup_native_root_families trusted key w blindLog switchLog
    blind switch provisioned blindWrites switchWrites
  have built : (OracleProgram.run (setup trusted key decode) w).run.1 = deploy trusted key decode provisioned := by
    simp only [setup,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
      OracleProgram.run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,List.append_nil]
    rw [← blindRoots,← switchRoots,← profileId,← blindId,← switchId]
  rw [built,← serialized_file file chunks stop writes complete]
  exact ((serialized_deployment_setup trusted key decode file chunks stop writes complete provisioned).mp parsed).symm

end HasteBootsExtractedStatement
