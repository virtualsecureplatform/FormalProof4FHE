namespace HasteBootsExtractedStatement
open FormalProof4FHE.HasteBoots
open Aeneas Aeneas.Std Result

/-- The pinned PartialEq implementation succeeds on every pair of stored
words and compares their field values, including noncanonical encodings. -/
theorem equal_words_exact (a b : Std.U64) :
    statement.native_field.equal_words a b =
      ok (decide (NativeFieldRepresentation.goldValue (wireWord a) =
        NativeFieldRepresentation.goldValue (wireWord b))) := by
  have read (x : Std.U64) : ∃ v, statement.native_field.Goldilocks.as_canonical_u64 x = ok v ∧
      v.val = (NativeFieldRepresentation.goldValue (wireWord x)).val := by
    obtain ⟨f,v,created,_,run,val⟩ := native_gold_field x
    change ok x = ok f at created
    cases Result.ok.inj created
    exact ⟨v,run,val⟩
  obtain ⟨u,ru,vu⟩ := read a
  obtain ⟨v,rv,vv⟩ := read b
  have eqv : u = v ↔ NativeFieldRepresentation.goldValue (wireWord a) =
      NativeFieldRepresentation.goldValue (wireWord b) := by
    constructor
    · intro h
      apply ZMod.val_injective
      rw [← vu,← vv,h]
    · intro h
      apply UScalar.eq_of_val_eq
      rw [vu,vv,h]
  simp only [statement.native_field.equal_words,
    statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks.eq,ru,rv,bind_tc_ok,eqv]

/-- The extracted negation used in the key-switch target table yields the
same raw word as native Goldilocks negation for every stored representative. -/
theorem key_switch_neg_word_exact (raw : Std.U64) :
    ∃ negated, statement.native_field.key_switch_neg_word raw = ok negated ∧
      wireWord negated = NativeGoldArithmetic.neg (wireWord raw) := by
  obtain ⟨field,value,created,_,read,val⟩ := native_gold_field raw
  change ok raw = ok field at created
  cases Result.ok.inj created
  change statement.native_field.to_canonical_u64 raw = ok value at read
  have canonical : value.val = NativeFieldRepresentation.goldCanonical (wireWord raw) :=
    val.trans (NativeFieldRepresentation.goldValue_val _)
  have modulus : statement.native_field.P.val = NativeFields.goldilocksModulus := by
    unfold statement.native_field.P NativeFields.goldilocksModulus
    rfl
  unfold statement.native_field.key_switch_neg_word
  rw [read,bind_tc_ok]
  by_cases zero : value = 0#u64
  · have zeroVal : NativeFieldRepresentation.goldCanonical (wireWord raw) = 0 := by
      rw [← canonical,zero]
      rfl
    refine ⟨0#u64,by rw [ite_eq_left zero],Fin.ext ?_⟩
    change 0 = NativeGoldArithmetic.negRaw (wireWord raw)
    simp [NativeGoldArithmetic.negRaw,zeroVal]
  · have nonzero : NativeFieldRepresentation.goldCanonical (wireWord raw) ≠ 0 := by
      intro h
      apply zero
      apply UScalar.eq_of_val_eq
      rw [canonical,h]
      rfl
    have fits : value.val ≤ statement.native_field.P.val := by
      rw [canonical,modulus]
      exact (NativeFieldRepresentation.goldCanonical_lt _).le
    obtain ⟨negated,subtracted,word,_⟩ := WP.spec_imp_exists (UScalar.sub_spec (x := statement.native_field.P) (y := value) fits)
    refine ⟨negated,by rwa [ite_eq_right zero],Fin.ext ?_⟩
    change negated.val = NativeGoldArithmetic.negRaw (wireWord raw)
    rw [word,modulus,canonical,NativeGoldArithmetic.negRaw,ite_eq_right nonzero]

private def extractedKeySwitchNeg (word : NativeFieldRepresentation.GoldWord) :
    NativeFieldRepresentation.GoldWord :=
  match statement.native_field.key_switch_neg_word ⟨BitVec.ofFin word⟩ with
  | ok negated => wireWord negated
  | _ => 0

private theorem extracted_key_switch_neg_exact (word : NativeFieldRepresentation.GoldWord) :
    extractedKeySwitchNeg word = NativeGoldArithmetic.neg word := by
  obtain ⟨out,ran,computed⟩ := key_switch_neg_word_exact ⟨BitVec.ofFin word⟩
  unfold extractedKeySwitchNeg
  rw [ran]
  exact computed

/-- Construct the public key-switch input table with the extracted field negation. -/
private def calibratedKeySwitchInputTable (ctx : NativeGoldKeySwitchWire.Input) :
    Option NativeGoldPackedFold.Table :=
  let n := ctx.key.config.n.val
  if ctx.accumulator.val.length = 2 * n then
    let half := (ctx.accumulator.val.take n).map extractedKeySwitchNeg
    NativeGoldKeySwitchTables.checked (ctx.parameters 3).numVariables.val
      (ctx.parameters 3).width.val (half ++ half)
  else none

theorem calibrated_key_switch_input_table_exact (ctx : NativeGoldKeySwitchWire.Input) :
    calibratedKeySwitchInputTable ctx = NativeGoldKeySwitchTables.input ctx := by
  have negation : extractedKeySwitchNeg = NativeGoldArithmetic.neg :=
    funext extracted_key_switch_neg_exact
  simp only [calibratedKeySwitchInputTable, NativeGoldKeySwitchTables.input, negation]

open NativeGoldKeySwitchTables NativeFieldRepresentation in
/-- Populate the public extraction tables with the checked Rust negation
and compiled body arithmetic. The packed table dimensions are retained. -/
noncomputable def calibratedKeySwitchExtractionTables (ctx : NativeGoldKeySwitchWire.Input) :
    Option (NativeGoldPackedFold.Table × NativeGoldPackedFold.Table) :=
  let n := ctx.key.config.n.val
  let lwe := ctx.key.config.lwe.val
  if ctx.accumulator.val.length = 2*n ∧ ctx.outputA.val.length = lwe then
    (ctx.outputA.val[0]?).bind (fun first =>
      (ctx.accumulator.val[n]?).bind (fun body =>
        (NativeGoldPbsPublicInputs.lut ctx.key.config.n 1).bind (fun lut =>
          (lut[0]?).bind (fun bias =>
            let initialMask := (List.replicate (2*n) (0 : GoldWord)).set 0 1
            let initialTarget := (List.replicate (2*n) (0 : GoldWord)).set 0 first
            (((List.range (lwe-1)).map (fun i => i+1)).foldlM (fun (pair : List GoldWord × List GoldWord) i =>
              (ctx.outputA.val[i]?).map (fun value =>
                (pair.1.set (n-i) 1,pair.2.set (n-i) (extractedKeySwitchNeg value)))) (initialMask,initialTarget)).bind (fun (mask,target) =>
                  let mask := mask.set n 1
                  let target := target.set n (compiledSubWord (compiledSubWord ctx.outputB body) bias)
                  (checked (ctx.parameters 0).numVariables.val (ctx.parameters 0).width.val mask).bind (fun mask =>
                    (checked (ctx.parameters 0).numVariables.val (ctx.parameters 0).width.val target).map (mask,·)))))))
  else none

theorem calibrated_key_switch_extraction_tables_exact (ctx : NativeGoldKeySwitchWire.Input) :
    calibratedKeySwitchExtractionTables ctx = NativeGoldKeySwitchTables.extraction ctx := by
  simp only [calibratedKeySwitchExtractionTables,NativeGoldKeySwitchTables.extraction,
    extracted_key_switch_neg_exact,compiled_sub_word_exact]

/-- The inherited calibrated PCS validation succeeds for all stored rows,
including noncanonical field representatives. -/
theorem validate_folded_values_total (row : Slice Std.U64) :
    statement.native_field.validate_folded_values row = ok (.Ok ()) := rfl

/-- The vector inequality in check_folded takes both lengths into account
and short-circuits at the first pair with distinct field values. -/
theorem folded_row_mismatch_exact (left right : alloc.vec.Vec Std.U64) :
    let field := fun x : Std.U64 => NativeFieldRepresentation.goldValue (wireWord x)
    statement.native_field.folded_row_mismatch left right =
      ok (decide (left.val.map field ≠ right.val.map field)) := by
  intro field
  let cmp := statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
  have ne (a b : Std.U64) : cmp.ne a b = ok (decide (field a ≠ field b)) := by
    change (do let same ← statement.native_field.equal_words a b; ok (!same)) = _
    rw [equal_words_exact,bind_tc_ok]
    simp [field]
  have zipped (xs ys : List Std.U64) (len : xs.length = ys.length) :
      (xs.zip ys).anyM (fun p => cmp.ne p.1 p.2) = ok (decide (xs.map field ≠ ys.map field)) := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all [pure]
    | cons a xs ih =>
      cases ys with
      | nil => simp at len
      | cons b ys =>
        have rest : xs.length = ys.length := by simpa using len
        by_cases h : field a = field b
        · simpa [ne,h,pure] using ih ys rest
        · simp [ne,h,pure]
  change (if left.val.length = right.val.length then
    (left.val.zip right.val).anyM (fun p => cmp.ne p.1 p.2) else ok true) = _
  split
  · exact zipped _ _ ‹_›
  · rename_i diff
    have mismatch : left.val.map field ≠ right.val.map field := fun h =>
      diff (by simpa using congrArg List.length h)
    simp [mismatch]

private theorem batch_group_zipped_keys_equal {T K : Type} [DecidableEq K]
    (key : T → K) (compare : T → T → Result Bool)
    (checked : ∀ x y, compare x y = ok (decide (key x = key y)))
    (left right : List T) (size : left.length = right.length) :
    (left.zip right).allM (fun (x, y) => compare x y) =
      ok (decide (left.map key = right.map key)) := by
  induction left generalizing right with
  | nil => cases right <;> simp_all [pure]
  | cons first rest ih =>
    cases right with
    | nil => simp at size
    | cons other tail =>
      have sameSize : rest.length = tail.length := by simpa using size
      by_cases equal : key first = key other
      · simpa [checked, equal, pure] using ih tail sameSize
      · simp [checked, equal, pure]

open FormalProof4FHE.HasteBoots in
private def batchGroupMatrixKey (matrix : statement.GroupMatrix Std.U64) : NativeGoldQueryGroups.MatrixKey :=
  (matrix.width.val, matrix.values.val.map (fun word => NativeFieldRepresentation.goldCanonical (wireWord word)))

open FormalProof4FHE.HasteBoots in
def batchGroupPairKey (pair : statement.GroupPair Std.U64) : NativeGoldQueryGroups.PairKey :=
  (batchGroupMatrixKey pair.zero, batchGroupMatrixKey pair.one)

open FormalProof4FHE.HasteBoots in
private theorem batch_group_matrix_eq_exact (left right : statement.GroupMatrix Std.U64) :
    statement.GroupMatrix.Insts.CoreCmpPartialEqGroupMatrix.eq
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks left right =
      ok (decide (batchGroupMatrixKey left = batchGroupMatrixKey right)) := by
  let key := fun word : Std.U64 => NativeFieldRepresentation.goldCanonical (wireWord word)
  let eq := statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
  have words (x y : Std.U64) : eq.eq x y = ok (decide (key x = key y)) := by
    change statement.native_field.equal_words x y = _
    have equiv : NativeFieldRepresentation.goldValue (wireWord x) =
        NativeFieldRepresentation.goldValue (wireWord y) ↔ key x = key y := by
      unfold key
      rw [← NativeFieldRepresentation.goldValue_val, ← NativeFieldRepresentation.goldValue_val]
      constructor
      · exact congrArg ZMod.val
      · intro same
        apply ZMod.val_injective
        exact same
    simp only [equal_words_exact, equiv]
  by_cases width : left.width = right.width
  · rw [statement.GroupMatrix.Insts.CoreCmpPartialEqGroupMatrix.eq, ite_eq_left width]
    unfold alloc.vec.partial_eq.PartialEqVec.eq
    have keys : (batchGroupMatrixKey left = batchGroupMatrixKey right) ↔
        left.values.val.map key = right.values.val.map key := by
      simp [batchGroupMatrixKey, key, width]
    simp only [keys]
    split
    · exact batch_group_zipped_keys_equal key eq.eq words _ _ ‹_›
    · rename_i distinct
      have unequal : left.values.val.map key ≠ right.values.val.map key := fun same =>
        distinct (by simpa using congrArg List.length same)
      simp [unequal]
  · have raw : left.width.val ≠ right.width.val := fun same => width (UScalar.eq_of_val_eq same)
    simp [statement.GroupMatrix.Insts.CoreCmpPartialEqGroupMatrix.eq, width, batchGroupMatrixKey, raw]

open FormalProof4FHE.HasteBoots in
private theorem batch_group_pair_ne_exact (left right : statement.GroupPair Std.U64) :
    (statement.GroupPair.Insts.CoreCmpPartialEqGroupPair
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks).ne left right =
      ok (decide (batchGroupPairKey left ≠ batchGroupPairKey right)) := by
  change (do
    let equal ← statement.GroupPair.Insts.CoreCmpPartialEqGroupPair.eq
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks left right
    ok (!equal)) = _
  by_cases same : batchGroupMatrixKey left.zero = batchGroupMatrixKey right.zero <;>
    simp [statement.GroupPair.Insts.CoreCmpPartialEqGroupPair.eq, batch_group_matrix_eq_exact,
      batchGroupPairKey, same, bind_tc_ok]

open FormalProof4FHE.HasteBoots in
/-- Construct the exact left prefix and compare both matrices of every pair,
using field equality for Goldilocks values. -/
theorem batch_native_prefix_equal_exact (left right : Slice (statement.GroupPair Std.U64)) (count : Std.Usize)
    (leftBound : count.val ≤ left.val.length) (rightBound : count.val ≤ right.val.length) :
    statement.batch_prefix_equal (statement.GroupPair.Insts.CoreCmpPartialEqGroupPair
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks) left right count =
      ok (decide ((left.val.take count.val).map batchGroupPairKey = (right.val.take count.val).map batchGroupPairKey)) := by
  obtain ⟨leftPrefix, readLeft, leftAt, leftSize⟩ := WP.spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨count⟩ left leftBound)
  obtain ⟨rightPrefix, readRight, rightAt, rightSize⟩ := WP.spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨count⟩ right rightBound)
  let eq := statement.GroupPair.Insts.CoreCmpPartialEqGroupPair
    statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
  have agrees (x y : statement.GroupPair Std.U64) :
      (do let different ← eq.ne x y; ok (decide (¬ different = true))) = ok (decide (batchGroupPairKey x = batchGroupPairKey y)) := by
    rw [batch_group_pair_ne_exact, bind_tc_ok]
    by_cases same : batchGroupPairKey x = batchGroupPairKey y <;> simp [same]
  simp only [statement.batch_prefix_equal, Slice.index_SliceIndexRangeToUsizeSliceInst, readLeft, readRight, bind_tc_ok]
  change core.slice.cmp.PartialEqSlice.eq eq leftPrefix rightPrefix = _
  unfold core.slice.cmp.PartialEqSlice.eq
  have sizes : leftPrefix.length = rightPrefix.length := leftSize.trans rightSize.symm
  rw [ite_eq_left sizes]
  simpa only [leftAt, rightAt, List.slice_zero_j] using
    batch_group_zipped_keys_equal batchGroupPairKey (fun x y => do let different ← eq.ne x y; ok (decide (¬ different = true)))
      agrees leftPrefix.val rightPrefix.val sizes

open FormalProof4FHE.HasteBoots in
/-- Transport native prefix equality to the exact keys used by the
representative search and the prepared batch response groups. -/
theorem batch_native_prefix_key_exact
    (left right : Slice (statement.GroupPair Std.U64)) (count : Std.Usize)
    (leftQuery rightQuery : NativeGoldPcsWire.Query)
    (leftAt : left.val.map batchGroupPairKey = leftQuery.val.map NativeGoldQueryGroups.pairKey)
    (rightAt : right.val.map batchGroupPairKey = rightQuery.val.map NativeGoldQueryGroups.pairKey)
    (leftBound : count.val ≤ left.val.length) (rightBound : count.val ≤ right.val.length) :
    statement.batch_prefix_equal (statement.GroupPair.Insts.CoreCmpPartialEqGroupPair
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks) left right count =
      ok (decide (NativeGoldQueryGroups.key count.val leftQuery = NativeGoldQueryGroups.key count.val rightQuery)) := by
  rw [batch_native_prefix_equal_exact left right count leftBound rightBound]
  simp only [NativeGoldQueryGroups.key, List.map_take, leftAt, rightAt]

open FormalProof4FHE.HasteBoots in
private def liveBatchGroupKey
    (queries : NativePrefixCodec.Vector NativeGoldPcsWire.Query)
    (count position : Std.Usize) : NativeGoldQueryGroups.Key :=
  ((queries.val[position.val]?).map (NativeGoldQueryGroups.key count.val)).getD []

open FormalProof4FHE.HasteBoots in
private theorem batch_live_group_compare_exact
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (modeled : NativePrefixCodec.Vector NativeGoldPcsWire.Query)
    (arraysAt : queries.val.map (fun pairs => pairs.val.map batchGroupPairKey) =
      modeled.val.map (fun pairs => pairs.val.map NativeGoldQueryGroups.pairKey))
    (count representative current : Std.Usize)
    (bounds : ∀ row ∈ queries.val, count.val ≤ row.val.length)
    (within : representative.val < queries.val.length)
    (query : alloc.vec.Vec (statement.GroupPair Std.U64))
    (queryAt : queries.val[current.val]? = some query) :
    statement.batch_group_compare (statement.GroupPair.Insts.CoreCmpPartialEqGroupPair
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks)
      queries (alloc.vec.Vec.deref query) count representative =
      ok (decide (liveBatchGroupKey modeled count representative = liveBatchGroupKey modeled count current)) := by
  obtain ⟨entry, read, entryAt⟩ := WP.spec_imp_exists
    (Slice.index_usize_spec queries representative within)
  have entryRead : queries.val[representative.val]? = some entry :=
    (List.getElem?_eq_getElem within).trans (congrArg some entryAt.symm)
  have project (position : Std.Usize) (row : alloc.vec.Vec (statement.GroupPair Std.U64))
      (atRow : queries.val[position.val]? = some row) :
      (row.val.take count.val).map batchGroupPairKey = liveBatchGroupKey modeled count position := by
    have same := congrArg (fun rows : List (List NativeGoldQueryGroups.PairKey) => rows[position.val]?) arraysAt
    simp only [List.getElem?_map, atRow, Option.map_some] at same
    obtain ⟨modelRow, modelAt, equal⟩ := Option.map_eq_some_iff.mp same.symm
    simp only [liveBatchGroupKey, modelAt, Option.map_some, Option.getD_some, NativeGoldQueryGroups.key,
      List.map_take, equal]
  rw [statement.batch_group_compare, read, bind_tc_ok]
  have entryMem : entry ∈ queries.val := entryAt.symm ▸ List.getElem_mem within
  obtain ⟨queryBound, queryRead⟩ := List.getElem?_eq_some_iff.mp queryAt
  have queryMem : query ∈ queries.val := queryRead ▸ List.getElem_mem queryBound
  dsimp only
  rw [batch_native_prefix_equal_exact (alloc.vec.Vec.deref entry) (alloc.vec.Vec.deref query)
    count (bounds entry entryMem) (bounds query queryMem)]
  change ok (decide ((entry.val.take count.val).map batchGroupPairKey =
    (query.val.take count.val).map batchGroupPairKey)) = _
  simp only [project _ _ entryRead, project _ _ queryAt]

open FormalProof4FHE.HasteBoots in
/-- The representative search reads the live query array through the Rust
comparison callback. Its result and update implement one canonical group step. -/
theorem batch_live_group_step_exact
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (modeled : NativePrefixCodec.Vector NativeGoldPcsWire.Query)
    (arraysAt : queries.val.map (fun pairs => pairs.val.map batchGroupPairKey) =
      modeled.val.map (fun pairs => pairs.val.map NativeGoldQueryGroups.pairKey))
    (count index : Std.Usize)
    (bounds : ∀ row ∈ queries.val, count.val ≤ row.val.length)
    (query : alloc.vec.Vec (statement.GroupPair Std.U64))
    (queryAt : queries.val[index.val]? = some query)
    (representatives groups : alloc.vec.Vec Std.Usize)
    (inRange : ∀ representative ∈ representatives.val, representative.val < queries.val.length)
    (room : groups.val.length < Usize.max) (representativeRoom : representatives.val.length < Usize.max) :
    let check := statement.batch_group_compare (statement.GroupPair.Insts.CoreCmpPartialEqGroupPair
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks)
      queries (alloc.vec.Vec.deref query) count
    let callback : core.ops.function.FnMut Unit Std.Usize Bool :=
      { FnOnceInst := ⟨fun _ => check⟩
        call_mut := fun state representative => do
          let result ← check representative
          ok (result, state) }
    ∃ group representatives' groups',
      statement.batch_group_find callback (alloc.vec.Vec.deref representatives) () = ok group ∧
      statement.batch_group_update representatives groups index group = ok (representatives', groups') ∧
      let key := liveBatchGroupKey modeled count
      let step := BatchGrouping.step (representatives.val.map key) (key index)
      representatives'.val.map key = step.1 ∧
      groups'.val.map UScalar.val = groups.val.map UScalar.val ++ [step.2] := by
  intro check callback
  apply batch_group_find_and_update_exact callback (liveBatchGroupKey modeled count)
    representatives groups index () _ room representativeRoom
  intro current representative member
  cases current
  refine ⟨(), ?_⟩
  have compared := batch_live_group_compare_exact queries modeled arraysAt count representative index
    bounds (inRange representative member) query queryAt
  change check representative = _ at compared
  simp only [callback, compared, bind_tc_ok]

private theorem batch_group_queries_loop_unfold {T : Type} (eq : core.cmp.PartialEq T T)
    (queries : Slice (alloc.vec.Vec T)) (count index : Std.Usize)
    (representatives groups : alloc.vec.Vec Std.Usize) :
    statement.batch_group_queries_loop eq queries count representatives groups index =
      match statement.batch_group_queries_loop.body eq queries count representatives groups index with
      | ok (.cont (nextRepresentatives, nextGroups, next)) =>
        statement.batch_group_queries_loop eq queries count nextRepresentatives nextGroups next
      | ok (.done found) => ok found
      | fail error => fail error
      | div => div := by
  unfold statement.batch_group_queries_loop
  rw [loop]
  dsimp only
  cases statement.batch_group_queries_loop.body eq queries count representatives groups index with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

private theorem batch_group_update_preserves_indices
    (representatives groups representatives' groups' : alloc.vec.Vec Std.Usize)
    (index : Std.Usize) (group : Option Std.Usize)
    (room : groups.val.length < Usize.max) (repRoom : representatives.val.length < Usize.max)
    (ran : statement.batch_group_update representatives groups index group = ok (representatives', groups'))
    (inRange : ∀ j ∈ representatives.val, j.val < index.val)
    (repLen : representatives.val.length ≤ index.val) (groupLen : groups.val.length = index.val) :
    (∀ j ∈ representatives'.val, j.val < index.val + 1) ∧
    representatives'.val.length ≤ index.val + 1 ∧ groups'.val.length = index.val + 1 ∧
    representatives'.val = (match group with
      | none => representatives.val ++ [index]
      | some _ => representatives.val) := by
  cases group with
  | none =>
    obtain ⟨newGroups, pushed, gs⟩ := WP.spec_imp_exists
      (alloc.vec.Vec.push_spec groups (alloc.vec.Vec.len representatives) room)
    obtain ⟨newRepresentatives, added, rs⟩ := WP.spec_imp_exists
      (alloc.vec.Vec.push_spec representatives index repRoom)
    rw [statement.batch_group_update, pushed, added, bind_tc_ok, bind_tc_ok] at ran
    obtain ⟨sameR, sameG⟩ := Prod.mk.inj (Result.ok.inj ran)
    subst representatives'
    subst groups'
    refine ⟨?_, ?_, ?_, rs⟩
    · intro j member
      rw [rs] at member
      rcases List.mem_append.mp member with old | new
      · exact Nat.lt_succ_of_lt (inRange j old)
      · obtain rfl := List.mem_singleton.mp new
        omega
    · simp [rs, repLen]
    · simp [gs, groupLen]
  | some nativeGroup =>
    obtain ⟨newGroups, pushed, gs⟩ := WP.spec_imp_exists (alloc.vec.Vec.push_spec groups nativeGroup room)
    rw [statement.batch_group_update, pushed, bind_tc_ok] at ran
    obtain ⟨sameR, sameG⟩ := Prod.mk.inj (Result.ok.inj ran)
    subst representatives'
    subst groups'
    exact ⟨fun j member => Nat.lt_succ_of_lt (inRange j member), by omega, by simp [gs, groupLen], rfl⟩

open FormalProof4FHE.HasteBoots in
/-- The original query positions used to prepare structured batch weights. -/
def batchRepresentativePositions (left : Nat) (queries : NativePrefixCodec.Vector NativeGoldPcsWire.Query) :
    List Nat :=
  List.ofFn (fun group : Fin (NativeGoldQueryGroups.groupCount left queries) =>
    (NativeGoldQueryGroups.representative left queries group).val)

open FormalProof4FHE.HasteBoots in
/-- The production query loop produces the exact representative keys and group
numbers used by the batch preparation and claim checks. -/
theorem batch_live_group_queries_exact
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (modeled : NativePrefixCodec.Vector NativeGoldPcsWire.Query)
    (arraysAt : queries.val.map (fun pairs => pairs.val.map batchGroupPairKey) =
      modeled.val.map (fun pairs => pairs.val.map NativeGoldQueryGroups.pairKey))
    (count : Std.Usize) (bounds : ∀ row ∈ queries.val, count.val ≤ row.val.length) :
    let eq := statement.GroupPair.Insts.CoreCmpPartialEqGroupPair
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
    ∃ representatives groups, statement.batch_group_queries eq queries count = ok (representatives, groups) ∧
      (representatives.val.map (liveBatchGroupKey modeled count), groups.val.map UScalar.val) =
        BatchGrouping.compute (NativeGoldQueryGroups.keys count.val modeled) ∧
      representatives.val.map UScalar.val = batchRepresentativePositions count.val modeled := by
  intro eq
  let key := liveBatchGroupKey modeled count
  let keys := NativeGoldQueryGroups.keys count.val modeled
  have size : keys.length = queries.val.length := by
    simpa [keys, NativeGoldQueryGroups.keys] using congrArg List.length arraysAt.symm
  have keyAt (word : Std.Usize) (inside : word.val < keys.length) :
      keys[word.val] = key word := by
    have modeledInside : word.val < modeled.val.length := by
      simpa [keys, NativeGoldQueryGroups.keys] using inside
    simp only [keys, key, NativeGoldQueryGroups.keys, List.getElem_map, liveBatchGroupKey,
      List.getElem?_eq_getElem modeledInside, Option.map_some, Option.getD_some]
  have run : ∀ remaining (index : Std.Usize) (representatives groups : alloc.vec.Vec Std.Usize),
      index.val ≤ queries.val.length →
      queries.val.length - index.val = remaining →
      representatives.val.length ≤ index.val → groups.val.length = index.val →
      (∀ j ∈ representatives.val, j.val < index.val) →
      (∀ k ∈ keys.take index.val, k ∈ representatives.val.map key) →
      (∀ j ∈ representatives.val, key j ∉ keys.take j.val) →
      ∃ finalGroups finalRepresentatives,
        statement.batch_group_queries_loop eq queries count representatives groups index =
          ok (finalRepresentatives, finalGroups) ∧
        let expected := BatchGrouping.run (representatives.val.map key) (keys.drop index.val)
        finalRepresentatives.val.map key = expected.1 ∧
        finalGroups.val.map UScalar.val = groups.val.map UScalar.val ++ expected.2 ∧
        (∀ j ∈ finalRepresentatives.val, j.val < keys.length) ∧
        (∀ j ∈ finalRepresentatives.val, key j ∉ keys.take j.val) := by
    intro remaining
    induction remaining with
    | zero =>
      intro index representatives groups atMost rest _ _ inRange _ first
      have guard : ¬ index < Slice.len queries := by
        change ¬ index.val < (Slice.len queries).val
        rw [Slice.len_val]
        change ¬ index.val < queries.val.length
        omega
      refine ⟨groups, representatives, ?_, ?_, ?_, fun j member => by have := inRange j member; omega, first⟩
      · rw [batch_group_queries_loop_unfold]
        simp [statement.batch_group_queries_loop.body, guard]
      all_goals
        have empty : keys.drop index.val = [] := List.drop_eq_nil_iff.mpr (by omega)
        simp [empty, BatchGrouping.run]
    | succ remaining ih =>
      intro index representatives groups _ rest repLen groupLen inRange covered first
      have inside : index.val < queries.val.length := by omega
      have guard : index < Slice.len queries := by
        change index.val < (Slice.len queries).val
        rwa [Slice.len_val]
      have capacity := queries.length_ineq
      have room : groups.val.length < Usize.max := by omega
      have repRoom : representatives.val.length < Usize.max := by omega
      obtain ⟨query, read, queryAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec queries index inside)
      have queryRead : queries.val[index.val]? = some query :=
        (List.getElem?_eq_getElem inside).trans (congrArg some queryAt.symm)
      let state : statement.batch_group_queries.closure (statement.GroupPair Std.U64) := (queries, query, count)
      let callback := statement.batch_group_queries.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool eq
      obtain ⟨group, found, groupAt⟩ := batch_group_find_exact_of_state callback (alloc.vec.Vec.deref representatives)
        (fun representative => decide (key representative = key index)) (· = state)
        (by
          intro current representative atState member
          subst current
          refine ⟨state, ?_, rfl⟩
          have compared := batch_live_group_compare_exact queries modeled arraysAt count representative index
            bounds ((inRange representative member).trans inside) query queryRead
          simp only [callback, statement.batch_group_queries.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut,
            state, eq, compared, bind_tc_ok, key]) state rfl
      have chosen : group.map UScalar.val =
          let entries := representatives.val.map key
          let pos := entries.findIdx (fun entry => decide (entry = key index))
          if pos < entries.length then some pos else none := by
        let pos := representatives.val.findIdx (fun representative => decide (key representative = key index))
        change group.map UScalar.val = (if pos < representatives.val.length then some pos else none) at groupAt
        simpa only [batch_findIdx_project, List.length_map] using groupAt
      obtain ⟨nextRepresentatives, nextGroups, updated, repAt, groupsAt⟩ :=
        batch_group_update_exact key representatives groups index group room repRoom chosen
      obtain ⟨nextRange, nextRepLen, nextGroupLen, nextWords⟩ := batch_group_update_preserves_indices
        representatives groups nextRepresentatives nextGroups index group room repRoom updated inRange repLen groupLen
      obtain ⟨next, incremented, nextAt⟩ :=
        WP.spec_imp_exists (Usize.add_spec (x := index) (y := 1#usize) (by change index.val + 1 ≤ Usize.max; omega))
      change next.val = index.val + 1 at nextAt
      have nextCoverage (k) (member : k ∈ keys.take next.val) : k ∈ nextRepresentatives.val.map key := by
        rw [nextAt, List.take_succ_eq_append_getElem (show index.val < keys.length by omega),
          keyAt index (by omega)] at member
        rw [repAt]
        rcases List.mem_append.mp member with old | added
        · exact List.IsPrefix.sublist (BatchGrouping.step_prefix _ _) |>.subset (covered k old)
        · obtain rfl := List.mem_singleton.mp added
          exact List.mem_iff_getElem?.mpr ⟨_, BatchGrouping.step_lookup _ _⟩
      have nextFirst (j) (member : j ∈ nextRepresentatives.val) : key j ∉ keys.take j.val := by
        rw [nextWords] at member
        cases group with
        | some found => exact first j member
        | none =>
          rcases List.mem_append.mp member with old | new
          · exact first j old
          · have same : j = index := List.mem_singleton.mp new
            subst j
            intro earlier
            have hit := List.findIdx_lt_length_of_exists
              (p := fun k => decide (k = key index)) ⟨key index, covered _ earlier, by simp⟩
            rw [ite_eq_left hit] at chosen
            contradiction
      obtain ⟨finalGroups, finalRepresentatives, executed, repsFinal, groupsFinal, finalRange, finalFirst⟩ :=
        ih next nextRepresentatives nextGroups (by omega) (by omega) (nextAt ▸ nextRepLen) (nextAt ▸ nextGroupLen)
          (fun j member => nextAt ▸ nextRange j member) nextCoverage nextFirst
      refine ⟨finalGroups, finalRepresentatives, ?_, ?_, ?_, finalRange, finalFirst⟩
      · rw [batch_group_queries_loop_unfold]
        simp only [statement.batch_group_queries_loop.body, ite_eq_left guard, read, bind_tc_ok]
        change (match (do
          let selected ← statement.batch_group_find callback (alloc.vec.Vec.deref representatives) state
          let (rs, gs) ← statement.batch_group_update representatives groups index selected
          let after ← index + 1#usize
          ok (ControlFlow.cont (rs, gs, after))) with
          | ok (ControlFlow.cont (rs, gs, after)) => statement.batch_group_queries_loop eq queries count rs gs after
          | ok (ControlFlow.done result) => ok result
          | fail error => fail error
          | div => div) = _
        simp only [found, updated, incremented, bind_tc_ok, executed]
      all_goals
        have suffix : keys.drop index.val = key index :: keys.drop next.val := by
          rw [List.drop_eq_getElem_cons (show index.val < keys.length by omega), keyAt index, nextAt]
      · rw [repAt] at repsFinal
        simpa only [suffix, BatchGrouping.run] using repsFinal
      · rw [repAt, groupsAt, List.append_assoc, List.singleton_append] at groupsFinal
        simpa only [suffix, BatchGrouping.run] using groupsFinal
  let empty := alloc.vec.Vec.new Std.Usize
  obtain ⟨groups, representatives, ran, repsAt, groupsAt, inRange, first⟩ :=
    run queries.val.length 0#usize empty empty (by simp) (by simp) (by decide) (by decide)
      (by simp [empty]) (by simp) (by simp [empty])
  have modeledReps : representatives.val.map key = (BatchGrouping.compute keys).1 := by
    simpa [empty, BatchGrouping.compute] using repsAt
  have repLength : representatives.val.length = (BatchGrouping.compute keys).1.length := by
    simpa only [List.length_map] using congrArg List.length modeledReps
  refine ⟨representatives, groups, ran, ?_, ?_⟩
  · simpa [empty, alloc.vec.Vec.new, BatchGrouping.compute, keys, key] using Prod.ext repsAt groupsAt
  · unfold batchRepresentativePositions
    apply List.ext_getElem (by simpa only [List.length_map, List.length_ofFn] using repLength)
    intro i inside _
    have inReps : i < representatives.val.length := by simpa only [List.length_map] using inside
    let word := representatives.val[i]
    let group : Fin (BatchGrouping.compute keys).1.length := ⟨i, repLength ▸ inReps⟩
    let nativePos : Fin keys.length := ⟨word.val, inRange word (List.getElem_mem inReps)⟩
    let firstPos := BatchGrouping.representative keys group
    have sameKey : key word = (BatchGrouping.compute keys).1.get group := by
      have atSlot := congrArg (fun entries => entries[i]?) modeledReps
      have groupBound : i < (BatchGrouping.compute keys).1.length := group.isLt
      rw [List.getElem?_map, List.getElem?_eq_getElem inReps, Option.map_some,
        List.getElem?_eq_getElem groupBound] at atSlot
      exact Option.some.inj atSlot
    have nativeAt : keys.get nativePos = key word := keyAt word nativePos.isLt
    have modelAt : keys.get firstPos = key word :=
      (BatchGrouping.representative_key keys group).trans sameKey.symm
    have noEarlierNative : ¬ nativePos.val < firstPos.val := by
      intro earlier
      exact BatchGrouping.representative_first keys group nativePos earlier (nativeAt.trans sameKey)
    have noEarlierModel : ¬ firstPos.val < word.val := by
      intro earlier
      have insideTake : firstPos.val < (keys.take word.val).length := by
        rw [List.length_take]
        exact Nat.lt_min.mpr ⟨earlier, firstPos.isLt⟩
      have member := List.getElem_mem insideTake
      rw [List.getElem_take] at member
      exact first word (List.getElem_mem inReps) (modelAt ▸ member)
    simp only [List.getElem_map, List.getElem_ofFn]
    change nativePos.val = firstPos.val
    exact Nat.le_antisymm (Nat.le_of_not_gt noEarlierModel) (Nat.le_of_not_gt noEarlierNative)

/-- The final single-opening comparison borrows the claim as a slice and
owns the finished vector. Full-range indexing preserves both lengths. -/
theorem single_claim_verdict {C : Type} (params : NativeBrakedownContext.Parameters C)
    (query : NativeGoldPcsWire.Query) (response : List NativeFieldRepresentation.GoldWord)
    (claimed : NativeLookupRequestWire.Row) (finished : alloc.vec.Vec Std.U64) (value : Slice Std.U64)
    (claimWords : claimed.val = value.val.map wireWord)
    (computed : NativeGoldPcsArithmetic.finish params.numVariables.val params.width.val params.leftVariables.val
      query.models response = some (finished.val.map wireWord)) :
    claim_compare.mismatch statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks finished value =
      ok (decide (NativeGoldPcsClaim.verify params query response claimed ≠ .ok ())) := by
  have compared := folded_row_mismatch_exact finished value
  change statement.native_field.folded_row_mismatch finished value = _
  rw [compared]
  simp only [NativeGoldPcsClaim.verify,computed,claimWords]
  by_cases same : (finished.val.map wireWord).map NativeFieldRepresentation.goldValue =
      (value.val.map wireWord).map NativeFieldRepresentation.goldValue
  · have equal := (NativeGoldPcsClaim.equal_iff _ _).mpr same
    simp only [List.map_map,Function.comp_def] at same
    simp [equal,same]
  · have unequal : NativeGoldPcsClaim.equal (finished.val.map wireWord) (value.val.map wireWord) = false := by
      apply Bool.eq_false_iff.mpr
      exact fun h => same ((NativeGoldPcsClaim.equal_iff _ _).mp h)
    simp only [List.map_map,Function.comp_def] at same
    simp [unequal,same]

/-- Traverse the native response in destination order. Each checked read
returns its transposed cell, including the first and last lane. -/
theorem single_finish_transpose (copyInst : core.marker.Copy Std.U64) (response : Slice Std.U64)
    (width cols : Std.Usize) (size : response.length = width.val * cols.val) :
    ∃ cells : Fin cols.val → Fin width.val → Std.U64,
      (∀ right lane, claim_compare.response_cell copyInst response
        (Usize.ofNatCore lane.val (lane.isLt.trans width.hmax)) cols
        (Usize.ofNatCore right.val (right.isLt.trans cols.hmax)) = ok (cells right lane)) ∧
      (List.ofFn (fun right => List.ofFn (fun lane => wireWord (cells right lane)))).flatten =
        NativeGoldPcsArithmetic.transpose width.val cols.val (response.val.map wireWord) := by
  let cells := fun (right : Fin cols.val) (lane : Fin width.val) =>
    response.val[lane.val*cols.val+right.val]?.getD 0#u64
  refine ⟨cells,?_,?_⟩
  · intro right lane
    let l := Usize.ofNatCore lane.val (lane.isLt.trans width.hmax)
    let r := Usize.ofNatCore right.val (right.isLt.trans cols.hmax)
    obtain ⟨h,read⟩ := single_column_cell copyInst response l cols r width.val (by simp [l])
      (by simp [r]) size
    change statement.single_column_cell copyInst response l cols r = _
    rw [read]
    have valid : lane.val*cols.val+right.val < response.length := by simpa [l,r] using h
    simp [cells,l,r,List.getElem?_eq_getElem valid]
  · unfold NativeGoldPcsArithmetic.transpose
    congr 1
    apply congrArg List.ofFn
    funext right
    apply congrArg List.ofFn
    funext lane
    simp only [cells,List.getElem?_map]
    cases response.val[lane.val*cols.val+right.val]? <;> rfl

def packedRowAccumulate (coefficients values : List Std.U64) (initial : Std.U64) : Result Std.U64 :=
  (coefficients.zip values).foldlM (fun acc p => singleDotStep acc p.1 p.2) initial

private theorem packed_row_accumulate (coefficients values : List Std.U64) (initial : Std.U64) :
    ∃ out, packedRowAccumulate coefficients values initial = ok out ∧
      wireWord out = NativeGoldMatrix.dotFrom ((coefficients.map wireWord).zip (values.map wireWord)) (wireWord initial) := by
  obtain ⟨out,run,value⟩ := single_dot_accumulation (coefficients.zip values) initial
  refine ⟨out,run,?_⟩
  simpa only [NativeGoldMatrix.dotFrom,List.zip_map,List.foldl_map,Prod.map,wireWord] using value

/-- The second matrix product continues from the first product's exact lazy
word. This applies also when the constant-lane branch passes the same vector twice. -/
theorem packed_fold_lane_exact (width : Nat) (pair : NativeGoldCoefficientsQuery.Pair)
    (left right zeroRow oneRow : List Std.U64) (lane : Fin width)
    (zeroRead : zeroRow.map wireWord = NativeGoldMatrix.row pair.zero lane.val)
    (oneRead : oneRow.map wireWord = NativeGoldMatrix.row pair.one lane.val) :
    ∃ out, (do let first ← packedRowAccumulate zeroRow left 0#u64
               packedRowAccumulate oneRow right first) = ok out ∧
      wireWord out = (NativeGoldPackedFold.combine width pair (left.map wireWord) (right.map wireWord))[lane.val]'(by
        rw [NativeGoldPackedFold.combine_length]; exact lane.isLt) := by
  obtain ⟨first,ranFirst,firstVal⟩ := packed_row_accumulate zeroRow left 0#u64
  obtain ⟨last,ranLast,lastVal⟩ := packed_row_accumulate oneRow right first
  refine ⟨last,by rw [ranFirst]; exact ranLast,?_⟩
  rw [oneRead,firstVal,zeroRead] at lastVal
  simp only [NativeGoldPackedFold.combine,NativeGoldMatrixAccumulate.payload,List.getElem_map,List.getElem_range,
    List.getElem?_map,List.getElem?_range lane.isLt,Option.map_some,Option.getD_some,
    List.getElem?_replicate,lane.isLt,ite_true]
  exact lastVal

def packedMatrixAdd (width : Nat) (coefficients vector initial : List Std.U64) : Result (List Std.U64) :=
  (List.range width).mapM (fun lane => packedRowAccumulate
    ((coefficients.drop (lane*width)).take width) vector (initial[lane]?.getD 0#u64))

private theorem packed_map_words (indices : List Nat) (run : Nat → Result Std.U64)
    (word : Nat → NativeFieldRepresentation.GoldWord)
    (each : ∀ i ∈ indices, ∃ out, run i = ok out ∧ wireWord out = word i) :
    ∃ result, indices.mapM run = ok result ∧ result.map wireWord = indices.map word := by
  induction indices with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons i rest ih =>
    obtain ⟨out,read,value⟩ := each i (by simp)
    obtain ⟨tail,ran,words⟩ := ih (fun j hj => each _ (List.mem_cons_of_mem _ hj))
    exact ⟨out::tail,by simp [List.mapM_cons,read,ran,pure],by simp [value,words]⟩

theorem packed_matrix_add_exact (width : Nat) (matrix : NativeGoldMatrix.Matrix)
    (coefficients vector initial : List Std.U64) (dimensions : matrix.width = width)
    (stored : matrix.values = coefficients.map wireWord) :
    ∃ result, packedMatrixAdd width coefficients vector initial = ok result ∧
      result.map wireWord = NativeGoldMatrixAccumulate.payload width matrix (vector.map wireWord) (initial.map wireWord) := by
  apply packed_map_words
  intro i _
  obtain ⟨out,ran,value⟩ := packed_row_accumulate ((coefficients.drop (i*width)).take width) vector
    (initial[i]?.getD 0#u64)
  refine ⟨out,ran,?_⟩
  simp only [NativeGoldMatrix.row,stored,dimensions,List.map_drop,List.map_take,List.getElem?_map] at *
  have zeroWord : wireWord 0#u64 = 0 := by decide
  cases h : initial[i]? with
  | none => simpa [h,zeroWord] using value
  | some x => simpa [h] using value

def packedComputeRow (width : Nat) (zero one left right : List Std.U64) : Result (List Std.U64) := do
  let first ← packedMatrixAdd width zero left (List.replicate width 0#u64)
  packedMatrixAdd width one right first

theorem packed_compute_row_exact (width : Nat) (pair : NativeGoldCoefficientsQuery.Pair)
    (zero one left right : List Std.U64) (zeroWidth : pair.zero.width = width) (oneWidth : pair.one.width = width)
    (zeroWords : pair.zero.values = zero.map wireWord) (oneWords : pair.one.values = one.map wireWord) :
    ∃ result, packedComputeRow width zero one left right = ok result ∧
      result.map wireWord = NativeGoldPackedFold.combine width pair (left.map wireWord) (right.map wireWord) := by
  obtain ⟨first,run,firstVal⟩ := packed_matrix_add_exact width pair.zero zero left (List.replicate width 0#u64) zeroWidth zeroWords
  obtain ⟨result,finish,value⟩ := packed_matrix_add_exact width pair.one one right first oneWidth oneWords
  have zeroWord : wireWord 0#u64 = 0 := by decide
  exact ⟨result,by simp only [packedComputeRow,run,bind_tc_ok,finish],
    by simpa only [NativeGoldPackedFold.combine,firstVal,List.map_replicate,zeroWord] using value⟩

/-- Row-granularity semantics of the ascending in-place copy loop. -/
private def packedRowWrites {T : Type} (combine : T → T → T) (initial : List T) : Nat → List T
  | 0 => initial
  | k+1 =>
    let rows := packedRowWrites combine initial k
    match rows[2*k]?,rows[2*k+1]? with
    | some left,some right => rows.set k (combine left right)
    | _,_ => rows

private theorem packed_write_prefix {T : Type} (combine : T → T → T) (initial : List T) (k : Nat)
    (fits : 2*k ≤ initial.length) :
    ∀ i, (packedRowWrites combine initial k)[i]? =
      if i < k then Option.map₂ combine initial[2*i]? initial[2*i+1]? else initial[i]? := by
  induction k with
  | zero => simp [packedRowWrites]
  | succ k ih =>
    have prior := ih (by omega)
    have hl : 2*k < initial.length := by omega
    have hr : 2*k+1 < initial.length := by omega
    intro i
    simp only [packedRowWrites,prior (2*k),prior (2*k+1),ite_eq_right (by omega : ¬ 2*k < k),
      ite_eq_right (by omega : ¬ 2*k+1 < k),List.getElem?_eq_getElem hl,List.getElem?_eq_getElem hr]
    by_cases atRow : i = k
    · subst i
      have size : k < (packedRowWrites combine initial k).length := by
        have read := prior k
        rw [ite_eq_right (Nat.lt_irrefl k),List.getElem?_eq_getElem (by omega : k < initial.length)] at read
        exact (List.getElem?_eq_some_iff.mp read).1
      simp [size,hl,hr,Option.map₂]
    · simp only [List.getElem?_set_ne (Ne.symm atRow),prior]
      by_cases earlier : i < k <;> simp [earlier,show (i < k+1) ↔ i < k by omega]

theorem packed_in_place_result {T : Type} (combine : T → T → T) (initial : List T) (count : Nat)
    (fits : 2*count ≤ initial.length) :
    (packedRowWrites combine initial count).take count = List.ofFn (fun i : Fin count =>
      combine (initial[2*i.val]'(by have := i.isLt; omega))
        (initial[2*i.val+1]'(by have := i.isLt; omega))) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take]
  by_cases h : i < count
  · have l : 2*i < initial.length := by omega
    have r : 2*i+1 < initial.length := by omega
    simp [h,packed_write_prefix combine initial count fits,l,r,Option.map₂]
  · simp [h]

def packedFoldRowsWithFlag (constant : Bool) (table : NativeGoldPackedFold.Table) (pair : NativeGoldCoefficientsQuery.Pair) :
    List NativeFieldRepresentation.GoldWord :=
  let count := 2^(table.numVars-1)
  let combine := NativeGoldPackedFold.combine table.width pair
  let rows := List.ofFn (fun i : Fin (2^table.numVars) => NativeGoldPackedFold.cell table i.val)
  (if constant then
     List.replicate count (combine (NativeGoldPackedFold.cell table 0) (NativeGoldPackedFold.cell table 0))
   else (packedRowWrites combine rows count).take count).flatten

def packedFoldRows (table : NativeGoldPackedFold.Table) (pair : NativeGoldCoefficientsQuery.Pair) :=
  packedFoldRowsWithFlag (NativeGoldPackedFold.constant table) table pair

theorem packed_fold_rows_exact (table : NativeGoldPackedFold.Table) (pair : NativeGoldCoefficientsQuery.Pair)
    (positive : table.numVars ≠ 0) : packedFoldRows table pair = NativeGoldPackedFold.foldedValues table pair := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero positive
  unfold packedFoldRows packedFoldRowsWithFlag NativeGoldPackedFold.foldedValues
  cases flag : NativeGoldPackedFold.constant table with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true,reduceIte,hn,Nat.add_one_sub_one]
    rw [packed_in_place_result _ _ _ (by simp [Nat.pow_succ,Nat.mul_comm])]
    simp

/-- Fold the query suffix in its original order, retaining the updated table
between pairs and stopping on the first invalid pair or exhausted table. -/
def packedSuffixRows (table : NativeGoldPackedFold.Table) :
    List NativeGoldCoefficientsQuery.Pair → Option (List NativeFieldRepresentation.GoldWord)
  | [] => some table.values
  | pair :: rest =>
    if NativeGoldPackedFold.validate table && NativeGoldMatrix.validate pair.zero table.width &&
        NativeGoldMatrix.validate pair.one table.width && decide (table.numVars ≠ 0) then
      packedSuffixRows ⟨table.numVars-1,table.width,packedFoldRows table pair⟩ rest
    else none

theorem packed_suffix_rows_exact (table : NativeGoldPackedFold.Table) (pairs : List NativeGoldCoefficientsQuery.Pair) :
    packedSuffixRows table pairs = (NativeGoldPackedFold.loop table pairs).map NativeGoldPackedFold.Table.values := by
  induction pairs generalizing table with
  | nil => rfl
  | cons pair rest ih =>
    simp only [packedSuffixRows,NativeGoldPackedFold.loop,NativeGoldPackedFold.fold]
    split
    next guard =>
      have positive : table.numVars ≠ 0 := by
        simp only [Bool.and_eq_true,decide_eq_true_eq] at guard
        exact guard.2
      rw [packed_fold_rows_exact _ _ positive]
      exact ih _
    next => rfl

/-- With checked dimensions, the suffix execution supplies the previously
required finish result for the extracted vector-to-slice verdict. -/
theorem packed_suffix_claim_verdict {C : Type} (params : NativeBrakedownContext.Parameters C)
    (query : NativeGoldPcsWire.Query) (response : List NativeFieldRepresentation.GoldWord)
    (claimed : NativeLookupRequestWire.Row) (finished : alloc.vec.Vec Std.U64) (value : Slice Std.U64)
    (claimWords : claimed.val = value.val.map wireWord)
    (vars : params.numVariables.val < 64) (left : params.leftVariables.val ≤ params.numVariables.val)
    (arity : query.models.length = params.numVariables.val)
    (size : response.length = params.width.val*2^(params.numVariables.val-params.leftVariables.val))
    (valid : NativeGoldPackedFold.validate ⟨params.numVariables.val-params.leftVariables.val,params.width.val,
      NativeGoldPcsArithmetic.transpose params.width.val (2^(params.numVariables.val-params.leftVariables.val)) response⟩ = true)
    (ran : packedSuffixRows ⟨params.numVariables.val-params.leftVariables.val,params.width.val,
      NativeGoldPcsArithmetic.transpose params.width.val (2^(params.numVariables.val-params.leftVariables.val)) response⟩
      (query.models.drop params.leftVariables.val) = some (finished.val.map wireWord)) :
    claim_compare.mismatch statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks finished value =
      ok (decide (NativeGoldPcsClaim.verify params query response claimed ≠ .ok ())) := by
  apply single_claim_verdict _ _ _ _ _ _ claimWords
  rw [packed_suffix_rows_exact] at ran
  simpa [NativeGoldPcsArithmetic.finish,NativeGoldPackedFold.evaluate,vars,left,arity,size,valid] using ran

/-- Every coordinate supplied to the concrete Goldilocks kernel after its
canonicalization step is the canonical word of the modeled field element. -/
theorem kernel_input_word (raw : Std.U64) :
    ∃ normalized, fieldOps.canonicalized raw = ok normalized ∧
      wireWord normalized = ConstructedGoldPbsSetupExists.word
        (NativeFieldRepresentation.goldValue (wireWord raw)) := by
  obtain ⟨field, value, newField, _, read, val⟩ := native_gold_field raw
  change ok raw = ok field at newField
  cases Result.ok.inj newField
  change statement.native_field.to_canonical_u64 raw = ok value at read
  refine ⟨value, ?_, Fin.ext val⟩
  simp only [statement.native_field.Goldilocks.Insts.StatementNative_fieldFieldU64.canonicalized,
    read, bind_tc_ok]

private theorem mask_fields (words : List Std.U64) :
    List.Forall₂ RepresentsField words (words.map wireWord) := by
  induction words with
  | nil => exact .nil
  | cons x xs ih => exact .cons (native_gold_field x) ih

/-- Every mask lane and body fed to the Rust constructor has the field
interpretation of the corresponding word in the exact statement decoder. -/
theorem native_statement_fields (input : Slice Std.U8)
    (parsed : Array (Array Std.U64 728#usize × Std.U64) 3#usize)
    (run : statement.statement input = ok (some parsed)) :
    ∃ l r o s, parsed = Array.make 3#usize [l,r,o] ∧
      NativeExactCodec.read NativeGoldPbsSetupWire.statementCodec (input.val.map wireByte) = some s ∧
      List.Forall₂ RepresentsField l.1.val s.leftA.val ∧ RepresentsField l.2 s.leftB ∧
      List.Forall₂ RepresentsField r.1.val s.rightA.val ∧ RepresentsField r.2 s.rightB ∧
      List.Forall₂ RepresentsField o.1.val s.outputA.val ∧ RepresentsField o.2 s.outputB := by
  obtain ⟨l,r,o,fields,decoded⟩ := calibrated_statement_decode input parsed run
  exact ⟨l,r,o,statementOf l r o,fields,decoded,mask_fields _,native_gold_field _,
    mask_fields _,native_gold_field _,mask_fields _,native_gold_field _⟩

/-- The random and structured comparisons use the canonical equality of
Goldilocks, including when the encoded response has a lazy representative. -/
theorem single_coordinate_comparison (g : NativeBrakedownParameters.Geometry)
    (random structured test evaluation values : List NativeFieldRepresentation.GoldWord)
    (index lane component : Nat) (r s t e : Std.U64)
    (randomRun : wireWord r = NativeGoldColumnChecks.dot g.rows g.blockWidth random values lane component)
    (structuredRun : wireWord s = NativeGoldColumnChecks.dot g.rows g.blockWidth structured values lane component)
    (testAt : test[lane*g.stride+index*g.blockWidth+component]? = some (wireWord t))
    (evalAt : evaluation[lane*g.stride+index*g.blockWidth+component]? = some (wireWord e)) :
    (do let first ← statement.native_field.equal_words r t
        if first then statement.native_field.equal_words s e else ok false) =
      ok (NativeGoldColumnChecks.coordinate g random structured test evaluation values index lane component) := by
  simp only [NativeGoldColumnChecks.coordinate,← randomRun,← structuredRun,testAt,evalAt,Option.getD_some,
    NativeGoldColumnChecks.equal,equal_words_exact,NativeFieldRepresentation.goldValue_eq_iff,bind_tc_ok]
  cases decide (NativeFieldRepresentation.goldCanonical (wireWord r) =
      NativeFieldRepresentation.goldCanonical (wireWord t)) <;> rfl

def singleDotFromRows (g : NativeBrakedownParameters.Geometry) (weights values : List Std.U64)
    (lane component : Nat) : Result Std.U64 :=
  (List.ofFn (fun row : Fin g.rows => (weights[lane*g.rows+row.val]?.getD 0#u64,
    values[row.val*g.blockWidth+component]?.getD 0#u64))).foldlM
      (fun acc pair => singleDotStep acc pair.1 pair.2) 0#u64

def singleCoordinate (g : NativeBrakedownParameters.Geometry)
    (random structured test evaluation values : List Std.U64) (index lane component : Nat) : Result Bool :=
    let address := lane*g.stride+index*g.blockWidth+component
    do let r ← singleDotFromRows g random values lane component
        let passed ← statement.native_field.equal_words r (test[address]?.getD 0#u64)
        if passed then
          let s ← singleDotFromRows g structured values lane component
          statement.native_field.equal_words s (evaluation[address]?.getD 0#u64)
        else ok false

/-- The unsigned Rust implementation uses the same carry correction as
the pinned native multiplication and addition step. -/
theorem single_gold_dot_step_extracted_exact (acc weight cell : Std.U64) :
    statement.single_gold_dot_step (acc, weight, cell) = singleDotStep acc weight cell := by
  simp only [statement.single_gold_dot_step, singleDotStep, lift]
  generalize statement.single_gold_product weight cell = product
  cases product with
  | fail reason => rfl
  | div => rfl
  | ok wide =>
    simp only [bind_tc_ok]
    generalize statement.single_gold_reduce_terms wide = reduced
    cases reduced with
    | fail reason => rfl
    | div => rfl
    | ok terms =>
      obtain ⟨x, y⟩ := terms
      have eps : statement.WORKER_EPSILON = ok 4294967295#u64 := by
        unfold statement.WORKER_EPSILON
        rfl
      simp only [bind_tc_ok, single_gold_sbb]
      generalize core.num.U64.overflowing_add x y = sum
      obtain ⟨wrapped, carry⟩ := sum
      cases carry
      · rfl
      · have correction : (4294967295#u64 : Std.U64) = ⟨(4294967295 : BitVec 64)⟩ :=
          UScalar.eq_of_val_eq (by decide)
        simp only [ite_true, eps, bind_tc_ok, correction]

/-- One iteration of the extracted dot consumes the enumerated weight,
reads the same column cell as the equation, and advances the accumulator. -/
theorem single_dot_rows_step_exact {F : Type}
    (call : core.ops.function.FnMut F (Std.U64 × Std.U64 × Std.U64) Std.U64)
    (values : Slice Std.U64) (block coordinate row : Std.Usize)
    (iterator nextIterator : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U64))
    (state nextState : F) (acc weight : Std.U64) (rows : Nat)
    (withinRow : row.val < rows) (withinBlock : coordinate.val < block.val)
    (size : values.length = rows * block.val)
    (next : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter Std.U64) iterator = ok (some (row, weight), nextIterator))
    (step : ∀ value, call.call_mut state (acc, weight, value) = do
      let result ← singleDotStep acc weight value
      ok (result, nextState)) :
    ∃ inside : row.val*block.val+coordinate.val < values.length,
      statement.single_dot_rows_loop.body call values block coordinate iterator state acc = (do
        let result ← singleDotStep acc weight (values.val[row.val*block.val+coordinate.val]'inside)
        ok (.cont (nextIterator, nextState, result))) := by
  have endRow := Nat.mul_le_mul_right block.val (Nat.succ_le_of_lt withinRow)
  rw [Nat.succ_mul, ← size] at endRow
  have capacity : values.length ≤ Usize.max := values.length_ineq
  have inside : row.val*block.val+coordinate.val < values.length := by omega
  obtain ⟨base, mul, baseVal⟩ := WP.spec_imp_exists (Usize.mul_spec (x := row) (y := block) (by omega))
  obtain ⟨address, sum, addressVal⟩ :=
    WP.spec_imp_exists (Usize.add_spec (x := base) (y := coordinate) (by omega))
  have actual : address.val = row.val*block.val+coordinate.val := by omega
  obtain ⟨value, read, valueEq⟩ := WP.spec_imp_exists (Slice.index_usize_spec values address (by omega))
  refine ⟨inside, ?_⟩
  have atValue : value = values.val[row.val*block.val+coordinate.val]'inside := by
    simpa only [actual] using valueEq
  simp only [statement.single_dot_rows_loop.body, next, mul, sum, read, bind_tc_ok, step, bind_assoc, atValue]

private theorem single_dot_rows_unfold {F : Type}
    (call : core.ops.function.FnMut F (Std.U64 × Std.U64 × Std.U64) Std.U64)
    (values : Slice Std.U64) (block coordinate : Std.Usize)
    (iterator : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U64))
    (state : F) (acc : Std.U64) :
    statement.single_dot_rows_loop call iterator values block coordinate state acc =
      match statement.single_dot_rows_loop.body call values block coordinate iterator state acc with
      | ok (.cont (next, nextState, result)) =>
          statement.single_dot_rows_loop call next values block coordinate nextState result
      | ok (.done result) => ok result
      | fail reason => fail reason
      | div => div := by
  unfold statement.single_dot_rows_loop
  rw [loop]
  dsimp only
  cases statement.single_dot_rows_loop.body call values block coordinate iterator state acc with
  | ok action =>
    cases action with
    | cont next => obtain ⟨_, _, _⟩ := next; rfl
    | done result => rfl
  | fail _ | div => rfl

/-- The compiler-generated loop computes the fold of the remaining
enumerated weight slice, using the same column cells in ascending order. -/
theorem single_dot_rows_loop_exact {F : Type}
    (call : core.ops.function.FnMut F (Std.U64 × Std.U64 × Std.U64) Std.U64)
    (values : Slice Std.U64) (block coordinate : Std.Usize)
    (iterator : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U64))
    (state : F) (acc : Std.U64)
    (position : iterator.count.val = iterator.iter.i)
    (withinBlock : coordinate.val < block.val)
    (size : values.length = iterator.iter.slice.length * block.val)
    (step : ∀ state acc weight value, call.call_mut state (acc, weight, value) = do
      let result ← singleDotStep acc weight value
      ok (result, state)) :
    statement.single_dot_rows_loop call iterator values block coordinate state acc =
      (List.range' iterator.iter.i (iterator.iter.slice.length - iterator.iter.i)).foldlM
        (fun current row => singleDotStep current (iterator.iter.slice.val[row]?.getD 0#u64)
          (values.val[row*block.val+coordinate.val]?.getD 0#u64)) acc := by
  rw [single_dot_rows_unfold]
  let inst := core.iter.traits.iterator.IteratorSliceIter Std.U64
  by_cases pending : iterator.iter.i < iterator.iter.slice.length
  · let tail := { iterator.iter with i := iterator.iter.i + 1 }
    let weight := iterator.iter.slice[iterator.iter.i]'pending
    have inner : inst.next iterator.iter ⦃ p => p.1 = some weight ∧ p.2 = tail ⦄ := by
      simp [inst, core.slice.iter.IteratorSliceIter.next,
        pending, weight, tail, Slice.getElem_Nat_eq]
      exact Slice.getElem_Nat_eq iterator.iter.slice iterator.iter.i pending
    have fits : iterator.count.val + 1 ≤ Usize.max := by
      have bounded : iterator.iter.slice.length ≤ Usize.max := iterator.iter.slice.length_ineq
      omega
    obtain ⟨⟨item, next⟩, nextRun, itemEq, iteratorEq, countEq⟩ := WP.spec_imp_exists
      (core.iter.adapters.enumerate.IteratorEnumerate.next_some_spec inst iterator weight tail inner fits)
    subst item
    have nextPos : next.count.val = next.iter.i := by rw [countEq, iteratorEq, position]
    have sameSlice : next.iter.slice = iterator.iter.slice := by rw [iteratorEq]
    have nextIndex : next.iter.i = iterator.iter.i + 1 := by rw [iteratorEq]
    obtain ⟨inside, body⟩ := single_dot_rows_step_exact call values block coordinate iterator.count
      iterator next state state acc weight iterator.iter.slice.length (by rwa [position])
      withinBlock size nextRun (step state acc weight)
    have inCell : iterator.iter.i*block.val+coordinate.val < values.length := by rwa [position] at inside
    have count : iterator.iter.slice.length - iterator.iter.i =
        (next.iter.slice.length - next.iter.i) + 1 := by rw [sameSlice, nextIndex]; omega
    obtain ⟨value, computed, _⟩ := single_dot_step_exact acc weight
      (values.val[iterator.count.val*block.val+coordinate.val]'inside)
    have weightValue : weight = iterator.iter.slice.val[iterator.iter.i]'pending := rfl
    have valueStep : singleDotStep acc (iterator.iter.slice.val[iterator.iter.i]?.getD 0#u64)
        (values.val[iterator.iter.i*block.val+coordinate.val]?.getD 0#u64) = ok value := by
      simpa only [List.getElem?_eq_getElem pending, List.getElem?_eq_getElem inCell, Option.getD_some,
        weightValue, position] using computed
    rw [body, computed, bind_tc_ok, count, List.range'_succ, List.foldlM_cons, valueStep, bind_tc_ok]
    have recurse := single_dot_rows_loop_exact call values block coordinate next state value
      nextPos withinBlock (by rwa [sameSlice]) step
    simpa only [sameSlice, nextIndex] using recurse
  · have inner : inst.next iterator.iter ⦃ p => p.1 = none ∧ p.2 = iterator.iter ⦄ := by
      simp [inst, core.slice.iter.IteratorSliceIter.next, pending]
    obtain ⟨⟨item, next⟩, nextRun, itemEq, _, _⟩ := WP.spec_imp_exists
      (core.iter.adapters.enumerate.IteratorEnumerate.next_none_spec inst iterator iterator.iter inner)
    subst item
    change core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter Std.U64) iterator = ok (none, next) at nextRun
    have count : iterator.iter.slice.length - iterator.iter.i = 0 := by omega
    simp only [statement.single_dot_rows_loop.body, nextRun, bind_tc_ok, count, List.range'_zero, List.foldlM_nil]
    rfl
termination_by iterator.iter.slice.length - iterator.iter.i
decreasing_by rw [sameSlice, nextIndex]; omega

/-- The extracted slice, enumerator, and dot loop compute the row fold
for the selected lane and coordinate. -/
theorem single_dot_rows_from_arrays {F : Type}
    (call : core.ops.function.FnMut F (Std.U64 × Std.U64 × Std.U64) Std.U64)
    (g : NativeBrakedownParameters.Geometry) (weights values : Slice Std.U64)
    (width lane rows block coordinate : Std.Usize) (state : F)
    (laneBound : lane.val < width.val) (coordinateBound : coordinate.val < block.val)
    (rowsEq : rows.val = g.rows) (blockEq : block.val = g.blockWidth)
    (weightsSize : weights.length = width.val*rows.val) (valuesSize : values.length = rows.val*block.val)
    (step : ∀ state acc weight value, call.call_mut state (acc, weight, value) = do
      let result ← singleDotStep acc weight value
      ok (result, state)) :
    statement.single_dot_rows call weights values lane rows block coordinate state =
      singleDotFromRows g weights.val values.val lane.val coordinate.val := by
  obtain ⟨part, sliced, contents, length⟩ := single_weight_lane weights lane rows width laneBound weightsSize
  let iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U64) :=
    { iter := ⟨part, 0⟩, count := 0#usize }
  have native := single_dot_rows_loop_exact call values block coordinate iter state 0#u64 rfl
    coordinateBound (by change values.length = part.length*block.val; rwa [length]) step
  have run : statement.single_dot_rows call weights values lane rows block coordinate state =
      statement.single_dot_rows_loop call iter values block coordinate state 0#u64 := by
    calc
      _ = (do let part ← statement.single_weight_lane weights lane rows
              let slice ← core.slice.Slice.iter part
              let enumerated ← core.slice.iter.IteratorSliceIter.enumerate slice
              statement.single_dot_rows_loop call enumerated values block coordinate state 0#u64) := by
        simp only [statement.single_dot_rows, statement.single_weight_lane, bind_assoc]
      _ = _ := by simp only [sliced, bind_tc_ok, core.slice.Slice.iter,
        core.slice.iter.IteratorSliceIter.enumerate, iter]
  rw [run, native]
  let pairs := (List.range' 0 rows.val).map (fun row =>
    (part.val[row]?.getD 0#u64, values.val[row*block.val+coordinate.val]?.getD 0#u64))
  have endBound := Nat.mul_le_mul_right rows.val (Nat.succ_le_of_lt laneBound)
  rw [← weightsSize] at endBound
  have pairsEq : pairs = List.ofFn (fun row : Fin g.rows =>
      (weights.val[lane.val*g.rows+row.val]?.getD 0#u64,
        values.val[row.val*g.blockWidth+coordinate.val]?.getD 0#u64)) := by
    apply List.ext_getElem (by simp [pairs, rowsEq])
    intro row _ bounded
    have rowBound : row < rows.val := by simpa only [List.length_ofFn, ← rowsEq] using bounded
    have inside : row < part.val.length := by change row < part.length; rwa [length]
    have original : lane.val*rows.val+row < weights.val.length := by
      change lane.val*rows.val+row < weights.length
      rw [Nat.succ_mul] at endBound
      omega
    simp only [pairs, List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, List.getElem_ofFn]
    have weightAddress : lane.val*g.rows+row = lane.val*rows.val+row := by rw [rowsEq]
    have valueAddress : row*g.blockWidth+coordinate.val = row*block.val+coordinate.val := by rw [blockEq]
    rw [weightAddress, valueAddress, List.getElem?_eq_getElem inside,
      List.getElem?_eq_getElem original, Option.getD_some, Option.getD_some]
    congr 1
    simp only [contents]
    apply List.getElem_slice
    change (lane.val+1)*rows.val ≤ weights.length ∧ lane.val*rows.val+row < (lane.val+1)*rows.val
    exact ⟨endBound, by rw [Nat.succ_mul]; omega⟩
  change (List.range' 0 (part.length - 0)).foldlM
    (fun current row => singleDotStep current (part.val[row]?.getD 0#u64)
      (values.val[row*block.val+coordinate.val]?.getD 0#u64)) 0#u64 = _
  simp only [Nat.sub_zero, length]
  rw [show (List.range' 0 rows.val).foldlM
      (fun current row => singleDotStep current (part.val[row]?.getD 0#u64)
        (values.val[row*block.val+coordinate.val]?.getD 0#u64)) 0#u64 =
      pairs.foldlM (fun current pair => singleDotStep current pair.1 pair.2) 0#u64 by
    simp only [pairs, List.foldlM_map], pairsEq]
  rfl

/-- The extracted Rust test reads the same responses as the column
model and evaluates the structured dot only after the random test passes. -/
theorem single_coordinate_guard_exact {F : Type}
    (call : core.ops.function.FnMut F Bool Std.U64) (state next final : F)
    (g : NativeBrakedownParameters.Geometry) (random structured values : List Std.U64)
    (test evaluation : Slice Std.U64) (index lane component : Nat) (address : Std.Usize)
    (addressEq : address.val = lane*g.stride+index*g.blockWidth+component)
    (testBound : address.val < test.val.length) (evalBound : address.val < evaluation.val.length)
    (r s : Std.U64)
    (dotRandom : singleDotFromRows g random values lane component = ok r)
    (dotStructured : singleDotFromRows g structured values lane component = ok s)
    (callRandom : call.call_mut state false = ok (r, next))
    (callStructured : call.call_mut next true = ok (s, final)) :
    statement.single_coordinate_guard call address test evaluation state =
      singleCoordinate g random structured test.val evaluation.val values index lane component := by
  obtain ⟨t, readTest, testValue⟩ := WP.spec_imp_exists
    (Slice.index_usize_spec test address testBound)
  obtain ⟨e, readEval, evalValue⟩ := WP.spec_imp_exists
    (Slice.index_usize_spec evaluation address evalBound)
  have testAt : test.val[lane*g.stride+index*g.blockWidth+component]?.getD 0#u64 = t := by
    rw [← addressEq, List.getElem?_eq_getElem testBound, Option.getD_some]
    exact testValue.symm
  have evalAt : evaluation.val[lane*g.stride+index*g.blockWidth+component]?.getD 0#u64 = e := by
    rw [← addressEq, List.getElem?_eq_getElem evalBound, Option.getD_some]
    exact evalValue.symm
  simp only [statement.single_coordinate_guard, singleCoordinate, callRandom, callStructured,
    readTest, readEval, dotRandom, dotStructured, testAt, evalAt, bind_tc_ok]
  cases first : statement.native_field.equal_words r t with
  | fail reason => rfl
  | div => rfl
  | ok passed =>
    cases passed with
    | false => rfl
    | true =>
      cases second : statement.native_field.equal_words s e with
      | fail reason => rfl
      | div => rfl
      | ok passed => cases passed <;> rfl

/-- The checked Rust address computation and the extracted guard agree
with the column model for every cell in the encoded response. -/
theorem single_addressed_coordinate_guard_exact {F : Type}
    (call : core.ops.function.FnMut F Bool Std.U64) (state next final : F)
    (g : NativeBrakedownParameters.Geometry) (random structured values : List Std.U64)
    (test evaluation : Slice Std.U64) (lane stride index block coordinate : Std.Usize)
    (width : Nat) (strideEq : stride.val = g.stride) (blockEq : block.val = g.blockWidth)
    (layout : g.stride = g.blocks * g.blockWidth) (inLane : lane.val < width)
    (inColumn : index.val < g.blocks) (inBlock : coordinate.val < g.blockWidth)
    (testSize : test.length = width * g.stride) (evalSize : evaluation.length = test.length)
    (r s : Std.U64)
    (dotRandom : singleDotFromRows g random values lane.val coordinate.val = ok r)
    (dotStructured : singleDotFromRows g structured values lane.val coordinate.val = ok s)
    (callRandom : call.call_mut state false = ok (r, next))
    (callStructured : call.call_mut next true = ok (s, final)) :
    (do let address ← statement.single_response_address lane stride index block coordinate
        statement.single_coordinate_guard call address test evaluation state) =
      singleCoordinate g random structured test.val evaluation.val values index.val lane.val coordinate.val := by
  obtain ⟨address, computed, addressVal, testBound, evalBound, _, _⟩ :=
    single_response_reads test evaluation lane stride index block coordinate width g.blocks
      (by simpa only [strideEq, blockEq] using layout) inLane inColumn
      (by simpa only [blockEq] using inBlock) (by simpa only [strideEq] using testSize) evalSize
  rw [computed, bind_tc_ok]
  exact single_coordinate_guard_exact call state next final g random structured values test evaluation
    index.val lane.val coordinate.val address (by simpa only [strideEq, blockEq] using addressVal)
    testBound evalBound r s dotRandom dotStructured callRandom callStructured

/-- The extracted Rust worker computes its address, folds its two weight
lanes, and returns the modeled coordinate verdict. -/
theorem single_coordinate_from_extracted_folds {S : Type}
    (copy : core.marker.Copy S)
    (stepCall : core.ops.function.FnMut S (Std.U64 × Std.U64 × Std.U64) Std.U64)
    (stepState : S) (g : NativeBrakedownParameters.Geometry)
    (random structured test evaluation values : Slice Std.U64)
    (width rows lane stride index block coordinate : Std.Usize)
    (rowsEq : rows.val = g.rows) (strideEq : stride.val = g.stride) (blockEq : block.val = g.blockWidth)
    (layout : g.stride = g.blocks*g.blockWidth) (inLane : lane.val < width.val)
    (inColumn : index.val < g.blocks) (inBlock : coordinate.val < block.val)
    (randomSize : random.length = width.val*rows.val)
    (structuredSize : structured.length = width.val*rows.val)
    (testSize : test.length = width.val*g.stride) (evalSize : evaluation.length = test.length)
    (valuesSize : values.length = rows.val*block.val)
    (step : ∀ state acc weight value, stepCall.call_mut state (acc, weight, value) = do
      let result ← singleDotStep acc weight value
      ok (result, state))
    : statement.single_coordinate_worker copy stepCall random structured test evaluation values
        lane rows stride index block coordinate stepState =
      singleCoordinate g random.val structured.val test.val evaluation.val values.val
        index.val lane.val coordinate.val := by
  obtain ⟨address, computed, addressVal, testBound, evalBound, readTest, readEval⟩ :=
    single_response_reads test evaluation lane stride index block coordinate width.val g.blocks
      (by simpa only [strideEq, blockEq] using layout) inLane inColumn inBlock
      (by simpa only [strideEq] using testSize) evalSize
  have nativeAddress : address.val = lane.val*g.stride+index.val*g.blockWidth+coordinate.val := by
    simpa only [strideEq, blockEq] using addressVal
  have randomRun := single_dot_rows_from_arrays stepCall g random values width lane rows block coordinate
    stepState inLane inBlock rowsEq blockEq randomSize valuesSize step
  have structuredRun := single_dot_rows_from_arrays stepCall g structured values width lane rows block coordinate
    stepState inLane inBlock rowsEq blockEq structuredSize valuesSize step
  simp only [statement.single_coordinate_worker, singleCoordinate, computed, bind_tc_ok, randomRun,
    structuredRun, readTest, readEval, ← nativeAddress, List.getElem?_eq_getElem testBound,
    List.getElem?_eq_getElem evalBound, Option.getD_some]
  cases singleDotFromRows g random.val values.val lane.val coordinate.val with
  | fail reason => rfl
  | div => rfl
  | ok r =>
    simp only [bind_tc_ok]
    cases statement.native_field.equal_words r (test.val[address.val]'testBound) with
    | fail reason => rfl
    | div => rfl
    | ok passed =>
      cases passed with
      | false => rfl
      | true =>
        cases singleDotFromRows g structured.val values.val lane.val coordinate.val with
        | fail reason => rfl
        | div => rfl
        | ok s =>
          simp only [bind_tc_ok]
          cases statement.native_field.equal_words s (evaluation.val[address.val]'evalBound) with
          | fail reason => rfl
          | div => rfl
          | ok passed => cases passed <;> rfl

theorem single_coordinate_from_arrays (g : NativeBrakedownParameters.Geometry)
    (random structured test evaluation values : List Std.U64) (width index lane component : Nat)
    (layout : g.stride = g.blocks*g.blockWidth) (inColumn : index < g.blocks)
    (inLane : lane < width) (inBlock : component < g.blockWidth)
    (randomSize : random.length = width*g.rows) (structuredSize : structured.length = width*g.rows)
    (testSize : test.length = width*g.stride) (evalSize : evaluation.length = width*g.stride)
    (columnSize : values.length = g.rows*g.blockWidth) :
    singleCoordinate g random structured test evaluation values index lane component =
      ok (NativeGoldColumnChecks.coordinate g (random.map wireWord) (structured.map wireWord)
        (test.map wireWord) (evaluation.map wireWord) (values.map wireWord) index lane component) := by
  let address := lane*g.stride+index*g.blockWidth+component
  unfold singleCoordinate
  obtain ⟨r,rr,rv⟩ := single_dot_coordinate g.rows g.blockWidth lane component width
    random values inLane inBlock randomSize columnSize
  obtain ⟨s,sr,sv⟩ := single_dot_coordinate g.rows g.blockWidth lane component width
    structured values inLane inBlock structuredSize columnSize
  have endColumn := Nat.mul_le_mul_right g.blockWidth (Nat.succ_le_of_lt inColumn)
  have endLane := Nat.mul_le_mul_right g.stride (Nat.succ_le_of_lt inLane)
  rw [Nat.succ_mul,← layout] at endColumn
  rw [Nat.succ_mul] at endLane
  have inside : address < width*g.stride := by dsimp [address]; omega
  have ht : address < test.length := by omega
  have he : address < evaluation.length := by omega
  let t := test[address]?.getD 0#u64
  let e := evaluation[address]?.getD 0#u64
  have readT : (test.map wireWord)[address]? = some (wireWord t) := by
    simp only [t,List.getElem?_map,List.getElem?_eq_getElem ht,Option.getD_some,Option.map_some]
  have readE : (evaluation.map wireWord)[address]? = some (wireWord e) := by
    simp only [e,List.getElem?_map,List.getElem?_eq_getElem he,Option.getD_some,Option.map_some]
  have check := single_coordinate_comparison g _ _ _ _ _ index lane component r s t e rv sv readT readE
  simp only [singleDotFromRows,rr,sr,bind_tc_ok]
  exact check

theorem single_all_exact {T : Type} (xs : List T) (run : T → Result Bool) (flag : T → Bool)
    (correct : ∀ x ∈ xs, run x = ok (flag x)) :
    xs.allM run = ok (xs.all flag) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := correct x (by simp)
    have tail := ih (fun y hy => correct y (List.mem_cons_of_mem x hy))
    simp only [List.allM,List.all_cons,head,bind_tc_ok]
    cases flag x <;> simp_all
    rfl

private noncomputable def packedWordMul (left right : Std.U64) : Result Std.U64 := do
  let wide ← statement.single_gold_product left right
  let (x,y) ← statement.single_gold_reduce_terms wide
  let sum := core.num.U64.overflowing_add x y
  let reg := y.bv.truncate 32
  let adjustment := (reg - reg - (if sum.2 then 1 else 0)).zeroExtend 64
  sum.1 + (⟨adjustment⟩ : Std.U64)

private theorem packed_word_mul_exact (left right : Std.U64) :
    ∃ out, packedWordMul left right = ok out ∧
      wireWord out = NativeGoldArithmetic.mul (wireWord left) (wireWord right) := by
  obtain ⟨wide,x,y,product,terms,out,ran,value⟩ := single_gold_mul_exact left right
  refine ⟨out,?_,Fin.ext value⟩
  unfold packedWordMul
  simp only [product,terms,bind_tc_ok]
  exact ran

private def nttFieldWord (value : NativeFieldRepresentation.GoldWord) : Std.U64 :=
  ⟨BitVec.ofFin value⟩

private theorem ntt_wire_field_word (value : NativeFieldRepresentation.GoldWord) :
    wireWord (nttFieldWord value) = value := rfl

private theorem ntt_field_word_wire (value : Std.U64) :
    nttFieldWord (wireWord value) = value := by
  apply UScalar.eq_of_val_eq
  rfl

theorem ntt_gold_mul_exact (left right : Std.U64) :
    statement.ntt_gold_mul left right =
      ok (nttFieldWord (NativeGoldArithmetic.mul (wireWord left) (wireWord right))) := by
  obtain ⟨wide, x, y, product, terms, out, ran, value⟩ := single_gold_mul_exact left right
  have outAt : out = nttFieldWord (NativeGoldArithmetic.mul (wireWord left) (wireWord right)) :=
    UScalar.eq_of_val_eq value
  rw [← outAt]
  have eps : statement.WORKER_EPSILON = ok 4294967295#u64 := by
    unfold statement.WORKER_EPSILON
    rfl
  simp only [statement.ntt_gold_mul, product, terms, lift, bind_tc_ok]
  let sum := core.num.U64.overflowing_add x y
  have adjust : (⟨(y.bv.truncate 32 - y.bv.truncate 32 -
      (if sum.2 then 1 else 0)).zeroExtend 64⟩ : Std.U64) =
      (if sum.2 then 4294967295#u64 else 0#u64) := by
    rw [single_gold_sbb]
    cases sum.2 <;> rfl
  change sum.1 + (⟨(y.bv.truncate 32 - y.bv.truncate 32 -
    (if sum.2 then 1 else 0)).zeroExtend 64⟩ : Std.U64) = ok out at ran
  rw [adjust] at ran
  change (do
    let adjustment ← if sum.2 then statement.WORKER_EPSILON else ok 0#u64
    sum.1 + adjustment) = ok out
  cases flag : sum.2 <;> simpa only [flag, eps, Bool.false_eq_true, ite_false, ite_true,
    bind_tc_ok] using ran

theorem ntt_gold_canonical_exact (word : Std.U64) :
    statement.native_field.to_canonical_u64 word =
      ok (nttFieldWord (NativeGoldInverse.canonical (wireWord word))) := by
  obtain ⟨field, value, created, _, read, val⟩ := native_gold_field word
  change ok word = ok field at created
  cases Result.ok.inj created
  change statement.native_field.to_canonical_u64 word = ok value at read
  rw [read]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  exact val.trans (NativeFieldRepresentation.goldValue_val _)

private theorem ntt_gold_squares_loop_unfold (remaining : Std.Usize) (word : Std.U64) :
    statement.ntt_gold_squares_loop remaining word =
      match statement.ntt_gold_squares_loop.body remaining word with
      | ok (.cont (next, value)) => statement.ntt_gold_squares_loop next value
      | ok (.done result) => ok result
      | fail error => fail error
      | div => div := by
  unfold statement.ntt_gold_squares_loop
  rw [loop]
  dsimp only
  cases statement.ntt_gold_squares_loop.body remaining word with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

theorem ntt_gold_squares_exact (remaining : Std.Usize) (word : Std.U64) :
    statement.ntt_gold_squares remaining word =
      ok (nttFieldWord (NativeGoldInverse.squares remaining.val (wireWord word))) := by
  have run (n : Nat) (counter : Std.Usize) (value : Std.U64) (count : counter.val = n) :
      statement.ntt_gold_squares_loop counter value =
        ok (nttFieldWord (NativeGoldInverse.squares n (wireWord value))) := by
    induction n generalizing counter value with
    | zero =>
      have zero : counter = 0#usize := UScalar.eq_of_val_eq count
      rw [ntt_gold_squares_loop_unfold]
      simp only [statement.ntt_gold_squares_loop.body, zero, bne_self_eq_false, Bool.false_eq_true, ite_false,
        NativeGoldInverse.squares, Function.iterate_zero_apply, ntt_field_word_wire]
    | succ n ih =>
      have positive : 1 ≤ counter.val := by omega
      have nonzero : counter ≠ 0#usize := by
        intro zero
        have equalsZero : counter.val = 0 := congrArg UScalar.val zero
        omega
      obtain ⟨next, decremented, nextAt, _⟩ := WP.spec_imp_exists
        (Usize.sub_spec (x := counter) (y := 1#usize) positive)
      have nAt : next.val = n := by
        change next.val = counter.val - 1 at nextAt
        omega
      have step : (counter != 0#usize) = true := bne_iff_ne.mpr nonzero
      let squared := NativeGoldInverse.square (wireWord value)
      have multiplied : statement.ntt_gold_mul value value = ok (nttFieldWord squared) :=
        ntt_gold_mul_exact value value
      have continued := ih next (nttFieldWord squared) nAt
      rw [ntt_gold_squares_loop_unfold]
      simp only [statement.ntt_gold_squares_loop.body, step, ite_true, multiplied, decremented, bind_tc_ok]
      rw [continued, ntt_wire_field_word]
      change ok (nttFieldWord (NativeGoldInverse.squares n squared)) =
        ok (nttFieldWord (NativeGoldInverse.square^[n + 1] (wireWord value)))
      rw [Function.iterate_succ_apply]
      rfl
  exact run remaining.val remaining word rfl

theorem ntt_gold_exp_acc_exact (count : Std.Usize) (base tail : Std.U64) :
    statement.ntt_gold_exp_acc count base tail =
      ok (nttFieldWord (NativeGoldInverse.expAcc count.val (wireWord base) (wireWord tail))) := by
  simp only [statement.ntt_gold_exp_acc, ntt_gold_canonical_exact, ntt_gold_squares_exact,
    ntt_gold_mul_exact, bind_tc_ok, ntt_wire_field_word, NativeGoldInverse.expAcc]

private theorem ntt_canonical_word_val (word : Std.U64) :
    (nttFieldWord (NativeGoldInverse.canonical (wireWord word))).val =
      NativeFieldRepresentation.goldCanonical (wireWord word) := rfl

section
attribute [local irreducible] NativeGoldArithmetic.mul NativeGoldInverse.expAcc
  NativeGoldInverse.canonical

/-- The extracted Rust chain returns the modeled raw inverse word, including
the zero and noncanonical zero branches. -/
theorem ntt_gold_inverse_exact (word : Std.U64) :
    statement.ntt_gold_inverse word =
      ok ((NativeGoldInverse.tryInverse (wireWord word)).map nttFieldWord) := by
  by_cases zero : NativeFieldRepresentation.goldCanonical (wireWord word) = 0
  · have nativeZero : nttFieldWord (NativeGoldInverse.canonical (wireWord word)) = 0#u64 :=
      UScalar.eq_of_val_eq ((ntt_canonical_word_val word).trans zero)
    simp only [statement.ntt_gold_inverse, ntt_gold_canonical_exact, bind_tc_ok, nativeZero, ite_true,
      NativeGoldInverse.tryInverse, zero, Option.map_none]
  · have nonzero : nttFieldWord (NativeGoldInverse.canonical (wireWord word)) ≠ 0#u64 :=
      fun equal => zero ((ntt_canonical_word_val word).symm.trans (congrArg UScalar.val equal))
    have three : (3#usize : Std.Usize).val = 3 := by decide
    have six : (6#usize : Std.Usize).val = 6 := by decide
    have twelve : (12#usize : Std.Usize).val = 12 := by decide
    have thirtyTwo : (32#usize : Std.Usize).val = 32 := by decide
    simp only [statement.ntt_gold_inverse, ntt_gold_canonical_exact, bind_tc_ok, nonzero, ite_false,
      ntt_gold_mul_exact, ntt_gold_exp_acc_exact, ntt_wire_field_word, NativeGoldInverse.tryInverse, zero,
      Option.map_some, NativeGoldInverse.chain, NativeGoldInverse.square, three, six, twelve, thirtyTwo]

/-- Compose the extracted operations used by Goldilocks division. The
optional result carries the inverse precondition of the Rust division. -/
def nttGoldDivide (left right : Std.U64) : Result (Option Std.U64) := do
  match ← statement.ntt_gold_inverse right with
  | none => ok none
  | some inverse =>
    let quotient ← statement.ntt_gold_mul left inverse
    ok (some quotient)

theorem ntt_gold_divide_exact (left right : Std.U64) :
    nttGoldDivide left right =
      ok ((NativeGoldBaseInterpolation.divide (wireWord left) (wireWord right)).map nttFieldWord) := by
  simp only [nttGoldDivide, ntt_gold_inverse_exact, bind_tc_ok, NativeGoldBaseInterpolation.divide]
  generalize NativeGoldInverse.tryInverse (wireWord right) = inverted
  cases inverted with
  | none => rfl
  | some inverse =>
    simp only [Option.map_some, ntt_gold_mul_exact, ntt_wire_field_word, bind_tc_ok]

end

private def nttLagrangeDifference :
    core.ops.function.Fn Unit (Std.U64 × Std.U64 × Std.U64) (Std.U64 × Std.U64) :=
  let run := fun args : Std.U64 × Std.U64 × Std.U64 =>
    ok (nttFieldWord (compiledSubWord (wireWord args.1) (wireWord args.2.2)),
      nttFieldWord (compiledSubWord (wireWord args.2.1) (wireWord args.2.2)))
  { FnMutInst := {
      FnOnceInst := ⟨fun _ => run⟩
      call_mut := fun state args => do
        let pair ← run args
        ok (pair, state) }
    call := fun _ => run }

private theorem ntt_lagrange_difference_exact (point basis other : Std.U64) :
    nttLagrangeDifference.call () (point, basis, other) =
      ok (nttFieldWord (NativeGoldArithmetic.sub (wireWord point) (wireWord other)),
        nttFieldWord (NativeGoldArithmetic.sub (wireWord basis) (wireWord other))) := by
  simp only [nttLagrangeDifference, compiled_sub_word_exact]

private theorem ntt_lagrange_loop_unfold (nodes : Slice Std.U64) (point : Std.U64)
    (index : Std.Usize) (numerator denominator : Std.U64) (position : Std.Usize) :
    statement.ntt_lagrange_products_loop nttLagrangeDifference nodes point index () numerator denominator position =
      match statement.ntt_lagrange_products_loop.body nttLagrangeDifference nodes point index ()
        numerator denominator position with
      | ok (.cont (above, below, next)) =>
        statement.ntt_lagrange_products_loop nttLagrangeDifference nodes point index () above below next
      | ok (.done result) => ok result
      | fail error => fail error
      | div => div := by
  unfold statement.ntt_lagrange_products_loop
  rw [loop]
  dsimp only
  cases statement.ntt_lagrange_products_loop.body nttLagrangeDifference nodes point index ()
      numerator denominator position with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

section
attribute [local irreducible] NativeGoldArithmetic.mul NativeGoldArithmetic.sub

/-- The extracted Rust loop preserves the order and raw words of both
Lagrange products and skips exactly the coefficient's own node. -/
theorem ntt_lagrange_products_exact (nodes : Slice Std.U64) (point : Std.U64)
    (index : Std.Usize) (inside : index.val < nodes.val.length) :
    let words := nodes.val.map wireWord
    let basis : Fin words.length := ⟨index.val, by simpa only [words, List.length_map] using inside⟩
    let products := NativeGoldLagrangeWeights.products words (wireWord point) basis
    statement.ntt_lagrange_products nttLagrangeDifference nodes point index () =
      ok (nttFieldWord products.1, nttFieldWord products.2) := by
  intro words basis products
  let indices := List.ofFn (fun i : Fin words.length => i)
  have size : indices.length = nodes.val.length := by simp only [indices, List.length_ofFn, words, List.length_map]
  let goldStep (acc : NativeFieldRepresentation.GoldWord × NativeFieldRepresentation.GoldWord)
      (other : Fin words.length) :=
    if other = basis then acc else
      (NativeGoldArithmetic.mul acc.1 (NativeGoldArithmetic.sub (wireWord point) (words.get other)),
        NativeGoldArithmetic.mul acc.2 (NativeGoldArithmetic.sub (words.get basis) (words.get other)))
  let encode (acc : NativeFieldRepresentation.GoldWord × NativeFieldRepresentation.GoldWord) :=
    (nttFieldWord acc.1, nttFieldWord acc.2)
  have relates (raw : Fin words.length) : words.get raw = wireWord
      (nodes.val[raw.val]'(by have bound := raw.isLt; simpa only [words, List.length_map] using bound)) := by
    simp only [words, List.get_eq_getElem, List.getElem_map]
  have walk (rest : List (Fin words.length)) (position : Std.Usize) (numerator denominator : Std.U64)
      (suffix : indices.drop position.val = rest) :
      statement.ntt_lagrange_products_loop nttLagrangeDifference nodes point index ()
        numerator denominator position =
        ok (encode (rest.foldl goldStep (wireWord numerator, wireWord denominator))) := by
    induction rest generalizing position numerator denominator with
    | nil =>
      have done : ¬ position < Slice.len nodes := by
        change ¬ position.val < (Slice.len nodes).val
        rw [Slice.len_val]
        change ¬ position.val < nodes.val.length
        rw [← size]
        exact Nat.not_lt.mpr (List.drop_eq_nil_iff.mp suffix)
      rw [ntt_lagrange_loop_unfold]
      simp only [statement.ntt_lagrange_products_loop.body, done, ite_false, List.foldl_nil, encode,
        ntt_field_word_wire]
    | cons other tail ih =>
      have remaining := congrArg List.length suffix
      simp only [List.length_drop, List.length_cons] at remaining
      have live : position.val < indices.length := by omega
      have bound : position.val < nodes.val.length := by rwa [size] at live
      have guard : position < Slice.len nodes := by
        change position.val < (Slice.len nodes).val
        rwa [Slice.len_val]
      rw [List.drop_eq_getElem_cons live] at suffix
      obtain ⟨head, nextSuffix⟩ := List.cons.inj suffix
      have positionAt : position.val = other.val := by
        have decoded := congrArg Fin.val head
        simpa only [indices, List.getElem_ofFn] using decoded
      have cap := nodes.length_ineq
      obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists (Usize.add_spec (x := position) (y := 1#usize)
        (by change position.val + 1 ≤ Usize.max; omega))
      change next.val = position.val + 1 at nextAt
      have tailAt : indices.drop next.val = tail := by simpa only [nextAt] using nextSuffix
      by_cases skip : other = basis
      · have same : index = position := UScalar.eq_of_val_eq (by
          rw [positionAt, skip])
        have branch : (index != position) = false := by rw [same, bne_self_eq_false]
        rw [ntt_lagrange_loop_unfold]
        simp only [statement.ntt_lagrange_products_loop.body, guard, ite_true, branch,
          Bool.false_eq_true, ite_false, bind_tc_ok, advanced, List.foldl_cons, goldStep, skip]
        exact ih next numerator denominator tailAt
      · have different : index ≠ position := by
          intro equal
          apply skip
          exact Fin.ext (positionAt.symm.trans (congrArg UScalar.val equal).symm)
        have branch : (index != position) = true := bne_iff_ne.mpr different
        obtain ⟨fixed, fixedRun, fixedAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec nodes index inside)
        obtain ⟨current, currentRun, currentAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec nodes position bound)
        have fixedWord : wireWord fixed = words.get basis := by rw [fixedAt, relates]
        have currentWord : wireWord current = words.get other := by
          rw [relates]
          have currentAt' : some current = nodes.val[position.val]? :=
            (congrArg some currentAt).trans (List.getElem?_eq_getElem bound).symm
          rw [positionAt] at currentAt'
          have otherBound : other.val < nodes.val.length := positionAt ▸ bound
          exact congrArg wireWord (Option.some.inj
            (currentAt'.trans (List.getElem?_eq_getElem otherBound)))
        let above := nttFieldWord (NativeGoldArithmetic.mul (wireWord numerator)
          (NativeGoldArithmetic.sub (wireWord point) (words.get other)))
        let below := nttFieldWord (NativeGoldArithmetic.mul (wireWord denominator)
          (NativeGoldArithmetic.sub (words.get basis) (words.get other)))
        rw [ntt_lagrange_loop_unfold]
        simp only [statement.ntt_lagrange_products_loop.body, guard, ite_true, branch, fixedRun, currentRun,
          ntt_lagrange_difference_exact, bind_tc_ok, ntt_gold_mul_exact, ntt_wire_field_word, fixedWord, currentWord,
          advanced, List.foldl_cons, goldStep, skip, ite_false]
        simpa only [above, below, ntt_wire_field_word] using ih next above below tailAt
  exact walk indices 0#usize 1#u64 1#u64 (by simp)

/-- Divide the two native products to obtain the raw Lagrange coefficient. -/
def nttLagrangeCoefficient (nodes : Slice Std.U64) (point : Std.U64) (index : Std.Usize) :
    Result (Option Std.U64) := do
  let (numerator, denominator) ← statement.ntt_lagrange_products nttLagrangeDifference nodes point index ()
  nttGoldDivide numerator denominator

theorem ntt_lagrange_coefficient_exact (nodes : Slice Std.U64) (point : Std.U64)
    (index : Std.Usize) (inside : index.val < nodes.val.length) :
    let words := nodes.val.map wireWord
    let basis : Fin words.length := ⟨index.val, by simpa only [words, List.length_map] using inside⟩
    nttLagrangeCoefficient nodes point index =
      ok ((NativeGoldLagrangeWeights.coefficient words (wireWord point) basis).map nttFieldWord) := by
  intro words basis
  have products : statement.ntt_lagrange_products nttLagrangeDifference nodes point index () =
      ok (nttFieldWord (NativeGoldLagrangeWeights.products words (wireWord point) basis).1,
        nttFieldWord (NativeGoldLagrangeWeights.products words (wireWord point) basis).2) :=
    ntt_lagrange_products_exact nodes point index inside
  simp only [nttLagrangeCoefficient, products, bind_tc_ok, ntt_gold_divide_exact, ntt_wire_field_word,
    NativeGoldLagrangeWeights.coefficient]

end

private def nttLagrangeScanModel (output : alloc.vec.Vec Std.U64 × Option Std.Usize) :
    NativeGoldLagrangeWeights.Scan :=
  match output.2 with
  | some index => .hit index.val
  | none => .offNodes (output.1.val.map wireWord)

private theorem ntt_lagrange_scan_loop_unfold (point : Std.U64) (count : Std.Usize)
    (nodes : alloc.vec.Vec Std.U64) (node : Std.U64) (index : Std.Usize) :
    statement.ntt_lagrange_scan_loop point count nodes node index =
      match statement.ntt_lagrange_scan_loop.body point count nodes node index with
      | ok (.cont (nextNodes, nextNode, nextIndex)) =>
        statement.ntt_lagrange_scan_loop point count nextNodes nextNode nextIndex
      | ok (.done output) => ok output
      | fail error => fail error
      | div => div := by
  unfold statement.ntt_lagrange_scan_loop
  rw [loop]
  dsimp only
  cases statement.ntt_lagrange_scan_loop.body point count nodes node index with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- The extracted scan retains the first matching node or the complete
ordered raw node list, including equality on lazy Goldilocks words. -/
theorem ntt_lagrange_scan_exact (point : Std.U64) (count : Std.Usize) :
    ∃ output, statement.ntt_lagrange_scan point count = ok output ∧
      nttLagrangeScanModel output = NativeGoldLagrangeWeights.scan (wireWord point) count.val 0 0 [] ∧
      (∀ index, output.2 = some index → index.val < count.val) := by
  have run (remaining : Nat) (nodes : alloc.vec.Vec Std.U64) (node : Std.U64)
      (index : Std.Usize) (extent : index.val + remaining = count.val) (size : nodes.val.length = index.val) :
      ∃ output, statement.ntt_lagrange_scan_loop point count nodes node index = ok output ∧
        nttLagrangeScanModel output =
          NativeGoldLagrangeWeights.scan (wireWord point) remaining index.val (wireWord node)
            (nodes.val.map wireWord) ∧
        (∀ hit, output.2 = some hit → hit.val < count.val) := by
    induction remaining generalizing nodes node index with
    | zero =>
      have done : ¬ index < count := by change ¬ index.val < count.val; omega
      refine ⟨(nodes, none), ?_, rfl, by simp⟩
      rw [ntt_lagrange_scan_loop_unfold]
      simp only [statement.ntt_lagrange_scan_loop.body, done, ite_false]
    | succ remaining ih =>
      have live : index.val < count.val := by omega
      have guard : index < count := live
      have equal : statement.native_field.equal_words point node =
          ok (NativeGoldBaseInterpolation.equal (wireWord point) (wireWord node)) := by
        simp only [equal_words_exact, NativeFieldRepresentation.goldValue_eq_iff,
          NativeGoldBaseInterpolation.equal]
      cases matched : NativeGoldBaseInterpolation.equal (wireWord point) (wireWord node) with
      | true =>
        refine ⟨(nodes, some index), ?_, ?_, ?_⟩
        · rw [ntt_lagrange_scan_loop_unfold]
          simp only [statement.ntt_lagrange_scan_loop.body, guard, ite_true, equal, matched, bind_tc_ok]
        · simp only [nttLagrangeScanModel, NativeGoldLagrangeWeights.scan, matched, ite_true]
        · intro hit found
          cases Option.some.inj found
          exact live
      | false =>
        have cap := count.hmax
        have room : nodes.val.length < Usize.max := by
          have bound : count.val ≤ Usize.max := by scalar_tac
          omega
        obtain ⟨pushed, pushRun, pushAt⟩ := WP.spec_imp_exists (alloc.vec.Vec.push_spec nodes node room)
        obtain ⟨nextNode, added, addAt⟩ := single_gold_add_exact node 1#u64
        have nextNodeAt : wireWord nextNode = NativeGoldArithmetic.add (wireWord node) 1 := Fin.ext addAt
        obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists (Usize.add_spec (x := index) (y := 1#usize)
          (by change index.val + 1 ≤ Usize.max; scalar_tac))
        change next.val = index.val + 1 at nextAt
        obtain ⟨output, continued, decoded, hits⟩ := ih pushed nextNode next (by omega)
          (by rw [pushAt, List.length_append, List.length_singleton, size, nextAt])
        refine ⟨output, ?_, ?_, hits⟩
        · rw [ntt_lagrange_scan_loop_unfold]
          simp only [statement.ntt_lagrange_scan_loop.body, guard, ite_true, equal, matched, bind_tc_ok,
            Bool.false_eq_true, ite_false, pushRun, added, advanced, continued]
        · simpa only [NativeGoldLagrangeWeights.scan, matched, Bool.false_eq_true, ite_false,
            nextAt, nextNodeAt, pushAt, List.map_append, List.map_cons, List.map_nil] using decoded
  exact run count.val (alloc.vec.Vec.with_capacity Std.U64 count) 0#u64 0#usize (by simp)
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])

/-- The node-hit allocation and store produce exactly the Kronecker vector. -/
theorem ntt_lagrange_one_hot_exact (count index : Std.Usize) (inside : index.val < count.val) :
    ∃ output, statement.ntt_lagrange_one_hot count index = ok output ∧
      output.val.map wireWord =
        List.ofFn (fun lane : Fin count.val => if lane.val = index.val then 1 else 0) := by
  obtain ⟨zero, allocated, words, _⟩ := WP.spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 count rfl)
  have bound : index.val < zero.val.length := by rwa [words, List.length_replicate]
  obtain ⟨⟨_, back⟩, accessed, _, wrote⟩ := WP.spec_imp_exists
    (alloc.vec.Vec.index_mut_usize_spec zero index bound)
  let output := back 1#u64
  have stored : output.val = zero.val.set index.val 1#u64 := by
    change (back 1#u64).val = _
    rw [wrote]
    rfl
  refine ⟨output, ?_, ?_⟩
  · simp only [statement.ntt_lagrange_one_hot, allocated, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index,
      accessed, output]
  · rw [stored, List.map_set, words, List.map_replicate]
    apply List.ext_getElem
    · simp only [List.length_set, List.length_replicate, List.length_ofFn]
    · intro lane left right
      rw [List.getElem_ofFn, List.getElem_set]
      by_cases equal : index.val = lane
      · simp [equal]
        rfl
      · simp [equal, Ne.symm equal]
        rfl

/-- Evaluate the coefficients for a completed node scan in node order. -/
def nttLagrangeCoefficients (nodes : Slice Std.U64) (point : Std.U64) :
    List (Fin (nodes.val.map wireWord).length) → Result (Option (List Std.U64))
  | [] => ok (some [])
  | index :: rest => do
    let native := Usize.ofNatCore index.val (by
      have bound : index.val < nodes.val.length := by simpa only [List.length_map] using index.isLt
      have := nodes.length_ineq
      scalar_tac)
    match ← nttLagrangeCoefficient nodes point native with
    | none => ok none
    | some value =>
      let later ← nttLagrangeCoefficients nodes point rest
      ok (later.map (List.cons value))

theorem ntt_lagrange_coefficients_exact (nodes : Slice Std.U64) (point : Std.U64)
    (indices : List (Fin (nodes.val.map wireWord).length)) :
    nttLagrangeCoefficients nodes point indices =
      ok ((indices.mapM (NativeGoldLagrangeWeights.coefficient (nodes.val.map wireWord) (wireWord point))).map
        (List.map nttFieldWord)) := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
    unfold nttLagrangeCoefficients
    let native := Usize.ofNatCore index.val (by
      have bound : index.val < nodes.val.length := by simpa only [List.length_map] using index.isLt
      have := nodes.length_ineq
      scalar_tac)
    have indexAt : native.val = index.val := Usize.ofNatCore_val_eq _
    have bounded : native.val < nodes.val.length := by
      rw [indexAt]
      simpa only [List.length_map] using index.isLt
    have read := ntt_lagrange_coefficient_exact nodes point native bounded
    have same : (⟨native.val, by simpa only [List.length_map] using bounded⟩ :
        Fin (nodes.val.map wireWord).length) = index := Fin.ext indexAt
    dsimp only at read
    rw [same] at read
    change (do
      match ← nttLagrangeCoefficient nodes point native with
      | none => ok none
      | some value => (do
        let later ← nttLagrangeCoefficients nodes point rest
        ok (later.map (List.cons value)))) = _
    simp only [read, bind_tc_ok, List.mapM_cons]
    generalize NativeGoldLagrangeWeights.coefficient (nodes.val.map wireWord) (wireWord point) index = value
    cases value with
    | none => rfl
    | some value =>
      simp only [Option.map_some, ih, bind_tc_ok, pure]
      cases rest.mapM (NativeGoldLagrangeWeights.coefficient (nodes.val.map wireWord) (wireWord point)) <;> rfl

/-- Return the raw one-hot vector on a node hit or the complete ordered
coefficient vector on a miss. -/
def nttLagrangeWeights (count : Std.Usize) (point : Std.U64) : Result (Option (List Std.U64)) := do
  let (nodes, hit) ← statement.ntt_lagrange_scan point count
  match hit with
  | some index =>
    let output ← statement.ntt_lagrange_one_hot count index
    ok (some output.val)
  | none =>
    nttLagrangeCoefficients (alloc.vec.Vec.deref nodes) point (List.ofFn fun i => i)

theorem ntt_lagrange_weights_exact (count : Std.Usize) (point : Std.U64) :
    nttLagrangeWeights count point =
      ok ((NativeGoldLagrangeWeights.weights count.val (wireWord point)).map (List.map nttFieldWord)) := by
  obtain ⟨⟨nodes, hit⟩, ran, modeled, bounded⟩ := ntt_lagrange_scan_exact point count
  unfold nttLagrangeWeights NativeGoldLagrangeWeights.weights
  rw [ran, bind_tc_ok, ← modeled]
  cases hit with
  | none =>
    exact ntt_lagrange_coefficients_exact (alloc.vec.Vec.deref nodes) point (List.ofFn fun i => i)
  | some index =>
    obtain ⟨output, built, words⟩ := ntt_lagrange_one_hot_exact count index (bounded index rfl)
    have raw := congrArg (List.map nttFieldWord) words
    simp only [List.map_map, Function.comp_def, ntt_field_word_wire] at raw
    change output.val.map id = _ at raw
    rw [List.map_id] at raw
    simp only [nttLagrangeScanModel, built, bind_tc_ok, Option.map_some, raw]

/-- The packed ZeroCheck terminal compares the native product with the
expected word, using field equality for both canonical and lazy words. -/
private noncomputable def packedTerminalLane (actual equality expected : Std.U64) : Result Bool := do
  let product ← packedWordMul actual equality
  statement.native_field.equal_words product expected

private theorem packed_terminal_lane_exact (actual equality expected : Std.U64) :
    packedTerminalLane actual equality expected =
      ok (decide (NativeFieldRepresentation.goldCanonical
        (NativeGoldArithmetic.mul (wireWord actual) (wireWord equality)) =
        NativeFieldRepresentation.goldCanonical (wireWord expected))) := by
  obtain ⟨out,ran,word⟩ := packed_word_mul_exact actual equality
  unfold packedTerminalLane
  rw [ran,bind_tc_ok,equal_words_exact,word]
  simp only [NativeFieldRepresentation.goldValue_eq_iff]

/-- The extracted degree chain checks both products in usize order and
rejects zero width at the checked subtraction. -/
theorem packed_evaluator_degree_exact (width degree : Std.Usize) :
    ∃ computed, statement.packed_evaluator_degree width degree = ok computed ∧
      computed.map (fun value => value.val) =
        if width.val * 2 ≤ Usize.max ∧ width.val ≠ 0 ∧
          (width.val * 2 - 1) * degree.val ≤ Usize.max then
          some ((width.val * 2 - 1) * degree.val)
        else none := by
  have firstSpec := Usize.checked_mul_bv_spec width 2#usize
  cases first : Usize.checked_mul width 2#usize with
  | none =>
    rw [first] at firstSpec
    have overflow : Usize.max < width.val * 2 := firstSpec
    refine ⟨none,?_,by simp [Nat.not_le.mpr overflow]⟩
    simp [statement.packed_evaluator_degree,first,lift]
  | some doubled =>
    rw [first] at firstSpec
    obtain ⟨fits,doubledValue,_⟩ := firstSpec
    change width.val * 2 ≤ Usize.max at fits
    change doubled.val = width.val * 2 at doubledValue
    have subSpec := Usize.checked_sub_bv_spec doubled 1#usize
    cases second : Usize.checked_sub doubled 1#usize with
    | none =>
      rw [second] at subSpec
      change doubled.val < 1 at subSpec
      have zero : width.val = 0 := by omega
      refine ⟨none,?_,by simp [zero]⟩
      simp [statement.packed_evaluator_degree,first,second,lift]
    | some odd =>
      rw [second] at subSpec
      obtain ⟨positive,oddValue,_⟩ := subSpec
      change 1 ≤ doubled.val at positive
      change odd.val = doubled.val - 1 at oddValue
      have widthPositive : width.val ≠ 0 := by omega
      have degreeSpec := Usize.checked_mul_bv_spec odd degree
      cases third : Usize.checked_mul odd degree with
      | none =>
        rw [third] at degreeSpec
        have overflow : Usize.max < (width.val * 2 - 1) * degree.val := by
          simpa only [oddValue,doubledValue] using degreeSpec
        refine ⟨none,?_,by simp [Nat.not_le.mpr overflow]⟩
        simp [statement.packed_evaluator_degree,first,second,third,lift]
      | some value =>
        rw [third] at degreeSpec
        obtain ⟨fitsDegree,valueAt,_⟩ := degreeSpec
        have bound : (width.val * 2 - 1) * degree.val ≤ Usize.max := by
          simpa only [oddValue,doubledValue] using fitsDegree
        refine ⟨some value,?_,by simp [fits,widthPositive,bound,valueAt,oddValue,doubledValue]⟩
        simp [statement.packed_evaluator_degree,first,second,third,lift]

/-- For an admitted packed shape the extracted arithmetic returns the
exact modeled interpolation degree on the calibrated 64-bit target. -/
theorem packed_evaluator_validated_degree (target : System.Platform.numBits = 64)
    (shape : NativeGoldPackedShape.Shape) (width degree : Std.Usize)
    (widthValue : width.val = shape.width.val)
    (degreeValue : degree.val = NativeGoldPackedShape.maxArity shape)
    (roundDegree : Nat) (validated : NativeGoldPackedShape.validate shape = some roundDegree) :
    ∃ native, statement.packed_evaluator_degree width degree = ok (some native) ∧
      native.val = roundDegree := by
  obtain ⟨admitted,roundValue⟩ := (NativeGoldPackedShape.validate_iff shape roundDegree).mp validated
  obtain ⟨computed,ran,result⟩ := packed_evaluator_degree_exact width degree
  have cap := Usize.max_succ_eq_pow
  rw [target] at cap
  have doubled := admitted.2.2.2.2.2.1
  have degreeBound := admitted.2.2.2.2.2.2.1
  have expression : (width.val * 2 - 1) * degree.val = NativeGoldPackedShape.roundDegree shape := by
    rw [widthValue,degreeValue,NativeGoldPackedShape.roundDegree,Nat.mul_comm shape.width.val 2]
  have widthBound : width.val * 2 ≤ Usize.max := by
    rw [widthValue,Nat.mul_comm shape.width.val 2]
    omega
  have fits : (width.val * 2 - 1) * degree.val ≤ Usize.max := by
    rw [expression]
    omega
  have positive : width.val ≠ 0 := by simpa only [widthValue] using admitted.1
  rw [ite_eq_left ⟨widthBound,positive,fits⟩,expression,← roundValue] at result
  cases computed with
  | none => contradiction
  | some native => exact ⟨native,ran,Option.some.inj result⟩

/-- Widening before increment makes the characteristic comparison exact
even at the largest native usize degree. -/
theorem packed_evaluator_characteristic_exact (target : System.Platform.numBits = 64)
    (degree : Std.Usize) (characteristic : Std.U128) :
    statement.packed_evaluator_characteristic_rejects degree characteristic =
      ok (decide (characteristic.val ≤ degree.val + 1)) := by
  have limit := degree.hmax
  change degree.val < 2 ^ System.Platform.numBits at limit
  rw [target] at limit
  have widened : (UScalar.cast .U128 degree).val = degree.val := by
    rw [UScalar.cast_val_eq,UScalarTy.U128_numBits_eq,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨incremented,added,value⟩ := WP.spec_imp_exists (U128.add_spec
    (x := UScalar.cast .U128 degree) (y := 1#u128) (by
      rw [widened,U128.max_eq]
      change degree.val + 1 ≤ 2^128 - 1
      omega))
  change incremented.val = (UScalar.cast .U128 degree).val + 1 at value
  rw [widened] at value
  simp only [statement.packed_evaluator_characteristic_rejects,lift,bind_tc_ok,added]
  change ok (decide (characteristic.val ≤ incremented.val)) = _
  rw [value]

private def packedGoldDegree (width degree : Std.Usize) : Result (Option Std.Usize) := do
  match ← statement.packed_evaluator_degree width degree with
  | none => ok none
  | some native =>
    let rejects ← statement.packed_evaluator_characteristic_rejects native 18446744069414584321#u128
    if rejects then ok none else ok (some native)

/-- After the structural guards, the checked native degree and Goldilocks
characteristic comparison accept exactly the modeled degree. -/
theorem packed_evaluator_gold_degree_iff (target : System.Platform.numBits = 64)
    (shape : NativeGoldPackedShape.Shape) (width degree : Std.Usize)
    (widthValue : width.val = shape.width.val)
    (degreeValue : degree.val = NativeGoldPackedShape.maxArity shape)
    (numFactors : shape.numFactors.val ≠ 0) (hasTerms : shape.terms.val ≠ [])
    (numVariables : shape.numVariables.val < 64)
    (indices : ∀ term ∈ shape.terms.val, term.2.val ≠ [] ∧
      ∀ index ∈ term.2.val, index.val < shape.numFactors.val)
    (roundDegree : Nat) :
    (∃ native, packedGoldDegree width degree = ok (some native) ∧ native.val = roundDegree) ↔
      NativeGoldPackedShape.validate shape = some roundDegree := by
  constructor
  · rintro ⟨native,ran,nativeValue⟩
    obtain ⟨computed,checked,computedValue⟩ := packed_evaluator_degree_exact width degree
    unfold packedGoldDegree at ran
    rw [checked,bind_tc_ok] at ran
    cases computed with
    | none => exact nomatch Result.ok.inj ran
    | some measured =>
      simp only [packed_evaluator_characteristic_exact target,bind_tc_ok] at ran
      change (if decide (NativeFields.goldilocksModulus ≤ measured.val + 1) then
        ok none else ok (some measured)) = ok (some native) at ran
      split at ran
      · exact nomatch Result.ok.inj ran
      · rename_i passes
        have characteristic : measured.val + 1 < NativeFields.goldilocksModulus := by
          simpa only [Bool.not_eq_true,decide_eq_false_iff_not,Nat.not_le] using passes
        have same := Option.some.inj (Result.ok.inj ran)
        subst native
        split at computedValue
        · rename_i fits
          have computedDegree := Option.some.inj computedValue
          have cap := Usize.max_succ_eq_pow
          rw [target] at cap
          have expression : (width.val * 2 - 1) * degree.val = NativeGoldPackedShape.roundDegree shape := by
            rw [widthValue,degreeValue,NativeGoldPackedShape.roundDegree,Nat.mul_comm shape.width.val 2]
          rw [expression] at computedDegree
          refine (NativeGoldPackedShape.validate_iff shape roundDegree).mpr ⟨?_,nativeValue.symm.trans computedDegree⟩
          refine ⟨?_,numFactors,hasTerms,numVariables,indices,?_,?_,?_⟩
          · simpa only [widthValue] using fits.2.1
          · have bounded := fits.1
            rw [widthValue,Nat.mul_comm shape.width.val 2] at bounded
            omega
          · have bounded := fits.2.2
            rw [expression] at bounded
            omega
          · simpa only [computedDegree] using characteristic
        · contradiction
  · intro validated
    obtain ⟨native,ran,nativeValue⟩ := packed_evaluator_validated_degree target shape width degree
      widthValue degreeValue roundDegree validated
    obtain ⟨_,small,_⟩ := NativeGoldPackedShape.validated_degree shape roundDegree validated
    refine ⟨native,?_,nativeValue⟩
    unfold packedGoldDegree
    rw [ran,bind_tc_ok]
    simp only [packed_evaluator_characteristic_exact target,bind_tc_ok]
    change (if decide (NativeFields.goldilocksModulus ≤ native.val + 1) then
      ok none else ok (some native)) = ok (some native)
    simp [nativeValue,Nat.not_le.mpr small]

/-- The extracted structural guard rejects empty shapes and rejects a
variable count at or above the native word width. -/
theorem packed_evaluator_empty_exact (target : System.Platform.numBits = 64)
    (width factors : Std.Usize) (termsEmpty : Bool) (variableCount : Std.Usize) :
    statement.packed_evaluator_empty_rejects width factors termsEmpty variableCount =
      ok (decide (width.val = 0 ∨ factors.val = 0 ∨ termsEmpty = true ∨ 64 ≤ variableCount.val)) := by
  have bits : (UScalar.cast .Usize core.num.Usize.BITS).val = 64 := by
    simp [UScalar.cast_val_eq,core.num.Usize.BITS,UScalarTy.numBits,target]
  have zero (word : Std.Usize) : word = 0#usize ↔ word.val = 0 :=
    ⟨fun h => congrArg (fun w : Std.Usize => w.val) h,
      fun h => UScalar.eq_of_val_eq h⟩
  unfold statement.packed_evaluator_empty_rejects
  by_cases emptyWidth : width.val = 0
  · simp [zero,emptyWidth]
  by_cases emptyFactors : factors.val = 0
  · simp [zero,emptyWidth,emptyFactors]
  cases termsEmpty
  · simp only [zero,emptyWidth,emptyFactors,ite_false,Bool.false_eq_true,false_or,lift,bind_tc_ok]
    change ok (decide ((UScalar.cast .Usize core.num.Usize.BITS).val ≤ variableCount.val)) = _
    rw [bits]
  · simp [zero,emptyWidth,emptyFactors]

private theorem packed_slice_length_mismatch {T : Type} (slice : Slice T) (expected : Std.Usize) :
    (slice.len != expected) = decide (slice.val.length ≠ expected.val) := by
  have length : slice.len.val = slice.val.length := Slice.len_val slice
  have same : slice.len = expected ↔ slice.val.length = expected.val :=
    ⟨fun equal => length.symm.trans (congrArg (fun word : Std.Usize => word.val) equal),
     fun equal => UScalar.eq_of_val_eq (length.trans equal)⟩
  apply Bool.eq_iff_iff.mpr
  simp [bne,same]

/-- The extracted factor-count and row-width guards compare the actual
borrowed slice lengths with the native shape dimensions. -/
theorem packed_evaluator_factor_length_guards (factors : Slice (Slice Std.U64))
    (row : Slice Std.U64) (factorCount width : Std.Usize) :
    statement.packed_evaluator_factor_count_rejects factors factorCount =
        ok (decide (factors.val.length ≠ factorCount.val)) ∧
      statement.packed_evaluator_factor_width_rejects row width =
        ok (decide (row.val.length ≠ width.val)) :=
  ⟨congrArg ok (packed_slice_length_mismatch factors factorCount),
   congrArg ok (packed_slice_length_mismatch row width)⟩

private def packedFactorDimensions (factors : Slice (Slice Std.U64))
    (factorCount width : Std.Usize) : Result Bool := do
  let rejected ← statement.packed_evaluator_factor_count_rejects factors factorCount
  if rejected then ok false
  else factors.val.allM fun row => do
    let rejected ← statement.packed_evaluator_factor_width_rejects row width
    ok (!rejected)

/-- The count guard short-circuits before the row-width checks. The two
guards together agree with the modeled dimensions of the borrowed rows. -/
theorem packed_evaluator_factor_dimensions_exact (shape : NativeGoldPackedShape.Shape)
    (factors : Slice (Slice Std.U64)) (rows : List NativeGoldPackedZeroWire.Row)
    (factorCount width : Std.Usize) (factorValue : factorCount.val = shape.numFactors.val)
    (widthValue : width.val = shape.width.val)
    (stored : rows.map Subtype.val = factors.val.map (fun row => row.val.map wireWord)) :
    packedFactorDimensions factors factorCount width =
      ok (NativeGoldPackedExpression.dimensions shape rows) := by
  have lengthCount : rows.length = factors.val.length := by
    simpa only [List.length_map] using congrArg List.length stored
  have widths : rows.map (fun row => row.val.length) = factors.val.map (fun row => row.val.length) := by
    simpa only [List.map_map,Function.comp_def,List.length_map] using congrArg (List.map List.length) stored
  have allWidths : rows.all (fun row => decide (row.val.length = shape.width.val)) =
      factors.val.all (fun row => decide (row.val.length = shape.width.val)) := by
    simpa only [List.all_map,Function.comp_def] using
      congrArg (fun sizes : List Nat => sizes.all (fun size => decide (size = shape.width.val))) widths
  have countGuard : statement.packed_evaluator_factor_count_rejects factors factorCount =
      ok (decide (factors.val.length ≠ shape.numFactors.val)) := by
    change ok (factors.len != factorCount) = _
    simpa only [factorValue] using congrArg ok (packed_slice_length_mismatch factors factorCount)
  unfold packedFactorDimensions NativeGoldPackedExpression.dimensions
  rw [countGuard,bind_tc_ok,lengthCount,allWidths]
  by_cases count : factors.val.length = shape.numFactors.val
  · have mismatch : decide (factors.val.length ≠ shape.numFactors.val) = false :=
      decide_eq_false_iff_not.mpr (fun differs => differs count)
    simp only [mismatch,Bool.false_eq_true,ite_false,decide_eq_true count,Bool.true_and]
    apply single_all_exact
    intro row _
    rw [(packed_evaluator_factor_length_guards factors row factorCount width).2,bind_tc_ok,widthValue]
    by_cases same : row.val.length = shape.width.val <;> simp [same]
  · simp [count]

/-- The extracted allocation initializes every logical output lane with
the native Goldilocks zero representation. -/
theorem packed_evaluator_initialize_exact (width : Std.Usize) :
    ∃ output, statement.packed_evaluator_initialize width = ok output ∧
      (alloc.vec.Vec.deref output).val = List.replicate width.val 0#u64 := by
  obtain ⟨output,ran,words,_⟩ := WP.spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 width rfl)
  exact ⟨output,ran,words⟩

/-- The evaluator's two indexing operations are in bounds after the
shape and factor-vector guards, for each term, factor index, and lane. -/
theorem packed_evaluator_factor_read (shape : NativeGoldPackedShape.Shape)
    (factors : List NativeGoldPackedZeroWire.Row) (degree : Nat)
    (validated : NativeGoldPackedShape.validate shape = some degree)
    (dimensions : NativeGoldPackedExpression.dimensions shape factors = true)
    (term : NativeGoldPackedShape.Term) (termMem : term ∈ shape.terms.val)
    (index : NativeUsizeMessage.Usize) (indexMem : index ∈ term.2.val)
    (lane : Fin shape.width.val) :
    ∃ (rowBound : index.val < factors.length)
      (laneBound : lane.val < (factors[index.val]'rowBound).val.length),
      NativeGoldPackedExpression.read factors index lane.val =
        some ((factors[index.val]'rowBound).val[lane.val]'laneBound) := by
  have admitted := ((NativeGoldPackedShape.validate_iff shape degree).mp validated).1
  obtain ⟨count,widths⟩ := (NativeGoldPackedExpression.dimensions_iff shape factors).mp dimensions
  have rowBound : index.val < factors.length := by
    rw [count]
    exact (admitted.2.2.2.2.1 term termMem).2 index indexMem
  have laneBound : lane.val < (factors[index.val]'rowBound).val.length := by
    rw [widths _ (List.getElem_mem rowBound)]
    exact lane.isLt
  refine ⟨rowBound,laneBound,?_⟩
  simp only [NativeGoldPackedExpression.read,List.getElem?_eq_getElem rowBound,
    Option.bind_some,List.getElem?_eq_getElem laneBound]

/-- The two slice loads return the stored word at the modeled factor and lane. -/
theorem packed_evaluator_slice_read (factors : Slice (Slice Std.U64))
    (rows : List NativeGoldPackedZeroWire.Row) (index lane : Std.Usize)
    (rowBound : index.val < factors.val.length)
    (laneBound : lane.val < (factors.val[index.val]'rowBound).val.length)
    (indexWord : NativeUsizeMessage.Usize) (indexValue : indexWord.val = index.val)
    (stored : rows.map Subtype.val = factors.val.map (fun row => row.val.map wireWord)) :
    ∃ value, statement.packed_evaluator_read factors index lane = ok value ∧
      NativeGoldPackedExpression.read rows indexWord lane.val = some (wireWord value) := by
  obtain ⟨row,loaded,rowValue⟩ := WP.spec_imp_exists (Slice.index_usize_spec factors index rowBound)
  subst row
  obtain ⟨value,read,valueAt⟩ := WP.spec_imp_exists
    (Slice.index_usize_spec (factors.val[index.val]'rowBound) lane laneBound)
  refine ⟨value,by simp only [statement.packed_evaluator_read,loaded,bind_tc_ok,read],?_⟩
  unfold NativeGoldPackedExpression.read
  rw [indexValue]
  have mapped : (rows[index.val]?).bind (fun row => row.val[lane.val]?) =
      ((rows.map Subtype.val)[index.val]?).bind (fun row => row[lane.val]?) := by
    rw [List.getElem?_map]
    cases rows[index.val]? <;> rfl
  rw [mapped,stored]
  simp only [List.getElem?_map,List.getElem?_eq_getElem rowBound,Option.map_some,
    Option.bind_some,List.getElem?_eq_getElem laneBound,valueAt]

/-- A factor read from the admitted evaluator has both bounds needed by
the slice loads. The loaded native word represents the modeled value. -/
theorem packed_evaluator_guarded_read (shape : NativeGoldPackedShape.Shape)
    (factors : Slice (Slice Std.U64)) (rows : List NativeGoldPackedZeroWire.Row)
    (degree : Nat) (validated : NativeGoldPackedShape.validate shape = some degree)
    (dimensions : NativeGoldPackedExpression.dimensions shape rows = true)
    (stored : rows.map Subtype.val = factors.val.map (fun row => row.val.map wireWord))
    (term : NativeGoldPackedShape.Term) (termMem : term ∈ shape.terms.val)
    (indexWord : NativeUsizeMessage.Usize) (indexMem : indexWord ∈ term.2.val)
    (index lane : Std.Usize) (indexValue : indexWord.val = index.val)
    (laneInside : lane.val < shape.width.val) :
    ∃ value, statement.packed_evaluator_read factors index lane = ok value ∧
      NativeGoldPackedExpression.read rows indexWord lane.val = some (wireWord value) := by
  obtain ⟨rowBound,laneBound,_⟩ := packed_evaluator_factor_read shape rows degree validated dimensions
    term termMem indexWord indexMem ⟨lane.val,laneInside⟩
  have count : rows.length = factors.val.length := by
    simpa only [List.length_map] using congrArg List.length stored
  have nativeRow : index.val < factors.val.length := by
    simpa only [indexValue,count] using rowBound
  have modeledRow : index.val < rows.length := by
    simpa only [indexValue] using rowBound
  have sameRow : (rows[index.val]'modeledRow).val =
      (factors.val[index.val]'nativeRow).val.map wireWord := by
    have selected := congrArg (fun lists : List (List NativeFieldRepresentation.GoldWord) =>
      lists[index.val]?) stored
    simpa only [List.getElem?_map,List.getElem?_eq_getElem modeledRow,
      List.getElem?_eq_getElem nativeRow,Option.map_some,Option.some.injEq] using selected
  have nativeLane : lane.val < (factors.val[index.val]'nativeRow).val.length := by
    have size := congrArg List.length sameRow
    simp only [List.length_map] at size
    rw [← size]
    simpa only [indexValue] using laneBound
  exact packed_evaluator_slice_read factors rows index lane nativeRow nativeLane indexWord indexValue stored

private noncomputable def packedSliceProduct (factors : Slice (Slice Std.U64))
    (lane : Std.Usize) : List Std.Usize → Std.U64 → Result Std.U64
  | [], current => ok current
  | index :: rest, current => do
    let value ← statement.packed_evaluator_read factors index lane
    let next ← packedWordMul current value
    packedSliceProduct factors lane rest next

/-- The factor slice loads and extracted multiplication compute the same
ordered product as the model, with the original stored coefficient. -/
theorem packed_evaluator_slice_product (shape : NativeGoldPackedShape.Shape)
    (factors : Slice (Slice Std.U64)) (rows : List NativeGoldPackedZeroWire.Row)
    (degree : Nat) (validated : NativeGoldPackedShape.validate shape = some degree)
    (dimensions : NativeGoldPackedExpression.dimensions shape rows = true)
    (stored : rows.map Subtype.val = factors.val.map (fun row => row.val.map wireWord))
    (term : NativeGoldPackedShape.Term) (termMem : term ∈ shape.terms.val)
    (lane : Std.Usize) (inside : lane.val < shape.width.val)
    (indices : List (Std.Usize × NativeUsizeMessage.Usize))
    (indexWords : ∀ pair ∈ indices, pair.2 ∈ term.2.val ∧ pair.2.val = pair.1.val)
    (initial : Std.U64) :
    ∃ result, packedSliceProduct factors lane (indices.map Prod.fst) initial = ok result ∧
      NativeGoldPackedExpression.product rows lane.val (indices.map Prod.snd) (wireWord initial) =
        some (wireWord result) := by
  induction indices generalizing initial with
  | nil => exact ⟨initial,rfl,rfl⟩
  | cons pair rest ih =>
    obtain ⟨member,word⟩ := indexWords pair List.mem_cons_self
    obtain ⟨value,loaded,valueAt⟩ := packed_evaluator_guarded_read shape factors rows degree
      validated dimensions stored term termMem pair.2 member pair.1 lane word inside
    obtain ⟨next,multiplied,nextWord⟩ := packed_word_mul_exact initial value
    obtain ⟨result,ran,modeled⟩ := ih (fun item h => indexWords item (List.mem_cons_of_mem _ h)) next
    refine ⟨result,?_,?_⟩
    · simp only [List.map_cons,packedSliceProduct,loaded,bind_tc_ok,multiplied,ran]
    · simpa only [List.map_cons,NativeGoldPackedExpression.product,valueAt,Option.bind_some,← nextWord] using modeled

private noncomputable def packedSliceLaneWrite (output : Slice Std.U64) (lane : Std.Usize)
    (product : Std.U64) : Result (Slice Std.U64) := do
  let (current, writeBack) ← statement.packed_evaluator_slot output lane
  let next ← statement.single_gold_add current product
  ok (writeBack next)

/-- The native indexed addition replaces exactly the selected output word. -/
theorem packed_evaluator_lane_write (output : Slice Std.U64) (lane : Std.Usize)
    (product : Std.U64) (inside : lane.val < output.val.length) :
    ∃ updated, packedSliceLaneWrite output lane product = ok updated ∧
      updated.val.map wireWord =
        (output.val.map wireWord).set lane.val
          (NativeGoldArithmetic.add (wireWord (output.val[lane.val]'inside)) (wireWord product)) := by
  obtain ⟨current,loaded,currentAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec output lane inside)
  obtain ⟨next,added,word⟩ := single_gold_add_exact current product
  refine ⟨output.set lane next,?_,?_⟩
  · simp only [packedSliceLaneWrite,statement.packed_evaluator_slot,Slice.index_mut_usize,loaded,added,bind_tc_ok]
  · have nextWord : wireWord next = NativeGoldArithmetic.add (wireWord current) (wireWord product) :=
      Fin.ext word
    rw [Slice.set_val_eq,List.map_set,nextWord,currentAt]

/-- One evaluator lane runs the complete factor product before writing the
corresponding sum. The updated slice retains the original lane count. -/
theorem packed_evaluator_slice_lane (shape : NativeGoldPackedShape.Shape)
    (factors : Slice (Slice Std.U64)) (rows : List NativeGoldPackedZeroWire.Row)
    (degree : Nat) (validated : NativeGoldPackedShape.validate shape = some degree)
    (dimensions : NativeGoldPackedExpression.dimensions shape rows = true)
    (stored : rows.map Subtype.val = factors.val.map (fun row => row.val.map wireWord))
    (term : NativeGoldPackedShape.Term) (termMem : term ∈ shape.terms.val)
    (lane : Std.Usize) (inside : lane.val < shape.width.val)
    (output : Slice Std.U64) (width : output.val.length = shape.width.val)
    (indices : List (Std.Usize × NativeUsizeMessage.Usize))
    (allIndices : indices.map Prod.snd = term.2.val)
    (indexWords : ∀ pair ∈ indices, pair.2.val = pair.1.val) :
    ∃ updated product,
      (do let value ← packedSliceProduct factors lane (indices.map Prod.fst) ⟨BitVec.ofFin term.1⟩
          packedSliceLaneWrite output lane value) = ok updated ∧
      NativeGoldPackedExpression.product rows lane.val term.2.val term.1 = some product ∧
      updated.val.length = output.val.length ∧
      updated.val.map wireWord =
        (output.val.map wireWord).set lane.val
          (NativeGoldArithmetic.add (wireWord (output.val[lane.val]'(by simpa only [width] using inside))) product) := by
  have membership : ∀ pair ∈ indices, pair.2 ∈ term.2.val ∧ pair.2.val = pair.1.val := by
    intro pair member
    refine ⟨?_,indexWords pair member⟩
    rw [← allIndices]
    exact List.mem_map_of_mem member
  obtain ⟨value,ran,valueAt⟩ := packed_evaluator_slice_product shape factors rows degree validated
    dimensions stored term termMem lane inside indices membership ⟨BitVec.ofFin term.1⟩
  rw [allIndices] at valueAt
  obtain ⟨updated,wrote,words⟩ := packed_evaluator_lane_write output lane value (by simpa only [width] using inside)
  have length := congrArg List.length words
  simp only [List.length_map,List.length_set] at length
  refine ⟨updated,wireWord value,?_,valueAt,length,words⟩
  rw [ran,bind_tc_ok,wrote]

private noncomputable def packedSliceLanes (factors : Slice (Slice Std.U64))
    (indices : List Std.Usize) (coefficient : Std.U64) (lanes : List Std.Usize)
    (output : Slice Std.U64) : Result (Slice Std.U64) :=
  lanes.foldlM (fun output lane => do
    let value ← packedSliceProduct factors lane indices coefficient
    packedSliceLaneWrite output lane value) output

private def packedModelLanes (rows : List NativeGoldPackedZeroWire.Row)
    (term : NativeGoldPackedShape.Term) (lanes : List Std.Usize)
    (output : List NativeFieldRepresentation.GoldWord) : Option (List NativeFieldRepresentation.GoldWord) :=
  lanes.foldlM (fun output lane =>
    (NativeGoldPackedExpression.product rows lane.val term.2.val term.1).bind fun product =>
      (output[lane.val]?).map fun current =>
        output.set lane.val (NativeGoldArithmetic.add current product)) output

/-- Each completed slice update preserves the width needed for the next
lane and produces the same stored-word list as the corresponding model update. -/
theorem packed_evaluator_slice_lanes (shape : NativeGoldPackedShape.Shape)
    (factors : Slice (Slice Std.U64)) (rows : List NativeGoldPackedZeroWire.Row)
    (degree : Nat) (validated : NativeGoldPackedShape.validate shape = some degree)
    (dimensions : NativeGoldPackedExpression.dimensions shape rows = true)
    (stored : rows.map Subtype.val = factors.val.map (fun row => row.val.map wireWord))
    (term : NativeGoldPackedShape.Term) (termMem : term ∈ shape.terms.val)
    (indices : List (Std.Usize × NativeUsizeMessage.Usize))
    (allIndices : indices.map Prod.snd = term.2.val)
    (indexWords : ∀ pair ∈ indices, pair.2.val = pair.1.val)
    (lanes : List Std.Usize) (inside : ∀ lane ∈ lanes, lane.val < shape.width.val)
    (output : Slice Std.U64) (width : output.val.length = shape.width.val) :
    ∃ updated, packedSliceLanes factors (indices.map Prod.fst) ⟨BitVec.ofFin term.1⟩ lanes output = ok updated ∧
      packedModelLanes rows term lanes (output.val.map wireWord) = some (updated.val.map wireWord) ∧
      updated.val.length = shape.width.val := by
  induction lanes generalizing output with
  | nil => exact ⟨output,rfl,rfl,width⟩
  | cons lane rest ih =>
    have inWidth := inside lane List.mem_cons_self
    have inOutput : lane.val < output.val.length := by simpa only [width] using inWidth
    obtain ⟨next,product,ran,modeled,len,words⟩ := packed_evaluator_slice_lane shape factors rows
      degree validated dimensions stored term termMem lane inWidth output width indices allIndices indexWords
    obtain ⟨updated,remaining,modelRemaining,finalWidth⟩ :=
      ih (fun item h => inside item (List.mem_cons_of_mem _ h)) next (len.trans width)
    refine ⟨updated,?_,?_,finalWidth⟩
    · change ((do let value ← packedSliceProduct factors lane (indices.map Prod.fst) ⟨BitVec.ofFin term.1⟩
                  packedSliceLaneWrite output lane value) >>= fun next =>
          packedSliceLanes factors (indices.map Prod.fst) ⟨BitVec.ofFin term.1⟩ rest next) = ok updated
      rw [ran,bind_tc_ok,remaining]
    · have read : (output.val.map wireWord)[lane.val]? =
          some (wireWord (output.val[lane.val]'inOutput)) := by
        simp only [List.getElem?_map,List.getElem?_eq_getElem inOutput,Option.map_some]
      change ((NativeGoldPackedExpression.product rows lane.val term.2.val term.1).bind
        (fun value => ((output.val.map wireWord)[lane.val]?).map
          (fun current => (output.val.map wireWord).set lane.val (NativeGoldArithmetic.add current value)))).bind
        (packedModelLanes rows term rest) = _
      simp only [modeled,Option.bind_some,read,Option.map_some,← words,modelRemaining]

private theorem packed_set_next_lane (written : List NativeFieldRepresentation.GoldWord)
    (current next : NativeFieldRepresentation.GoldWord)
    (tail : List NativeFieldRepresentation.GoldWord) :
    (written ++ current :: tail).set written.length next = written ++ next :: tail := by
  induction written with
  | nil => rfl
  | cons head rest ih =>
    simpa only [List.cons_append,List.length_cons,List.set_cons_succ] using congrArg (List.cons head) ih

/-- A consecutive lane traversal writes the same vector as the modeled term
evaluation, while retaining the written written by preceding iterations. -/
theorem packed_model_lanes_exact (rows : List NativeGoldPackedZeroWire.Row)
    (term : NativeGoldPackedShape.Term) (lanes : List Std.Usize)
    (written input : List NativeFieldRepresentation.GoldWord)
    (order : lanes.map (fun lane => lane.val) = List.range' written.length input.length) :
    packedModelLanes rows term lanes (written ++ input) =
      (NativeGoldPackedExpression.applyTerm rows term written.length input).map (written ++ ·) := by
  induction lanes generalizing written input with
  | nil =>
    have size := congrArg List.length order
    have empty : input = [] := List.length_eq_zero_iff.mp (by simpa using size.symm)
    subst input
    rfl
  | cons lane rest ih =>
    cases input with
    | nil => simp at order
    | cons current tail =>
      simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at order
      obtain ⟨laneAt,restOrder⟩ := order
      have read : (written ++ current :: tail)[lane.val]? = some current := by
        rw [laneAt,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
        rfl
      change ((NativeGoldPackedExpression.product rows lane.val term.2.val term.1).bind
        (fun product => ((written ++ current :: tail)[lane.val]?).map
          (fun cell => (written ++ current :: tail).set lane.val (NativeGoldArithmetic.add cell product)))).bind
        (packedModelLanes rows term rest) = _
      rw [read,laneAt]
      cases valueAt : NativeGoldPackedExpression.product rows written.length term.2.val term.1 with
      | none => simp only [valueAt,Option.bind_none,NativeGoldPackedExpression.applyTerm,Option.map_none]
      | some product =>
        let next := NativeGoldArithmetic.add current product
        have after : rest.map (fun item => item.val) = List.range' (written ++ [next]).length tail.length := by
          simpa only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] using restOrder
        have updated : (written ++ current :: tail).set written.length next = (written ++ [next]) ++ tail := by
          rw [packed_set_next_lane,List.append_assoc,List.singleton_append]
        simp only [valueAt,Option.bind_some,Option.map_some,NativeGoldPackedExpression.applyTerm]
        change packedModelLanes rows term rest ((written ++ current :: tail).set written.length next) =
          ((NativeGoldPackedExpression.applyTerm rows term (written.length + 1) tail).map (List.cons next)).map
            (written ++ ·)
        rw [updated,ih _ _ after]
        simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Option.map_map,
          Function.comp_def,List.append_assoc,List.singleton_append]

/-- Starting at lane zero and visiting the original width computes a
complete term using native slice reads, multiplication, and indexed writes. -/
theorem packed_evaluator_slice_term (shape : NativeGoldPackedShape.Shape)
    (factors : Slice (Slice Std.U64)) (rows : List NativeGoldPackedZeroWire.Row)
    (degree : Nat) (validated : NativeGoldPackedShape.validate shape = some degree)
    (dimensions : NativeGoldPackedExpression.dimensions shape rows = true)
    (stored : rows.map Subtype.val = factors.val.map (fun row => row.val.map wireWord))
    (term : NativeGoldPackedShape.Term) (termMem : term ∈ shape.terms.val)
    (indices : List (Std.Usize × NativeUsizeMessage.Usize))
    (allIndices : indices.map Prod.snd = term.2.val)
    (indexWords : ∀ pair ∈ indices, pair.2.val = pair.1.val)
    (lanes : List Std.Usize) (inside : ∀ lane ∈ lanes, lane.val < shape.width.val)
    (order : lanes.map (fun lane => lane.val) = List.range' 0 shape.width.val)
    (output : Slice Std.U64) (width : output.val.length = shape.width.val) :
    ∃ updated, packedSliceLanes factors (indices.map Prod.fst) ⟨BitVec.ofFin term.1⟩ lanes output = ok updated ∧
      NativeGoldPackedExpression.applyTerm rows term 0 (output.val.map wireWord) =
        some (updated.val.map wireWord) ∧ updated.val.length = shape.width.val := by
  obtain ⟨updated,ran,modeled,finalWidth⟩ := packed_evaluator_slice_lanes shape factors rows degree
    validated dimensions stored term termMem indices allIndices indexWords lanes inside output width
  have ordered : lanes.map (fun lane => lane.val) =
      List.range' ([] : List NativeFieldRepresentation.GoldWord).length (output.val.map wireWord).length := by
    simpa only [List.length_nil,List.length_map,width] using order
  have model := packed_model_lanes_exact rows term lanes [] (output.val.map wireWord) ordered
  simp only [List.nil_append,List.length_nil] at model
  refine ⟨updated,ran,?_,finalWidth⟩
  rw [model] at modeled
  cases evaluated : NativeGoldPackedExpression.applyTerm rows term 0 (output.val.map wireWord) with
  | none => simp [evaluated] at modeled
  | some result => simpa only [evaluated,Option.map_some,List.nil_append] using modeled

private def packedTermIndices (term : NativeGoldPackedShape.Term) :
    List (Std.Usize × NativeUsizeMessage.Usize) :=
  term.2.val.map (fun index => (⟨BitVec.ofNat _ index.val⟩,index))

/-- Decoded factor indices retain their order and value in the native
64-bit iterator, including repeated indices. -/
theorem packed_evaluator_index_words (target : System.Platform.numBits = 64)
    (term : NativeGoldPackedShape.Term) :
    (packedTermIndices term).map Prod.snd = term.2.val ∧
      ∀ pair ∈ packedTermIndices term, pair.2.val = pair.1.val := by
  constructor
  · simp only [packedTermIndices,List.map_map,Function.comp_def]
    exact List.map_id _
  · intro pair member
    obtain ⟨index,_,rfl⟩ := List.mem_map.mp member
    change index.val = index.val % 2 ^ System.Platform.numBits
    rw [target,Nat.mod_eq_of_lt index.isLt]

/-- The borrowed factor-index vectors coincide word for word with the
indices consumed by the native evaluator loop. -/
theorem packed_evaluator_term_slice_indices (target : System.Platform.numBits = 64)
    (shape : NativeGoldPackedShape.Shape) (terms : Slice (Slice Std.Usize))
    (represented : terms.val.map (fun indices => indices.val.map (fun word => word.val)) =
      shape.terms.val.map (fun term => term.2.val.map (fun index => index.val))) :
    terms.val.map (fun indices => indices.val) =
      shape.terms.val.map (fun term => (packedTermIndices term).map Prod.fst) := by
  have nativeValues (term : NativeGoldPackedShape.Term) :
      ((packedTermIndices term).map Prod.fst).map (fun word => word.val) =
        term.2.val.map (fun index => index.val) := by
    simp only [packedTermIndices,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro index _
    change index.val % 2 ^ System.Platform.numBits = index.val
    rw [target,Nat.mod_eq_of_lt index.isLt]
  have injective : Function.Injective (fun word : Std.Usize => word.val) :=
    fun _ _ h => UScalar.eq_of_val_eq h
  have mapInjective := (List.map_injective_iff.mpr injective)
  apply List.map_injective_iff.mpr mapInjective
  simp only [List.map_map,Function.comp_def,nativeValues]
  exact represented

private def packedTermIndicesPass (factorCount : Std.Usize) (term : NativeGoldPackedShape.Term) : Result Bool :=
  if term.2.val.isEmpty then ok false
  else (packedTermIndices term).allM fun pair => do
    let rejects ← statement.packed_evaluator_index_rejects pair.1 factorCount
    ok (!rejects)

private theorem packed_term_indices_pass (target : System.Platform.numBits = 64)
    (factorCount : Std.Usize) (term : NativeGoldPackedShape.Term) :
    packedTermIndicesPass factorCount term =
      ok (decide (term.2.val ≠ []) &&
        term.2.val.all (fun index => decide (index.val < factorCount.val))) := by
  unfold packedTermIndicesPass
  by_cases empty : term.2.val = []
  · simp [empty]
  have notEmpty : term.2.val.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
  have ⟨modeled,values⟩ := packed_evaluator_index_words target term
  simp only [notEmpty,Bool.false_eq_true,ite_false,decide_eq_true empty,Bool.true_and]
  rw [← modeled,List.all_map]
  apply single_all_exact
  intro pair member
  have same := values pair member
  unfold statement.packed_evaluator_index_rejects
  change ok (!(decide (factorCount.val ≤ pair.1.val))) = ok (decide (pair.2.val < factorCount.val))
  rw [← same]
  simp only [← decide_not,Nat.not_le]

/-- The nested factor guards reject empty products and every index outside
the native factor count. -/
theorem packed_evaluator_indices_exact (target : System.Platform.numBits = 64)
    (factorCount : Std.Usize) (terms : List NativeGoldPackedShape.Term) :
    terms.allM (packedTermIndicesPass factorCount) =
      ok (decide (∀ term ∈ terms, term.2.val ≠ [] ∧ ∀ index ∈ term.2.val, index.val < factorCount.val)) := by
  rw [show (decide (∀ term ∈ terms, term.2.val ≠ [] ∧
      ∀ index ∈ term.2.val, index.val < factorCount.val)) =
      terms.all (fun term => decide (term.2.val ≠ []) &&
        term.2.val.all (fun index => decide (index.val < factorCount.val))) by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,List.all_eq_true,Bool.and_eq_true]]
  apply single_all_exact
  intro term _
  exact packed_term_indices_pass target factorCount term

private theorem packed_arity_fold (lengths : List Nat) (initial : Nat) :
    lengths.foldl max initial = max initial (lengths.foldr max 0) := by
  induction lengths generalizing initial with
  | nil => simp
  | cons length rest ih =>
    simp only [List.foldl_cons,List.foldr_cons,ih,max_assoc]

/-- Scanning the native factor lengths in source order yields the shape's
maximum arity. An empty scan returns zero before the shape guard rejects it. -/
theorem packed_evaluator_arity_from_lengths (shape : NativeGoldPackedShape.Shape)
    (lengths : List Std.Usize)
    (represented : lengths.map (fun word => word.val) = shape.terms.val.map (fun term => term.2.val.length)) :
    (lengths.map (fun word => word.val)).foldl max 0 = NativeGoldPackedShape.maxArity shape := by
  rw [represented,packed_arity_fold,zero_max]
  simp only [NativeGoldPackedShape.maxArity,List.foldr_map]

private def packedArityLengthSlice (terms : Slice (Slice Std.Usize)) : Slice Std.Usize :=
  ⟨terms.val.map Slice.len,by simpa only [List.length_map] using terms.property⟩

/-- The flat native length view is derived from the actual borrowed
term slices, in their original order. -/
theorem packed_evaluator_term_slice_lengths (shape : NativeGoldPackedShape.Shape)
    (terms : Slice (Slice Std.Usize))
    (represented : terms.val.map (fun indices => indices.val.map (fun word => word.val)) =
      shape.terms.val.map (fun term => term.2.val.map (fun index => index.val))) :
    (packedArityLengthSlice terms).val.map (fun word => word.val) =
      shape.terms.val.map (fun term => term.2.val.length) := by
  have sizes := congrArg (List.map List.length) represented
  simp only [List.map_map,Function.comp_def,List.length_map] at sizes
  change (terms.val.map Slice.len).map (fun word => word.val) = _
  simp only [List.map_map,Function.comp_def,Slice.len_val]
  exact sizes

/-- The maximum of the decoded product arities fits in the native word.
Each term contributes its actual factor-vector length. -/
theorem packed_evaluator_arity_fits (target : System.Platform.numBits = 64) (shape : NativeGoldPackedShape.Shape) :
    ∃ native : Std.Usize, native.val = NativeGoldPackedShape.maxArity shape := by
  have fits (terms : List NativeGoldPackedShape.Term) :
      terms.foldr (fun term rest => max term.2.val.length rest) 0 < 2^64 := by
    induction terms with
    | nil => decide
    | cons term rest ih =>
      exact max_lt term.2.property ih
  have width : NativeGoldPackedShape.maxArity shape < 2 ^ UScalarTy.Usize.numBits := by
    change NativeGoldPackedShape.maxArity shape < 2 ^ System.Platform.numBits
    rw [target]
    exact fits shape.terms.val
  exact ⟨Usize.ofNatCore _ width,Usize.ofNatCore_val_eq width⟩

private def packedShapeValidate (shape : NativeGoldPackedShape.Shape)
    (width factorCount variableCount degree : Std.Usize) : Result (Option Std.Usize) := do
  let empty ← statement.packed_evaluator_empty_rejects width factorCount shape.terms.val.isEmpty variableCount
  if empty then ok none
  else
    let indicesPass ← shape.terms.val.allM (packedTermIndicesPass factorCount)
    if indicesPass then packedGoldDegree width degree else ok none

/-- Compose the extracted shape guards with the checked degree computation.
A successful native validation exposes precisely the modeled round degree. -/
theorem packed_evaluator_shape_validate_iff (target : System.Platform.numBits = 64)
    (shape : NativeGoldPackedShape.Shape) (width factorCount variableCount degree : Std.Usize)
    (widthValue : width.val = shape.width.val)
    (factorValue : factorCount.val = shape.numFactors.val)
    (variableValue : variableCount.val = shape.numVariables.val)
    (degreeValue : degree.val = NativeGoldPackedShape.maxArity shape)
    (roundDegree : Nat) :
    (∃ native, packedShapeValidate shape width factorCount variableCount degree = ok (some native) ∧
      native.val = roundDegree) ↔ NativeGoldPackedShape.validate shape = some roundDegree := by
  let empty := shape.width.val = 0 ∨ shape.numFactors.val = 0 ∨
    shape.terms.val.isEmpty = true ∨ 64 ≤ shape.numVariables.val
  let validIndices := ∀ term ∈ shape.terms.val, term.2.val ≠ [] ∧
    ∀ index ∈ term.2.val, index.val < shape.numFactors.val
  have emptyGuard : statement.packed_evaluator_empty_rejects width factorCount shape.terms.val.isEmpty variableCount =
      ok (decide empty) := by
    rw [packed_evaluator_empty_exact target,widthValue,factorValue,variableValue]
  have indexGuard : shape.terms.val.allM (packedTermIndicesPass factorCount) = ok (decide validIndices) := by
    rw [packed_evaluator_indices_exact target,factorValue]
  have structural (nonempty : ¬ empty) :
      shape.numFactors.val ≠ 0 ∧ shape.terms.val ≠ [] ∧ shape.numVariables.val < 64 := by
    refine ⟨fun zero => nonempty (Or.inr (Or.inl zero)),?_,?_⟩
    · intro noTerms
      exact nonempty (Or.inr (Or.inr (Or.inl (by simp [noTerms]))))
    · exact Nat.lt_of_not_ge (fun big => nonempty (Or.inr (Or.inr (Or.inr big))))
  constructor
  · rintro ⟨native,ran,value⟩
    unfold packedShapeValidate at ran
    rw [emptyGuard,bind_tc_ok] at ran
    by_cases isEmpty : empty
    · simp [isEmpty] at ran
    simp only [decide_eq_false_iff_not.mpr isEmpty,Bool.false_eq_true,ite_false,indexGuard,bind_tc_ok] at ran
    by_cases valid : validIndices
    · obtain ⟨factors,terms,count⟩ := structural isEmpty
      apply (packed_evaluator_gold_degree_iff target shape width degree widthValue degreeValue
        factors terms count valid roundDegree).mp
      exact ⟨native,by simpa only [decide_eq_true valid,ite_true] using ran,value⟩
    · simp [valid] at ran
  · intro modeled
    obtain ⟨admitted,_⟩ := (NativeGoldPackedShape.validate_iff shape roundDegree).mp modeled
    obtain ⟨widthOk,factors,terms,count,valid,_,_,_⟩ := admitted
    have nonempty : ¬ empty := by
      simp [empty,widthOk,factors,terms,Nat.not_le.mpr count]
    obtain ⟨native,ran,value⟩ := (packed_evaluator_gold_degree_iff target shape width degree
      widthValue degreeValue factors terms count valid roundDegree).mpr modeled
    have validBit : decide validIndices = true := decide_eq_true valid
    refine ⟨native,?_,value⟩
    unfold packedShapeValidate
    simp only [emptyGuard,bind_tc_ok,decide_eq_false_iff_not.mpr nonempty,Bool.false_eq_true,ite_false,
      indexGuard,validBit,ite_true,ran]

/-- The extracted shape checks return a verdict for every native input.
Any rejection corresponds to the absence of a modeled degree. -/
theorem packed_evaluator_shape_validate_exact (target : System.Platform.numBits = 64)
    (shape : NativeGoldPackedShape.Shape) (width factorCount variableCount arity : Std.Usize)
    (widthValue : width.val = shape.width.val) (factorValue : factorCount.val = shape.numFactors.val)
    (variableValue : variableCount.val = shape.numVariables.val)
    (arityValue : arity.val = NativeGoldPackedShape.maxArity shape) :
    ∃ result, packedShapeValidate shape width factorCount variableCount arity = ok result ∧
      result.map (fun degree => degree.val) = NativeGoldPackedShape.validate shape := by
  have agreement := packed_evaluator_shape_validate_iff target shape width factorCount variableCount arity
    widthValue factorValue variableValue arityValue
  have total : ∃ result, packedShapeValidate shape width factorCount variableCount arity = ok result := by
    unfold packedShapeValidate
    rw [packed_evaluator_empty_exact target,bind_tc_ok]
    split
    · exact ⟨none,rfl⟩
    rw [packed_evaluator_indices_exact target,bind_tc_ok]
    split
    · obtain ⟨degree,checked,_⟩ := packed_evaluator_degree_exact width arity
      unfold packedGoldDegree
      rw [checked,bind_tc_ok]
      cases degree with
      | none => exact ⟨none,rfl⟩
      | some degree =>
        simp only [packed_evaluator_characteristic_exact target,bind_tc_ok]
        split <;> exact ⟨_,rfl⟩
    · exact ⟨none,rfl⟩
  obtain ⟨result,ran⟩ := total
  refine ⟨result,ran,?_⟩
  cases result with
  | none =>
    cases evaluated : NativeGoldPackedShape.validate shape with
    | none => rfl
    | some degree =>
      obtain ⟨native,accepted,_⟩ := (agreement degree).mpr evaluated
      exact nomatch Result.ok.inj (ran.symm.trans accepted)
  | some native =>
    exact ((agreement native.val).mp ⟨native,ran,rfl⟩).symm

private noncomputable def packedSliceTerms (factors : Slice (Slice Std.U64)) (lanes : List Std.Usize)
    (indices : NativeGoldPackedShape.Term → List (Std.Usize × NativeUsizeMessage.Usize))
    (terms : List NativeGoldPackedShape.Term) (output : Slice Std.U64) : Result (Slice Std.U64) :=
  terms.foldlM (fun output term =>
    packedSliceLanes factors ((indices term).map Prod.fst) ⟨BitVec.ofFin term.1⟩ lanes output) output

/-- The packed evaluator preserves the source term order and each term's
factor order, and uses the updated slice as the next term's input. -/
theorem packed_evaluator_slice_terms (shape : NativeGoldPackedShape.Shape)
    (factors : Slice (Slice Std.U64)) (rows : List NativeGoldPackedZeroWire.Row)
    (degree : Nat) (validated : NativeGoldPackedShape.validate shape = some degree)
    (dimensions : NativeGoldPackedExpression.dimensions shape rows = true)
    (stored : rows.map Subtype.val = factors.val.map (fun row => row.val.map wireWord))
    (indices : NativeGoldPackedShape.Term → List (Std.Usize × NativeUsizeMessage.Usize))
    (terms : List NativeGoldPackedShape.Term)
    (admitted : ∀ term ∈ terms, term ∈ shape.terms.val)
    (allIndices : ∀ term ∈ terms, (indices term).map Prod.snd = term.2.val)
    (indexWords : ∀ term ∈ terms, ∀ pair ∈ indices term, pair.2.val = pair.1.val)
    (lanes : List Std.Usize) (inside : ∀ lane ∈ lanes, lane.val < shape.width.val)
    (order : lanes.map (fun lane => lane.val) = List.range' 0 shape.width.val)
    (output : Slice Std.U64) (width : output.val.length = shape.width.val) :
    ∃ updated, packedSliceTerms factors lanes indices terms output = ok updated ∧
      NativeGoldPackedExpression.terms rows terms (output.val.map wireWord) =
        some (updated.val.map wireWord) ∧ updated.val.length = shape.width.val := by
  induction terms generalizing output with
  | nil => exact ⟨output,rfl,rfl,width⟩
  | cons term rest ih =>
    have member : term ∈ term :: rest := List.mem_cons_self
    obtain ⟨next,ran,modeled,nextWidth⟩ := packed_evaluator_slice_term shape factors rows degree
      validated dimensions stored term (admitted term member) (indices term) (allIndices term member)
      (indexWords term member) lanes inside order output width
    obtain ⟨updated,remaining,modelRemaining,finalWidth⟩ := ih
      (fun item h => admitted item (List.mem_cons_of_mem _ h))
      (fun item h => allIndices item (List.mem_cons_of_mem _ h))
      (fun item h => indexWords item (List.mem_cons_of_mem _ h)) next nextWidth
    refine ⟨updated,?_,?_,finalWidth⟩
    · change (packedSliceLanes factors ((indices term).map Prod.fst) ⟨BitVec.ofFin term.1⟩ lanes output
        >>= packedSliceTerms factors lanes indices rest) = _
      rw [ran,bind_tc_ok,remaining]
    · simp only [NativeGoldPackedExpression.terms,modeled,Option.bind_some,modelRemaining]

/-- After successful validation and zero initialization, the evaluator's
slice computation returns exactly the modeled packed expression. -/
theorem packed_evaluator_slice_exact (shape : NativeGoldPackedShape.Shape)
    (factors : Slice (Slice Std.U64)) (rows : List NativeGoldPackedZeroWire.Row)
    (degree : Nat) (validated : NativeGoldPackedShape.validate shape = some degree)
    (dimensions : NativeGoldPackedExpression.dimensions shape rows = true)
    (stored : rows.map Subtype.val = factors.val.map (fun row => row.val.map wireWord))
    (indices : NativeGoldPackedShape.Term → List (Std.Usize × NativeUsizeMessage.Usize))
    (allIndices : ∀ term ∈ shape.terms.val, (indices term).map Prod.snd = term.2.val)
    (indexWords : ∀ term ∈ shape.terms.val, ∀ pair ∈ indices term, pair.2.val = pair.1.val)
    (lanes : List Std.Usize) (inside : ∀ lane ∈ lanes, lane.val < shape.width.val)
    (order : lanes.map (fun lane => lane.val) = List.range' 0 shape.width.val)
    (output : Slice Std.U64) (initialized : output.val = List.replicate shape.width.val 0#u64) :
    ∃ updated, packedSliceTerms factors lanes indices shape.terms.val output = ok updated ∧
      NativeGoldPackedExpression.evaluate shape rows = some (updated.val.map wireWord) ∧
      updated.val.length = shape.width.val := by
  have width : output.val.length = shape.width.val := by
    rw [initialized,List.length_replicate]
  obtain ⟨updated,ran,modeled,finalWidth⟩ := packed_evaluator_slice_terms shape factors rows degree
    validated dimensions stored indices shape.terms.val (fun _ member => member)
    allIndices indexWords lanes inside order output width
  refine ⟨updated,ran,?_,finalWidth⟩
  rw [NativeGoldPackedExpression.evaluate,validated,Option.bind_some,dimensions,ite_eq_left rfl]
  rw [initialized,List.map_replicate] at modeled
  exact modeled

private def packedTerminalIdentityWith (check : Std.U64 → Std.U64 → Std.U64 → Result Bool)
    (actual equality expected : List Std.U64) : Result Bool :=
  if decide (actual.length = expected.length) && decide (actual.length = equality.length) then
    ((actual.zip equality).zip expected).allM
      (fun lane => check lane.1.1 lane.1.2 lane.2)
  else ok false

private theorem packed_terminal_identity_with_exact {Word : Type} (word : Std.U64 → Word)
    (check : Std.U64 → Std.U64 → Std.U64 → Result Bool) (flag : Word → Word → Word → Bool)
    (checkExact : ∀ a b c, check a b c = ok (flag (word a) (word b) (word c)))
    (actual equality expected : List Std.U64) :
    packedTerminalIdentityWith check actual equality expected = ok
      (decide ((actual.map word).length = (expected.map word).length) &&
       decide ((actual.map word).length = (equality.map word).length) &&
       (((actual.map word).zip (equality.map word)).zip (expected.map word)).all
         (fun lane => flag lane.1.1 lane.1.2 lane.2)) := by
  unfold packedTerminalIdentityWith
  simp only [List.length_map,List.zip_map,List.all_map]
  split
  · rename_i sizes
    simp only [sizes,Bool.true_and]
    apply single_all_exact
    intro lane _
    exact checkExact lane.1.1 lane.1.2 lane.2
  · rename_i sizes
    have different : (decide (actual.length = expected.length) &&
        decide (actual.length = equality.length)) = false := Bool.eq_false_iff.mpr sizes
    rw [different,Bool.false_and]

/-- Length checks precede the zipped terminal comparisons. On equal lengths,
the extracted products and equality tests give the modeled identity bit. -/
noncomputable def packedTerminalIdentity (actual equality expected : List Std.U64) : Result Bool :=
  packedTerminalIdentityWith packedTerminalLane actual equality expected

theorem packed_terminal_identity_exact (actual equality expected : List Std.U64) :
    packedTerminalIdentity actual equality expected =
      ok (NativeGoldPackedTerminal.identity (actual.map wireWord) (equality.map wireWord)
        (expected.map wireWord)) :=
  packed_terminal_identity_with_exact wireWord packedTerminalLane
    (fun a b c => decide (NativeFieldRepresentation.goldCanonical (NativeGoldArithmetic.mul a b) =
      NativeFieldRepresentation.goldCanonical c))
    packed_terminal_lane_exact actual equality expected

/-- The Rust guard rejects before zipping when either terminal vector
differs in length from the evaluated lanes. -/
theorem packed_terminal_length_mismatch_exact (actual expected equality : Std.Usize) :
    statement.packed_terminal_length_mismatch actual expected equality =
      ok (decide (¬ (actual.val = expected.val ∧ actual.val = equality.val))) := by
  have wordEq (x y : Std.Usize) : x = y ↔ x.val = y.val :=
    ⟨congrArg (fun word : Std.Usize => word.val),UScalar.eq_of_val_eq⟩
  simp only [← wordEq actual expected,← wordEq actual equality]
  by_cases first : actual = expected
  · by_cases second : actual = equality <;>
      simp_all [statement.packed_terminal_length_mismatch]
  · simp [statement.packed_terminal_length_mismatch,first]

noncomputable def packedTerminalSliceIdentity (actual equality expected : Slice Std.U64) : Result Bool := do
  let mismatch ← statement.packed_terminal_length_mismatch actual.len expected.len equality.len
  if mismatch then ok false else packedTerminalIdentity actual.val equality.val expected.val

theorem packed_terminal_slice_identity_exact (actual equality expected : Slice Std.U64) :
    packedTerminalSliceIdentity actual equality expected =
      ok (NativeGoldPackedTerminal.identity (actual.val.map wireWord) (equality.val.map wireWord)
        (expected.val.map wireWord)) := by
  unfold packedTerminalSliceIdentity
  rw [packed_terminal_length_mismatch_exact,bind_tc_ok]
  simp only [Slice.len_val]
  by_cases fits : actual.val.length = expected.val.length ∧ actual.val.length = equality.val.length
  · have accepted : decide (¬ (actual.val.length = expected.val.length ∧
        actual.val.length = equality.val.length)) = false :=
      decide_eq_false_iff_not.mpr (fun fails => fails fits)
    simpa only [accepted,Bool.false_eq_true,ite_false] using
      packed_terminal_identity_exact actual.val equality.val expected.val
  · have rejected : decide (¬ (actual.val.length = expected.val.length ∧
        actual.val.length = equality.val.length)) = true := decide_eq_true fits
    have guard : (decide (actual.val.length = expected.val.length) &&
        decide (actual.val.length = equality.val.length)) = false := by
      cases same : (decide (actual.val.length = expected.val.length) &&
          decide (actual.val.length = equality.val.length)) with
      | false => rfl
      | true =>
        have lengths : actual.val.length = expected.val.length ∧ actual.val.length = equality.val.length := by
          simpa only [Bool.and_eq_true,decide_eq_true_eq] using same
        exact False.elim (fits lengths)
    simp only [rejected,ite_true,NativeGoldPackedTerminal.identity,List.length_map,guard,Bool.false_and]

private def packedTerminalWords (words : List NativeFieldRepresentation.GoldWord) : List Std.U64 :=
  words.map (fun word => ⟨BitVec.ofFin word⟩)

private theorem packed_terminal_words_roundtrip (words : List NativeFieldRepresentation.GoldWord) :
    (packedTerminalWords words).map wireWord = words := by
  rw [packedTerminalWords,List.map_map]
  exact List.map_id _

/-- Evaluate the terminal expression, then check each output lane using
the extracted multiplication and equality operations. -/
noncomputable def packedTerminalCheck (shape : NativeGoldPackedShape.Shape)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (factors : List NativeGoldPackedZeroWire.Row) :
    Result Bool :=
  match NativeGoldPackedExpression.evaluate shape factors with
  | none => ok false
  | some actual => packedTerminalIdentity (packedTerminalWords actual)
      (packedTerminalWords claim.equality) (packedTerminalWords claim.expected)

theorem packed_terminal_check_exact (shape : NativeGoldPackedShape.Shape)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (factors : List NativeGoldPackedZeroWire.Row) :
    packedTerminalCheck shape claim factors = ok (NativeGoldPackedTerminal.check shape claim factors) := by
  unfold packedTerminalCheck NativeGoldPackedTerminal.check
  cases NativeGoldPackedExpression.evaluate shape factors with
  | none => rfl
  | some actual =>
    dsimp only
    simp only [packed_terminal_identity_exact,packed_terminal_words_roundtrip]

theorem packed_terminal_evaluated_slice_length (shape : NativeGoldPackedShape.Shape)
    (factors : List NativeGoldPackedZeroWire.Row) (actual : Slice Std.U64)
    (evaluation : NativeGoldPackedExpression.evaluate shape factors = some (actual.val.map wireWord)) :
    actual.len.val = shape.width.val := by
  simpa only [Slice.len_val,List.length_map] using
    (NativeGoldPackedExpression.evaluate_spec shape factors _ evaluation).2.2.2.1

/-- Relate the terminal slice comparison to the expression check when the
evaluated lanes and both claim vectors are available as Rust slices. -/
theorem packed_terminal_evaluated_slices_exact (shape : NativeGoldPackedShape.Shape)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (factors : List NativeGoldPackedZeroWire.Row)
    (actual equality expected : Slice Std.U64)
    (evaluation : NativeGoldPackedExpression.evaluate shape factors = some (actual.val.map wireWord))
    (equalityWords : equality.val.map wireWord = claim.equality)
    (expectedWords : expected.val.map wireWord = claim.expected) :
    packedTerminalSliceIdentity actual equality expected =
      ok (NativeGoldPackedTerminal.check shape claim factors) := by
  rw [packed_terminal_slice_identity_exact,equalityWords,expectedWords]
  simp only [NativeGoldPackedTerminal.check,evaluation]

/-- The terminal comparison consumes the output of the completed evaluator
and the exact decoded equality and expected vectors. -/
theorem packed_terminal_slice_pipeline_exact (shape : NativeGoldPackedShape.Shape)
    (factors : Slice (Slice Std.U64)) (rows : List NativeGoldPackedZeroWire.Row)
    (degree : Nat) (validated : NativeGoldPackedShape.validate shape = some degree)
    (dimensions : NativeGoldPackedExpression.dimensions shape rows = true)
    (stored : rows.map Subtype.val = factors.val.map (fun row => row.val.map wireWord))
    (indices : NativeGoldPackedShape.Term → List (Std.Usize × NativeUsizeMessage.Usize))
    (allIndices : ∀ term ∈ shape.terms.val, (indices term).map Prod.snd = term.2.val)
    (indexWords : ∀ term ∈ shape.terms.val, ∀ pair ∈ indices term, pair.2.val = pair.1.val)
    (lanes : List Std.Usize) (inside : ∀ lane ∈ lanes, lane.val < shape.width.val)
    (order : lanes.map (fun lane => lane.val) = List.range' 0 shape.width.val)
    (output : Slice Std.U64) (initialized : output.val = List.replicate shape.width.val 0#u64)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (equality expected : Slice Std.U64)
    (equalityWords : equality.val.map wireWord = claim.equality)
    (expectedWords : expected.val.map wireWord = claim.expected) :
    (do let actual ← packedSliceTerms factors lanes indices shape.terms.val output
        packedTerminalSliceIdentity actual equality expected) =
      ok (NativeGoldPackedTerminal.check shape claim rows) := by
  obtain ⟨actual,ran,evaluated,_⟩ := packed_evaluator_slice_exact shape factors rows degree
    validated dimensions stored indices allIndices indexWords lanes inside order output initialized
  rw [ran,bind_tc_ok]
  exact packed_terminal_evaluated_slices_exact shape claim rows actual equality expected evaluated
    equalityWords expectedWords

private def calibratedKeySwitchOutputRoot (ctx : NativeGoldKeySwitchExtraction.Context) :
    Option NativeRootMessage.Digest :=
  let roots := ctx.input.proof.coefficients
  if target : System.Platform.numBits = 64 then
    let co : Aeneas.Std.alloc.vec.Vec _ := ⟨roots.val, (parentWireSlice target roots).property⟩
    let d := Usize.ofNatCore ctx.digits.val
      (by simpa only [UScalarTy.Usize_numBits_eq, target] using ctx.digits.isLt)
    nativeKeySwitchOutputLookup co d
  else roots.val[ctx.digits.val]?

theorem calibrated_key_switch_output_root_exact (ctx : NativeGoldKeySwitchExtraction.Context) :
    calibratedKeySwitchOutputRoot ctx = ctx.input.proof.coefficients.val[ctx.digits.val]? := by
  by_cases target : System.Platform.numBits = 64
  · simp only [calibratedKeySwitchOutputRoot, dite_eq_left target]
    refine (native_key_switch_output_lookup _ _).trans ?_
    rw [Usize.ofNatCore_val_eq]
  · simp only [calibratedKeySwitchOutputRoot, dite_eq_right target]

open NativeGoldKeySwitchExtraction in
/-- The key-switch terminal consumes the same three factors and selects the
coefficient opening only after the extracted lane checks succeed. -/
private noncomputable def calibratedKeySwitchPrepareWith (ctx : Context)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (check : NativeGoldPackedZeroWire.Row → NativeGoldPackedZeroWire.Row → Result Bool) : Option Terminal :=
  (NativeGoldPackedFold.evaluate tables.1 claim.query).bind (fun mask =>
    (NativeGoldPackedFold.evaluate tables.2 claim.query).bind (fun target =>
      (NativeGoldNttRelationData.vector mask).bind (fun mask =>
        (NativeGoldNttRelationData.vector target).bind (fun target =>
          match check mask target with
          | ok true =>
            (NativeGoldPcsWire.fromPairs claim.query).bind (fun query =>
              (calibratedKeySwitchOutputRoot ctx).map
                (fun root => ⟨mask,target,query,⟨ctx.input.parameters 0,root⟩⟩))
          | _ => none))))

theorem calibrated_key_switch_prepare_with_exact (ctx : NativeGoldKeySwitchExtraction.Context)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (check : NativeGoldPackedZeroWire.Row → NativeGoldPackedZeroWire.Row → Result Bool)
    (checked : ∀ mask target, check mask target = ok (NativeGoldPackedTerminal.check
      (NativeGoldKeySwitchExtraction.shape ctx) claim [ctx.input.proof.extraction.value,mask,target])) :
    calibratedKeySwitchPrepareWith ctx tables claim check = NativeGoldKeySwitchExtraction.prepare ctx tables claim := by
  simp only [calibratedKeySwitchPrepareWith,NativeGoldKeySwitchExtraction.prepare,checked,
    calibrated_key_switch_output_root_exact]
  congr 1
  funext mask
  congr 1
  funext target
  congr 1
  funext maskRow
  congr 1
  funext targetRow
  cases NativeGoldPackedTerminal.check (NativeGoldKeySwitchExtraction.shape ctx) claim
    [ctx.input.proof.extraction.value,maskRow,targetRow] <;> rfl

/-- For a completed public table evaluation, only the two computed
rows enter the terminal test. -/
theorem calibrated_key_switch_prepare_evaluated (ctx : NativeGoldKeySwitchExtraction.Context)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (mask targetRow : NativeGoldPackedZeroWire.Row)
    (maskAt : NativeGoldPackedFold.evaluate tables.1 claim.query = some mask.val)
    (targetAt : NativeGoldPackedFold.evaluate tables.2 claim.query = some targetRow.val)
    (check : NativeGoldPackedZeroWire.Row → NativeGoldPackedZeroWire.Row → Result Bool)
    (checked : check mask targetRow = ok (NativeGoldPackedTerminal.check
      (NativeGoldKeySwitchExtraction.shape ctx) claim [ctx.input.proof.extraction.value,mask,targetRow])) :
    calibratedKeySwitchPrepareWith ctx tables claim check = NativeGoldKeySwitchExtraction.prepare ctx tables claim := by
  have maskVector : NativeGoldNttRelationData.vector mask.val = some mask := by
    rw [NativeGoldNttRelationData.vector,dite_eq_left mask.property]
  have targetVector : NativeGoldNttRelationData.vector targetRow.val = some targetRow := by
    rw [NativeGoldNttRelationData.vector,dite_eq_left targetRow.property]
  simp only [calibratedKeySwitchPrepareWith,NativeGoldKeySwitchExtraction.prepare,maskAt,targetAt,
    Option.bind_some,maskVector,targetVector,checked,calibrated_key_switch_output_root_exact]
  cases NativeGoldPackedTerminal.check (NativeGoldKeySwitchExtraction.shape ctx) claim
    [ctx.input.proof.extraction.value,mask,targetRow] <;> rfl

open NativeGoldKeySwitchExtraction in
noncomputable def calibratedKeySwitchPrepare (ctx : Context)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) : Option Terminal :=
  calibratedKeySwitchPrepareWith ctx tables claim (fun mask target =>
    packedTerminalCheck (shape ctx) claim [ctx.input.proof.extraction.value,mask,target])

theorem calibrated_key_switch_prepare_exact (ctx : NativeGoldKeySwitchExtraction.Context)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) :
    calibratedKeySwitchPrepare ctx tables claim = NativeGoldKeySwitchExtraction.prepare ctx tables claim :=
  calibrated_key_switch_prepare_with_exact ctx tables claim _ (fun _ _ => packed_terminal_check_exact _ _ _)

/-- On the calibrated target, a prepared terminal uses the commitment
returned by the extracted Rust read on the original proof vector. -/
theorem calibrated_key_switch_prepared_output_root (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchExtraction.Context)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (terminal : NativeGoldKeySwitchExtraction.Terminal)
    (prepared : calibratedKeySwitchPrepare ctx tables claim = some terminal) :
    let roots := ctx.input.proof.coefficients
    let co : Aeneas.Std.alloc.vec.Vec _ := ⟨roots.val, (parentWireSlice target roots).property⟩
    let d := Usize.ofNatCore ctx.digits.val
      (by simpa only [UScalarTy.Usize_numBits_eq, target] using ctx.digits.isLt)
    statement.key_switch_output_root co d = ok terminal.source.root := by
  rw [calibrated_key_switch_prepare_exact] at prepared
  have spec := NativeGoldKeySwitchExtraction.prepare_spec ctx tables claim terminal prepared
  dsimp only
  apply native_key_switch_output_read
  rw [Usize.ofNatCore_val_eq]
  exact spec.2.2.2.2.2

/-- The prepared output opening reads the final coefficient commitment
from the native vector recovered by the typed proof reader. -/
theorem calibrated_key_switch_typed_output_root
    (bytes : InputIndexedOracle.Input) (proof : ConstructedGoldPbsExternalPacketCodec.Proof)
    (coefficients : Aeneas.Std.alloc.vec.Vec InputIndexedOracle.Input)
    (typed : typedProof bytes = some (proofFields proof, []))
    (stored : (typedProof bytes).map (fun fields => fields.1.2.2.2.1) = some coefficients.val)
    (ctx : NativeGoldKeySwitchExtraction.Context)
    (sameProof : ctx.input.proof = proof.2.2.2)
    (digits : ctx.digits.val = 13)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (terminal : NativeGoldKeySwitchExtraction.Terminal)
    (prepared : calibratedKeySwitchPrepare ctx tables claim = some terminal) :
    statement.key_switch_output_root coefficients 13#usize = ok (List.ofFn terminal.source.root) := by
  rw [calibrated_key_switch_prepare_exact] at prepared
  have selected := (NativeGoldKeySwitchExtraction.prepare_spec ctx tables claim terminal prepared).2.2.2.2.2
  rw [sameProof, digits] at selected
  exact native_key_switch_output_root_of_typed_proof bytes proof coefficients
    terminal.source.root typed stored selected

/-- The final PCS call pairs the returned ZeroCheck query with the
claimed value and opening decoded from the same typed proof as its root. -/
theorem calibrated_key_switch_typed_output_operands
    (bytes : InputIndexedOracle.Input) (proof : ConstructedGoldPbsExternalPacketCodec.Proof)
    (coefficients : Aeneas.Std.alloc.vec.Vec InputIndexedOracle.Input)
    (typed : typedProof bytes = some (proofFields proof, []))
    (stored : (typedProof bytes).map (fun fields => fields.1.2.2.2.1) = some coefficients.val)
    (ctx : NativeGoldKeySwitchExtraction.Context) (sameProof : ctx.input.proof = proof.2.2.2)
    (digits : ctx.digits.val = 13)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (terminal : NativeGoldKeySwitchExtraction.Terminal)
    (prepared : calibratedKeySwitchPrepare ctx tables claim = some terminal) :
    statement.key_switch_output_operands coefficients 13#usize claim.query
      ctx.input.proof.extraction.value.val (openingFields ctx.input.proof.extraction.opening) =
      ok (List.ofFn terminal.source.root, terminal.query.models, ctx.input.proof.extraction.value.val,
        openingFields ctx.input.proof.extraction.opening) ∧
    terminal.query.models = claim.query ∧
    (typedProof bytes).map (fun fields =>
      let (_, _, _, (_, _, _, _, _, _, _, (_, value, opening))) := fields.1
      (value, opening)) =
      some (ctx.input.proof.extraction.value.val, openingFields ctx.input.proof.extraction.opening) := by
  have root := calibrated_key_switch_typed_output_root bytes proof coefficients typed stored ctx sameProof
    digits tables claim terminal prepared
  rw [calibrated_key_switch_prepare_exact] at prepared
  have query := (NativeGoldKeySwitchExtraction.prepare_spec ctx tables claim terminal prepared).2.2.2.1
  refine ⟨?_, query, ?_⟩
  · simp only [key_switch_output_operands_exact, root, bind_tc_ok, query]
  · simp only [typed, sameProof, Option.map_some, proofFields, switchingFields, extractionFields]

open NativeGoldKeySwitchExtraction in
/-- Dispatch the final opening only when the extracted terminal check
accepts the single sampled claim. -/
private noncomputable def calibratedKeySwitchAfterZeroWith {M : Type} (ctx : Context)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (machine : NativeGoldSingleZeroVerifier.Machine)
    (prepareTerminal : NativeGoldPackedZeroVerifier.Subclaim → Option Terminal)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) : OracleProgram.Program (Outcome M) :=
  match machine.inner.control with
  | .ready _ | .sampling _ _ => .pure (.algebraSuspended tables machine)
  | .failed _ => .pure (.algebraRejected tables machine)
  | .finished [claim] =>
    match prepareTerminal claim with
    | none => .pure (.terminalRejected tables machine)
    | some terminal =>
      let work : Work := ⟨tables,machine,claim,terminal⟩
      OracleProgram.bind (openings ctx work single memory) (fun result => .pure (.verification work result))
  | .finished _ => .pure (.algebraRejected tables machine)

theorem calibrated_key_switch_after_zero_with_exact {M : Type} (ctx : NativeGoldKeySwitchExtraction.Context)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (machine : NativeGoldSingleZeroVerifier.Machine)
    (prepareTerminal : NativeGoldPackedZeroVerifier.Subclaim → Option NativeGoldKeySwitchExtraction.Terminal)
    (prepared : ∀ claim, prepareTerminal claim = NativeGoldKeySwitchExtraction.prepare ctx tables claim)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) :
    calibratedKeySwitchAfterZeroWith ctx tables machine prepareTerminal single memory =
      NativeGoldKeySwitchExtraction.afterZero ctx tables machine single memory := by
  simp only [calibratedKeySwitchAfterZeroWith,NativeGoldKeySwitchExtraction.afterZero,prepared]
  cases machine.inner.control with
  | finished claims =>
    cases claims with
    | nil => rfl
    | cons claim remaining => cases remaining <;> rfl
  | _ => rfl

open NativeGoldKeySwitchExtraction in
noncomputable def calibratedKeySwitchAfterZero {M : Type} (ctx : Context)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (machine : NativeGoldSingleZeroVerifier.Machine)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) : OracleProgram.Program (Outcome M) :=
  calibratedKeySwitchAfterZeroWith ctx tables machine (calibratedKeySwitchPrepare ctx tables) single memory

private theorem calibrated_key_switch_after_zero_exact {M : Type} (ctx : NativeGoldKeySwitchExtraction.Context)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (machine : NativeGoldSingleZeroVerifier.Machine)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) :
    calibratedKeySwitchAfterZero ctx tables machine single memory =
      NativeGoldKeySwitchExtraction.afterZero ctx tables machine single memory :=
  calibrated_key_switch_after_zero_with_exact ctx tables machine _
    (calibrated_key_switch_prepare_exact ctx tables) single memory

private def calibratedSingleZeroShape (parent : NativeTranscript.Transcript)
    (shape : NativeGoldPackedShape.Shape) : NativeTranscript.Transcript :=
  NativeTranscript.appendBytes parent nativeSingleZeroShapeLabel (NativeGoldPackedShape.shapeCodec.encode shape)

private theorem calibrated_single_zero_shape_exact (parent : NativeTranscript.Transcript)
    (shape : NativeGoldPackedShape.Shape) :
    calibratedSingleZeroShape parent shape = NativeGoldSingleZeroWire.bindShape parent shape := rfl

private noncomputable def calibratedZeroWord (word : NativeFieldRepresentation.GoldWord) : Bool :=
  match statement.native_field.equal_words ⟨BitVec.ofFin word⟩ 0#u64 with
  | ok checked => checked
  | _ => false

private theorem calibrated_zero_word_exact (word : NativeFieldRepresentation.GoldWord) :
    calibratedZeroWord word = decide (NativeFieldRepresentation.goldCanonical word = 0) := by
  unfold calibratedZeroWord
  rw [equal_words_exact]
  simp only [NativeFieldRepresentation.goldValue_eq_iff]
  rfl

private noncomputable def calibratedFirstBoundary (width : Nat) (row : NativeGoldPackedZeroWire.Row) : Bool :=
  (List.range (2 * width)).all fun index =>
    match row.val[index]? with
    | none => false
    | some word => calibratedZeroWord word

private theorem calibrated_first_boundary_exact (width : Nat) (row : NativeGoldPackedZeroWire.Row) :
    calibratedFirstBoundary width row = NativeGoldPackedChecks.boundary width row := by
  simp only [calibratedFirstBoundary, NativeGoldPackedChecks.boundary, calibrated_zero_word_exact]
  rfl

/-- The native first message checks every row length before scanning the
boundary words with Goldilocks equality. -/
private noncomputable def calibratedCheckFirst (shape : NativeGoldPackedShape.Shape)
    (first : NativeGoldPackedZeroWire.First) : Bool :=
  match NativeGoldPackedShape.validate shape with
  | none => false
  | some degree => decide (first.val.length = shape.width.val) &&
      first.val.all (fun row => decide (row.val.length = degree + 1)) &&
      first.val.all (calibratedFirstBoundary shape.width.val)

theorem calibrated_check_first_exact (shape : NativeGoldPackedShape.Shape)
    (first : NativeGoldPackedZeroWire.First) :
    calibratedCheckFirst shape first = NativeGoldPackedChecks.checkFirst shape first := by
  apply Bool.eq_iff_iff.mpr
  cases valid : NativeGoldPackedShape.validate shape with
  | none => simp only [calibratedCheckFirst, NativeGoldPackedChecks.checkFirst, valid]
  | some degree =>
    have check : calibratedFirstBoundary shape.width.val = NativeGoldPackedChecks.boundary shape.width.val :=
      funext (calibrated_first_boundary_exact shape.width.val)
    simp only [calibratedCheckFirst, NativeGoldPackedChecks.checkFirst, valid, check,
      Bool.and_eq_true, List.all_eq_true, forall_and, and_assoc]

private noncomputable def calibratedSingleZeroInitial (parent : NativeTranscript.Transcript)
    (shape : NativeGoldPackedShape.Shape) (proof : NativeGoldPackedZeroWire.Instance) :
    NativeGoldSingleZeroVerifier.Machine :=
  match NativeGoldPackedZeroPreflight.metadata shape with
  | none => ⟨⟨.failed .invalidFirst, ⟨parent, [], 0, [], [], none, 0, [], []⟩, [], []⟩, false⟩
  | some info =>
    let bound := calibratedSingleZeroShape parent shape
    if calibratedCheckFirst shape proof.first then
      ⟨⟨.ready .equality, ⟨bound, [info], 0, [], [], none, 0, [], []⟩, [], []⟩, false⟩
    else ⟨⟨.failed .invalidFirst, ⟨bound, [], 0, [], [], none, 0, [], []⟩, [], []⟩, false⟩

theorem calibrated_single_zero_initial_exact (parent : NativeTranscript.Transcript)
    (shape : NativeGoldPackedShape.Shape) (proof : NativeGoldPackedZeroWire.Instance) :
    calibratedSingleZeroInitial parent shape proof = NativeGoldSingleZeroVerifier.initial parent shape proof := by
  unfold calibratedSingleZeroInitial NativeGoldSingleZeroVerifier.initial NativeGoldSingleZeroWire.begin
  simp only [calibrated_single_zero_shape_exact, calibrated_check_first_exact]
  cases NativeGoldPackedZeroPreflight.metadata shape with
  | none => rfl
  | some info =>
    cases NativeGoldPackedChecks.checkFirst shape proof.first <;> rfl

private def calibratedSingleZeroFirstMessage (parent : NativeTranscript.Transcript)
    (first : NativeGoldPackedZeroWire.First) : NativeTranscript.Transcript :=
  NativeTranscript.appendBytes parent nativeSingleZeroFirstMessageLabel
    (NativeGoldPackedZeroWire.firstCodec.encode first)

private def calibratedSingleZeroBeginTail (parent : NativeTranscript.Transcript)
    (shape : NativeGoldPackedShape.Shape) (proof : NativeGoldPackedZeroWire.Instance)
    (expected : List NativeFieldRepresentation.GoldWord) : Option NativeTranscript.Transcript :=
  (NativeGoldPackedZeroPreflight.reducedShape shape).bind fun reduced =>
    (NativeGoldPackedShape.validate reduced).bind fun degree =>
      if proof.rest.val.length ≠ reduced.numVariables.val ∨
          proof.rest.val.any (fun row => decide (row.val.length ≠ degree + 1)) then none
      else if expected.length ≠ reduced.width.val then none
      else if fits : expected.length < 2 ^ 64 then
        let bound := NativeTranscript.appendBytes parent nativeSingleZeroTailShapeLabel
          (NativeGoldPackedShape.shapeCodec.encode reduced)
        some (NativeTranscript.appendBytes bound nativeSingleZeroTailClaimLabel
          (NativeLookupRequestWire.rowCodec.encode ⟨expected, fits⟩))
      else none

theorem calibrated_single_zero_begin_tail_exact (parent : NativeTranscript.Transcript)
    (shape : NativeGoldPackedShape.Shape) (proof : NativeGoldPackedZeroWire.Instance)
    (expected : List NativeFieldRepresentation.GoldWord) :
    calibratedSingleZeroBeginTail parent shape proof expected =
      NativeGoldSingleZeroWire.beginTail parent shape proof expected := rfl

private noncomputable def packedRoundLane (first second claim : Std.U64) : Result Bool := do
  let sum ← statement.single_gold_add first second
  statement.native_field.equal_words sum claim

private theorem packed_round_lane_exact (first second claim : Std.U64) :
    packedRoundLane first second claim =
      ok (decide (NativeFieldRepresentation.goldCanonical
        (NativeGoldArithmetic.add (wireWord first) (wireWord second)) =
        NativeFieldRepresentation.goldCanonical (wireWord claim))) := by
  obtain ⟨sum, added, value⟩ := single_gold_add_exact first second
  have word : wireWord sum = NativeGoldArithmetic.add (wireWord first) (wireWord second) :=
    Fin.ext value
  unfold packedRoundLane
  rw [added, bind_tc_ok, equal_words_exact, word]
  simp only [NativeFieldRepresentation.goldValue_eq_iff]

private def packedRoundResult (result : Result Bool) : Bool :=
  match result with
  | ok checked => checked
  | _ => false

private noncomputable def calibratedRoundWords
    (first second claim : NativeFieldRepresentation.GoldWord) : Bool :=
  packedRoundResult (packedRoundLane ⟨BitVec.ofFin first⟩ ⟨BitVec.ofFin second⟩ ⟨BitVec.ofFin claim⟩)

private theorem calibrated_round_words_exact
    (first second claim : NativeFieldRepresentation.GoldWord) :
    calibratedRoundWords first second claim =
      decide (NativeFieldRepresentation.goldCanonical (NativeGoldArithmetic.add first second) =
        NativeFieldRepresentation.goldCanonical claim) :=
  congrArg packedRoundResult (packed_round_lane_exact ⟨BitVec.ofFin first⟩ ⟨BitVec.ofFin second⟩ ⟨BitVec.ofFin claim⟩)

private noncomputable def calibratedRoundAdjacent (row expected : NativeGoldPackedZeroWire.Row)
    (lane : Nat) : Bool :=
  match row.val[2 * lane]?, row.val[2 * lane + 1]?, expected.val[lane]? with
  | some first, some second, some claim => calibratedRoundWords first second claim
  | _, _, _ => false

private theorem calibrated_round_adjacent_exact (row expected : NativeGoldPackedZeroWire.Row)
    (lane : Nat) : calibratedRoundAdjacent row expected lane = NativeGoldPackedChecks.adjacent row expected lane := by
  unfold calibratedRoundAdjacent NativeGoldPackedChecks.adjacent
  cases row.val[2 * lane]? <;> cases row.val[2 * lane + 1]? <;> cases expected.val[lane]? <;>
    simp only [calibrated_round_words_exact]

private noncomputable def calibratedSingleZeroRecurrence (width : Nat) (messages : List NativeGoldPackedZeroWire.Row)
    (expected : List (List NativeFieldRepresentation.GoldWord)) : Bool :=
  (messages.zip expected).all fun pair =>
    if fits : pair.2.length < 2 ^ 64 then (List.range width).all (calibratedRoundAdjacent pair.1 ⟨pair.2, fits⟩)
    else false

theorem calibrated_single_zero_recurrence_exact (width : Nat) (messages : List NativeGoldPackedZeroWire.Row)
    (expected : List (List NativeFieldRepresentation.GoldWord)) :
    calibratedSingleZeroRecurrence width messages expected = NativeGoldPackedZeroVerifier.check width messages expected := by
  have check : calibratedRoundAdjacent = NativeGoldPackedChecks.adjacent := by
    funext row claim lane
    exact calibrated_round_adjacent_exact row claim lane
  simp only [calibratedSingleZeroRecurrence, NativeGoldPackedZeroVerifier.check, NativeGoldPackedChecks.checkRound, check]

open NativeGoldSingleZeroVerifier in
private noncomputable def calibratedSingleZeroPrepareRound (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (machine : Machine) :
    Machine ⊕ (Machine × NativeGoldPackedZeroVerifier.Request) :=
  if !machine.tailBound then
    match machine.inner.state.expected.head? with
    | none => .inl (fail machine .invalidFirst)
    | some expected =>
      match calibratedSingleZeroBeginTail machine.inner.state.transcript shape proof expected with
      | none => .inl (fail machine .invalidPacket)
      | some before =>
        .inl { machine with tailBound := true, inner.state.transcript := before, inner.control := .ready .round }
  else if machine.inner.state.round < shape.numVariables.val - 1 then
    if fits : machine.inner.state.round < 2 ^ 64 then
      match NativeGoldPackedBatchRoundPacket.packet ⟨machine.inner.state.round, fits⟩ (certificate proof) with
      | none => .inl (fail machine .invalidPacket)
      | some packet =>
        match packet.messages.val.head? with
        | none => .inl (fail machine .invalidPacket)
        | some message =>
          if calibratedSingleZeroRecurrence shape.width.val packet.messages.val machine.inner.state.expected then
            let before := NativeTranscript.appendBytes machine.inner.state.transcript nativeSingleZeroTailRoundLabel
              (NativeLookupRequestWire.rowCodec.encode message)
            .inr ({ machine with inner.state.transcript := before },
              ⟨.round shape.width.val packet, before, nativeSingleZeroTailCoinsLabel, shape.width⟩)
          else .inl (fail machine .recurrence)
    else .inl (fail machine .invalidCount)
  else .inl { machine with inner := NativeGoldPackedZeroVerifier.finish (statement shape) machine.inner }

open NativeGoldSingleZeroVerifier in
private theorem calibrated_single_zero_prepare_round_exact (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (machine : Machine) :
    calibratedSingleZeroPrepareRound shape proof machine = prepare .round shape proof machine := by
  simp only [calibratedSingleZeroPrepareRound, calibrated_single_zero_recurrence_exact, prepare]
  rfl

open NativeGoldSingleZeroVerifier in
private noncomputable def calibratedSingleZeroTick (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (machine : Machine) : OracleProgram.Program Machine :=
  match machine.inner.control with
  | .ready .equality =>
    if machine.inner.state.equalityIndex = 0 then
      let count := shape.width.val * (shape.numVariables.val - 1)
      if fits : count < 2 ^ 64 then
        let request : NativeGoldPackedZeroVerifier.Request :=
          ⟨.equality 0 shape.width.val (shape.numVariables.val - 1),
            machine.inner.state.transcript, nativeSingleZeroEqualityLabel, ⟨count, fits⟩⟩
        OracleProgram.bind (NativePrimeRequest.beginRequest NativeFields.goldilocksModulus
          request.before .vector request.label request.count) fun field =>
            .pure { machine with inner.control := .sampling request field }
      else .pure (fail machine .invalidCount)
    else .pure { machine with inner.control := .ready .first }
  | .ready .first =>
    let width := shape.width.val
    if fits : width * width < 2 ^ 64 ∧ width * width + width < 2 ^ 64 then
      let parent := calibratedSingleZeroFirstMessage machine.inner.state.transcript proof.first
      let bound := { machine with inner.state.transcript := parent }
      let request : NativeGoldPackedZeroVerifier.Request :=
        ⟨.first width, parent, nativeSingleZeroFirstCoinsLabel, ⟨width * width + width, fits.2⟩⟩
      OracleProgram.bind (NativePrimeRequest.beginRequest NativeFields.goldilocksModulus
        request.before .vector request.label request.count) fun field =>
          .pure { bound with inner.control := .sampling request field }
    else .pure (fail machine .invalidCount)
  | .ready .round =>
    match calibratedSingleZeroPrepareRound shape proof machine with
    | .inl stopped => .pure stopped
    | .inr (bound, request) =>
      OracleProgram.bind (NativePrimeRequest.beginRequest NativeFields.goldilocksModulus
        request.before .vector request.label request.count) fun field =>
          .pure { bound with inner.control := .sampling request field }
  | _ => tick shape proof machine

open NativeGoldSingleZeroVerifier in
private theorem calibrated_single_zero_tick_exact (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (machine : Machine) :
    calibratedSingleZeroTick shape proof machine = tick shape proof machine := by
  cases control : machine.inner.control with
  | ready phase =>
    cases phase with
    | equality =>
      simp only [calibratedSingleZeroTick, tick, control, prepare]
      have label : nativeSingleZeroEqualityLabel = NativeGoldPackedZeroVerifier.equalityLabel := rfl
      rw [label]
      split
      · split <;> rfl
      · rfl
    | first =>
      simp only [calibratedSingleZeroTick, tick, control, prepare]
      split <;> rfl
    | round =>
      simp only [calibratedSingleZeroTick, control, tick, calibrated_single_zero_prepare_round_exact]
      rfl
  | _ => simp only [calibratedSingleZeroTick, control]

open NativeGoldSingleZeroVerifier in
private noncomputable def calibratedSingleZeroSteps (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) : Nat → Machine → OracleProgram.Program Machine
  | 0, machine => .pure machine
  | fuel + 1, machine =>
    OracleProgram.bind (calibratedSingleZeroTick shape proof machine) (calibratedSingleZeroSteps shape proof fuel)

open NativeGoldSingleZeroVerifier in
theorem calibrated_single_zero_steps_exact (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (fuel : Nat) (machine : Machine) :
    calibratedSingleZeroSteps shape proof fuel machine = steps shape proof fuel machine := by
  induction fuel generalizing machine with
  | zero => rfl
  | succ fuel ih =>
    have recurse : calibratedSingleZeroSteps shape proof fuel = steps shape proof fuel := funext ih
    simp only [calibratedSingleZeroSteps, steps, calibrated_single_zero_tick_exact, recurse]

/-- The first oracle observation after the native ZeroCheck preflight
is the equality-vector request for the bound shape. -/
theorem calibrated_single_zero_equality_start (parent : NativeTranscript.Transcript)
    (shape : NativeGoldPackedShape.Shape) (proof : NativeGoldPackedZeroWire.Instance)
    (world : InputIndexedOracle.World) (info : NativeGoldPackedZeroPreflight.Info)
    (valid : NativeGoldPackedZeroPreflight.metadata shape = some info)
    (first : NativeGoldPackedChecks.checkFirst shape proof.first = true)
    (fits : shape.width.val * (shape.numVariables.val - 1) < 2 ^ 64) :
    let count := shape.width.val * (shape.numVariables.val - 1)
    let phase := NativePrimeRequest.phase NativeFields.goldilocksModulus
      (calibratedSingleZeroShape parent shape) .vector nativeSingleZeroEqualityLabel ⟨count, fits⟩
    (OracleProgram.run (calibratedSingleZeroTick shape proof
      (calibratedSingleZeroInitial parent shape proof)) world).run.2 = [.start phase.pending.input] := by
  rw [calibrated_single_zero_tick_exact, NativeGoldSingleZeroVerifier.run_tick]
  simp only [calibratedSingleZeroInitial, valid, calibrated_check_first_exact, first, ite_true,
    NativeGoldSingleZeroVerifier.tickExecute, NativeGoldSingleZeroVerifier.prepare, dite_eq_left fits]
  rfl

/-- The first reduction binds its proof message before requesting the
mixing matrix and row challenges from a single transcript state. -/
theorem calibrated_single_zero_first_start (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (machine : NativeGoldSingleZeroVerifier.Machine)
    (world : InputIndexedOracle.World) (ready : machine.inner.control = .ready .first)
    (fits : shape.width.val * shape.width.val < 2 ^ 64 ∧
      shape.width.val * shape.width.val + shape.width.val < 2 ^ 64) :
    let width := shape.width.val
    let parent := calibratedSingleZeroFirstMessage machine.inner.state.transcript proof.first
    let phase := NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector
      nativeSingleZeroFirstCoinsLabel ⟨width * width + width, fits.2⟩
    (OracleProgram.run (calibratedSingleZeroTick shape proof machine) world).run.2 =
      [.start phase.pending.input] := by
  rw [calibrated_single_zero_tick_exact, NativeGoldSingleZeroVerifier.run_tick]
  simp only [NativeGoldSingleZeroVerifier.tickExecute, ready, NativeGoldSingleZeroVerifier.prepare,
    dite_eq_left fits]
  rfl

/-- A successful reduced-shape and claim binding advances the machine
before any tail-round oracle request, including a zero-round tail. -/
theorem calibrated_single_zero_tail_bound (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (machine : NativeGoldSingleZeroVerifier.Machine)
    (world : InputIndexedOracle.World) (expected : List NativeFieldRepresentation.GoldWord)
    (parent : NativeTranscript.Transcript) (ready : machine.inner.control = .ready .round)
    (unbound : machine.tailBound = false) (claim : machine.inner.state.expected.head? = some expected)
    (bound : calibratedSingleZeroBeginTail machine.inner.state.transcript shape proof expected = some parent) :
    (OracleProgram.run (calibratedSingleZeroTick shape proof machine) world).run =
      ({ machine with tailBound := true, inner.state.transcript := parent, inner.control := .ready .round }, []) := by
  simp only [calibratedSingleZeroTick, ready, calibratedSingleZeroPrepareRound, unbound,
    Bool.not_false, ite_true, claim, bound, OracleProgram.run, CanonicalTranscriptSampler.run_pure]

/-- Rejection of the first proof message keeps only the shape binding
and makes no equality challenge request. -/
theorem calibrated_single_zero_first_rejection (parent : NativeTranscript.Transcript)
    (shape : NativeGoldPackedShape.Shape) (proof : NativeGoldPackedZeroWire.Instance)
    (world : InputIndexedOracle.World) (info : NativeGoldPackedZeroPreflight.Info)
    (valid : NativeGoldPackedZeroPreflight.metadata shape = some info)
    (rejected : NativeGoldPackedChecks.checkFirst shape proof.first = false) :
    let machine := calibratedSingleZeroInitial parent shape proof
    machine.inner.control = .failed .invalidFirst ∧
      machine.inner.state.transcript = calibratedSingleZeroShape parent shape ∧
      (OracleProgram.run (calibratedSingleZeroTick shape proof machine) world).run.2 = [] := by
  dsimp only
  rw [calibrated_single_zero_tick_exact]
  simp only [calibratedSingleZeroInitial, valid, calibrated_check_first_exact, rejected,
    Bool.false_eq_true, ite_false, NativeGoldSingleZeroVerifier.tick]
  exact ⟨True.intro, True.intro, rfl⟩

open NativeGoldKeySwitchExtraction in
/-- Thread the public tables built with extracted arithmetic into the
terminal zero-check and final opening. -/
noncomputable def calibratedKeySwitchExtractionProgram {M : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) : OracleProgram.Program (Outcome M) :=
  match calibratedKeySwitchExtractionTables ctx.input with
  | none => .pure .tablesUnavailable
  | some tables =>
    OracleProgram.bind
      (calibratedSingleZeroSteps (shape ctx) ctx.input.proof.extraction.zero ctx.zeroFuel
        (calibratedSingleZeroInitial ctx.parent (shape ctx) ctx.input.proof.extraction.zero))
      (fun machine => calibratedKeySwitchAfterZero ctx tables machine single memory)

theorem calibrated_key_switch_extraction_program_exact {M : Type} (ctx : NativeGoldKeySwitchExtraction.Context)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) :
    calibratedKeySwitchExtractionProgram ctx single memory =
      NativeGoldKeySwitchExtraction.program ctx single memory := by
  unfold calibratedKeySwitchExtractionProgram NativeGoldKeySwitchExtraction.program
  simp only [calibrated_key_switch_extraction_tables_exact, calibrated_key_switch_after_zero_exact,
    calibrated_single_zero_initial_exact, calibrated_single_zero_steps_exact]
  cases NativeGoldKeySwitchTables.extraction ctx.input <;> rfl

open NativeGoldKeySwitchProgram in
private noncomputable def calibratedKeySwitchAfterRadix {M : Type} (ctx : Context) (product : Product M)
    (context : NativeGoldRadixProgram.Context) (single : NativeGoldPcsProgram.Scheduler M) :
    NativeGoldRadixProgram.Outcome M → OracleProgram.Program (Outcome M)
  | .lookup radix lookup => match NativeGoldRadixProgram.completion lookup with
    | none => .pure (.radixStopped product context (.lookup radix lookup))
    | some completed =>
      let reached : Reached M := ⟨product,context,radix,lookup,completed⟩
      OracleProgram.bind (calibratedKeySwitchExtractionProgram (extractionContext ctx reached) single completed.batches.memory)
        (fun result => .pure (.verification reached result))
  | result => .pure (.radixStopped product context result)

private theorem calibrated_key_switch_after_radix_exact {M : Type}
    (ctx : NativeGoldKeySwitchProgram.Context) (product : NativeGoldKeySwitchProgram.Product M)
    (context : NativeGoldRadixProgram.Context) (single : NativeGoldPcsProgram.Scheduler M) :
    calibratedKeySwitchAfterRadix ctx product context single = NativeGoldKeySwitchProgram.afterRadix ctx product context single := by
  funext result
  cases result <;> try rfl
  case lookup radix lookup =>
    cases completed : NativeGoldRadixProgram.completion lookup <;>
      simp [calibratedKeySwitchAfterRadix,NativeGoldKeySwitchProgram.afterRadix,
        completed,calibrated_key_switch_extraction_program_exact]

/-- The extracted geometry guards reject before the native verifier
computes either base-two logarithm. -/
theorem ntt_wrong_geometry_exact (width shapeWidth polynomialSize numPolynomials : Std.Usize) :
    statement.ntt_wrong_geometry width shapeWidth polynomialSize numPolynomials =
      ok (decide (width ≠ shapeWidth) || !shapeWidth.val.isPowerOfTwo ||
        !polynomialSize.val.isPowerOfTwo || decide (polynomialSize.val < shapeWidth.val) ||
        !numPolynomials.val.isPowerOfTwo) := by
  simp [statement.ntt_wrong_geometry, core.num.Usize.is_power_of_two, bind_tc_ok]
  split <;> simp_all
  by_cases widthOk : shapeWidth.val.isPowerOfTwo <;>
    by_cases sizeOk : polynomialSize.val.isPowerOfTwo <;>
    by_cases ordered : polynomialSize.val < shapeWidth.val <;>
    simp_all
  split <;> simp_all

/-- The checked shift used by NTT shape construction returns a power of
two precisely when the exponent fits the 64-bit word. -/
theorem ntt_constructor_shift_exact (target : System.Platform.numBits = 64) (numVars : Std.Usize) :
    ∃ shifted, statement.ntt_constructor_shift numVars = ok shifted ∧
      shifted.map (fun value => value.val) =
        if numVars.val < 64 then some (2 ^ numVars.val) else none := by
  have bits : (UScalar.cast .Usize core.num.Usize.BITS).val = 64 := by
    simp [UScalar.cast_val_eq, core.num.Usize.BITS, UScalarTy.numBits, target]
  by_cases fits : numVars.val < 64
  · have wordFits : numVars.val < UScalarTy.Usize.numBits := by
      simpa [UScalarTy.numBits, target] using fits
    obtain ⟨value, ran, meaning, _⟩ := WP.spec_imp_exists (Usize.ShiftLeft_spec 1#usize numVars wordFits)
    have size : Usize.size = 2 ^ 64 := by simp [Usize.size, Usize.numBits, target]
    have power : 2 ^ numVars.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) fits
    have valueAt : value.val = 2 ^ numVars.val := by
      rw [meaning, size]
      change (1 <<< numVars.val) % (2 ^ 64) = _
      rw [Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt power]
    refine ⟨some value, ?_, by simp [fits, valueAt]⟩
    simp [statement.ntt_constructor_shift, lift, bits, fits, ran]
  · refine ⟨none, ?_, by simp [fits]⟩
    simp [statement.ntt_constructor_shift, lift, bits, fits]

/-- The extracted constructor computes exactly the polynomial count from
a checked shift result, preserving geometry, overflow and divisibility checks. -/
theorem ntt_constructor_count_exact (width size : Std.Usize) (shifted : Option Std.Usize) :
    ∃ count, statement.ntt_constructor_count width size shifted = ok count ∧
      count.map (fun result => result.val) =
        if width.val.isPowerOfTwo ∧ size.val.isPowerOfTwo ∧ width.val ≤ size.val then
          shifted.bind (fun power =>
            let length := power.val * width.val
            if length ≤ Usize.max ∧ size.val ≤ length ∧ length % size.val = 0 then some (length / size.val)
            else none)
        else none := by
  by_cases widthOk : width.val.isPowerOfTwo
  · by_cases sizeOk : size.val.isPowerOfTwo
    · by_cases ordered : size.val < width.val
      · refine ⟨none, ?_, by simp [ordered.not_ge]⟩
        simp [statement.ntt_constructor_count, core.num.Usize.is_power_of_two, widthOk, sizeOk, ordered]
      · have order : width.val ≤ size.val := Nat.le_of_not_gt ordered
        have nonzero : size.val ≠ 0 := Nat.ne_of_gt (Nat.pos_of_isPowerOfTwo sizeOk)
        cases shifted with
        | none =>
          refine ⟨none, ?_, by simp [widthOk, sizeOk, order]⟩
          simp [statement.ntt_constructor_count, core.num.Usize.is_power_of_two, widthOk, sizeOk, ordered]
        | some power =>
          have product := Usize.checked_mul_bv_spec power width
          cases mul : Usize.checked_mul power width with
          | none =>
            rw [mul] at product
            have overflow : Usize.max < power.val * width.val := product
            refine ⟨none, ?_, by simp [widthOk, sizeOk, order, overflow.not_ge]⟩
            simp [statement.ntt_constructor_count, core.num.Usize.is_power_of_two, widthOk, sizeOk, ordered, mul, lift]
          | some length =>
            rw [mul] at product
            obtain ⟨fits, lengthAt, _⟩ := product
            change power.val * width.val ≤ Usize.max at fits
            change length.val = power.val * width.val at lengthAt
            by_cases small : length.val < size.val
            · refine ⟨none, ?_, by simp [widthOk, sizeOk, order, ← lengthAt, small.not_ge]⟩
              simp [statement.ntt_constructor_count, core.num.Usize.is_power_of_two, widthOk, sizeOk, ordered,
                mul, lift, small]
            · obtain ⟨rem, ranRem, remAt⟩ := WP.spec_imp_exists (Usize.rem_spec length nonzero)
              have bounded : length.val ≤ Usize.max := by rw [lengthAt]; exact fits
              by_cases divides : length.val % size.val = 0
              · obtain ⟨quotient, ranDiv, quotientAt⟩ := WP.spec_imp_exists (Usize.div_spec length nonzero)
                refine ⟨some quotient, ?_, by
                  simp [widthOk, sizeOk, order, ← lengthAt, bounded, Nat.le_of_not_gt small, divides, quotientAt]⟩
                simp [statement.ntt_constructor_count, core.num.Usize.is_power_of_two, widthOk, sizeOk, ordered,
                  mul, lift, small, ranRem, remAt, divides, ranDiv]
              · refine ⟨none, ?_, by simp [widthOk, sizeOk, order, ← lengthAt, divides]⟩
                simp [statement.ntt_constructor_count, core.num.Usize.is_power_of_two, widthOk, sizeOk, ordered,
                  mul, lift, small, ranRem, remAt, divides]
    · refine ⟨none, ?_, by simp [sizeOk]⟩
      simp [statement.ntt_constructor_count, core.num.Usize.is_power_of_two, widthOk, sizeOk]
  · refine ⟨none, ?_, by simp [widthOk]⟩
    simp [statement.ntt_constructor_count, core.num.Usize.is_power_of_two, widthOk]

/-- Combining the extracted checked shift with the table geometry
computes a polynomial count before table generation and initialization. -/
theorem ntt_constructor_geometry_exact (target : System.Platform.numBits = 64)
    (numVars width size : Std.Usize) :
    ∃ count, (do
        let shifted ← statement.ntt_constructor_shift numVars
        statement.ntt_constructor_count width size shifted) = ok count ∧
      count.map (fun result => result.val) =
        if width.val.isPowerOfTwo ∧ size.val.isPowerOfTwo ∧ width.val ≤ size.val ∧ numVars.val < 64 then
          let length := 2 ^ numVars.val * width.val
          if length ≤ Usize.max ∧ size.val ≤ length ∧ length % size.val = 0 then some (length / size.val)
          else none
        else none := by
  obtain ⟨shifted, ranShift, shiftAt⟩ := ntt_constructor_shift_exact target numVars
  obtain ⟨count, ranCount, countAt⟩ := ntt_constructor_count_exact width size shifted
  refine ⟨count, by rw [ranShift, bind_tc_ok, ranCount], ?_⟩
  let measure (power : Nat) :=
    let length := power * width.val
    if length ≤ Usize.max ∧ size.val ≤ length ∧ length % size.val = 0 then some (length / size.val)
    else none
  have measured : shifted.bind (fun power => measure power.val) =
      (shifted.map (fun power => power.val)).bind measure := by
    cases shifted <;> rfl
  rw [countAt]
  change (if width.val.isPowerOfTwo ∧ size.val.isPowerOfTwo ∧ width.val ≤ size.val then
    shifted.bind (fun power => measure power.val) else none) = _
  rw [measured, shiftAt]
  by_cases fits : numVars.val < 64 <;> simp [measure, fits]

private theorem ntt_power_of_two_exact (n : Nat) :
    NativeGoldNttRelationWire.powerOfTwo n = decide n.isPowerOfTwo := by
  have meaning : (n ≠ 0 ∧ n = 2^(n.size-1)) ↔ n.isPowerOfTwo := by
    constructor
    · rintro ⟨_,value⟩
      exact ⟨n.size-1,value⟩
    · rintro ⟨k,rfl⟩
      simp [Nat.size_pow]
  unfold NativeGoldNttRelationWire.powerOfTwo
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => decide_eq_true (meaning.mp (of_decide_eq_true h)),
    fun h => decide_eq_true (meaning.mpr (of_decide_eq_true h))⟩

/-- The successful Rust geometry guards and the final variable-count
comparison are exactly the model's validation test. -/
theorem ntt_validation_exact (shape : NativeGoldNttRelationWire.Shape)
    (params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) :
    NativeGoldNttRelationWire.validate shape params =
      (decide (params.width = shape.width) && decide shape.width.val.isPowerOfTwo &&
        decide shape.polynomialSize.val.isPowerOfTwo &&
        decide (shape.width.val ≤ shape.polynomialSize.val) &&
        decide shape.numPolynomials.val.isPowerOfTwo &&
        decide (params.numVariables.val =
          NativeGoldNttRelationWire.coefficientVariables shape + NativeGoldNttRelationWire.rowVariables shape)) := by
  simp only [NativeGoldNttRelationWire.validate,ntt_power_of_two_exact]

/-- On the positive values accepted by the geometry guards, the pinned
standard library computes the same logarithm as the NTT model. -/
theorem ntt_ilog2_nonzero_exact (value : Std.Usize) (positive : 0 < value.val) :
    ∃ log : Std.U32, statement.ntt_ilog2_nonzero value = ok log ∧
      log.val = NativeGoldNttRelationWire.log value.val := by
  let width := UScalarTy.Usize.numBits
  have bits : (core.num.Usize.BITS : U32).val = width := by
    exact UScalar.ofNatCore_val_eq _
  have widthBound : width ≤ 64 := by
    rcases System.Platform.numBits_eq with target | target <;>
      simp [width,UScalarTy.Usize_numBits_eq,target]
  have logBound : Nat.log 2 value.val < width :=
    Nat.log_lt_of_lt_pow (Nat.ne_of_gt positive) value.hmax
  have nonzero : value.bv ≠ 0 := by
    intro h
    have zero := congrArg BitVec.toNat h
    change value.val = 0 at zero
    omega
  have zeros : (core.num.Usize.leading_zeros value).val =
      width - Nat.log 2 value.val - 1 := by
    change (BitVec.ofNat 32 (BitVec.leadingZeros value.bv)).toNat = _
    simp only [BitVec.leadingZeros,ite_eq_right nonzero,BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    change width - Nat.log 2 value.val - 1 < 4294967296
    omega
  obtain ⟨last,first,atLast⟩ := WP.spec_imp_exists
    (U32.sub_spec (x := core.num.Usize.BITS) (y := 1#u32) (by
      change 1 ≤ (core.num.Usize.BITS : U32).val
      rw [bits]
      omega))
  have one : (1#u32 : Std.U32).val = 1 := by decide
  have lastValue : last.val = width-1 := by simpa only [bits,one] using atLast.1
  obtain ⟨out,second,atOut⟩ := WP.spec_imp_exists
    (U32.sub_spec (x := last) (y := core.num.Usize.leading_zeros value) (by omega))
  refine ⟨out,by simp only [statement.ntt_ilog2_nonzero,first,second,lift,bind_tc_ok],?_⟩
  have sizePositive : 0 < value.val.size := Nat.size_pos.mpr positive
  have logExact : Nat.log 2 value.val = value.val.size-1 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · exact Nat.lt_size.mp (by omega)
    · rw [show value.val.size-1+1 = value.val.size by omega]
      exact Nat.lt_size_self _
  change out.val = value.val.size-1
  have outValue := atOut.1
  omega

/-- The native division, two logarithms and checked addition compute
the variable count used by shape validation. -/
theorem ntt_variable_count_exact (polynomialSize width numPolynomials : Std.Usize)
    (positiveWidth : 0 < width.val) (fits : width.val ≤ polynomialSize.val)
    (positiveCount : 0 < numPolynomials.val) :
    ∃ count : Std.Usize, statement.ntt_variable_count polynomialSize width numPolynomials = ok count ∧
      count.val = NativeGoldNttRelationWire.log (polynomialSize.val/width.val) +
        NativeGoldNttRelationWire.log numPolynomials.val := by
  obtain ⟨blocks,divided,blocksValue⟩ := WP.spec_imp_exists
    (Usize.div_spec polynomialSize (Nat.ne_of_gt positiveWidth))
  have positiveBlocks : 0 < blocks.val := by
    rw [blocksValue]
    exact Nat.div_pos fits positiveWidth
  obtain ⟨coeff,coeffRead,coeffValue⟩ := ntt_ilog2_nonzero_exact blocks positiveBlocks
  obtain ⟨row,rowRead,rowValue⟩ := ntt_ilog2_nonzero_exact numPolynomials positiveCount
  have platform : 32 ≤ UScalarTy.Usize.numBits ∧ UScalarTy.Usize.numBits ≤ 64 := by
    rcases System.Platform.numBits_eq with bits | bits <;> simp [UScalarTy.Usize_numBits_eq,bits]
  have upper (v : Std.Usize) : NativeGoldNttRelationWire.log v.val ≤ 64 := by
    have size : v.val.size ≤ UScalarTy.Usize.numBits := Nat.size_le.mpr v.hmax
    unfold NativeGoldNttRelationWire.log
    omega
  have coeffBound : coeff.val ≤ 64 := by rw [coeffValue]; exact upper blocks
  have rowBound : row.val ≤ 64 := by rw [rowValue]; exact upper numPolynomials
  have wide : 2^32 ≤ 2^UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) platform.1
  have coeffCast : (UScalar.cast .Usize coeff).val = coeff.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by omega)
  have rowCast : (UScalar.cast .Usize row).val = row.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by omega)
  have maxSize : Usize.max+1 = 2^UScalarTy.Usize.numBits := by scalar_tac
  obtain ⟨count,added,countValue⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := UScalar.cast .Usize coeff) (y := UScalar.cast .Usize row) (by omega))
  refine ⟨count,by simp only [statement.ntt_variable_count,divided,coeffRead,rowRead,lift,bind_tc_ok,added],?_⟩
  rw [countValue,coeffCast,rowCast,coeffValue,rowValue,blocksValue]

/-- The compression loop uses exactly the logarithm of the number of
packed coefficient blocks per polynomial. -/
theorem ntt_coefficient_count_exact (polynomialSize width : Std.Usize)
    (positiveWidth : 0 < width.val) (fits : width.val ≤ polynomialSize.val) :
    ∃ count : Std.Usize, statement.ntt_coefficient_count polynomialSize width = ok count ∧
      count.val = NativeGoldNttRelationWire.log (polynomialSize.val/width.val) := by
  obtain ⟨blocks,divided,blocksValue⟩ := WP.spec_imp_exists
    (Usize.div_spec polynomialSize (Nat.ne_of_gt positiveWidth))
  have positiveBlocks : 0 < blocks.val := by rw [blocksValue]; exact Nat.div_pos fits positiveWidth
  obtain ⟨log,read,value⟩ := ntt_ilog2_nonzero_exact blocks positiveBlocks
  have wide : UScalarTy.U32.numBits ≤ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with bits | bits <;> simp [UScalarTy.Usize_numBits_eq,bits]
  have castValue : (UScalar.cast .Usize log).val = log.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq _ _ wide
  refine ⟨UScalar.cast .Usize log,?_,?_⟩
  · simp only [statement.ntt_coefficient_count,divided,read,bind_tc_ok]
  · rw [castValue,value,blocksValue]

/-- Every diagonal write of the native source-query matrix is inside
the zero-filled allocation and addresses the matching row and column. -/
theorem ntt_matrix_slot_exact (i width : Std.Usize) (inside : i.val < width.val)
    (fits : width.val*width.val ≤ Usize.max) :
    ∃ size slot : Std.Usize,
      statement.ntt_matrix_size width = ok size ∧ statement.ntt_matrix_slot i width = ok slot ∧
      size.val = width.val*width.val ∧ slot.val = i.val*width.val+i.val ∧
      slot.val < size.val := by
  have rowFits := Nat.mul_le_mul_right width.val (Nat.succ_le_of_lt inside)
  rw [Nat.succ_mul] at rowFits
  obtain ⟨size,allocated,sizeValue⟩ := WP.spec_imp_exists (Usize.mul_spec (x := width) (y := width) fits)
  obtain ⟨base,multiplied,baseValue⟩ := WP.spec_imp_exists (Usize.mul_spec (x := i) (y := width) (by omega))
  obtain ⟨slot,added,slotValue⟩ := WP.spec_imp_exists (Usize.add_spec (x := base) (y := i) (by omega))
  refine ⟨size,slot,allocated,?_,sizeValue,by omega,by omega⟩
  simp only [statement.ntt_matrix_slot,multiplied,bind_tc_ok,added]

/-- Rust's assignment changes exactly the diagonal entry and preserves
the allocation size. -/
theorem ntt_matrix_store_exact {T : Type} (values : Slice T) (i width : Std.Usize)
    (scalar : T) (inside : i.val < width.val) (length : values.val.length = width.val*width.val) :
    ∃ updated, statement.ntt_matrix_store values i width scalar = ok updated ∧
      updated.val = values.val.set (i.val*width.val+i.val) scalar := by
  obtain ⟨size,slot,_,address,sizeValue,slotValue,slotFits⟩ :=
    ntt_matrix_slot_exact i width inside (by rw [← length]; exact values.property)
  have bound : slot.val < values.val.length := by rw [length,← sizeValue]; exact slotFits
  obtain ⟨current,read,currentValue⟩ := WP.spec_imp_exists (Slice.index_usize_spec values slot bound)
  have restore : values.set slot current = values := by
    apply Subtype.ext
    rw [Slice.set_val_eq,currentValue,List.set_getElem_self]
  obtain ⟨updated,write,rfl⟩ := WP.spec_imp_exists (Slice.update_spec values slot scalar bound)
  refine ⟨values.set slot scalar,?_,?_⟩
  · simp only [statement.ntt_matrix_store,address,Slice.index_mut_usize,read,bind_tc_ok,restore,write]
  · rw [Slice.set_val_eq,slotValue]

def writeNttDiagonal {T : Type} (width : Std.Usize) (scalar : T) :
    List Std.Usize → Slice T → Result (Slice T)
  | [], values => ok values
  | row::rest, values => do
      let next ← statement.ntt_matrix_store values row width scalar
      writeNttDiagonal width scalar rest next

/-- The native write sequence retains the order and extent of the
zero-initialized matrix buffer. -/
theorem ntt_matrix_writes_exact {T : Type} (width : Std.Usize) (scalar : T) (rows : List Std.Usize)
    (values : Slice T) (length : values.val.length = width.val*width.val)
    (inside : ∀ row ∈ rows, row.val < width.val) :
    ∃ updated, writeNttDiagonal width scalar rows values = ok updated ∧
      updated.val = rows.foldl (fun data (row : Std.Usize) =>
        data.set (row.val*width.val+row.val) scalar) values.val := by
  induction rows generalizing values with
  | nil => exact ⟨values,rfl,rfl⟩
  | cons row rest ih =>
      obtain ⟨next,update,contents⟩ := ntt_matrix_store_exact values row width scalar
        (inside row (List.mem_cons_self ..)) length
      have nextLength : next.val.length = width.val*width.val := by
        rw [contents,List.length_set,length]
      obtain ⟨out,ran,final⟩ := ih next nextLength (fun i member => inside i (List.mem_cons_of_mem _ member))
      refine ⟨out,by simp only [writeNttDiagonal,update,bind_tc_ok,ran],?_⟩
      simpa only [List.foldl_cons,contents] using final

/-- Starting from native zero initialization, the completed writes leave
zero at every index outside the diagonal and the supplied scalar on it. -/
theorem ntt_matrix_contents_exact (width : Std.Usize) (scalar : NativeFieldRepresentation.GoldWord)
    (rows : List Std.Usize) (zero : Slice NativeFieldRepresentation.GoldWord)
    (initial : zero.val = List.replicate (width.val*width.val) 0)
    (inside : ∀ row ∈ rows, row.val < width.val)
    (complete : rows.map (fun i => i.val) = List.range width.val) :
    ∃ updated, writeNttDiagonal width scalar rows zero = ok updated ∧
      updated.val.length = width.val*width.val ∧
      ∀ index < width.val*width.val, updated.val[index]? =
        some (if ∃ i < width.val, index = i*width.val+i then scalar else 0) := by
  have length : zero.val.length = width.val*width.val := by rw [initial,List.length_replicate]
  obtain ⟨updated,ran,contents⟩ := ntt_matrix_writes_exact width scalar rows zero length inside
  let slots := (List.range width.val).map (fun i => i*width.val+i)
  have addresses : rows.map (fun row => row.val*width.val+row.val) = slots := by
    change _ = (List.range width.val).map (fun i => i*width.val+i)
    rw [← complete,List.map_map]
    rfl
  have stored : updated.val = slots.foldl (fun data position => data.set position scalar) zero.val := by
    rw [contents,← addresses,List.foldl_map]
  refine ⟨updated,ran,?_,?_⟩
  · rw [stored,NativeGoldPbsFrontendMeaning.set_fold_length,length]
  · intro index bound
    have onDiagonal : index ∈ slots ↔ ∃ i < width.val, index = i*width.val+i := by
      simp only [slots,List.mem_map,List.mem_range]
      exact ⟨fun ⟨i,lt,atIndex⟩ => ⟨i,lt,atIndex.symm⟩,
        fun ⟨i,lt,atIndex⟩ => ⟨i,lt,atIndex.symm⟩⟩
    rw [stored,NativeGoldPbsFrontendMeaning.set_fold_get,length]
    by_cases diagonal : index ∈ slots
    · have member := onDiagonal.mp diagonal
      simp [bound,diagonal,member]
    · have outside : ¬ ∃ i < width.val, index = i*width.val+i :=
        fun member => diagonal (onDiagonal.mpr member)
      simp [bound,diagonal,outside,initial]

/-- The checked native diagonal buffer decodes to the identity matrix
used for one factor of the modeled source query. -/
theorem ntt_native_identity_exact (width : Std.Usize) (scalar : NativeFieldRepresentation.GoldWord)
    (rows : List Std.Usize) (zero : Slice NativeFieldRepresentation.GoldWord)
    (positive : 0 < width.val) (fits : width.val*width.val < 2^64)
    (initial : zero.val = List.replicate (width.val*width.val) 0)
    (inside : ∀ row ∈ rows, row.val < width.val)
    (complete : rows.map (fun i => i.val) = List.range width.val) :
    ∃ updated, writeNttDiagonal width scalar rows zero = ok updated ∧
      updated.val.length = width.val*width.val ∧
      NativeGoldNttRelationData.identity width.val scalar = some ⟨width.val,updated.val⟩ := by
  obtain ⟨updated,ran,length,atIndex⟩ :=
    ntt_matrix_contents_exact width scalar rows zero initial inside complete
  let data := List.ofFn (fun index : Fin (width.val*width.val) =>
    if index.val/width.val = index.val%width.val then scalar else 0)
  have stored : updated.val = data := by
    apply List.ext_getElem?
    intro i
    by_cases bounded : i < width.val*width.val
    · have cells : i < data.length := by simpa [data] using bounded
      have onDiagonal : (∃ j < width.val, i = j*width.val+j) ↔ i/width.val = i%width.val := by
        constructor
        · rintro ⟨j,jInside,rfl⟩
          rw [Nat.mul_comm j width.val,Nat.mul_add_div positive,Nat.div_eq_of_lt jInside,
            Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt jInside,Nat.add_zero]
        · intro equal
          refine ⟨i%width.val,Nat.mod_lt i positive,?_⟩
          have split := Nat.mod_add_div i width.val
          rw [equal] at split
          simpa only [Nat.add_comm,Nat.mul_comm] using split.symm
      rw [atIndex i bounded,List.getElem?_eq_getElem cells]
      simp [data,List.getElem_ofFn,onDiagonal]
    · have sourceOut : updated.val.length ≤ i := by omega
      have targetOut : data.length ≤ i := by simp [data]; omega
      rw [List.getElem?_eq_none sourceOut,List.getElem?_eq_none targetOut]
  have layout : data =
      (List.ofFn (fun i : Fin width.val =>
        List.ofFn (fun j : Fin width.val => if i = j then scalar else 0))).flatten := by
    unfold data
    rw [List.ofFn_mul]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    change (if (i.val*width.val+j.val)/width.val = (i.val*width.val+j.val)%width.val
      then scalar else 0) = (if i = j then scalar else 0)
    rw [Nat.mul_comm i.val width.val,Nat.mul_add_div positive,Nat.div_eq_of_lt j.isLt,
      Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt j.isLt,Nat.add_zero]
    simp only [Fin.ext_iff]
  refine ⟨updated,ran,length,?_⟩
  rw [NativeGoldNttRelationData.identity,← layout,← stored]
  exact (NativeGoldMatrix.checked_iff _ _ _).mpr ⟨by omega,fits,length,rfl⟩

/-- Construct the two source-query factors in Rust order, with a
zero-filled buffer for each diagonal. -/
def nttNativeRowPair (width : Std.Usize) (rows : List Std.Usize)
    (zero : Slice NativeFieldRepresentation.GoldWord) (point : NativeFieldRepresentation.GoldWord) :
    Result (Option NativeGoldCoefficientsQuery.Pair) := do
  let zeroFactor ← writeNttDiagonal width (NativeGoldArithmetic.sub 1 point) rows zero
  let oneFactor ← writeNttDiagonal width point rows zero
  ok ((NativeGoldMatrix.checked width.val zeroFactor.val).bind fun left =>
    (NativeGoldMatrix.checked width.val oneFactor.val).map fun right => ⟨left,right⟩)

theorem ntt_native_row_pair_exact (width : Std.Usize) (rows : List Std.Usize)
    (zero : Slice NativeFieldRepresentation.GoldWord) (point : NativeFieldRepresentation.GoldWord)
    (positive : 0 < width.val) (fits : width.val*width.val < 2^64)
    (initial : zero.val = List.replicate (width.val*width.val) 0)
    (inside : ∀ row ∈ rows, row.val < width.val)
    (complete : rows.map (fun i => i.val) = List.range width.val) :
    nttNativeRowPair width rows zero point = ok (NativeGoldNttRelationData.rowPair width.val point) := by
  obtain ⟨left,writeLeft,lengthLeft,leftModel⟩ := ntt_native_identity_exact width (NativeGoldArithmetic.sub 1 point)
    rows zero positive fits initial inside complete
  obtain ⟨right,writeRight,lengthRight,rightModel⟩ := ntt_native_identity_exact width point rows zero
    positive fits initial inside complete
  have checkedLeft := (NativeGoldMatrix.checked_iff width.val left.val ⟨width.val,left.val⟩).mpr
    ⟨Nat.ne_of_gt positive,fits,lengthLeft,rfl⟩
  have checkedRight := (NativeGoldMatrix.checked_iff width.val right.val ⟨width.val,right.val⟩).mpr
    ⟨Nat.ne_of_gt positive,fits,lengthRight,rfl⟩
  simp only [nttNativeRowPair,writeLeft,writeRight,bind_tc_ok,checkedLeft,checkedRight,
    NativeGoldNttRelationData.rowPair,leftModel,rightModel,Option.bind_some,Option.map_some]

/-- Append one native diagonal pair per sampled row coordinate, in
the order required by the source-query wire. -/
def nttNativeRowPairs (width : Std.Usize) (rows : List Std.Usize)
    (zero : Slice NativeFieldRepresentation.GoldWord) :
    List NativeFieldRepresentation.GoldWord → Result (Option (List NativeGoldCoefficientsQuery.Pair))
  | [] => ok (some [])
  | point::rest => do
      match ← nttNativeRowPair width rows zero point with
      | none => ok none
      | some pair =>
          let tail ← nttNativeRowPairs width rows zero rest
          ok (tail.map (List.cons pair))

theorem ntt_native_row_pairs_exact (width : Std.Usize) (rows : List Std.Usize)
    (zero : Slice NativeFieldRepresentation.GoldWord) (point : List NativeFieldRepresentation.GoldWord)
    (positive : 0 < width.val) (fits : width.val*width.val < 2^64)
    (initial : zero.val = List.replicate (width.val*width.val) 0)
    (inside : ∀ row ∈ rows, row.val < width.val)
    (complete : rows.map (fun i => i.val) = List.range width.val) :
    nttNativeRowPairs width rows zero point =
      ok (point.mapM (NativeGoldNttRelationData.rowPair width.val)) := by
  induction point with
  | nil => rfl
  | cons coordinate rest ih =>
      simp only [nttNativeRowPairs,ntt_native_row_pair_exact width rows zero coordinate
        positive fits initial inside complete,bind_tc_ok,List.mapM_cons]
      cases NativeGoldNttRelationData.rowPair width.val coordinate <;> simp [ih,pure]
      cases rest.mapM (NativeGoldNttRelationData.rowPair width.val) <;> rfl

/-- The native shape validation rejects malformed geometry before
performing the division and logarithms. -/
theorem ntt_wrong_shape_exact (numVars width shapeWidth polynomialSize numPolynomials : Std.Usize) :
    let valid := width.val = shapeWidth.val ∧ shapeWidth.val.isPowerOfTwo ∧
      polynomialSize.val.isPowerOfTwo ∧ shapeWidth.val ≤ polynomialSize.val ∧
      numPolynomials.val.isPowerOfTwo ∧
      numVars.val = NativeGoldNttRelationWire.log (polynomialSize.val/shapeWidth.val) +
        NativeGoldNttRelationWire.log numPolynomials.val
    statement.ntt_wrong_shape numVars width shapeWidth polynomialSize numPolynomials =
      ok (decide (¬ valid)) := by
  intro valid
  let geometry := width.val = shapeWidth.val ∧ shapeWidth.val.isPowerOfTwo ∧
    polynomialSize.val.isPowerOfTwo ∧ shapeWidth.val ≤ polynomialSize.val ∧ numPolynomials.val.isPowerOfTwo
  have wordEq : width = shapeWidth ↔ width.val = shapeWidth.val :=
    ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  have guard : statement.ntt_wrong_geometry width shapeWidth polynomialSize numPolynomials =
      ok (decide (¬ geometry)) := by
    rw [ntt_wrong_geometry_exact]
    apply congrArg ok
    apply Bool.eq_iff_iff.mpr
    simp [Bool.or_eq_true, geometry, ne_eq, wordEq, or_assoc]
  by_cases good : geometry
  · obtain ⟨count, computed, countValue⟩ := ntt_variable_count_exact polynomialSize shapeWidth numPolynomials
      (Nat.pos_of_isPowerOfTwo good.2.1) good.2.2.2.1 (Nat.pos_of_isPowerOfTwo good.2.2.2.2)
    have validAt : valid ↔ numVars.val = count.val := by
      rw [countValue]
      exact ⟨fun h => h.2.2.2.2.2, fun h => ⟨good.1,good.2.1,good.2.2.1,good.2.2.2.1,good.2.2.2.2,h⟩⟩
    simp [statement.ntt_wrong_shape,guard,good,computed,validAt]
    by_cases same : numVars.val = count.val
    · have eq : numVars = count := UScalar.eq_of_val_eq same
      simp [eq]
    · have ne : numVars ≠ count := UScalar.ne_of_val_ne same
      simp [same,ne]
  · have invalid : ¬ valid := fun h => good ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
    simp [statement.ntt_wrong_shape,guard,good,invalid]

private def nttNativeUsize (target : System.Platform.numBits = 64) (n : NativeUsizeMessage.Usize) :
    Std.Usize :=
  Usize.ofNatCore n.val (by simpa only [UScalarTy.Usize_numBits_eq,target] using n.isLt)

open NativeGoldNttRelationWire in
private def nttShapeFromCount (tables : NativeGoldBlockCode.Tables)
    (params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) (n : NativeUsizeMessage.Usize)
    (count : Option Nat) : Option Shape :=
  count.bind fun value =>
    if fits : value < 2 ^ 64 then
      if tables.generate (log n.val) then
        if tables.initTable (log n.val) then some ⟨n, params.width, ⟨value, fits⟩⟩ else none
      else none
    else none

open NativeGoldNttRelationWire in
private def calibratedNttConstruct (target : System.Platform.numBits = 64)
    (tables : NativeGoldBlockCode.Tables)
    (params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) (n : NativeUsizeMessage.Usize) :
    Option Shape :=
  let geometry := do
    let shifted ← statement.ntt_constructor_shift (nttNativeUsize target params.numVariables)
    statement.ntt_constructor_count (nttNativeUsize target params.width) (nttNativeUsize target n) shifted
  match geometry with
  | ok count => nttShapeFromCount tables params n (count.map (fun value => value.val))
  | _ => none

open NativeGoldNttRelationWire in
theorem calibrated_ntt_construct_exact (target : System.Platform.numBits = 64)
    (tables : NativeGoldBlockCode.Tables)
    (params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) (n : NativeUsizeMessage.Usize) :
    calibratedNttConstruct target tables params n = construct tables params n := by
  have stored (word : NativeUsizeMessage.Usize) : (nttNativeUsize target word).val = word.val :=
    Usize.ofNatCore_val_eq _
  have within (length : Nat) : length ≤ Usize.max ↔ length < 2 ^ 64 := by
    rw [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, target]
    omega
  obtain ⟨count, ran, computed⟩ := ntt_constructor_geometry_exact target
    (nttNativeUsize target params.numVariables) (nttNativeUsize target params.width) (nttNativeUsize target n)
  have ordered :
      (powerOfTwo params.width.val && powerOfTwo n.val && decide (params.width.val ≤ n.val)) =
        decide (params.width.val.isPowerOfTwo ∧ n.val.isPowerOfTwo ∧ params.width.val ≤ n.val) := by
    simp only [ntt_power_of_two_exact]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  unfold calibratedNttConstruct construct
  rw [ran]
  dsimp only
  rw [computed, ordered]
  simp only [stored, within, decide_eq_true_eq]
  by_cases geometry : params.width.val.isPowerOfTwo ∧ n.val.isPowerOfTwo ∧ params.width.val ≤ n.val
  · by_cases vars : params.numVariables.val < 64
    · simp only [geometry, vars, and_self, ite_true]
      split <;> rfl
    · simp [geometry, vars, nttShapeFromCount]
  · have rejected : ¬ (params.width.val.isPowerOfTwo ∧ n.val.isPowerOfTwo ∧
        params.width.val ≤ n.val ∧ params.numVariables.val < 64) :=
      fun h => geometry ⟨h.1, h.2.1, h.2.2.1⟩
    simp only [geometry, rejected, ite_false, nttShapeFromCount, Option.bind_none]

/-- A generated NTT table can be retained in the modeled cache before
using the verified constructor. The resulting shape and cached root
come from the checked count and the same generated table. -/
theorem calibrated_ntt_construct_after_cache_init (target : System.Platform.numBits = 64)
    (before : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable before)
    (params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) (n : NativeUsizeMessage.Usize)
    (count : Std.Usize) (table : ConcreteNTTGoldTable.Table)
    (geometry : (do
      let shifted ← statement.ntt_constructor_shift (nttNativeUsize target params.numVariables)
      statement.ntt_constructor_count (nttNativeUsize target params.width) (nttNativeUsize target n) shifted) =
        ok (some count))
    (generated : ConcreteNTTGoldTable.newTable (NativeGoldNttRelationWire.log n.val) = .created table) :
    ∃ after, ∃ cached : ConcreteNTTGoldCacheRCU.Reachable after,
      ∃ shape : NativeGoldNttRelationWire.Shape,
        calibratedNttConstruct target (NativeGoldBlockCodeBackend.observations after cached) params n = some shape ∧
        shape.polynomialSize = n ∧ shape.width = params.width ∧ shape.numPolynomials.val = count.val ∧
        (NativeGoldBlockCodeBackend.observations after cached).load (NativeGoldNttRelationWire.log n.val) =
          some (NativeGoldBlockCodeBackend.canonicalRoot _ table generated) ∧
        after.current.roots = before.current.roots ∧
        ∀ key old, ConcreteNTTCacheLookup.lookup before.current.tables key = some old →
          ConcreteNTTCacheLookup.lookup after.current.tables key = some old := by
  obtain ⟨after, cached, found, roots, preserved, _, _⟩ :=
    ConcreteNTTGoldCacheRCU.initialize_after_generation (NativeGoldNttRelationWire.log n.val)
      before reachable table generated
  have fits : count.val < 2 ^ 64 := by
    simpa only [Usize.bv_toNat, UScalarTy.Usize_numBits_eq, target] using count.bv.isLt
  have made := NativeGoldBlockCodeBackend.observed_generated after cached _ table generated
  have initialized := NativeGoldBlockCodeBackend.observed_initialized after cached _ table found
  have loaded := NativeGoldBlockCodeBackend.observed_loaded after cached _ table found generated
  refine ⟨after, cached, ⟨n, params.width, ⟨count.val, fits⟩⟩, ?_, rfl, rfl, rfl, loaded, roots, preserved⟩
  simp only [calibratedNttConstruct, geometry, Option.map_some, nttShapeFromCount, Option.bind_some,
    dite_eq_left fits, made, initialized, ite_true]

private def nttMatrixRows (target : System.Platform.numBits = 64) (width : NativeUsizeMessage.Usize) :
    List Std.Usize :=
  List.ofFn (fun i : Fin width.val => nttNativeUsize target ⟨i.val,i.isLt.trans width.isLt⟩)

private def nttZeroMatrix (size : Std.Usize) : Slice NativeFieldRepresentation.GoldWord :=
  ⟨List.replicate size.val 0,by
    rw [List.length_replicate]
    have fits := size.hmax
    have maximum : Usize.max+1 = 2^UScalarTy.Usize.numBits := by scalar_tac
    omega⟩

open NativeGoldNttRelationWire in
/-- Build each source query by copying the compression prefix and appending
the ordered diagonal pairs produced by the native writes. -/
def calibratedNttSourceQuery (target : System.Platform.numBits = 64) (shape : Shape)
    (compression : List NativeGoldCoefficientsQuery.Pair) (point : List NativeFieldRepresentation.GoldWord) :
    Option NativeGoldPcsWire.Query :=
  let width := nttNativeUsize target shape.width
  if 0 < shape.width.val ∧ shape.width.val*shape.width.val < 2^64 then
    match statement.ntt_matrix_size width with
    | ok size =>
        match nttNativeRowPairs width (nttMatrixRows target shape.width) (nttZeroMatrix size) point with
        | ok tail => tail.bind (fun tail => NativeGoldPcsWire.fromPairs (compression++tail))
        | _ => none
    | _ => none
  else NativeGoldNttRelationData.sourceQuery shape compression point

open NativeGoldNttRelationWire in
theorem calibrated_ntt_source_query_exact (target : System.Platform.numBits = 64) (shape : Shape)
    (compression : List NativeGoldCoefficientsQuery.Pair) (point : List NativeFieldRepresentation.GoldWord) :
    calibratedNttSourceQuery target shape compression point =
      NativeGoldNttRelationData.sourceQuery shape compression point := by
  by_cases valid : 0 < shape.width.val ∧ shape.width.val*shape.width.val < 2^64
  · let width := nttNativeUsize target shape.width
    have widthValue : width.val = shape.width.val := Usize.ofNatCore_val_eq _
    have maximum : Usize.max+1 = 2^64 := by rw [Usize.max_succ_eq_pow,target]
    obtain ⟨size,mul,value⟩ := WP.spec_imp_exists (Usize.mul_spec (x := width) (y := width) (by
      rw [widthValue]
      have := valid.2
      omega))
    have rowsValue : (nttMatrixRows target shape.width).map (fun i => i.val) = List.range width.val := by
      rw [widthValue,nttMatrixRows,List.map_ofFn]
      apply List.ext_getElem (by simp)
      intro i _ _
      simp only [List.getElem_ofFn,List.getElem_range]
      exact Usize.ofNatCore_val_eq _
    have inside : ∀ i ∈ nttMatrixRows target shape.width, i.val < width.val := by
      intro i member
      apply List.mem_range.mp
      rw [← rowsValue]
      exact List.mem_map.mpr ⟨i,member,rfl⟩
    have exactRows := ntt_native_row_pairs_exact width (nttMatrixRows target shape.width)
      (nttZeroMatrix size) point
      (by simpa only [widthValue] using valid.1) (by simpa only [widthValue] using valid.2)
      (by change List.replicate size.val 0 = _; rw [value]) inside rowsValue
    have allocated : statement.ntt_matrix_size (nttNativeUsize target shape.width) = ok size := mul
    simp only [width] at exactRows widthValue
    simp only [calibratedNttSourceQuery,ite_eq_left valid,allocated,exactRows,widthValue,
      NativeGoldNttRelationData.sourceQuery]
  · simp only [calibratedNttSourceQuery,ite_eq_right valid]

open NativeGoldNttRelationWire in
def calibratedNttCompressionCount (target : System.Platform.numBits = 64) (shape : Shape) : Nat :=
  if 0 < shape.width.val ∧ shape.width.val ≤ shape.polynomialSize.val then
    match statement.ntt_coefficient_count (nttNativeUsize target shape.polynomialSize)
        (nttNativeUsize target shape.width) with
    | ok count => count.val
    | _ => coefficientVariables shape
  else coefficientVariables shape

open NativeGoldNttRelationWire in
theorem calibrated_ntt_compression_count_exact (target : System.Platform.numBits = 64) (shape : Shape) :
    calibratedNttCompressionCount target shape = coefficientVariables shape := by
  by_cases valid : 0 < shape.width.val ∧ shape.width.val ≤ shape.polynomialSize.val
  · have stored (n : NativeUsizeMessage.Usize) : (nttNativeUsize target n).val = n.val :=
      Usize.ofNatCore_val_eq _
    obtain ⟨count,read,value⟩ := ntt_coefficient_count_exact (nttNativeUsize target shape.polynomialSize)
      (nttNativeUsize target shape.width) (by rw [stored]; exact valid.1) (by rw [stored,stored]; exact valid.2)
    simp only [calibratedNttCompressionCount,ite_eq_left valid,read,value,stored,coefficientVariables]
  · simp only [calibratedNttCompressionCount,ite_eq_right valid]

open NativeGoldNttRelationWire in
theorem ntt_shape_guard_matches_model (target : System.Platform.numBits = 64)
    (shape : Shape) (params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) :
    statement.ntt_wrong_shape (nttNativeUsize target params.numVariables)
        (nttNativeUsize target params.width) (nttNativeUsize target shape.width)
        (nttNativeUsize target shape.polynomialSize) (nttNativeUsize target shape.numPolynomials) =
      ok (!validate shape params) := by
  rw [ntt_wrong_shape_exact]
  have stored (n : NativeUsizeMessage.Usize) : (nttNativeUsize target n).val = n.val :=
    Usize.ofNatCore_val_eq _
  simp only [stored,ntt_validation_exact,coefficientVariables,rowVariables]
  apply congrArg ok
  apply Bool.eq_iff_iff.mpr
  have widthEq : params.width = shape.width ↔ params.width.val = shape.width.val :=
    ⟨congrArg Fin.val,Fin.ext⟩
  by_cases countAgrees : params.numVariables.val =
      log (shape.polynomialSize.val / shape.width.val) + log shape.numPolynomials.val <;>
    simp [widthEq,or_assoc,countAgrees]

open NativeGoldNttRelationWire in
/-- Validate the coefficient oracle before the evaluation oracle, and
return at the first rejected shape before binding makes observations. -/
def calibratedNttShapeChecks (target : System.Platform.numBits = 64) (shape : Shape)
    (co ev : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored) : Result Bool := do
  let check (params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) :=
    statement.ntt_wrong_shape (nttNativeUsize target params.numVariables)
      (nttNativeUsize target params.width) (nttNativeUsize target shape.width)
      (nttNativeUsize target shape.polynomialSize) (nttNativeUsize target shape.numPolynomials)
  if ← check co.parameters then ok false else
    let bad ← check ev.parameters
    ok (!bad)

open NativeGoldNttRelationWire in
theorem calibrated_ntt_shape_checks_exact (target : System.Platform.numBits = 64) (shape : Shape)
    (co ev : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored) :
    calibratedNttShapeChecks target shape co ev =
      ok (validate shape co.parameters && validate shape ev.parameters) := by
  simp only [calibratedNttShapeChecks,ntt_shape_guard_matches_model,bind_tc_ok]
  cases validate shape co.parameters <;> simp

open NativeGoldNttRelationWire in
/-- Use the native guards and the native table index before reading either
PCS context. The first context is bound before the second. -/
noncomputable def calibratedNttBinding (target : System.Platform.numBits = 64)
    (tables : NativeGoldBlockCode.Tables) (parent : NativeTranscript.Transcript) (shape : Shape)
    (co ev : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored) :
    OracleProgram.Program (Option Bound) :=
  match calibratedNttShapeChecks target shape co ev with
  | ok true =>
      match statement.ntt_ilog2_nonzero (nttNativeUsize target shape.polynomialSize) with
      | ok index =>
          match tables.load index.val with
          | none => .pure none
          | some root =>
              OracleProgram.bind (NativeBrakedownContext.context NativeGoldBlockCode.description.row co.parameters)
                (fun first => match first with
                  | none => .pure none
                  | some first =>
                      OracleProgram.bind (NativeBrakedownContext.context NativeGoldBlockCode.description.row ev.parameters)
                        (fun second => match second with
                          | none => .pure none
                          | some second => .pure (some ⟨root,(first,second),append parent shape root
                              (first,second) co ev⟩)))
      | _ => .pure none
  | _ => .pure none

open NativeGoldNttRelationWire in
theorem calibrated_ntt_binding_exact (target : System.Platform.numBits = 64)
    (tables : NativeGoldBlockCode.Tables) (parent : NativeTranscript.Transcript) (shape : Shape)
    (co ev : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored) :
    calibratedNttBinding target tables parent shape co ev = binding tables parent shape co ev := by
  rw [calibratedNttBinding,calibrated_ntt_shape_checks_exact]
  unfold binding
  cases allowed : validate shape co.parameters && validate shape ev.parameters with
  | false => rfl
  | true =>
      have first : validate shape co.parameters = true := by
        simp only [Bool.and_eq_true] at allowed
        exact allowed.1
      have sizeOk : shape.polynomialSize.val.isPowerOfTwo := by
        rw [ntt_validation_exact] at first
        simp only [Bool.and_eq_true,decide_eq_true_eq] at first
        exact first.1.1.1.2
      have stored : (nttNativeUsize target shape.polynomialSize).val = shape.polynomialSize.val :=
        Usize.ofNatCore_val_eq _
      obtain ⟨index,read,indexValue⟩ := ntt_ilog2_nonzero_exact
        (nttNativeUsize target shape.polynomialSize) (by rw [stored]; exact Nat.pos_of_isPowerOfTwo sizeOk)
      rw [stored] at indexValue
      simp only [read,indexValue,ite_true]
      rfl

/-- The native row draw uses the checked product of packing width and
the number of row variables. -/
theorem ntt_row_challenge_count_exact (width rows : Std.Usize) :
    ∃ count, statement.ntt_row_challenge_count width rows = ok count ∧
      (match count with
      | some n => n.val = width.val*rows.val ∧ n.val ≤ Usize.max
      | none => Usize.max < width.val*rows.val) := by
  have computed := Usize.checked_mul_bv_spec width rows
  refine ⟨_,rfl,?_⟩
  cases result : Usize.checked_mul width rows with
  | none => simpa only [result] using computed
  | some n =>
      rw [result] at computed
      exact ⟨computed.2.1,by rw [computed.2.1]; exact computed.1⟩

/-- A complete native row advances the slice by its full width. The
iterator emits nothing when the remaining slice is too short. -/
theorem ntt_row_chunk_exact {T : Type} (values : Slice T) (width : Std.Usize) :
    (do
      let result ← statement.ntt_row_chunk values width
      ok (result.map fun (row,tail) => (row.val,tail.val))) =
      ok (if width.val ≤ values.val.length then
        some (values.val.take width.val,values.val.drop width.val) else none) := by
  by_cases fits : width.val ≤ values.val.length
  · obtain ⟨⟨row,tail⟩,split,_,_,first,last⟩ :=
      WP.spec_imp_exists (core.slice.Slice.split_at.spec values width fits)
    simp [statement.ntt_row_chunk,fits,split,first,last]
  · simp [statement.ntt_row_chunk,fits]

/-- Follow the native row iterator for the known number of complete
rows, retaining each emitted prefix in the order sampled. -/
def readNttRows {T : Type} (width : Std.Usize) : Nat → Slice T → Result (Option (List (List T)))
  | 0, _ => ok (some [])
  | count+1, remaining => do
      match ← statement.ntt_row_chunk remaining width with
      | none => ok none
      | some (row,tail) =>
          let later ← readNttRows width count tail
          ok (later.map (List.cons row.val))

theorem ntt_full_rows_exact {T : Type} (width : Std.Usize) (count : Nat) (values : Slice T)
    (length : values.val.length = count*width.val) :
    readNttRows width count values =
      ok (some ((List.range count).map fun i => (values.val.drop (i*width.val)).take width.val)) := by
  induction count generalizing values with
  | zero => rfl
  | succ count ih =>
      have fits : width.val ≤ values.val.length := by rw [length,Nat.succ_mul]; omega
      have read := ntt_row_chunk_exact values width
      rw [ite_eq_left fits] at read
      cases computed : statement.ntt_row_chunk values width with
      | fail _ | div => simp [computed] at read
      | ok result =>
          cases result with
          | none => simp [computed] at read
          | some pair =>
              obtain ⟨row,tail⟩ := pair
              have parts : (row.val,tail.val) =
                  (values.val.take width.val,values.val.drop width.val) := by
                simpa [computed] using read
              have tailLength : tail.val.length = count*width.val := by
                rw [(Prod.mk.inj parts).2,List.length_drop,length,Nat.succ_mul]
                omega
              simp only [readNttRows,computed,bind_tc_ok,ih tail tailLength,Option.map_some,
                List.range_succ_eq_map,List.map_cons,List.map_map,
                Nat.zero_mul,List.drop_zero,(Prod.mk.inj parts).1]
              apply congrArg (fun rest => ok (some (values.val.take width.val :: rest)))
              apply List.map_congr_left
              intro i _
              simp only [Function.comp_def,(Prod.mk.inj parts).2,List.drop_drop,Nat.succ_mul,Nat.add_comm]

open NativeGoldNttRelationWire in
private def nttRowVariablesWord (shape : Shape) : NativeUsizeMessage.Usize :=
  ⟨rowVariables shape,by
    have size : shape.numPolynomials.val.size ≤ 64 := Nat.size_le.mpr shape.numPolynomials.isLt
    unfold rowVariables log
    omega⟩

open NativeGoldNttRelationWire NativeGoldNttRelationSampling in
/-- Build the atomic row request using the native checked count. -/
def calibratedNttRowRequest (target : System.Platform.numBits = 64) (shape : Shape) (bound : Bound) :
    Option Request :=
  match statement.ntt_row_challenge_count (nttNativeUsize target shape.width)
      (nttNativeUsize target (nttRowVariablesWord shape)) with
  | ok (some count) => some ⟨bound.parent,NativeTranscript.utf8 "packed NTT atomic row points v2",
      ⟨count.val,by simpa only [UScalarTy.Usize_numBits_eq,target] using count.hmax⟩⟩
  | _ => none

open NativeGoldNttRelationWire NativeGoldNttRelationSampling in
theorem calibrated_ntt_row_request_exact (target : System.Platform.numBits = 64) (shape : Shape) (bound : Bound) :
    calibratedNttRowRequest target shape bound = rowRequest shape bound := by
  obtain ⟨count,read,spec⟩ := ntt_row_challenge_count_exact (nttNativeUsize target shape.width)
    (nttNativeUsize target (nttRowVariablesWord shape))
  have stored (n : NativeUsizeMessage.Usize) : (nttNativeUsize target n).val = n.val :=
    Usize.ofNatCore_val_eq _
  have extent : Usize.max+1 = 2^64 := by rw [Usize.max_succ_eq_pow,target]
  rw [calibratedNttRowRequest,read]
  unfold rowRequest
  cases count with
  | none =>
      change Usize.max < _ at spec
      simp only [stored,nttRowVariablesWord] at spec
      rw [dite_eq_right (by omega)]
  | some n =>
      have fits : n.val < 2^64 := by simpa only [UScalarTy.Usize_numBits_eq,target] using n.hmax
      have value := spec.1
      simp only [stored,nttRowVariablesWord] at value
      rw [dite_eq_left (by omega)]
      exact congrArg some (congrArg (fun c => (⟨bound.parent,NativeTranscript.utf8 "packed NTT atomic row points v2",c⟩ : Request))
        (Fin.ext value))

open NativeGoldNttRelationWire in
/-- Interpret the atomic sampler's output with Rust's full-row iterator,
including the dedicated zero-variable branch. -/
def calibratedNttRowPoints (target : System.Platform.numBits = 64) (shape : Shape)
    (values : List NativeFieldRepresentation.GoldWord) : Option (List (List NativeFieldRepresentation.GoldWord)) :=
  if values.length = shape.width.val*rowVariables shape then
    if rowVariables shape = 0 then some (List.replicate shape.width.val []) else
      if fits : values.length ≤ Usize.max then
        match readNttRows (nttNativeUsize target (nttRowVariablesWord shape)) shape.width.val ⟨values,fits⟩ with
        | ok rows => rows
        | _ => none
      else NativeGoldNttRelationData.rowPoints shape values
  else none

open NativeGoldNttRelationWire in
theorem calibrated_ntt_row_points_exact (target : System.Platform.numBits = 64) (shape : Shape)
    (values : List NativeFieldRepresentation.GoldWord) :
    calibratedNttRowPoints target shape values = NativeGoldNttRelationData.rowPoints shape values := by
  by_cases length : values.length = shape.width.val*rowVariables shape
  · by_cases zero : rowVariables shape = 0
    · simp [calibratedNttRowPoints,NativeGoldNttRelationData.rowPoints,length,zero]
    · by_cases fits : values.length ≤ Usize.max
      · have val : (nttNativeUsize target (nttRowVariablesWord shape)).val = rowVariables shape :=
          Usize.ofNatCore_val_eq _
        have rows := ntt_full_rows_exact (nttNativeUsize target (nttRowVariablesWord shape))
          shape.width.val ⟨values,fits⟩ (by rw [val]; exact length)
        simp only [calibratedNttRowPoints,ite_eq_left length,ite_eq_right zero,dite_eq_left fits,rows,val,
          NativeGoldNttRelationData.rowPoints]
      · simp only [calibratedNttRowPoints,ite_eq_left length,ite_eq_right zero,dite_eq_right fits]
  · simp [calibratedNttRowPoints,NativeGoldNttRelationData.rowPoints,length]

open NativeGoldNttRelationWire in
/-- Use the native dimension guards before loading the transform table. -/
def calibratedNttFoldedDimensions (target : System.Platform.numBits = 64) (shape : Shape)
    (proof : Proof) : Result Bool := do
  let width := nttNativeUsize target shape.width
  let coefficients := nttNativeUsize target ⟨proof.coefficients.val.length,proof.coefficients.property⟩
  let evaluations := nttNativeUsize target ⟨proof.evaluations.val.length,proof.evaluations.property⟩
  if ← statement.ntt_wrong_folded_count coefficients evaluations width then ok false else
    let size := nttNativeUsize target shape.polynomialSize
    let mismatch ← (proof.coefficients.val ++ proof.evaluations.val).anyM (fun row =>
      statement.ntt_wrong_folded_row (nttNativeUsize target ⟨row.val.length,row.property⟩) size)
    ok (!mismatch)

open NativeGoldNttRelationWire in
private theorem calibrated_ntt_folded_dimensions_exact (target : System.Platform.numBits = 64) (shape : Shape)
    (proof : Proof) :
    calibratedNttFoldedDimensions target shape proof = ok (NativeGoldNttRelationData.dimensions shape proof) := by
  have stored (n : NativeUsizeMessage.Usize) : (nttNativeUsize target n).val = n.val :=
    Usize.ofNatCore_val_eq _
  have eqWord (a b : NativeUsizeMessage.Usize) :
      nttNativeUsize target a = nttNativeUsize target b ↔ a.val = b.val := by
    constructor
    · intro h
      simpa only [stored] using congrArg UScalar.val h
    · intro h
      apply UScalar.eq_of_val_eq
      simpa only [stored] using h
  have checks (rows : List NativeLookupRequestWire.Row) :
      rows.anyM (fun row => statement.ntt_wrong_folded_row
        (nttNativeUsize target ⟨row.val.length,row.property⟩) (nttNativeUsize target shape.polynomialSize)) =
        ok (!(rows.all fun row => decide (row.val.length = shape.polynomialSize.val))) := by
    induction rows with
    | nil => rfl
    | cons row rest ih =>
        let actual := nttNativeUsize target ⟨row.val.length,row.property⟩
        let expected := nttNativeUsize target shape.polynomialSize
        have head : statement.ntt_wrong_folded_row
            (nttNativeUsize target ⟨row.val.length,row.property⟩)
            (nttNativeUsize target shape.polynomialSize) =
              ok (decide (row.val.length ≠ shape.polynomialSize.val)) := by
          change statement.ntt_wrong_folded_row actual expected = _
          have equal : actual = expected ↔ row.val.length = shape.polynomialSize.val := eqWord _ _
          by_cases same : actual = expected
          · have lengthEq := equal.mp same
            simp [statement.ntt_wrong_folded_row,same,lengthEq]
          · have lengthNe := mt equal.mpr same
            simp [statement.ntt_wrong_folded_row,same,lengthNe]
        simp only [List.anyM_cons,List.all_cons,head,bind_tc_ok]
        by_cases good : row.val.length = shape.polynomialSize.val <;> simp [good,ih,pure]
  by_cases co : proof.coefficients.val.length = shape.width.val <;>
    by_cases ev : proof.evaluations.val.length = shape.width.val <;>
    simp [calibratedNttFoldedDimensions,NativeGoldNttRelationData.dimensions,statement.ntt_wrong_folded_count,
      eqWord,co,ev,checks,bind_tc_ok]

open NativeGoldNttRelationWire in
def calibratedNttFoldedCheck (target : System.Platform.numBits = 64) (tables : NativeGoldBlockCode.Tables)
    (shape : Shape) (proof : Proof) : Bool :=
  match calibratedNttFoldedDimensions target shape proof with
  | ok true =>
      match tables.load (log shape.polynomialSize.val) with
      | none => false
      | some root => NativeGoldNttRelationData.checkRows (log shape.polynomialSize.val) root
          proof.coefficients.val proof.evaluations.val
  | _ => false

open NativeGoldNttRelationWire in
theorem calibrated_ntt_folded_check_exact (target : System.Platform.numBits = 64)
    (tables : NativeGoldBlockCode.Tables) (shape : Shape) (proof : Proof) :
    calibratedNttFoldedCheck target tables shape proof = NativeGoldNttRelationData.check tables shape proof := by
  rw [calibratedNttFoldedCheck,calibrated_ntt_folded_dimensions_exact]
  unfold NativeGoldNttRelationData.check
  cases NativeGoldNttRelationData.dimensions shape proof <;> rfl

private theorem ntt_collect_rows_loop_unfold {T U E F : Type}
    (call : core.ops.function.FnMut F T (core.result.Result U E)) (rows : Slice T) (state : F)
    (collected : alloc.vec.Vec U) (index : Std.Usize) :
    statement.ntt_collect_rows_loop call rows state collected index =
      match statement.ntt_collect_rows_loop.body call rows state collected index with
      | ok (.cont (updated, appended, next)) => statement.ntt_collect_rows_loop call rows updated appended next
      | ok (.done result) => ok result
      | fail error => fail error
      | div => div := by
  unfold statement.ntt_collect_rows_loop
  rw [loop]
  dsimp only
  cases statement.ntt_collect_rows_loop.body call rows state collected index with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- A successful ordered model traversal gives the exact elements in the
Rust collector's result, including when its callback carries state. -/
theorem ntt_collect_rows_exact {T U E F M : Type}
    (call : core.ops.function.FnMut F T (core.result.Result U E))
    (rows : Slice T) (state : F) (value : U → M) (expected : List M)
    (related : List.Forall₂ (fun row model => ∀ current, ∃ actual updated,
      call.call_mut current row = ok (.Ok actual, updated) ∧ value actual = model) rows.val expected) :
    ∃ returned, statement.ntt_collect_rows call rows state = ok (.Ok returned) ∧
      returned.val.map value = expected := by
  have traverse : ∀ source destination, (List.Forall₂ (fun row model => ∀ current, ∃ actual updated,
        call.call_mut current row = ok (.Ok actual, updated) ∧ value actual = model) source destination) →
      ∀ (index : Std.Usize) (current : F) (collected : alloc.vec.Vec U),
        rows.val.drop index.val = source → collected.val.length = index.val →
        ∃ returned, statement.ntt_collect_rows_loop call rows current collected index = ok (.Ok returned) ∧
          returned.val.map value = collected.val.map value ++ destination := by
    intro source destination correspondence
    induction correspondence with
    | nil =>
      intro index current collected empty _
      have guard : ¬ index < Slice.len rows := by
        change ¬ index.val < (Slice.len rows).val
        rw [Slice.len_val]
        exact Nat.not_lt.mpr (List.drop_eq_nil_iff.mp empty)
      refine ⟨collected, ?_, by simp⟩
      rw [ntt_collect_rows_loop_unfold]
      simp [statement.ntt_collect_rows_loop.body, guard]
    | @cons row model tail remaining head tailAt ih =>
      intro index current collected suffix size
      have remainingSize := congrArg List.length suffix
      simp only [List.length_drop, List.length_cons] at remainingSize
      have inside : index.val < rows.val.length := by omega
      have guard : index < Slice.len rows := by
        change index.val < (Slice.len rows).val
        rwa [Slice.len_val]
      obtain ⟨actualRow, read, readAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec rows index inside)
      rw [List.drop_eq_getElem_cons inside] at suffix
      obtain ⟨rowAt, suffixAt⟩ := List.cons.inj suffix
      have selected : actualRow = row := readAt.trans rowAt
      obtain ⟨actual, updated, called, meaning⟩ := head current
      have cap := rows.length_ineq
      have room : collected.val.length < Usize.max := by omega
      obtain ⟨appended, pushed, appendedAt⟩ := WP.spec_imp_exists
        (alloc.vec.Vec.push_spec collected actual room)
      obtain ⟨next, advanced, nextAt⟩ :=
        WP.spec_imp_exists (Usize.add_spec (x := index) (y := 1#usize) (by change index.val + 1 ≤ Usize.max; omega))
      change next.val = index.val + 1 at nextAt
      obtain ⟨out, executed, outAt⟩ := ih next updated appended
        (by simpa only [nextAt] using suffixAt) (by simp [appendedAt, size, nextAt])
      refine ⟨out, ?_, ?_⟩
      · rw [ntt_collect_rows_loop_unfold]
        simp [statement.ntt_collect_rows_loop.body, guard, read, selected, called, pushed, advanced,
          core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, executed]
      · simpa only [appendedAt, List.map_append, List.map_cons, List.map_nil, meaning, List.append_assoc,
          List.singleton_append] using outAt
  obtain ⟨returned, ran, outAt⟩ := traverse rows.val expected related 0#usize state
    (alloc.vec.Vec.with_capacity U (Slice.len rows)) (by simp) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  exact ⟨returned, ran, by simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using outAt⟩

/-- A model traversal can be checked row by row against the Rust callback. -/
theorem ntt_collect_rows_model_exact {T U E F A M : Type}
    (call : core.ops.function.FnMut F T (core.result.Result U E))
    (rows : Slice T) (state : F) (input : T → A) (value : U → M) (model : A → Option M)
    (expected : List M)
    (related : List.Forall₂ (fun row item => model row = some item) (rows.val.map input) expected)
    (checked : ∀ row expected, model (input row) = some expected → ∀ current,
      ∃ actual updated, call.call_mut current row = ok (.Ok actual, updated) ∧ value actual = expected) :
    ∃ returned, statement.ntt_collect_rows call rows state = ok (.Ok returned) ∧
      returned.val.map value = expected := by
  apply ntt_collect_rows_exact call rows state value expected
  have lift : ∀ (source : List T) (destination : List M),
      List.Forall₂ (fun row item => model row = some item) (source.map input) destination →
      List.Forall₂ (fun row item => ∀ current, ∃ actual updated,
        call.call_mut current row = ok (.Ok actual, updated) ∧ value actual = item) source destination := by
    intro source
    induction source with
    | nil => intro destination related; cases related; exact .nil
    | cons row rest ih =>
      intro destination related
      cases related with
      | cons head tail => exact .cons (checked row _ head) (ih _ tail)
  exact lift rows.val expected related

open NativeGoldNttRelationWire NativeGoldNttRelationData in
/-- Prepare the batch queries before the coefficient and evaluation
responses, with each query built by the extracted source-query writes. -/
def calibratedNttPrepare (target : System.Platform.numBits = 64) (shape : Shape) (proof : Proof)
    (points : List (List NativeFieldRepresentation.GoldWord))
    (compression : List NativeGoldCoefficientsQuery.Pair) : Option Obligations :=
  (points.mapM (calibratedNttSourceQuery target shape compression)).bind (fun queries =>
    (vector queries).bind (fun queries =>
      (proof.coefficients.val.mapM (compressedValue shape compression)).bind (fun coefficients =>
        (vector coefficients).bind (fun coefficients =>
          (proof.evaluations.val.mapM (compressedValue shape compression)).bind (fun evaluations =>
            (vector evaluations).map (fun evaluations => ⟨queries,coefficients,evaluations⟩))))))

open NativeGoldNttRelationWire NativeGoldNttRelationData in
theorem calibrated_ntt_prepare_exact (target : System.Platform.numBits = 64) (shape : Shape) (proof : Proof)
    (points : List (List NativeFieldRepresentation.GoldWord))
    (compression : List NativeGoldCoefficientsQuery.Pair) :
    calibratedNttPrepare target shape proof points compression = prepare shape proof points compression := by
  have queries : calibratedNttSourceQuery target shape compression = sourceQuery shape compression :=
    funext (calibrated_ntt_source_query_exact target shape compression)
  rw [calibratedNttPrepare,queries]
  rfl

open NativeGoldNttRelationWire NativeGoldNttRelationSampling in
def calibratedNttAfterCompression (target : System.Platform.numBits = 64)
    (shape : Shape) (proof : Proof) (bound : Bound) (draw : Draw)
    (points : List (List NativeFieldRepresentation.GoldWord)) : NativeGoldNttRelationSampling.Result → Outcome
  | .done progress =>
      match calibratedNttPrepare target shape proof points progress.pairs with
      | none => .obligationsUnavailable bound draw points progress
      | some obligations => .prepared ⟨bound,draw,points,progress,obligations⟩
  | result => .compressionStopped bound draw points result

open NativeGoldNttRelationWire NativeGoldNttRelationSampling in
theorem calibrated_ntt_after_compression_exact (target : System.Platform.numBits = 64)
    (shape : Shape) (proof : Proof) (bound : Bound) (draw : Draw)
    (points : List (List NativeFieldRepresentation.GoldWord)) :
    calibratedNttAfterCompression target shape proof bound draw points =
      afterCompression shape proof bound draw points := by
  funext result
  cases result with
  | done progress =>
      simp only [calibratedNttAfterCompression,afterCompression,calibrated_ntt_prepare_exact]
      rfl
  | suspended _ _ _ _ => rfl
  | invalid _ _ => rfl

open NativeGoldNttRelationWire NativeGoldNttRelationSampling in
noncomputable def calibratedNttAfterRows (target : System.Platform.numBits = 64)
    (tables : NativeGoldBlockCode.Tables) (shape : Shape) (proof : Proof) (fuel : Nat)
    (bound : Bound) (request : Request) : NativeFieldVector.Status → OracleProgram.Program Outcome
  | .suspended state => .pure (.rowSuspended bound request state)
  | .finished state parent =>
      let draw : Draw := ⟨request,state,parent⟩
      match calibratedNttRowPoints target shape draw.values with
      | none => .pure (.rowsUnavailable bound draw)
      | some points =>
          let parent := folded parent proof
          if calibratedNttFoldedCheck target tables shape proof then
            OracleProgram.bind (compress shape fuel (calibratedNttCompressionCount target shape) ⟨parent,[]⟩)
              (fun result => .pure (calibratedNttAfterCompression target shape proof bound draw points result))
          else .pure (.foldedRejected bound draw points)

open NativeGoldNttRelationWire NativeGoldNttRelationSampling in
theorem calibrated_ntt_after_rows_exact (target : System.Platform.numBits = 64)
    (tables : NativeGoldBlockCode.Tables) (shape : Shape) (proof : Proof) (fuel : Nat)
    (bound : Bound) (request : Request) :
    calibratedNttAfterRows target tables shape proof fuel bound request =
      afterRows tables shape proof fuel bound request := by
  funext status
  cases status with
  | suspended _ => rfl
  | finished _ _ =>
      simp only [calibratedNttAfterRows,afterRows,calibrated_ntt_row_points_exact,calibrated_ntt_folded_check_exact,
        calibrated_ntt_compression_count_exact,calibrated_ntt_after_compression_exact]
      rfl

open NativeGoldNttRelationWire NativeGoldNttRelationSampling in
/-- Start the NTT sampling program only after the checked native binding. -/
noncomputable def calibratedNttSampling (target : System.Platform.numBits = 64)
    (tables : NativeGoldBlockCode.Tables) (parent : NativeTranscript.Transcript) (shape : Shape)
    (co ev : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)
    (proof : Proof) (fuel : Nat) : OracleProgram.Program Outcome :=
  OracleProgram.bind (calibratedNttBinding target tables parent shape co ev) (fun bound => match bound with
    | none => .pure .bindingRejected
    | some bound => match calibratedNttRowRequest target shape bound with
        | none => .pure (.countUnavailable bound)
        | some request => OracleProgram.bind (sample fuel request)
            (calibratedNttAfterRows target tables shape proof fuel bound request))

open NativeGoldNttRelationWire NativeGoldNttRelationSampling in
theorem calibrated_ntt_sampling_exact (target : System.Platform.numBits = 64)
    (tables : NativeGoldBlockCode.Tables) (parent : NativeTranscript.Transcript) (shape : Shape)
    (co ev : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored) (proof : Proof) (fuel : Nat) :
    calibratedNttSampling target tables parent shape co ev proof fuel =
      NativeGoldNttRelationSampling.program tables parent shape co ev proof fuel := by
  simp only [calibratedNttSampling,calibrated_ntt_binding_exact,calibrated_ntt_row_request_exact,
    NativeGoldNttRelationSampling.program,calibrated_ntt_after_rows_exact]
  rfl

open NativeGoldNttRelationProgram in
/-- Run each NTT child with the native binding before the two batch openings. -/
noncomputable def calibratedNttChild {M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) :
    OracleProgram.Program (Outcome M) :=
  OracleProgram.bind (calibratedNttSampling target ctx.tables ctx.parent ctx.shape
    ctx.coefficients ctx.evaluations ctx.proof ctx.fieldFuel) (fun sampled => match sampled with
    | .prepared work => OracleProgram.bind (openings ctx work choose memory)
        (fun result => .pure (.verification work result))
    | prior => .pure (.sampling prior))

open NativeGoldNttRelationProgram in
theorem calibrated_ntt_child_exact {M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) :
    calibratedNttChild target ctx choose memory = program ctx choose memory := by
  rw [calibratedNttChild,calibrated_ntt_sampling_exact]
  rfl

open NativeGoldPbsNttLoop in
noncomputable def calibratedNttLoop {M : Type} (target : System.Platform.numBits = 64)
    (tables : NativeGoldBlockCode.Tables) (shape : NativeGoldNttRelationWire.Shape)
    (fieldFuel : Nat) (choose : NativeGoldBatchPcsProgram.Scheduler M) (workerFuel : Nat) :
    Nat → List Item → Progress M → OracleProgram.Program (NativeGoldPbsNttLoop.Result M)
  | _,[],before => .pure (.done before)
  | index,item::rest,before =>
      let call : Call := ⟨index,item.1.1,item.1.2,item.2⟩
      OracleProgram.bind (calibratedNttChild target (call.context tables shape fieldFuel workerFuel before.parent)
        choose before.memory) (fun outcome => match advance before call outcome with
        | none => .pure (.stopped before call outcome)
        | some after => calibratedNttLoop target tables shape fieldFuel choose workerFuel (index+1) rest after)

open NativeGoldPbsNttLoop in
theorem calibrated_ntt_loop_exact {M : Type} (target : System.Platform.numBits = 64)
    (tables : NativeGoldBlockCode.Tables) (shape : NativeGoldNttRelationWire.Shape)
    (fieldFuel : Nat) (choose : NativeGoldBatchPcsProgram.Scheduler M) (workerFuel index : Nat)
    (items : List Item) (before : Progress M) :
    calibratedNttLoop target tables shape fieldFuel choose workerFuel index items before =
      loop tables shape fieldFuel choose workerFuel index items before := by
  induction items generalizing index before with
  | nil => rfl
  | cons item rest ih =>
      simp only [calibratedNttLoop,NativeGoldPbsNttLoop.loop,calibrated_ntt_child_exact,ih]
      rfl

private theorem indexedProductSources {α : Type} (d : Nat) (ev ko : List α)
    (he : d < ev.length) (hk : d ≤ ko.length) :
    ((ev.take d).zip ko).flatMap (fun pair => [pair.1, pair.2]) ++ (ev.drop d).take 1 =
      (List.ofFn (fun i : Fin d => [ev[i.val]'(by omega), ko[i.val]'(by omega)])).flatten ++
        [ev[d]] := by
  have pairs : (ev.take d).zip ko =
      List.ofFn (fun i : Fin d => (ev[i.val]'(by omega), ko[i.val]'(by omega))) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left he.le, Nat.min_eq_left hk]
    · intro i hi hj
      simp
  have last : (ev.drop d).take 1 = [ev[d]] := by
    apply List.ext_getElem
    · simp
      omega
    · intro i hi hj
      have : i = 0 := by simpa using hj
      subst i
      simp
  simp only [pairs, last, List.flatMap, List.map_ofFn]
  rfl

open NativeGoldKeySwitchWire in
/-- The native product uses alternating evaluation and key oracles,
followed by the output evaluation at the digit count. -/
theorem calibrated_key_switch_product_sources_exact (input : Input) (count : NativeUsizeMessage.Usize)
    (keys : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored))
    (counts : privateCounts input count = true) (keysFit : count.val ≤ keys.val.length) :
    let ev := (evaluations input).val
    have evFit : count.val < ev.length := by
      simp only [ev, evaluations, NativeGoldPbsParameters.publicSources, List.length_map,
        (privateCounts_spec input count counts).2]
      omega
    productSources input count keys =
      NativeGoldNttRelationData.vector
        ((List.ofFn (fun i : Fin count.val =>
          [ev[i.val]'(by omega), keys.val[i.val]'(by omega)])).flatten ++ [ev[count.val]]) := by
  have evaluationFits : count.val < (evaluations input).val.length := by
    simp only [evaluations, NativeGoldPbsParameters.publicSources, List.length_map,
      (privateCounts_spec input count counts).2]
    omega
  exact congrArg NativeGoldNttRelationData.vector
    (indexedProductSources count.val (evaluations input).val keys.val evaluationFits keysFit)

private noncomputable def calibratedRelationTerminal (parent : NativeTranscript.Transcript)
    (shape : NativeGoldPackedShape.Shape) (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (values : NativeGoldPackedZeroWire.First) : Option NativeTranscript.Transcript :=
  match packedTerminalCheck shape claim values.val with
  | ok true => some (NativeGoldRelationTerminal.bindValues parent values)
  | _ => none

private theorem calibrated_relation_terminal_exact (parent : NativeTranscript.Transcript)
    (shape : NativeGoldPackedShape.Shape) (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (values : NativeGoldPackedZeroWire.First) :
    calibratedRelationTerminal parent shape claim values =
      NativeGoldRelationTerminal.terminal parent shape claim values := by
  rw [calibratedRelationTerminal, packed_terminal_check_exact, NativeGoldRelationTerminal.terminal]
  cases NativeGoldPackedTerminal.check shape claim values.val <;> rfl

open NativeGoldRelationVerification in
private noncomputable def calibratedRelationAfterZero {M : Type}
    (ctx : Context) (prepared : NativeGoldRelationPreflight.Prepared)
    (machine : NativeGoldSingleZeroVerifier.Machine) (single : NativeGoldPcsProgram.Scheduler M)
    (memory : M) : OracleProgram.Program (Outcome M) :=
  match machine.inner.control with
  | .ready _ | .sampling _ _ => .pure (.algebraSuspended prepared machine)
  | .failed _ => .pure (.algebraRejected prepared machine)
  | .finished [claim] =>
    match calibratedRelationTerminal machine.inner.state.transcript ctx.shape claim ctx.proof.values with
    | none => .pure (.terminalRejected prepared machine)
    | some parent =>
      match NativeGoldPcsWire.fromPairs claim.query with
      | none => .pure (.queryUnavailable prepared machine)
      | some query =>
        OracleProgram.bind (NativeGoldRelationOpenings.loop ctx.tables query ctx.fieldFuel single ctx.workerFuel 0
          (items ctx) ⟨parent, memory, []⟩) (fun result =>
            .pure (.verification prepared machine claim query parent result))
  | .finished _ => .pure (.algebraRejected prepared machine)

open NativeGoldRelationVerification in
private theorem calibrated_relation_after_zero_exact {M : Type}
    (ctx : Context) (prepared : NativeGoldRelationPreflight.Prepared)
    (machine : NativeGoldSingleZeroVerifier.Machine) (single : NativeGoldPcsProgram.Scheduler M)
    (memory : M) : calibratedRelationAfterZero ctx prepared machine single memory =
      afterZero ctx prepared machine single memory := by
  simp only [calibratedRelationAfterZero, calibrated_relation_terminal_exact, afterZero]
  rfl

open NativeGoldRelationVerification in
private noncomputable def calibratedRelationProgram {M : Type}
    (ctx : Context) (single : NativeGoldPcsProgram.Scheduler M) (memory : M) :
    OracleProgram.Program (Outcome M) :=
  OracleProgram.bind (NativeGoldRelationPreflight.begin NativeGoldBlockCode.description.row ctx.parent ctx.shape
    ctx.sources ctx.proof.values ctx.proof.openings.val.length) fun (parent, prepared) =>
      match prepared with
      | none => .pure (.preflight parent)
      | some prepared =>
        OracleProgram.bind (calibratedSingleZeroSteps ctx.shape ctx.proof.zero ctx.zeroFuel
          (calibratedSingleZeroInitial prepared.parent ctx.shape ctx.proof.zero)) fun next =>
            calibratedRelationAfterZero ctx prepared next single memory

open NativeGoldRelationVerification in
theorem calibrated_relation_program_exact {M : Type}
    (ctx : Context) (single : NativeGoldPcsProgram.Scheduler M) (memory : M) :
    calibratedRelationProgram ctx single memory = program ctx single memory := by
  simp only [calibratedRelationProgram, program, continueProgram, calibrated_relation_after_zero_exact,
    calibrated_single_zero_initial_exact, calibrated_single_zero_steps_exact]
  rfl

open NativeGoldRelationVerification in
private theorem calibrated_relation_after_machine {M : Type}
    (ctx : Context) (single : NativeGoldPcsProgram.Scheduler M) (memory : M)
    (world : InputIndexedOracle.World) (before : NativeTranscript.Transcript)
    (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine) :
    let start := (OracleProgram.run (NativeGoldRelationPreflight.begin NativeGoldBlockCode.description.row
      ctx.parent ctx.shape ctx.sources ctx.proof.values ctx.proof.openings.val.length) world).run
    let checked := (OracleProgram.run (calibratedSingleZeroSteps ctx.shape ctx.proof.zero ctx.zeroFuel
      (calibratedSingleZeroInitial prepared.parent ctx.shape ctx.proof.zero)) world).run
    start.1 = (before, some prepared) →
    checked.1 = machine →
    let later := (OracleProgram.run (calibratedRelationAfterZero ctx prepared machine single memory) world).run
    (OracleProgram.run (calibratedRelationProgram ctx single memory) world).run =
      (later.1, start.2 ++ (checked.2 ++ later.2)) := by
  dsimp only
  intro bound completed
  simp only [calibratedRelationProgram, OracleProgram.run_bind, ObservationReplay.run_bind, bound, completed]

open NativeGoldRelationVerification in
/-- A false result from the extracted terminal check stops the relation
before the terminal-value frame and before any PCS opening. -/
theorem calibrated_relation_terminal_rejection {M : Type}
    (ctx : Context) (single : NativeGoldPcsProgram.Scheduler M) (memory : M)
    (world : InputIndexedOracle.World) (before : NativeTranscript.Transcript)
    (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) :
    let start := (OracleProgram.run (NativeGoldRelationPreflight.begin NativeGoldBlockCode.description.row
      ctx.parent ctx.shape ctx.sources ctx.proof.values ctx.proof.openings.val.length) world).run
    let checked := (OracleProgram.run (calibratedSingleZeroSteps ctx.shape ctx.proof.zero ctx.zeroFuel
      (calibratedSingleZeroInitial prepared.parent ctx.shape ctx.proof.zero)) world).run
    start.1 = (before, some prepared) →
    checked.1 = machine →
    machine.inner.control = .finished [claim] →
    packedTerminalCheck ctx.shape claim ctx.proof.values.val = ok false →
    (OracleProgram.run (calibratedRelationProgram ctx single memory) world).run =
      (.terminalRejected prepared machine, start.2 ++ checked.2) := by
  intro start checked bound completed finished rejected
  rw [calibrated_relation_after_machine ctx single memory world before prepared machine bound completed]
  simp only [calibratedRelationAfterZero, finished, calibratedRelationTerminal, rejected,
    OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]
  rfl

open NativeGoldRelationVerification in
/-- When the extracted terminal arithmetic accepts a completed claim,
its query can be passed to PCS and the terminal values are bound before
the original opening loop. -/
theorem calibrated_relation_terminal_openings {M : Type}
    (ctx : Context) (single : NativeGoldPcsProgram.Scheduler M) (memory : M)
    (world : InputIndexedOracle.World) (before : NativeTranscript.Transcript)
    (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) :
    let start := (OracleProgram.run (NativeGoldRelationPreflight.begin NativeGoldBlockCode.description.row
      ctx.parent ctx.shape ctx.sources ctx.proof.values ctx.proof.openings.val.length) world).run
    let checked := (OracleProgram.run (calibratedSingleZeroSteps ctx.shape ctx.proof.zero ctx.zeroFuel
      (calibratedSingleZeroInitial prepared.parent ctx.shape ctx.proof.zero)) world).run
    start.1 = (before, some prepared) →
    checked.1 = machine →
    machine.inner.control = .finished [claim] →
    packedTerminalCheck ctx.shape claim ctx.proof.values.val = ok true →
    let parent := NativeGoldRelationTerminal.bindValues machine.inner.state.transcript ctx.proof.values
    ∃ query : NativeGoldPcsWire.Query,
      query.models = claim.query ∧
      let opened := (OracleProgram.run (NativeGoldRelationOpenings.loop ctx.tables query ctx.fieldFuel single ctx.workerFuel
        0 (items ctx) ⟨parent, memory, []⟩) world).run
      (OracleProgram.run (calibratedRelationProgram ctx single memory) world).run =
        (.verification prepared machine claim query parent opened.1, start.2 ++ (checked.2 ++ opened.2)) := by
  intro start checked bound completed finished accepted parent
  have modelRun : (NativeGoldSingleZeroVerifier.execute ctx.shape ctx.proof.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) world).1 = machine := by
    simpa only [checked, calibrated_single_zero_steps_exact, calibrated_single_zero_initial_exact,
      NativeGoldSingleZeroVerifier.run_steps] using completed
  have finalControl : (NativeGoldSingleZeroVerifier.execute ctx.shape ctx.proof.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) world).1.inner.control =
        .finished [claim] := by rw [modelRun, finished]
  obtain ⟨query, converted, models⟩ := NativeGoldRelationTerminal.query_available
    prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world claim finalControl
  refine ⟨query, models, ?_⟩
  have continued := calibrated_relation_after_machine ctx single memory world before prepared machine bound completed
  dsimp only
  rw [continued]
  simp only [calibratedRelationAfterZero, finished, calibratedRelationTerminal, accepted, converted,
    OracleProgram.run_bind, ObservationReplay.run_bind, OracleProgram.run,
    CanonicalTranscriptSampler.run_pure, List.append_nil, parent]
  rfl

open NativeGoldKeySwitchPrefix in
private noncomputable def calibratedKeySwitchAfterNTT {M : Type}
    (ctx : Context) (prepared : Prepared M) (single : NativeGoldPcsProgram.Scheduler M) :
    NativeGoldPbsNttLoop.Result M → OracleProgram.Program (Outcome M)
  | .done ntt =>
    match productContext ctx prepared ntt with
    | none => .pure (.productUnavailable prepared ntt)
    | some context =>
      OracleProgram.bind (calibratedRelationProgram context single ntt.memory) fun result =>
        .pure (.verification prepared ntt context result)
  | result => .pure (.ntt prepared result)

open NativeGoldKeySwitchPrefix in
private theorem calibrated_key_switch_after_ntt_exact {M : Type}
    (ctx : Context) (prepared : Prepared M) (single : NativeGoldPcsProgram.Scheduler M) :
    calibratedKeySwitchAfterNTT ctx prepared single = afterNTT ctx prepared single := by
  funext result
  cases result with
  | stopped => rfl
  | done ntt =>
    simp only [calibratedKeySwitchAfterNTT, afterNTT, calibrated_relation_program_exact]
    rfl

open NativeGoldKeySwitchPrefix in
private def calibratedKeySwitchLinks {M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context) (bound : NativeGoldKeySwitchBinding.Bound) (table : NativeGoldPackedFold.Table)
    (work : NativeGoldKeySwitchInput.Work) (progress : NativeGoldRelationOpenings.Progress M) :
    OracleProgram.Program (Option (Prepared M)) :=
  OracleProgram.bind (NativeGoldPbsParameters.publicKey (ctx.input.parameters 2)
    ctx.input.key.context ctx.input.key.roots) fun keys =>
      match keys with
      | none => .pure none
      | some keys =>
        .pure ((calibratedNttConstruct target ctx.tables (ctx.input.parameters 0) ctx.input.key.config.n).map
          (fun shape => ⟨bound, table, work, progress, keys, shape⟩))

open NativeGoldKeySwitchPrefix in
private theorem calibrated_key_switch_links_exact {M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context) (bound : NativeGoldKeySwitchBinding.Bound) (table : NativeGoldPackedFold.Table)
    (work : NativeGoldKeySwitchInput.Work) (progress : NativeGoldRelationOpenings.Progress M) :
    calibratedKeySwitchLinks target ctx bound table work progress = links ctx bound table work progress := by
  simp only [calibratedKeySwitchLinks, links, calibrated_ntt_construct_exact]
  rfl

open NativeGoldKeySwitchPrefix in
private noncomputable def calibratedKeySwitchAfterInput {M : Type}
    (target : System.Platform.numBits = 64) (ctx : Context)
    (bound : NativeGoldKeySwitchBinding.Bound) (table : NativeGoldPackedFold.Table)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M) :
    NativeGoldKeySwitchInput.Outcome M → OracleProgram.Program (Outcome M)
  | .verification work (.done progress) =>
    OracleProgram.bind (calibratedKeySwitchLinks target ctx bound table work progress) fun
    | none => .pure (.linksUnavailable bound table work progress)
    | some prepared =>
      OracleProgram.bind (calibratedNttLoop target ctx.tables prepared.shape ctx.fieldFuel batch ctx.workerFuel
        0 (NativeGoldKeySwitchWire.nttItems ctx.input) ⟨prepared.input.parent, prepared.input.memory, []⟩)
        (calibratedKeySwitchAfterNTT ctx prepared single)
  | result => .pure (.input bound table result)

open NativeGoldKeySwitchPrefix in
private theorem calibrated_key_switch_after_input_exact {M : Type}
    (target : System.Platform.numBits = 64) (ctx : Context)
    (bound : NativeGoldKeySwitchBinding.Bound) (table : NativeGoldPackedFold.Table)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M) :
    calibratedKeySwitchAfterInput target ctx bound table single batch = afterInput ctx bound table single batch := by
  funext result
  cases result <;> first
  | rfl
  | rename_i work openings
    cases openings <;> first
    | rfl
    | simp only [calibratedKeySwitchAfterInput, afterInput, calibrated_key_switch_links_exact]
      apply congrArg (OracleProgram.bind (links ctx bound table work _))
      funext linked
      cases linked with
      | none => rfl
      | some prepared => simp only [calibrated_ntt_loop_exact, nttProgram, calibrated_key_switch_after_ntt_exact]

/-- The parameter contexts are collected in the order used by the pinned
Rust key-switch binding. -/
theorem native_key_switch_role_order (parameters : NativeGoldKeySwitchWire.Parameters) :
    nativeKeySwitchRoles.map parameters = List.ofFn parameters := by
  have roles : nativeKeySwitchRoles = List.ofFn (id : Fin 6 → Fin 6) := by decide +kernel
  simp only [roles, List.map_ofFn, Function.comp_id]

/-- The ordered Rust tuple fields serialize to the modeled binding payload
using the calibrated field, digest, vector, and setup encodings. -/
theorem native_key_switch_payload_exact (input : NativeGoldKeySwitchWire.Input)
    (contexts : NativePrefixCodec.Vector NativeRootMessage.Digest) :
    nativeKeySwitchPayload input contexts = NativeGoldKeySwitchBinding.payload input contexts := by
  simp [nativeKeySwitchPayload, NativeGoldKeySwitchBinding.payload]

private def keySwitchCountPassed : Result Bool → Bool
  | ok wrong => !wrong
  | _ => false

private theorem key_switch_count_passed_iff (result : Result Bool) :
    keySwitchCountPassed result = true ↔ result = ok false := by
  cases result with
  | ok wrong => cases wrong <;> simp [keySwitchCountPassed]
  | fail _ | div => simp [keySwitchCountPassed]

private def calibratedKeySwitchPrivateCounts (target : System.Platform.numBits = 64)
    (input : NativeGoldKeySwitchWire.Input) (count : NativeUsizeMessage.Usize) : Bool :=
  if count = 13 then
    keySwitchCountPassed (statement.wrong_key_switch_counts (parentWireSlice target input.proof.coefficients)
      (parentWireSlice target input.proof.evaluations) 13#usize)
  else NativeGoldKeySwitchWire.privateCounts input count

private theorem calibrated_key_switch_private_counts_exact (target : System.Platform.numBits = 64)
    (input : NativeGoldKeySwitchWire.Input) (count : NativeUsizeMessage.Usize) :
    calibratedKeySwitchPrivateCounts target input count = NativeGoldKeySwitchWire.privateCounts input count := by
  by_cases calibrated : count = 13
  · rw [calibratedKeySwitchPrivateCounts, ite_eq_left calibrated, calibrated]
    apply Bool.eq_iff_iff.mpr
    rw [key_switch_count_passed_iff]
    exact native_key_switch_binding_counts_match input _ _ rfl rfl
  · rw [calibratedKeySwitchPrivateCounts, ite_eq_right calibrated]

private def calibratedKeySwitchNttCounts (target : System.Platform.numBits = 64)
    (input : NativeGoldKeySwitchWire.Input) (count : NativeUsizeMessage.Usize) : Bool :=
  if count = 13 then
    let proofs : Aeneas.Std.alloc.vec.Vec _ :=
      ⟨input.proof.ntt.val, (parentWireSlice target input.proof.ntt).property⟩
    keySwitchCountPassed (statement.wrong_key_switch_ntt_count proofs 13#usize)
  else NativeGoldKeySwitchWire.nttCounts input count

private theorem calibrated_key_switch_ntt_counts_exact (target : System.Platform.numBits = 64)
    (input : NativeGoldKeySwitchWire.Input) (count : NativeUsizeMessage.Usize) :
    calibratedKeySwitchNttCounts target input count = NativeGoldKeySwitchWire.nttCounts input count := by
  by_cases calibrated : count = 13
  · rw [calibratedKeySwitchNttCounts, ite_eq_left calibrated, calibrated]
    apply Bool.eq_iff_iff.mpr
    rw [key_switch_count_passed_iff]
    exact native_key_switch_ntt_count_match input _ rfl
  · rw [calibratedKeySwitchNttCounts, ite_eq_right calibrated]

open NativeGoldKeySwitchBinding in
/-- Use the labels and field order checked against the pinned key-switch
binding calls, with the same ordered context collection. -/
private def calibratedKeySwitchBinding (target : System.Platform.numBits = 64) (parent : NativeTranscript.Transcript)
    (input : NativeGoldKeySwitchWire.Input) : OracleProgram.Program (Option Bound) :=
  let parent := NativeTranscript.appendBytes parent nativeKeySwitchSharedLabel []
  OracleProgram.bind (preflight input) (fun valid => match valid with
    | none => .pure none
    | some _ => match NativeGoldKeySwitchWire.digits input.key.config with
      | none => .pure none
      | some count => if calibratedKeySwitchPrivateCounts target input count then
          OracleProgram.bind (NativeGoldPbsParameters.collect (nativeKeySwitchRoles.map input.parameters))
            (fun contexts => match contexts with
              | none => .pure none
              | some contexts => if fits : contexts.length < 2^64 then
                  let committed : NativePrefixCodec.Vector NativeRootMessage.Digest := ⟨contexts, fits⟩
                  .pure (some ⟨count, committed,
                    NativeTranscript.appendBytes parent nativeKeySwitchBindingLabel (nativeKeySwitchPayload input committed)⟩)
                else .pure none)
        else .pure none)

theorem calibrated_key_switch_binding_exact (target : System.Platform.numBits = 64) (parent : NativeTranscript.Transcript)
    (input : NativeGoldKeySwitchWire.Input) :
    calibratedKeySwitchBinding target parent input = NativeGoldKeySwitchBinding.binding parent input := by
  unfold calibratedKeySwitchBinding
  simp only [native_key_switch_role_order, native_key_switch_payload_exact, calibrated_key_switch_private_counts_exact]
  rfl

open NativeGoldKeySwitchBinding in
/-- Successful key-switch binding appends the two pinned Rust frames
and preserves the order of preflight and parameter-context observations. -/
theorem calibrated_key_switch_binding_trace (target : System.Platform.numBits = 64) (parent : NativeTranscript.Transcript)
    (input : NativeGoldKeySwitchWire.Input) (world : InputIndexedOracle.World)
    (bound : Bound)
    (verified : (OracleProgram.run (calibratedKeySwitchBinding target parent input) world).run.1 = some bound) :
    let contexts := NativeGoldPbsParameters.collect (nativeKeySwitchRoles.map input.parameters)
    (OracleProgram.run contexts world).run.1 = some bound.contexts.val ∧
      (OracleProgram.run (calibratedKeySwitchBinding target parent input) world).run.2 =
        ((OracleProgram.run (preflight input) world).run.2 ++ (OracleProgram.run contexts world).run.2) ∧
      bound.parent.input = parent.input ++
        TranscriptFrame.encode ⟨1, nativeKeySwitchSharedLabel, []⟩ ++
        TranscriptFrame.encode ⟨1, nativeKeySwitchBindingLabel, payload input bound.contexts⟩ := by
  rw [calibrated_key_switch_binding_exact] at verified
  have origin := binding_origin parent input world bound verified
  obtain ⟨⟨count, preflightAt⟩, digitsAt, counts, contextsAt, transcript⟩ := origin
  refine ⟨by simpa only [native_key_switch_role_order] using contextsAt, ?_, ?_⟩
  · have fits := bound.contexts.property
    simp only [calibratedKeySwitchBinding, native_key_switch_role_order, calibrated_key_switch_private_counts_exact,
      OracleProgram.run_bind,
      ObservationReplay.run_bind, preflightAt, digitsAt, counts, ite_true, contextsAt, dite_eq_left fits,
      OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]
  · rw [transcript]
    rfl

open NativeGoldKeySwitchInput in
private def calibratedKeySwitchInputBinding (ctx : Context) : OracleProgram.Program (Option Bound) :=
  OracleProgram.bind
    (NativeBrakedownContext.context NativeGoldBlockCode.description.row (ctx.input.parameters 3)) fun
    | none => .pure none
    | some context =>
      .pure ((NativeGoldNttRelationData.vector ctx.table.values).map (fun words =>
        ⟨context, words, NativeTranscript.appendBytes ctx.parent nativeKeySwitchInputLabel
          (List.ofFn context ++ (List.ofFn ctx.input.proof.input ++ NativeLookupRequestWire.rowCodec.encode words))⟩))

open NativeGoldKeySwitchInput in
theorem calibrated_key_switch_input_binding_exact (ctx : Context) :
    calibratedKeySwitchInputBinding ctx = binding ctx := by
  rfl

open NativeGoldKeySwitchInput in
private noncomputable def calibratedKeySwitchInputProgram {M : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) : OracleProgram.Program (Outcome M) :=
  OracleProgram.bind (calibratedKeySwitchInputBinding ctx) fun
    | none => .pure .bindingRejected
    | some bound => OracleProgram.bind (sampling ctx bound) (afterSampling ctx bound single memory)

open NativeGoldKeySwitchInput in
theorem calibrated_key_switch_input_program_exact {M : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) :
    calibratedKeySwitchInputProgram ctx single memory = program ctx single memory := by
  unfold calibratedKeySwitchInputProgram program
  rw [calibrated_key_switch_input_binding_exact]
  rfl

open NativeGoldKeySwitchPrefix in
private noncomputable def calibratedKeySwitchPrefix {M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context) (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) : OracleProgram.Program (Outcome M) :=
  OracleProgram.bind (calibratedKeySwitchBinding target ctx.parent ctx.input) fun
    | none => .pure .bindingRejected
    | some bound =>
      if calibratedKeySwitchNttCounts target ctx.input bound.digits then
        match calibratedKeySwitchInputTable ctx.input with
        | none => .pure (.tableUnavailable bound)
        | some table => OracleProgram.bind
            (calibratedKeySwitchInputProgram (inputContext ctx bound table) single memory)
            (calibratedKeySwitchAfterInput target ctx bound table single batch)
      else .pure (.countsRejected bound)

open NativeGoldKeySwitchPrefix in
theorem calibrated_key_switch_prefix_exact {M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context) (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) : calibratedKeySwitchPrefix target ctx single batch memory = program ctx single batch memory := by
  unfold calibratedKeySwitchPrefix program
  rw [calibrated_key_switch_binding_exact]
  apply congrArg (OracleProgram.bind (NativeGoldKeySwitchBinding.binding ctx.parent ctx.input))
  funext bound
  cases bound with
  | none => rfl
  | some bound =>
    simp only [afterBinding, calibrated_key_switch_after_input_exact, calibrated_key_switch_ntt_counts_exact,
      calibrated_key_switch_input_table_exact, calibrated_key_switch_input_program_exact]
    rfl

open NativeGoldKeySwitchPrefix in
/-- Compose the product result with the preceding key-switch checks and
retain the complete observation sequence through the product. -/
theorem calibrated_key_switch_product_outcome {M : Type}
    (target : System.Platform.numBits = 64) (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (prepared : Prepared M)
    (ntt : NativeGoldPbsNttLoop.Progress M) (product : NativeGoldRelationVerification.Context)
    (result : NativeGoldRelationVerification.Outcome M) :
    let bindingRun := (OracleProgram.run (NativeGoldKeySwitchBinding.binding ctx.parent ctx.input) world).run
    let inputRun := (OracleProgram.run (NativeGoldKeySwitchInput.program
      (inputContext ctx prepared.bound prepared.table) single memory) world).run
    let linkRun := (OracleProgram.run (links ctx prepared.bound prepared.table prepared.work prepared.input) world).run
    let nttRun := (OracleProgram.run (nttProgram ctx prepared batch) world).run
    let productRun := (OracleProgram.run (calibratedRelationProgram product single ntt.memory) world).run
    bindingRun.1 = some prepared.bound →
    NativeGoldKeySwitchWire.nttCounts ctx.input prepared.bound.digits = true →
    NativeGoldKeySwitchTables.input ctx.input = some prepared.table →
    inputRun.1 = .verification prepared.work (.done prepared.input) →
    linkRun.1 = some prepared →
    nttRun.1 = .done ntt →
    productContext ctx prepared ntt = some product →
    productRun.1 = result →
    (OracleProgram.run (calibratedKeySwitchPrefix target ctx single batch memory) world).run =
      (.verification prepared ntt product result,
        bindingRun.2 ++ (inputRun.2 ++ (linkRun.2 ++ (nttRun.2 ++ productRun.2)))) := by
  dsimp only
  rw [calibrated_key_switch_prefix_exact, calibrated_relation_program_exact]
  intro bound counts table input linked transformed assembled verified
  simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind, bound, afterBinding, counts, ite_true,
    table, input, afterInput, linked, transformed, afterNTT, assembled, verified, OracleProgram.run,
    CanonicalTranscriptSampler.run_pure, List.append_nil]

open NativeGoldKeySwitchWire NativeGoldPbsValidation in
/-- Read the native product dimensions and signed terms from the checked shape. -/
theorem calibrated_key_switch_product_shape_exact (input : Input) (count : NativeUsizeMessage.Usize)
    (shape : NativeGoldPackedShape.Shape) (computed : productShape input count = some shape) :
    shape.numVariables = (input.parameters 1).numVariables ∧
    shape.width = (input.parameters 1).width ∧
    shape.numFactors.val = 2 * count.val + 1 ∧
    shape.terms.val.map (fun term => (term.1, term.2.val.map Fin.val)) =
      ((List.range count.val).map (fun i => (1, [2 * i, 2 * i + 1]))) ++
        [(NativeGoldArithmetic.neg 1, [2 * count.val])] := by
  obtain ⟨factors, factorsAt, rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨terms, termsAt, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨last, lastAt, rest⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at rest
  split at rest
  · cases Option.some.inj rest
    refine ⟨rfl, rfl, checked_spec _ _ factorsAt, ?_⟩
    let read (i : Nat) : Option NativeGoldPackedShape.Term :=
      (checked (2 * i)).bind (fun first =>
        (checked (2 * i + 1)).map (fun second =>
          (1, ⟨[first, second], by change 2 < 2 ^ 64; decide⟩)))
    change (List.range count.val).mapM read = some terms at termsAt
    have meaning := NativeGoldLagrangeWeights.mapM_project (List.range count.val) read
      (fun (term : NativeGoldPackedShape.Term) => (term.1, term.2.val.map Fin.val))
      (fun i => (1, [2 * i, 2 * i + 1]))
    have fits : 2 * count.val + 1 < 2 ^ 64 := (checked_spec _ _ factorsAt) ▸ factors.isLt
    have projected := meaning (fun i member => by
      have hi := List.mem_range.mp member
      have firstFits : 2 * i < 2 ^ 64 := by omega
      have secondFits : 2 * i + 1 < 2 ^ 64 := by omega
      simp only [read, checked, dite_eq_left firstFits, dite_eq_left secondFits,
        Option.bind_some, Option.map_some]
      rfl)
    rw [termsAt] at projected
    have ordered := Option.some.inj projected
    simp only [List.map_append, List.map_cons, List.map_nil, checked_spec _ _ lastAt, ordered]
  · cases rest

open NativeGoldKeySwitchPrefix NativeGoldKeySwitchWire in
/-- A reached product check receives the indexed native factors and the
product proof, with the transcript returned by the NTT loop. -/
theorem calibrated_key_switch_reached_product_operands {M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context) (single : NativeGoldPcsProgram.Scheduler M)
    (batch : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (prepared : Prepared M) (ntt : NativeGoldPbsNttLoop.Progress M)
    (context : NativeGoldRelationVerification.Context) (result : NativeGoldRelationVerification.Outcome M)
    (reached : (OracleProgram.run (calibratedKeySwitchPrefix target ctx single batch memory) world).run.1 =
      .verification prepared ntt context result) :
    let ev := (evaluations ctx.input).val
    let d := prepared.bound.digits.val
    ∃ (_ : d < ev.length) (_ : d ≤ prepared.keys.val.length),
      NativeGoldNttRelationData.vector
        ((List.ofFn (fun i : Fin d =>
          [ev[i.val]'(by omega), prepared.keys.val[i.val]'(by omega)])).flatten ++ [ev[d]]) =
        some context.sources ∧
      context.parent = ntt.parent ∧ context.proof = ctx.input.proof.product ∧
      context.shape.numVariables = (ctx.input.parameters 1).numVariables ∧
      context.shape.width = (ctx.input.parameters 1).width ∧
      context.shape.numFactors.val = 2 * d + 1 ∧
      context.shape.terms.val.map (fun term => (term.1, term.2.val.map Fin.val)) =
        ((List.range d).map (fun i => (1, [2 * i, 2 * i + 1]))) ++
          [(NativeGoldArithmetic.neg 1, [2 * d])] := by
  rw [calibrated_key_switch_prefix_exact] at reached
  have origin := program_origin ctx single batch memory world prepared ntt context result reached
  obtain ⟨⟨initial, preflightAt⟩, digitsAt, counts, _, _⟩ :=
    NativeGoldKeySwitchBinding.binding_origin ctx.parent ctx.input world prepared.bound origin.bound
  obtain ⟨_, initialDigitsAt, dimensionsAt, _⟩ :=
    NativeGoldKeySwitchBinding.preflight_origin ctx.input world initial preflightAt
  have same := Option.some.inj (initialDigitsAt.symm.trans digitsAt)
  subst initial
  have keyCount : ctx.input.key.roots.val.length = prepared.bound.digits.val := by
    have facts := of_decide_eq_true dimensionsAt
    exact facts.2.2.2.1
  have linked := links_origin ctx prepared.bound prepared.table prepared.work prepared.input
    world prepared origin.links
  have keysAt := (NativeGoldPbsParameters.public_origin _ _ _ world prepared.keys linked.2.2.2.2.1).2
  have keysFit : prepared.bound.digits.val ≤ prepared.keys.val.length := by
    rw [keysAt]
    simpa only [NativeGoldPbsParameters.publicSources, List.length_map, keyCount] using
      Nat.le_refl prepared.bound.digits.val
  have evFit : prepared.bound.digits.val < (evaluations ctx.input).val.length := by
    simp only [evaluations, NativeGoldPbsParameters.publicSources, List.length_map,
      (privateCounts_spec ctx.input prepared.bound.digits counts).2]
    omega
  obtain ⟨shapeAt, sourcesAt, parentAt, proofAt⟩ :=
    productContext_spec ctx prepared ntt context origin.assembled
  rw [calibrated_key_switch_product_sources_exact ctx.input prepared.bound.digits prepared.keys counts keysFit]
    at sourcesAt
  exact ⟨evFit, keysFit, sourcesAt, parentAt, proofAt,
    calibrated_key_switch_product_shape_exact _ _ _ shapeAt⟩

open NativeGoldMonomialProgram in
private noncomputable def calibratedMonomialAfterPreparation {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldMonomialPreparation.Context) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) :
    NativeGoldMonomialPreparation.Outcome → OracleProgram.Program (Outcome M)
  | .prepared start =>
    OracleProgram.bind (calibratedNttLoop target ctx.tables start.shape ctx.fieldFuel batch ctx.workerFuel
      0 (NativeGoldMonomialPreparation.items ctx start) ⟨start.parent,memory,[]⟩) (afterNTT ctx start single)
  | result => .pure (.preparation result)

open NativeGoldMonomialProgram in
private theorem calibrated_monomial_after_preparation_exact {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldMonomialPreparation.Context) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) :
    calibratedMonomialAfterPreparation target ctx batch single memory = afterPreparation ctx batch single memory := by
  funext preparation
  cases preparation <;> try rfl
  all_goals simp only [calibratedMonomialAfterPreparation, afterPreparation, calibrated_ntt_loop_exact,
    NativeGoldMonomialPreparation.nttProgram]

open ConstructedGoldClassicalMonomialEntry in
private noncomputable def calibratedMonomialAfterAccumulator {M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context M) : ConstructedGoldClassicalAccumulatorEntry.Outcome M → OracleProgram.Program (Outcome M)
  | .verification prior shape ntt radix built (.verification work (.done progress)) =>
      let before : Prefix M := ⟨prior,shape,ntt,radix,built,work,progress⟩
      match nativeContext ctx before with
      | none => .pure (.constructionUnavailable before)
      | some context =>
        let nttContext := ctx.accumulator.radix.ntt
        let monomial := OracleProgram.bind (NativeGoldMonomialPreparation.program context)
          (calibratedMonomialAfterPreparation target context nttContext.batch nttContext.single progress.memory)
        OracleProgram.bind monomial (fun result => .pure (.verification before context result))
  | previous => .pure (.prior previous)

open ConstructedGoldClassicalMonomialEntry in
theorem calibrated_monomial_after_accumulator_exact {M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context M) : calibratedMonomialAfterAccumulator target ctx = afterAccumulator ctx := by
  funext previous
  cases previous <;> try rfl
  case verification prior shape ntt radix built result =>
    cases result <;> try rfl
    case verification work openings =>
      cases openings <;> try rfl
      case done progress =>
        simp only [calibratedMonomialAfterAccumulator, afterAccumulator,
          NativeGoldMonomialProgram.program, calibrated_monomial_after_preparation_exact]
        rfl

private def calibratedKeySwitchDigits {T : Type} (target : System.Platform.numBits = 64)
    (sources : NativePrefixCodec.Vector T) (digits : NativeUsizeMessage.Usize) : List T :=
  if digits.val ≤ sources.val.length then
    let co : Aeneas.Std.alloc.vec.Vec T := ⟨sources.val, (parentWireSlice target sources).property⟩
    match statement.key_switch_radix_digits co (nttNativeUsize target digits) with
    | ok view => view.val
    | _ => []
  else sources.val.take digits.val

private theorem calibrated_key_switch_digits_exact {T : Type} (target : System.Platform.numBits = 64)
    (sources : NativePrefixCodec.Vector T) (digits : NativeUsizeMessage.Usize) :
    calibratedKeySwitchDigits target sources digits = sources.val.take digits.val := by
  unfold calibratedKeySwitchDigits
  by_cases fits : digits.val ≤ sources.val.length
  · let co : Aeneas.Std.alloc.vec.Vec T := ⟨sources.val, (parentWireSlice target sources).property⟩
    have value : (nttNativeUsize target digits).val = digits.val := Usize.ofNatCore_val_eq _
    obtain ⟨view, read, values⟩ :=
      native_key_switch_radix_digits_exact co (nttNativeUsize target digits) (by rwa [value])
    simp only [ite_eq_left fits, show statement.key_switch_radix_digits
      ⟨sources.val, (parentWireSlice target sources).property⟩ (nttNativeUsize target digits) = ok view from read]
    simpa only [value] using values
  · exact ite_eq_right fits

/-- Successful key-switch binding guarantees that the extracted radix
prefix read is defined on the original coefficient commitments. -/
theorem calibrated_key_switch_digits_from_binding (target : System.Platform.numBits = 64)
    (ctx : NativeGoldKeySwitchPrefix.Context) (world : InputIndexedOracle.World)
    (bound : NativeGoldKeySwitchBinding.Bound)
    (boundAt : (OracleProgram.run (NativeGoldKeySwitchBinding.binding ctx.parent ctx.input) world).run.1 = some bound) :
    let sources := NativeGoldKeySwitchWire.sources ctx.input
    let co : Aeneas.Std.alloc.vec.Vec _ := ⟨sources.val, (parentWireSlice target sources).property⟩
    ∃ view, statement.key_switch_radix_digits co (nttNativeUsize target bound.digits) = ok view ∧
      view.val = sources.val.take bound.digits.val ∧
      calibratedKeySwitchDigits target sources bound.digits = view.val := by
  intro sources co
  have origin := NativeGoldKeySwitchBinding.binding_origin ctx.parent ctx.input world bound boundAt
  have counts := NativeGoldKeySwitchWire.privateCounts_spec ctx.input bound.digits origin.2.2.1
  have length : sources.val.length = bound.digits.val + 1 := by
    simpa only [sources, NativeGoldKeySwitchWire.sources, NativeGoldPbsParameters.publicSources, List.length_map]
      using counts.1
  have fits : bound.digits.val ≤ sources.val.length := by omega
  have value : (nttNativeUsize target bound.digits).val = bound.digits.val := Usize.ofNatCore_val_eq _
  obtain ⟨view, read, values⟩ :=
    native_key_switch_radix_digits_exact co (nttNativeUsize target bound.digits) (by rwa [value])
  refine ⟨view, read, by simpa only [value] using values, ?_⟩
  simp only [calibratedKeySwitchDigits, ite_eq_left fits, show statement.key_switch_radix_digits
    ⟨sources.val, (parentWireSlice target sources).property⟩ (nttNativeUsize target bound.digits) = ok view from read]

open NativeGoldKeySwitchProgram in
private def calibratedKeySwitchRadixContext {M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context) (product : Product M) : Option NativeGoldRadixProgram.Context :=
  (NativeGoldKeySwitchWire.decomposition ctx.front.input.key.config).bind (fun config =>
    (NativeGoldNttRelationData.vector (calibratedKeySwitchDigits target
      (NativeGoldKeySwitchWire.sources ctx.front.input) product.front.bound.digits)).map (fun digits =>
      ⟨⟨config,⟨ctx.front.input.parameters 3,ctx.front.input.proof.input⟩,ctx.front.input.parameters 4,ctx.front.input.parameters 5,digits⟩,
        product.progress.parent,ctx.front.input.proof.decomposition,
        ⟨ctx.front.tables,ctx.lookupFuel,ctx.equalityFuel,ctx.scalarFuel,ctx.front.fieldFuel,ctx.front.workerFuel⟩⟩))

open NativeGoldKeySwitchProgram in
theorem calibrated_key_switch_radix_context_exact {M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context) (product : Product M) :
    calibratedKeySwitchRadixContext target ctx product = radixContext ctx product := by
  simp only [calibratedKeySwitchRadixContext, radixContext, calibrated_key_switch_digits_exact]

open NativeGoldKeySwitchProgram in
private noncomputable def calibratedKeySwitchAfterPrefix {M : Type} (target : System.Platform.numBits = 64) (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M) :
    NativeGoldKeySwitchPrefix.Outcome M → OracleProgram.Program (Outcome M)
  | .verification before ntt context (.verification prepared machine claim query parent (.done progress)) =>
    let product : Product M := ⟨before,ntt,context,prepared,machine,claim,query,parent,progress⟩
    match calibratedKeySwitchRadixContext target ctx product with
    | none => .pure (.radixUnavailable product)
    | some context => OracleProgram.bind (NativeGoldRadixProgram.program context single batch progress.memory)
        (calibratedKeySwitchAfterRadix ctx product context single)
  | result => .pure (.front result)

/-- Install the extracted public tables and terminal arithmetic after the
earlier key-switch checks have returned a completed radix verification. -/
noncomputable def calibratedKeySwitchProgram {M : Type} (target : System.Platform.numBits = 64) (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) :
    OracleProgram.Program (NativeGoldKeySwitchProgram.Outcome M) :=
  OracleProgram.bind (calibratedKeySwitchPrefix target ctx.front single batch memory)
    (calibratedKeySwitchAfterPrefix target ctx single batch)

theorem calibrated_key_switch_program_exact {M : Type} (target : System.Platform.numBits = 64) (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) :
    calibratedKeySwitchProgram target ctx single batch memory = NativeGoldKeySwitchProgram.program ctx single batch memory := by
  unfold calibratedKeySwitchProgram NativeGoldKeySwitchProgram.program
  rw [calibrated_key_switch_prefix_exact]
  congr 1
  funext result
  cases result <;> try rfl
  case verification before ntt context result =>
    cases result <;> try rfl
    case verification prepared machine claim query parent openings =>
      cases openings <;> try rfl
      case done progress =>
        let product : NativeGoldKeySwitchProgram.Product M :=
          ⟨before,ntt,context,prepared,machine,claim,query,parent,progress⟩
        cases ready : NativeGoldKeySwitchProgram.radixContext ctx product <;>
          dsimp only [product] at ready <;>
          simp [calibratedKeySwitchAfterPrefix,NativeGoldKeySwitchProgram.afterPrefix,
            calibrated_key_switch_radix_context_exact,ready,calibrated_key_switch_after_radix_exact]

/-- The calibrated key-switch verdict can be proved from its constituent
stage results, including a completed output opening. -/
theorem calibrated_key_switch_completed_iff {M : Type}
    (target : System.Platform.numBits = 64) (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (reached : NativeGoldKeySwitchProgram.Reached M)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress M) :
    (OracleProgram.run (calibratedKeySwitchProgram target ctx single batch memory) world).run.1 =
        .verification reached (.verification work (.done progress)) ↔
      NativeGoldKeySwitchProgram.Origin ctx single batch memory world reached (.verification work (.done progress)) := by
  rw [calibrated_key_switch_program_exact]
  exact NativeGoldKeySwitchProgram.program_verification_iff ctx single batch memory world reached _

open ConstructedGoldPbsExternalSetup in
/-- Successful key switching for the decoded request selects the final
root from the request's typed proof at the digit slot determined by setup. -/
theorem calibrated_request_key_switch_typed_output_root {M : Type}
    (target : System.Platform.numBits = 64)
    (trusted : ConstructedGoldClassicalStandardEntry.Context M) (roots : Roots)
    (packet : Packet M) (bytes : InputIndexedOracle.Input)
    (coefficients : Aeneas.Std.alloc.vec.Vec InputIndexedOracle.Input)
    (typed : typedProof bytes = some (proofFields
      (packet.proof, packet.accumulator, packet.monomial, packet.switching), []))
    (stored : (typedProof bytes).map (fun fields => fields.1.2.2.2.1) = some coefficients.val)
    (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (work : NativeGoldKeySwitchExtraction.Work)
    (progress : NativeGoldRelationOpenings.Progress M) :
    let original := ConstructedGoldClassicalStandardEntry.original (requestContext trusted roots packet)
    let ntt := original.monomial.accumulator.radix.ntt
    let keySwitch := ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior
    (OracleProgram.run (calibratedKeySwitchProgram target keySwitch ntt.single ntt.batch
      prior.progress.memory) world).run.1 = .verification reached (.verification work (.done progress)) →
    statement.key_switch_output_root coefficients 13#usize = ok (List.ofFn work.terminal.source.root) := by
  intro original ntt keySwitch computed
  have run := (calibrated_key_switch_completed_iff target keySwitch ntt.single ntt.batch
    prior.progress.memory world reached work progress).mp computed
  have prefixRun := NativeGoldKeySwitchPrefix.program_origin keySwitch.front ntt.single ntt.batch
    prior.progress.memory world reached.product.front reached.product.ntt reached.product.context _ run.front
  have bound := NativeGoldKeySwitchBinding.binding_origin keySwitch.front.parent keySwitch.front.input
    world reached.product.front.bound prefixRun.bound
  have expected : NativeGoldKeySwitchWire.digits keySwitch.front.input.key.config = some 13 := by
    change NativeGoldKeySwitchWire.digits ⟨1024, 728, 5, 1⟩ = some 13
    decide +kernel
  have digits := Option.some.inj (bound.2.1.symm.trans expected)
  have index : reached.product.front.bound.digits.val = 13 :=
    (congrArg Fin.val digits).trans (by decide +kernel)
  let extraction := NativeGoldKeySwitchProgram.extractionContext keySwitch reached
  have terminal := NativeGoldKeySwitchExtraction.program_origin extraction ntt.single
    reached.completed.batches.memory world work (.done progress) run.extraction
  have selected := (NativeGoldKeySwitchExtraction.prepare_spec extraction work.tables work.claim
    work.terminal terminal.terminal).2.2.2.2.2
  change packet.switching.coefficients.val[reached.product.front.bound.digits.val]? =
    some work.terminal.source.root at selected
  exact native_key_switch_output_root_of_typed_proof bytes
    (packet.proof, packet.accumulator, packet.monomial, packet.switching) coefficients
    work.terminal.source.root typed stored (by simpa only [index] using selected)

open NativeGoldKeySwitchProgram in
/-- The first radix call after a successful product inherits the PCS
ending transcript and memory and receives the original radix proof. -/
theorem calibrated_key_switch_product_radix_handoff {M : Type}
    (target : System.Platform.numBits = 64) (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (product : Product M)
    (radix : NativeGoldRadixProgram.Context) :
    let prefixRun := (OracleProgram.run (calibratedKeySwitchPrefix target ctx.front single batch memory) world).run
    let radixRun := (OracleProgram.run (NativeGoldRadixProgram.program radix single batch product.progress.memory) world).run
    let remaining := (OracleProgram.run (calibratedKeySwitchAfterRadix ctx product radix single radixRun.1) world).run
    prefixRun.1 = product.outcome →
    calibratedKeySwitchRadixContext target ctx product = some radix →
    radix.parent = product.progress.parent ∧ radix.proof = ctx.front.input.proof.decomposition ∧
      (OracleProgram.run (calibratedKeySwitchProgram target ctx single batch memory) world).run =
        (remaining.1, prefixRun.2 ++ (radixRun.2 ++ remaining.2)) := by
  dsimp only
  intro prefixAt radixAt
  have modeled := radixContext_spec ctx product radix
    (by simpa only [calibrated_key_switch_radix_context_exact] using radixAt)
  refine ⟨modeled.2.2.2.2.2.2.1, modeled.2.2.2.2.2.2.2, ?_⟩
  cases product
  simp only [calibratedKeySwitchProgram, OracleProgram.run_bind, ObservationReplay.run_bind, prefixAt,
    Product.outcome, calibratedKeySwitchAfterPrefix, radixAt]

open NativeGoldKeySwitchProgram in
/-- The reached key-switch verifier threads the native radix transcript,
zero-check observations, and final opening into the joined outcome. -/
theorem calibrated_key_switch_terminal_handoff {M : Type}
    (target : System.Platform.numBits = 64) (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (reached : Reached M)
    (work : NativeGoldKeySwitchExtraction.Work) :
    let prefixRun := (OracleProgram.run (calibratedKeySwitchPrefix target ctx.front single batch memory) world).run
    let radixRun := (OracleProgram.run (NativeGoldRadixProgram.program reached.context single batch
      reached.product.progress.memory) world).run
    let extraction := extractionContext ctx reached
    let zeroRun := (OracleProgram.run
      (calibratedSingleZeroSteps (NativeGoldKeySwitchExtraction.shape extraction)
        extraction.input.proof.extraction.zero extraction.zeroFuel
        (calibratedSingleZeroInitial extraction.parent (NativeGoldKeySwitchExtraction.shape extraction)
          extraction.input.proof.extraction.zero)) world).run
    let terminalRun := (OracleProgram.run
      (calibratedKeySwitchAfterZero extraction work.tables work.machine single reached.completed.batches.memory)
      world).run
    prefixRun.1 = reached.product.outcome →
    calibratedKeySwitchRadixContext target ctx reached.product = some reached.context →
    radixRun.1 = .lookup reached.radix reached.lookup →
    NativeGoldRadixProgram.completion reached.lookup = some reached.completed →
    calibratedKeySwitchExtractionTables extraction.input = some work.tables →
    zeroRun.1 = work.machine →
    (OracleProgram.run (calibratedKeySwitchProgram target ctx single batch memory) world).run =
      (.verification reached terminalRun.1, prefixRun.2 ++ (radixRun.2 ++ (zeroRun.2 ++ terminalRun.2))) := by
  dsimp only
  intro prefixAt radixContextAt radixAt complete tablesAt zeroAt
  obtain ⟨_, _, handoff⟩ := calibrated_key_switch_product_radix_handoff target ctx single batch memory world
    reached.product reached.context prefixAt radixContextAt
  rw [handoff]
  cases reached
  simp only [radixAt, calibratedKeySwitchAfterRadix, complete, OracleProgram.run_bind,
    ObservationReplay.run_bind, calibratedKeySwitchExtractionProgram, tablesAt, zeroAt,
    OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

open ConstructedGoldClassicalKeySwitchEntry in
private noncomputable def calibratedAfterMonomial {M : Type} (target : System.Platform.numBits = 64) (ctx : Context M) :
    ConstructedGoldClassicalMonomialEntry.Outcome M → OracleProgram.Program (ConstructedGoldClassicalKeySwitchEntry.Outcome M)
  | .verification prior context (.verification work (.done progress)) =>
    let before : Prefix M := ⟨prior,context,work,progress⟩
    OracleProgram.bind (calibratedKeySwitchProgram target (nativeContext ctx before)
      ctx.monomial.accumulator.radix.ntt.single ctx.monomial.accumulator.radix.ntt.batch progress.memory)
      (fun result => .pure (.verification before result))
  | previous => .pure (.prior previous)

private theorem calibrated_after_monomial_exact {M : Type} (target : System.Platform.numBits = 64) (ctx : ConstructedGoldClassicalKeySwitchEntry.Context M) :
    calibratedAfterMonomial target ctx = ConstructedGoldClassicalKeySwitchEntry.afterMonomial ctx := by
  funext previous
  cases previous <;> try rfl
  case verification prior context result =>
    cases result <;> try rfl
    case verification work openings =>
      cases openings <;> try rfl
      simp [calibratedAfterMonomial,ConstructedGoldClassicalKeySwitchEntry.afterMonomial,
        calibrated_key_switch_program_exact]

/-- Each native NTT child consumes the coefficient root, evaluation root and
proof from the same index of the three arrays used by the modeled loop. -/
theorem ntt_operands_exact {C E P : Type} (co : Slice C) (ev : Slice E) (ntt : Slice P)
    (i : Std.Usize) (inside : i.val < ((co.val.zip ev.val).zip ntt.val).length) :
    statement.ntt_operands co ev ntt i = ok (((co.val.zip ev.val).zip ntt.val)[i.val]'inside) := by
  have bounds : i.val < co.val.length ∧ i.val < ev.val.length ∧ i.val < ntt.val.length := by
    simpa only [List.length_zip, Nat.lt_min, and_assoc] using inside
  obtain ⟨c,readC,rfl⟩ := WP.spec_imp_exists (Slice.index_usize_spec co i bounds.1)
  obtain ⟨e,readE,rfl⟩ := WP.spec_imp_exists (Slice.index_usize_spec ev i bounds.2.1)
  obtain ⟨p,readP,rfl⟩ := WP.spec_imp_exists (Slice.index_usize_spec ntt i bounds.2.2)
  simp only [statement.ntt_operands,readC,readE,readP,bind_tc_ok,List.getElem_zip]

/-- Each native radix call reads its own input commitment and proof and
takes precisely the corresponding contiguous coefficient-root window. -/
theorem radix_operands_exact {I C P : Type} (input : Slice I) (co : Slice C) (proof : Slice P)
    (half digits : Std.Usize) (nextFits : half.val+1 ≤ Usize.max)
    (inputFits : half.val < input.val.length) (proofFits : half.val < proof.val.length)
    (windowFits : (half.val+1)*digits.val ≤ co.val.length) :
    ∃ source window certificate, statement.radix_operands input co proof half digits = ok (source,window,certificate) ∧
      source = input.val[half.val]'inputFits ∧
      window.val = (co.val.drop (half.val*digits.val)).take digits.val ∧
      certificate = proof.val[half.val]'proofFits := by
  have ordered : half.val*digits.val ≤ (half.val+1)*digits.val :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  have capacity := co.property
  obtain ⟨source,inputRead,inputValue⟩ := WP.spec_imp_exists (Slice.index_usize_spec input half inputFits)
  obtain ⟨start,mulStart,startValue⟩ := WP.spec_imp_exists (Usize.mul_spec (x := half) (y := digits) (by omega))
  obtain ⟨next,add,nextValue⟩ := WP.spec_imp_exists (Usize.add_spec (x := half) (y := 1#usize) nextFits)
  change next.val = half.val+1 at nextValue
  obtain ⟨stop,mulStop,stopValue⟩ := WP.spec_imp_exists
    (Usize.mul_spec (x := next) (y := digits) (by rw [nextValue]; omega))
  rw [nextValue] at stopValue
  let range : core.ops.range.Range Std.Usize := ⟨start,stop⟩
  have startLe : range.start ≤ range.end := by
    change start.val ≤ stop.val
    omega
  have stopLe : range.end.val ≤ co.length := by
    change stop.val ≤ co.val.length
    omega
  obtain ⟨window,windowRead,windowValue,_⟩ := WP.spec_imp_exists
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec range co startLe stopLe)
  obtain ⟨certificate,proofRead,proofValue⟩ := WP.spec_imp_exists (Slice.index_usize_spec proof half proofFits)
  have extent : stop.val - start.val = digits.val := by rw [stopValue,startValue,Nat.add_mul,Nat.one_mul]; omega
  have indexed : core.slice.index.SliceIndexRangeUsizeSlice.index ⟨start,stop⟩ co = ok window := windowRead
  refine ⟨source,window,certificate,?_,inputValue,?_,proofValue⟩
  · simp only [statement.radix_operands,inputRead,mulStart,add,mulStop,
      Slice.index_SliceIndexRangeUsizeSliceInst,indexed,proofRead,bind_tc_ok]
  · rw [windowValue]
    change (co.val.drop start.val).take (stop.val-start.val) = _
    rw [extent,startValue]

/-- The two radix calls in the pinned parent use disjoint consecutive
coefficient windows and the corresponding input and proof entries. -/
theorem radix_operand_pair_exact {I C P : Type} (input : Slice I) (co : Slice C) (proof : Slice P)
    (digits : Std.Usize) (inputs : 2 ≤ input.val.length) (proofs : 2 ≤ proof.val.length)
    (coefficients : 2 * digits.val ≤ co.val.length) :
    ∃ first second : Slice C,
      statement.radix_operands input co proof 0#usize digits =
        ok (input.val[0]'(by omega), first, proof.val[0]'(by omega)) ∧
      statement.radix_operands input co proof 1#usize digits =
        ok (input.val[1]'(by omega), second, proof.val[1]'(by omega)) ∧
      first.val = co.val.take digits.val ∧
      second.val = (co.val.drop digits.val).take digits.val := by
  have zero : (0#usize : Std.Usize).val = 0 := rfl
  have one : (1#usize : Std.Usize).val = 1 := rfl
  have cap : 2 ≤ Usize.max := by scalar_tac
  obtain ⟨left, first, leftProof, leftRead, leftValue, firstValue, leftProofValue⟩ :=
    radix_operands_exact input co proof 0#usize digits (by rw [zero]; omega)
      (by rw [zero]; omega) (by rw [zero]; omega) (by rw [zero]; simp; omega)
  obtain ⟨right, second, rightProof, rightRead, rightValue, secondValue, rightProofValue⟩ :=
    radix_operands_exact input co proof 1#usize digits (by rw [one]; omega)
      (by rw [one]; omega) (by rw [one]; omega) (by rw [one]; exact coefficients)
  refine ⟨first, second, ?_, ?_, ?_, ?_⟩
  · simpa only [leftValue, leftProofValue, zero] using leftRead
  · simpa only [rightValue, rightProofValue, one] using rightRead
  · simpa only [zero, Nat.zero_mul, List.drop_zero] using firstValue
  · simpa only [one, Nat.one_mul] using secondValue

/-- The extracted radix operands agree with a prepared call, including
the eight digit roots passed through the native oracle projection. -/
theorem calibrated_radix_operands_from_prepared (input : NativeGoldPbsRadixLoop.Input)
    (half : Std.Usize) (call : NativeGoldPbsRadixLoop.Call) (length : NativeUsizeMessage.Usize)
    (configured : NativeGoldPbsValidation.decomposition input.setup.config = some (length,8))
    (prepared : NativeGoldPbsRadixLoop.prepare input half.val = some call)
    (roots : Slice NativeRootMessage.Digest)
    (co : Slice (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored))
    (proof : Slice NativeGoldRadixProgram.Proof)
    (rootsValue : roots.val = input.sources.inputs.val)
    (coValue : co.val =
      (NativeGoldPbsParameters.publicSources (input.parameters 0) input.sources.coefficients).val)
    (proofValue : proof.val = input.proofs.val)
    (nextFits : half.val+1 ≤ Usize.max) (inputFits : half.val < roots.val.length)
    (proofFits : half.val < proof.val.length) (windowFits : (half.val+1)*8 ≤ co.val.length) :
    ∃ window, statement.radix_operands roots co proof half 8#usize =
      ok (call.input.source.root,window,call.proof) ∧ window.val = call.input.digits.val := by
  obtain ⟨_,inputAt,_,_,_,proofAt,digitsAt⟩ :=
    radix_stage_source_slots input half.val call length configured prepared
  obtain ⟨source,window,certificate,read,sourceAt,windowAt,certificateAt⟩ :=
    radix_operands_exact roots co proof half 8#usize nextFits inputFits proofFits windowFits
  have rootRead : roots.val[half.val]? = some source := by
    rw [List.getElem?_eq_getElem inputFits,sourceAt]
  have proofRead : proof.val[half.val]? = some certificate := by
    rw [List.getElem?_eq_getElem proofFits,certificateAt]
  rw [rootsValue,inputAt] at rootRead
  rw [proofValue,proofAt] at proofRead
  rw [← Option.some.inj rootRead,← Option.some.inj proofRead] at read
  have eight : (8#usize : Std.Usize).val = 8 := by decide
  exact ⟨window,read,by simpa only [coValue,digitsAt,eight] using windowAt⟩

private def nttOperandIndex {C E P : Type} (co : Slice C) (ev : Slice E) (ntt : Slice P)
    (i : Fin ((co.val.zip ev.val).zip ntt.val).length) : Std.Usize :=
  Usize.ofNatCore i.val (by
    have bound := i.isLt
    simp only [List.length_zip,Nat.lt_min] at bound
    have fits : ntt.val.length ≤ Usize.max := ntt.property
    have maxSize : Usize.max+1 = 2^UScalarTy.Usize.numBits := by scalar_tac
    omega)

/-- Read the operand arrays in the validated parent loop's index order. -/
def readNttOperands {C E P : Type} (co : Slice C) (ev : Slice E) (ntt : Slice P) :
    Result (List ((C × E) × P)) :=
  (List.ofFn (fun i : Fin ((co.val.zip ev.val).zip ntt.val).length => i)).mapM
    (fun i => statement.ntt_operands co ev ntt (nttOperandIndex co ev ntt i))

theorem ntt_operand_sequence_exact {C E P : Type} (co : Slice C) (ev : Slice E) (ntt : Slice P) :
    readNttOperands co ev ntt = ok ((co.val.zip ev.val).zip ntt.val) := by
  let items := (co.val.zip ev.val).zip ntt.val
  let read (i : Fin items.length) := statement.ntt_operands co ev ntt (nttOperandIndex co ev ntt i)
  change (List.ofFn (fun i : Fin items.length => i)).mapM read = ok items
  let get (i : Fin items.length) := items[i.val]
  have each (i : Fin items.length) : read i = ok (get i) := by
    have atIndex : (nttOperandIndex co ev ntt i).val = i.val := Usize.ofNatCore_val_eq _
    have readAt := ntt_operands_exact co ev ntt (nttOperandIndex co ev ntt i)
      (by rw [atIndex]; exact i.isLt)
    simpa only [read,get,atIndex] using readAt
  have sequence (indices : List (Fin items.length)) :
      indices.mapM read = ok (indices.map get) := by
    induction indices with
    | nil => rfl
    | cons i rest ih => simp only [List.mapM_cons,List.map_cons,each,ih,bind_tc_ok,pure]
  rw [sequence,List.map_ofFn]
  exact congrArg ok List.ofFn_getElem

/-- The checked child count makes the extracted operand sequence cover the
whole native NTT loop, including its terminal child at index `2 * digits`. -/
theorem ntt_operand_sequence_of_child_count {C E P : Type}
    (co : Slice C) (ev : Slice E) (ntt : Slice P) (digits : Nat)
    (coefficients : 2 * digits + 1 ≤ co.val.length)
    (evaluations : 2 * digits + 1 ≤ ev.val.length)
    (proofs : ntt.val.length = 2 * digits + 1) :
    ∃ items : List ((C × E) × P), readNttOperands co ev ntt = ok items ∧
      items.length = 2 * digits + 1 ∧
      ∀ i : Fin (2 * digits + 1), items[i.val]? = some ((co.val[i.val]'(i.isLt.trans_le coefficients),
        ev.val[i.val]'(i.isLt.trans_le evaluations)), ntt.val[i.val]'(by rw [proofs]; exact i.isLt)) := by
  let items := (co.val.zip ev.val).zip ntt.val
  have length : items.length = 2 * digits + 1 := by
    simp only [items, List.length_zip, proofs, Nat.min_eq_right (Nat.le_min.mpr ⟨coefficients, evaluations⟩)]
  refine ⟨items, ntt_operand_sequence_exact co ev ntt, length, ?_⟩
  intro i
  have inside : i.val < items.length := by rw [length]; exact i.isLt
  simp only [List.getElem?_eq_getElem inside, items, List.getElem_zip]

open ConstructedGoldClassicalNttEntry NativeGoldPbsNttLoop in
/-- The native operand reads supply the exact NTT continuation, with the
same starting transcript and worker memory. -/
theorem ntt_tail_from_native_operands {R M : Type} (target : System.Platform.numBits = 64) (ctx : Context R M)
    (prior : Prefix M) (shape : NativeGoldNttRelationWire.Shape)
    (co ev : Slice (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored))
    (ntt : Slice NativeGoldNttRelationWire.Proof)
    (coefficients : co.val =
      (NativeGoldPbsParameters.publicSources (NativeGoldPbsParameters.retained ctx.bundle 0)
        ctx.proof.payload.sources.coefficients).val)
    (evaluations : ev.val =
      (NativeGoldPbsParameters.publicSources (NativeGoldPbsParameters.retained ctx.bundle 1)
        ctx.proof.payload.sources.evaluations).val)
    (proofs : ntt.val = ctx.proof.payload.ntt.val) :
    (do
      let items ← readNttOperands co ev ntt
      ok (calibratedNttLoop target ctx.runtime.tables shape ctx.runtime.fieldFuel
        ctx.batch ctx.runtime.workerFuel 0 items ⟨prior.progress.parent,prior.progress.memory,[]⟩)) =
      ok (tailProgram ctx prior shape) := by
  rw [ntt_operand_sequence_exact,bind_tc_ok,calibrated_ntt_loop_exact,coefficients,evaluations,proofs]
  rfl

open ConstructedGoldClassicalNttEntry NativeGoldPbsParameters in
/-- Enter the NTT stage through the extracted operand reads. -/
noncomputable def calibratedNttAfterPrefix {R M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context R M) (previous : ConstructedGoldClassicalPbsEntry.Outcome M) :
    OracleProgram.Program (Outcome M) :=
  match handoff previous with
  | none => .pure (.prior previous)
  | some prior =>
      match calibratedNttConstruct target ctx.runtime.tables (retained ctx.bundle 0) 1024 with
      | none => .pure (.shapeUnavailable prior)
      | some shape =>
          let co := parentWireSlice target (publicSources (retained ctx.bundle 0) ctx.proof.payload.sources.coefficients)
          let ev := parentWireSlice target (publicSources (retained ctx.bundle 1) ctx.proof.payload.sources.evaluations)
          let ntt := parentWireSlice target ctx.proof.payload.ntt
          let program := do
            let items ← readNttOperands co ev ntt
            ok (calibratedNttLoop target ctx.runtime.tables shape ctx.runtime.fieldFuel
              ctx.batch ctx.runtime.workerFuel 0 items ⟨prior.progress.parent,prior.progress.memory,[]⟩)
          match program with
          | ok next => OracleProgram.bind next (fun result => .pure (.verification prior shape result))
          | _ => .pure (.shapeUnavailable prior)

open ConstructedGoldClassicalNttEntry NativeGoldPbsParameters in
theorem calibrated_ntt_after_prefix_exact {R M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context R M) (previous : ConstructedGoldClassicalPbsEntry.Outcome M) :
    calibratedNttAfterPrefix target ctx previous = afterPrefix ctx previous := by
  unfold calibratedNttAfterPrefix afterPrefix
  simp only [calibrated_ntt_construct_exact]
  cases handoff previous with
  | none => rfl
  | some prior =>
      cases NativeGoldNttRelationWire.construct ctx.runtime.tables (retained ctx.bundle 0) 1024 with
      | none => rfl
      | some shape =>
          dsimp only
          rw [ntt_tail_from_native_operands target ctx prior shape _ _ _ rfl rfl rfl]

open ConstructedGoldClassicalNttEntry NativeGoldPbsParameters in
/-- The first NTT child starts at index zero with the completed Hadamard
transcript and scheduler memory. The handoff adds no observations. -/
theorem calibrated_ntt_starts_from_hadamard {R M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context R M) (prior : Prefix M) (shape : NativeGoldNttRelationWire.Shape)
    (shapeAt : NativeGoldNttRelationWire.construct ctx.runtime.tables (retained ctx.bundle 0) 1024 = some shape)
    (world : InputIndexedOracle.World) :
    let children := (OracleProgram.run
      (calibratedNttLoop target ctx.runtime.tables shape ctx.runtime.fieldFuel ctx.batch ctx.runtime.workerFuel
        0 (items ctx) ⟨prior.progress.parent, prior.progress.memory, []⟩) world).run
    (OracleProgram.run (calibratedNttAfterPrefix target ctx prior.outcome) world).run =
      (.verification prior shape children.1, children.2) := by
  have taken : handoff prior.outcome = some prior := by cases prior; rfl
  rw [calibrated_ntt_after_prefix_exact, afterPrefix, taken, shapeAt, calibrated_ntt_loop_exact]
  simp only [tailProgram, OracleProgram.run_bind, ObservationReplay.run_bind, OracleProgram.run,
    CanonicalTranscriptSampler.run_pure, List.append_nil]

open ConstructedGoldClassicalNttEntry NativeGoldPbsParameters in
/-- A completed Hadamard prefix supplies both successful parent guards
and the calibrated lengths of the arrays passed to the native dispatcher. -/
theorem modeled_hadamard_entry_guards {R M : Type} (ctx : Context R M)
    (memory : M) (world : InputIndexedOracle.World) (prior : Prefix M)
    (reached : (OracleProgram.run (prefixProgram ctx memory) world).run.1 = prior.outcome) :
    let pp := retained ctx.bundle
    let setup := (ConstructedGoldClassicalPbsEntry.expected ctx.id ctx.lutStep ctx.repetitions
      ctx.binary ctx.switching).inner
    (OracleProgram.run
      (NativeGoldPbsInnerBinding.start pp setup ctx.statement ctx.proof.payload.sources prior.parent)
      world).run.1 = some prior.binding ∧
    (OracleProgram.run (NativeGoldPbsParameters.publicKey (pp 2) setup.br.context setup.br.roots)
      world).run.1 = some prior.keys ∧
    ctx.proof.payload.ntt.val.length = 17 ∧ ctx.proof.payload.decomposition.val.length = 2 := by
  have constructed := ConstructedGoldClassicalPbsEntry.program_origin ctx.bundle ctx.id ctx.lutStep
    ctx.repetitions ctx.binary ctx.switching ctx.statement ctx.proof ctx.runtime ctx.single memory
    world prior.profile _ reached
  have outer := NativeGoldClassicalPbsEntry.program_origin prior.profile (retained ctx.bundle)
    (ConstructedGoldClassicalPbsEntry.expected ctx.id ctx.lutStep ctx.repetitions ctx.binary ctx.switching)
    ctx.statement ctx.proof ctx.runtime ctx.single memory world prior.parent prior.inputs _ constructed.2
  have inner := NativeGoldPbsHadamardEntry.program_origin (retained ctx.bundle) _ ctx.statement ctx.proof.payload
    (NativeGoldClassicalPbsEntry.execution ctx.runtime prior.parent) ctx.single memory world prior.binding
    prior.keys prior.built _ outer.2.2.2.2.2.2.2
  obtain ⟨_, _, _, _, decomposition, _⟩ := inner.2.1
  exact ⟨inner.1, inner.2.2.1, (prefix_counts ctx memory world prior reached).2.2, decomposition⟩

open ConstructedGoldClassicalNttEntry NativeGoldPbsParameters in
/-- After Hadamard succeeds, the checked shape constructor determines
whether the parent rejects without querying or starts the NTT children. -/
theorem calibrated_ntt_shape_stage_result {R M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context R M) (prior : Prefix M) (world : InputIndexedOracle.World) :
    (OracleProgram.run (calibratedNttAfterPrefix target ctx prior.outcome) world).run =
      (match calibratedNttConstruct target ctx.runtime.tables (retained ctx.bundle 0) 1024 with
      | none => (.shapeUnavailable prior, [])
      | some shape =>
        let children := (OracleProgram.run
          (calibratedNttLoop target ctx.runtime.tables shape ctx.runtime.fieldFuel ctx.batch ctx.runtime.workerFuel
            0 (items ctx) ⟨prior.progress.parent, prior.progress.memory, []⟩) world).run
        (.verification prior shape children.1, children.2)) := by
  have taken : handoff prior.outcome = some prior := by cases prior; rfl
  rw [calibrated_ntt_construct_exact]
  cases shapeAt : NativeGoldNttRelationWire.construct ctx.runtime.tables (retained ctx.bundle 0) 1024 with
  | none =>
    simp only [calibrated_ntt_after_prefix_exact, afterPrefix, taken, shapeAt,
      OracleProgram.run, CanonicalTranscriptSampler.run_pure]
  | some shape =>
    exact calibrated_ntt_starts_from_hadamard target ctx prior shape shapeAt world

open ConstructedGoldClassicalNttEntry in
/-- A prefix without a successful Hadamard result cannot start the NTT loop. -/
theorem calibrated_ntt_skips_rejected_hadamard {R M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context R M) (prior : ConstructedGoldClassicalPbsEntry.Outcome M)
    (stopped : handoff prior = none) (world : InputIndexedOracle.World) :
    (OracleProgram.run (calibratedNttAfterPrefix target ctx prior) world).run = (.prior prior, []) := by
  simp only [calibrated_ntt_after_prefix_exact, afterPrefix, stopped,
    OracleProgram.run, CanonicalTranscriptSampler.run_pure]

open ConstructedGoldClassicalNttEntry NativeGoldPbsParameters in
/-- A completed Hadamard prefix fixes the extracted NTT operand list to
all seventeen original coefficient, evaluation, and proof triples. -/
theorem calibrated_ntt_operands_from_hadamard {R M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context R M) (memory : M) (prior : Prefix M) (world : InputIndexedOracle.World)
    (computed : (OracleProgram.run (prefixProgram ctx memory) world).run.1 = prior.outcome) :
    let co := parentWireSlice target (publicSources (retained ctx.bundle 0) ctx.proof.payload.sources.coefficients)
    let ev := parentWireSlice target (publicSources (retained ctx.bundle 1) ctx.proof.payload.sources.evaluations)
    let ntt := parentWireSlice target ctx.proof.payload.ntt
    readNttOperands co ev ntt = ok (items ctx) ∧ (items ctx).length = 17 := by
  obtain ⟨coefficients, evaluations, children⟩ := prefix_counts ctx memory world prior computed
  refine ⟨?_, ?_⟩
  · exact ntt_operand_sequence_exact _ _ _
  · simp only [items, List.length_zip, publicSources, List.length_map, coefficients,
      evaluations, children, Nat.min_self]

open NativeGoldPbsRadixLoop in
/-- Prepare a radix child from the extracted Rust array reads. The
abstract fallback handles natural indices outside the native word range. -/
def calibratedRadixPrepare (target : System.Platform.numBits = 64) (input : Input) (half : Nat) :
    Option Call :=
  if fits : half+1 < 2^64 then
    (NativeGoldPbsValidation.decomposition input.setup.config).bind (fun (length,digits) =>
      let roots := parentWireSlice target input.sources.inputs
      let coefficients := parentWireSlice target
        (NativeGoldPbsParameters.publicSources (input.parameters 0) input.sources.coefficients)
      let proofs := parentWireSlice target input.proofs
      if half < roots.val.length ∧ half < proofs.val.length ∧ (half+1)*digits.val ≤ coefficients.val.length then
        match statement.radix_operands roots coefficients proofs
            (nttNativeUsize target ⟨half,by omega⟩) (nttNativeUsize target digits) with
        | ok (root,window,proof) =>
            (NativeGoldNttRelationData.vector window.val).map (fun sources =>
              ⟨half,⟨⟨input.setup.config.brBits,length,input.setup.config.repetitions⟩,
                ⟨input.parameters 3,root⟩,input.parameters 4,input.parameters 5,sources⟩,proof⟩)
        | _ => none
      else none)
  else prepare input half

open NativeGoldPbsRadixLoop in
theorem calibrated_radix_prepare_exact (target : System.Platform.numBits = 64) (input : Input) (half : Nat) :
    calibratedRadixPrepare target input half = prepare input half := by
  by_cases fits : half+1 < 2^64
  · simp only [calibratedRadixPrepare,dite_eq_left fits,prepare]
    cases configured : NativeGoldPbsValidation.decomposition input.setup.config with
    | none => rfl
    | some config =>
      obtain ⟨length,digits⟩ := config
      let roots := parentWireSlice target input.sources.inputs
      let co := parentWireSlice target
        (NativeGoldPbsParameters.publicSources (input.parameters 0) input.sources.coefficients)
      let proofs := parentWireSlice target input.proofs
      let index := nttNativeUsize target (⟨half,by omega⟩ : NativeUsizeMessage.Usize)
      let d := nttNativeUsize target digits
      have indexValue : index.val = half := Usize.ofNatCore_val_eq _
      have digitValue : d.val = digits.val := Usize.ofNatCore_val_eq _
      have cap : Usize.max+1 = 2^64 := by rw [Usize.max_succ_eq_pow,target]
      have nextFits : index.val+1 ≤ Usize.max := by omega
      let finish (root : NativeRootMessage.Digest)
          (sources : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored))
          (proof : NativeGoldRadixProgram.Proof) : Call :=
        ⟨half,⟨⟨input.setup.config.brBits,length,input.setup.config.repetitions⟩,
          ⟨input.parameters 3,root⟩,input.parameters 4,input.parameters 5,sources⟩,proof⟩
      change (if half < roots.val.length ∧ half < proofs.val.length ∧
          (half+1)*digits.val ≤ co.val.length then
        match statement.radix_operands roots co proofs index d with
        | ok (root,window,proof) =>
            (NativeGoldNttRelationData.vector window.val).map (fun sources => finish root sources proof)
        | _ => none
        else none) =
        roots.val[half]?.bind (fun root => proofs.val[half]?.bind (fun proof =>
          if (half+1)*digits.val ≤ co.val.length then
            (NativeGoldNttRelationData.vector ((co.val.drop (half*digits.val)).take digits.val)).map
              (fun sources => finish root sources proof)
          else none))
      by_cases rootAt : half < roots.val.length
      · by_cases proofAt : half < proofs.val.length
        · by_cases windowAt : (half+1)*digits.val ≤ co.val.length
          · obtain ⟨root,window,certificate,read,rootValue,windowValue,proofValue⟩ :=
              radix_operands_exact roots co proofs index d nextFits
                (by rw [indexValue]; exact rootAt) (by rw [indexValue]; exact proofAt)
                (by rw [indexValue,digitValue]; exact windowAt)
            have rootRead : roots.val[index.val]? = some root := by
              rw [List.getElem?_eq_getElem (show index.val < roots.val.length by rwa [indexValue]),rootValue]
            have proofRead : proofs.val[index.val]? = some certificate := by
              rw [List.getElem?_eq_getElem (show index.val < proofs.val.length by rwa [indexValue]),proofValue]
            rw [indexValue] at rootRead proofRead
            rw [indexValue,digitValue] at windowValue
            have bounds : half < roots.val.length ∧ half < proofs.val.length ∧
                (half+1)*digits.val ≤ co.val.length := ⟨rootAt,proofAt,windowAt⟩
            simp only [ite_eq_left bounds,read,rootRead,proofRead,Option.bind_some,ite_eq_left windowAt,windowValue]
          · have rejected : ¬ (half < roots.val.length ∧ half < proofs.val.length ∧
                (half+1)*digits.val ≤ co.val.length) := fun h => windowAt h.2.2
            cases roots.val[half]? <;> cases proofs.val[half]? <;>
              simp only [ite_eq_right rejected,ite_eq_right windowAt,Option.bind_none,Option.bind_some]
        · have rejected : ¬ (half < roots.val.length ∧ half < proofs.val.length ∧
              (half+1)*digits.val ≤ co.val.length) := fun h => proofAt h.2.1
          have proofRead := List.getElem?_eq_none (Nat.le_of_not_gt proofAt)
          cases roots.val[half]? <;>
            simp only [ite_eq_right rejected,proofRead,Option.bind_none,Option.bind_some]
      · have rejected : ¬ (half < roots.val.length ∧ half < proofs.val.length ∧
            (half+1)*digits.val ≤ co.val.length) := fun h => rootAt h.1
        have rootRead := List.getElem?_eq_none (Nat.le_of_not_gt rootAt)
        simp only [ite_eq_right rejected,rootRead,Option.bind_none]
  · simp only [calibratedRadixPrepare,dite_eq_right fits]

open NativeGoldPbsRadixLoop in
/-- Dispatch the radix children using the native preparation of each half.
A failed preparation or child stops the sequence at that half. -/
noncomputable def calibratedRadixLoop {M : Type} (target : System.Platform.numBits = 64)
    (input : Input) (single : NativeGoldPcsProgram.Scheduler M)
    (batch : NativeGoldBatchPcsProgram.Scheduler M) :
    Nat → Nat → Progress M → OracleProgram.Program (NativeGoldPbsRadixLoop.Result M)
  | _,0,before => .pure (.done before)
  | half,count+1,before =>
      match calibratedRadixPrepare target input half with
      | none => .pure (.unavailable before half)
      | some call =>
          OracleProgram.bind (NativeGoldRadixProgram.program (call.context input.runtime before.parent)
            single batch before.memory) (fun outcome => match advance before call outcome with
            | none => .pure (.stopped before call outcome)
            | some after => calibratedRadixLoop target input single batch (half+1) count after)

open NativeGoldPbsRadixLoop in
theorem calibrated_radix_loop_exact {M : Type} (target : System.Platform.numBits = 64)
    (input : Input) (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (half count : Nat) (before : Progress M) :
    calibratedRadixLoop target input single batch half count before =
      NativeGoldPbsRadixLoop.loop input single batch half count before := by
  induction count generalizing half before with
  | zero => rfl
  | succ count ih =>
      simp only [calibratedRadixLoop,calibrated_radix_prepare_exact,NativeGoldPbsRadixLoop.loop,ih]
      rfl

open ConstructedGoldClassicalRadixEntry in
noncomputable def calibratedRadixAfterNtt {M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context M) : ConstructedGoldClassicalNttEntry.Outcome M → OracleProgram.Program (Outcome M)
  | .verification prior shape (.done ntt) =>
      OracleProgram.bind (calibratedRadixLoop target (loopInput ctx) ctx.ntt.single ctx.ntt.batch 0 2
        ⟨ntt.parent,ntt.memory,[]⟩) (fun result => .pure (.verification prior shape ntt result))
  | previous => .pure (.prior previous)

open ConstructedGoldClassicalRadixEntry in
theorem calibrated_radix_after_ntt_exact {M : Type} (target : System.Platform.numBits = 64) (ctx : Context M) :
    calibratedRadixAfterNtt target ctx = afterNtt ctx := by
  funext previous
  cases previous <;> try rfl
  case verification prior shape result =>
    cases result with
    | stopped _ _ _ => rfl
    | done progress =>
        simp only [calibratedRadixAfterNtt,afterNtt,tailProgram,calibrated_radix_loop_exact]

/-- Run the verifier with the extracted classical prefix and key-switch
terminal arithmetic, retaining all stage inputs and observations. -/
noncomputable def calibratedStandardProgram {M : Type} (target : System.Platform.numBits = 64)
    (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M) :
    OracleProgram.Program (ConstructedGoldClassicalKeySwitchEntry.Outcome M) :=
  let original := ConstructedGoldClassicalStandardEntry.original ctx
  let ntt := original.monomial.accumulator.radix.ntt
  let entry : OracleProgram.Program (ConstructedGoldClassicalPbsEntry.Outcome M) :=
    match NativeGoldProfileConstruction.build ntt.bundle.specification with
    | .error error => .pure (.profileUnavailable error)
    | .ok profile => OracleProgram.bind (calibratedClassicalEntry target profile ntt.bundle
        (ConstructedGoldClassicalPbsEntry.expected ntt.id ntt.lutStep ntt.repetitions ntt.binary ntt.switching)
        ntt.statement ntt.proof ntt.runtime ntt.single memory)
        (fun result => .pure (.ran profile result))
  let transformed := OracleProgram.bind entry (calibratedNttAfterPrefix target ntt)
  let radix := OracleProgram.bind transformed (calibratedRadixAfterNtt target original.monomial.accumulator.radix)
  let accumulator := OracleProgram.bind radix (ConstructedGoldClassicalAccumulatorEntry.afterRadix original.monomial.accumulator)
  let monomial := OracleProgram.bind accumulator (calibratedMonomialAfterAccumulator target original.monomial)
  OracleProgram.bind monomial (calibratedAfterMonomial target original)

theorem calibrated_standard_prefix_exact {M : Type} (target : System.Platform.numBits = 64)
    (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M)
    (lut : ctx.lutStep = 1) (reps : ctx.repetitions = 1) :
    calibratedStandardProgram target ctx memory = ConstructedGoldClassicalStandardEntry.program ctx memory := by
  unfold calibratedStandardProgram ConstructedGoldClassicalStandardEntry.program
    ConstructedGoldClassicalKeySwitchEntry.program ConstructedGoldClassicalMonomialEntry.program
    ConstructedGoldClassicalAccumulatorEntry.program ConstructedGoldClassicalRadixEntry.program
    ConstructedGoldClassicalNttEntry.program ConstructedGoldClassicalNttEntry.prefixProgram
    ConstructedGoldClassicalPbsEntry.program
  dsimp only
  rw [calibrated_after_monomial_exact,calibrated_monomial_after_accumulator_exact,calibrated_radix_after_ntt_exact,
    funext (calibrated_ntt_after_prefix_exact target
      (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix.ntt)]
  cases NativeGoldProfileConstruction.build
      (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix.ntt.bundle.specification with
  | error _ => rfl
  | ok _ =>
    dsimp only
    rw [calibrated_classical_entry_exact]
    change (ConstructedGoldClassicalPbsEntry.expected ctx.id ctx.lutStep ctx.repetitions ctx.binary
      (ConstructedGoldClassicalStandardEntry.switching ctx.switchingContext ctx.switchingRoots
        ctx.switchingRepetitions)).inner.config = ⟨1024,728,8,5,1,1⟩
    rw [lut,reps]
    rfl

open ConstructedGoldPbsExternalSetup ConstructedGoldPbsExternalVerifier in
/-- The modeled response after the extracted classical prefix and the
remaining verifier stages, with the same typed deployment inputs. -/
noncomputable def calibratedCoreResponse {M : Type} (target : System.Platform.numBits = 64)
    (trusted : ConstructedGoldClassicalStandardEntry.Context M) (key : Key)
    (initial : M) (roots : Roots) (bytes : InputIndexedOracle.Input) (world : InputIndexedOracle.World) : Bool := by
  classical
  exact match (deploy trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial) roots).decode bytes with
    | none => false
    | some (ctx,mem) => decide (ctx.bundle = trusted.bundle ∧ ctx.repetitions.val = 1 ∧
        ctx.switchingRepetitions.val = 1 ∧
        ∃ prior reached work progress,
          (OracleProgram.run (calibratedStandardProgram target ctx mem) world).run.1 =
            .verification prior (.verification reached (.verification work (.done progress))))

open ConstructedGoldPbsExternalSetup ConstructedGoldPbsExternalVerifier in
theorem calibrated_core_response_exact {M : Type} (target : System.Platform.numBits = 64)
    (trusted : ConstructedGoldClassicalStandardEntry.Context M) (key : Key)
    (initial : M) (roots : Roots) (bytes : InputIndexedOracle.Input) (world : InputIndexedOracle.World) :
    calibratedCoreResponse target trusted key initial roots bytes world =
      response trusted.bundle (deploy trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial) roots) bytes world := by
  classical
  cases decoded : ConstructedGoldPbsExternalPacketCodec.decode initial bytes with
  | none => simp only [calibratedCoreResponse,response,deploy,decoded,Option.map_none]
  | some packet =>
    simp only [calibratedCoreResponse,response,deploy,decoded,Option.map_some,passes,requestContext,
      ConstructedGoldPbsExperiment.Accepted]
    rw [calibrated_standard_prefix_exact target _ _ rfl rfl]

/-- The extracted checks must all succeed before joined dispatch can enter
the typed verifier. -/
noncomputable def calibratedJoinedScans (input : Slice Std.U8) (profile : Array Std.U8 64#usize) : Bool :=
  match statement.joined_files input with
  | ok (some (s,b)) =>
    match statement.statement s, statement.proof b profile 12#u32 with
    | ok (some _), ok (some _) => true
    | _, _ => false
  | _ => false

open ConstructedGoldPbsExternalSetup ConstructedGoldPbsExternalVerifier in
/-- Compose the extracted joined frontend and classical prefix with the
remaining modeled verifier. Rejection at either boundary rejects the request. -/
theorem calibrated_joined_core_response_exact {M : Type} (target : System.Platform.numBits = 64)
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : Key) (initial : M) (roots : Roots)
    (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World) (pinned : roots.id = profileDigest profile) :
    (calibratedJoinedScans input profile &&
      calibratedCoreResponse target trusted key initial roots (input.val.map wireByte) world) =
      response trusted.bundle (deploy trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial) roots) (input.val.map wireByte) world := by
  rw [calibrated_core_response_exact]
  cases answer : response trusted.bundle (deploy trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial) roots)
      (input.val.map wireByte) world with
  | false => exact Bool.and_false _
  | true =>
    obtain ⟨s,b,_,_,_,_,split,⟨_,st⟩,_,_,_,_,pr⟩ :=
      calibrated_response_implies_proof_scan trusted key roots initial input world profile pinned answer
    simp only [calibratedJoinedScans,split,st,pr,Bool.and_self]

/-- Erase the native error payload at the adaptive observation boundary. -/
def observeRequestFinish {E : Type}
    (verdict : core.result.Result Unit E) (relation ntt radix : Std.Usize) :
    Result (Option (Std.Usize × Std.Usize)) := do
  let returned ← statement.finish_request verdict relation ntt radix
  match returned with
  | .Ok lengths => ok (some lengths)
  | .Err _ => ok none

def calibratedFinishRequest (accepted : Bool) (relation ntt radix : Std.Usize) :
    Result (Option (Std.Usize × Std.Usize)) :=
  let verdict : core.result.Result Unit Unit := if accepted then .Ok () else .Err ()
  observeRequestFinish verdict relation ntt radix

/-- An actual verifier result induces the same observation as its
Boolean accept/reject decision, regardless of the native error type. -/
theorem native_finish_observation_exact {E : Type}
    (verdict : core.result.Result Unit E) (relation ntt radix : Std.Usize) :
    observeRequestFinish verdict relation ntt radix =
      calibratedFinishRequest (match verdict with | .Ok () => true | .Err _ => false) relation ntt radix := by
  cases verdict with
  | Ok value =>
    cases value
    change observeRequestFinish (.Ok () : core.result.Result Unit E) relation ntt radix =
      observeRequestFinish (.Ok () : core.result.Result Unit Unit) relation ntt radix
    simp only [observeRequestFinish, native_request_finish_accepted, bind_assoc_eq, bind_tc_ok]
  | Err err => rfl

/-- The pinned post-binding checks preserve binding errors, check the
calibrated child counts, and only then propagate the public-key result. -/
theorem classical_after_binding_exact {N R E : Type}
    (proof : statement.ChildCounts N R) (countError : E)
    (binding publicKey later : core.result.Result Unit E) :
    statement.classical_after_binding binding proof 8#usize countError publicKey later =
      ok (match binding with
        | .Err error => .Err error
        | .Ok () =>
          if proof.ntt.val.length ≠ 17 ∨ proof.decomposition.val.length ≠ 2 then .Err countError
          else match publicKey with | .Err error => .Err error | .Ok () => later) := by
  cases binding with
  | Err error => rfl
  | Ok value =>
    cases value
    simp only [statement.classical_after_binding, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_ok, parent_child_counts_value, decide_eq_true_eq]
    split
    · rfl
    · cases publicKey <;> rfl

/-- No parent stage call runs until the binding, child counts and
public-key preparation have all succeeded. -/
theorem classical_bound_stage_calls_exact {N R E F : Type}
    (proof : statement.ChildCounts N R) (countError : E)
    (binding publicKey : core.result.Result Unit E)
    (stages : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F) :
    statement.classical_bound_stage_calls stages binding proof 8#usize countError publicKey native =
      (match binding with
        | .Err error => ok (.Err error)
        | .Ok () =>
          if proof.ntt.val.length ≠ 17 ∨ proof.decomposition.val.length ≠ 2 then ok (.Err countError)
          else match publicKey with
          | .Err error => ok (.Err error)
          | .Ok () => statement.classical_stage_calls stages native) := by
  cases binding with
  | Err error => rfl
  | Ok success =>
    cases success
    simp only [statement.classical_bound_stage_calls, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_ok, parent_child_counts_value, decide_eq_true_eq]
    split
    · rfl
    · cases publicKey <;> rfl

theorem classical_bound_stage_calls_acceptance {N R E F : Type}
    (proof : statement.ChildCounts N R) (countError : E)
    (binding publicKey : core.result.Result Unit E)
    (stages : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F) :
    statement.classical_bound_stage_calls stages binding proof 8#usize countError publicKey native = ok (.Ok ()) ↔
      binding = .Ok () ∧ proof.ntt.val.length = 17 ∧ proof.decomposition.val.length = 2 ∧
        publicKey = .Ok () ∧ statement.classical_stage_calls stages native = ok (.Ok ()) := by
  rw [classical_bound_stage_calls_exact]
  cases binding with
  | Err error => simp
  | Ok success =>
    cases success
    by_cases ntt : proof.ntt.val.length = 17 <;> by_cases radix : proof.decomposition.val.length = 2 <;>
      cases publicKey <;> simp [ntt, radix]

theorem classical_after_binding_acceptance {N R E : Type}
    (proof : statement.ChildCounts N R) (countError : E)
    (binding publicKey later : core.result.Result Unit E) :
    statement.classical_after_binding binding proof 8#usize countError publicKey later = ok (.Ok ()) ↔
      binding = .Ok () ∧ proof.ntt.val.length = 17 ∧ proof.decomposition.val.length = 2 ∧
        publicKey = .Ok () ∧ later = .Ok () := by
  rw [classical_after_binding_exact]
  cases binding with
  | Err error => simp
  | Ok value =>
    cases value
    by_cases counts : proof.ntt.val.length ≠ 17 ∨ proof.decomposition.val.length ≠ 2
    · simp [counts]
      exact fun ntt radix _ _ => counts.elim (fun h => h ntt) (fun h => h radix)
    · have good : proof.ntt.val.length = 17 ∧ proof.decomposition.val.length = 2 := by simpa using counts
      cases publicKey <;> simp [good.1, good.2]

/-- A rejected native child count returns the count error and stops the
modeled verifier before the next oracle query. -/
theorem classical_after_binding_count_rejection {N R A B E M : Type}
    (native : statement.ChildCounts N R) (countError : E)
    (publicKey later : core.result.Result Unit E)
    (pp : NativeGoldPbsParameters.Roles) (setup : NativeGoldPbsSetupWire.Setup)
    (proof : NativeGoldPbsHadamardEntry.Proof A B) (execution : NativeGoldPbsHadamardEntry.Execution)
    (before : NativeGoldPbsInnerBinding.Output) (choose : NativeGoldPcsProgram.Scheduler M) (memory : M)
    (cfg : setup.config = ⟨1024, 728, 8, 5, 1, 1⟩)
    (ntt : native.ntt.val.length = proof.ntt.val.length)
    (radix : native.decomposition.val.length = proof.decomposition.val.length)
    (rejected : statement.wrong_child_counts native 8#usize = ok true) :
    statement.classical_after_binding (.Ok ()) native 8#usize countError publicKey later = ok (.Err countError) ∧
      NativeGoldPbsHadamardEntry.afterBinding pp setup proof execution before choose memory =
        .pure (.childrenRejected before) := by
  refine ⟨?_, parent_count_rejection native pp setup proof execution before choose memory cfg ntt radix rejected⟩
  rw [parent_child_counts_value] at rejected
  have bad := of_decide_eq_true (Result.ok.inj rejected)
  simp only [classical_after_binding_exact, bad, ite_true]

/-- A failed key-context calculation forwards its error. A computed
digest is compared in full before permitting bootstrap-key oracle use. -/
theorem bootstrap_key_context_result_exact {E : Type}
    (actual : core.result.Result statement.Digest512 E)
    (expected : statement.Digest512) (mismatchError : E) :
    statement.bootstrap_key_context_result actual expected mismatchError =
      ok (match actual with
        | .Err error => .Err error
        | .Ok digest => if digest.val ≠ expected.val then .Err mismatchError else .Ok ()) := by
  cases actual with
  | Err error => rfl
  | Ok digest =>
    simp only [statement.bootstrap_key_context_result, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_ok, native_digest_mismatch, decide_eq_true_eq]
    split <;> rfl

theorem bootstrap_key_context_result_for_digest {E : Type}
    (actual expected : NativeRootMessage.Digest) (mismatchError : E) :
    statement.bootstrap_key_context_result (.Ok (nativeProfileDigest actual))
        (nativeProfileDigest expected) mismatchError =
      ok (if nativeBootstrapKeyContextRejected actual expected then .Err mismatchError else .Ok ()) := by
  rw [bootstrap_key_context_result_exact, native_bootstrap_key_context_exact]
  simp only [decide_eq_true_eq, ne_eq, nativeProfileDigest_injective.eq_iff]

/-- With SHA-512 interpreted in the shared oracle world, the extracted
public-key context guard succeeds exactly when the model builds the key sources. -/
theorem bootstrap_key_result_iff_modeled_sources {E : Type}
    (parameters : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (expected : NativeRootMessage.Digest) (roots : NativePrefixCodec.Vector NativeRootMessage.Digest)
    (world : InputIndexedOracle.World) (mismatchError : E) :
    let actual := InputIndexedOracle.sha512 world (NativeGoldPbsParameters.contextInput parameters)
    statement.bootstrap_key_context_result (.Ok (nativeProfileDigest actual))
      (nativeProfileDigest expected) mismatchError = ok (.Ok ()) ↔
    ∃ sources, (OracleProgram.run (NativeGoldPbsParameters.publicKey parameters expected roots) world).run.1 =
      some sources := by
  intro actual
  have computed :
      (OracleProgram.run (singleContextProgram singleCodeDescription.row parameters) world).run =
        (some actual, [.hash (NativeGoldPbsParameters.contextInput parameters) (List.ofFn actual)]) := by
    simp only [single_code_description_exact, single_context_program_exact]
    exact NativeGoldPbsParameters.context_exact parameters world
  rw [bootstrap_key_context_result_for_digest, ← parent_key_sources_exact]
  cases mismatch : nativeBootstrapKeyContextRejected actual expected with
  | true =>
    have rejected := congrArg Prod.fst (native_bootstrap_key_context_rejected parameters expected actual roots world
      _ computed mismatch)
    simp [rejected]
  | false =>
    have accepted := congrArg Prod.fst (native_bootstrap_key_context_accepted parameters expected actual roots world
      _ computed mismatch).1
    simp [accepted]

/-- The native context mismatch returns the key-context error and the
modeled Hadamard path retains only binding and context observations. -/
theorem classical_bootstrap_context_rejection {N R E M : Type} (target : System.Platform.numBits = 64)
    (native : statement.ChildCounts N R) (countError mismatchError : E)
    (later : core.result.Result Unit E)
    (role : Fin 4 → NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (setup : NativeGoldPbsSetupWire.Setup) (st : NativeGoldPbsSetupWire.Statement)
    (proof : NativeGoldPbsHadamardEntry.Proof N R) (execution : NativeGoldPbsHadamardEntry.Execution)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (binding : NativeGoldPbsInnerBinding.Output)
    (bound : (OracleProgram.run (calibratedParentBinding target role setup st proof.sources execution.parent)
      world).run.1 = some binding)
    (ntt : native.ntt.val.length = proof.ntt.val.length)
    (radix : native.decomposition.val.length = proof.decomposition.val.length)
    (counts : statement.wrong_child_counts native 8#usize = ok false)
    (digest : NativeRootMessage.Digest) (observations : List NativeTranscript.Observation)
    (computed : (OracleProgram.run (singleContextProgram singleCodeDescription.row ((parentRoles role) 2))
      world).run = (some digest, observations))
    (mismatch : nativeBootstrapKeyContextRejected digest setup.br.context = true) :
    (do
      let keyResult ← statement.bootstrap_key_context_result (.Ok (nativeProfileDigest digest))
        (nativeProfileDigest setup.br.context) mismatchError
      statement.classical_after_binding (.Ok ()) native 8#usize countError keyResult later) =
      ok (.Err mismatchError) ∧
    (OracleProgram.run (calibratedHadamardEntry target role setup st proof execution choose memory) world).run =
      (.keyRejected binding,
        (OracleProgram.run (calibratedParentBinding target role setup st proof.sources execution.parent) world).run.2 ++
          observations) := by
  have lengths := (parent_child_counts native).1 counts
  have passed : parentChildGate target proof = ok false :=
    (parent_child_gate_exact target proof).2 ⟨ntt.symm.trans lengths.1, radix.symm.trans lengths.2⟩
  refine ⟨?_, calibrated_hadamard_key_rejected target role setup st proof execution choose memory world binding
    bound passed digest observations computed mismatch⟩
  simp [bootstrap_key_context_result_for_digest, mismatch, bind_tc_ok,
    classical_after_binding_exact, lengths.1, lengths.2]

private def runClassicalStages {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (finalStage : Std.Usize) : List Std.Usize → F → Result (core.result.Result Unit E)
  | [], state => do
    let (returned, _) ← call.call_mut state finalStage
    ok returned
  | stage :: remaining, state => do
    let (returned, next) ← call.call_mut state stage
    let control ← core.result.Result.Insts.CoreOpsTry.branch returned
    match control with
    | .Continue _ => runClassicalStages call finalStage remaining next
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame E) residual

/-- The extracted parent threads the state of each successful call into
the next stage and returns the first error. -/
theorem classical_stage_calls_exact {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (state : F) :
    statement.classical_stage_calls call state =
      runClassicalStages call 6#usize [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize] state := by
  rfl

/-- Successful stages carry the actual updated callback state into the
next call, including the state at entry to key switching. -/
def ClassicalStagesSucceeded {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) :
    List Std.Usize → F → F → Prop
  | [], initial, final => initial = final
  | stage :: remaining, initial, final =>
    ∃ next, call.call_mut initial stage = ok (.Ok (), next) ∧
      ClassicalStagesSucceeded call remaining next final

/-- Per-stage correspondence transports the successful prefix in both
directions, with the final native and modeled states still related. -/
theorem classical_stages_correspond {E F S : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (modelStep : S → Std.Usize → Option S) (relates : F → S → Prop)
    (stages : List Std.Usize) (native : F) (model : S) (initial : relates native model)
    (forward : ∀ stage ∈ stages, ∀ state current next, relates state current →
      call.call_mut state stage = ok (.Ok (), next) →
      ∃ later, modelStep current stage = some later ∧ relates next later)
    (backward : ∀ stage ∈ stages, ∀ state current later, relates state current →
      modelStep current stage = some later →
      ∃ next, call.call_mut state stage = ok (.Ok (), next) ∧ relates next later) :
    (∀ reached, ClassicalStagesSucceeded call stages native reached →
      ∃ later, stages.foldlM modelStep model = some later ∧ relates reached later) ∧
    (∀ later, stages.foldlM modelStep model = some later →
      ∃ reached, ClassicalStagesSucceeded call stages native reached ∧ relates reached later) := by
  induction stages generalizing native model with
  | nil =>
    constructor
    · intro reached ran
      change native = reached at ran
      cases ran
      exact ⟨model, rfl, initial⟩
    · intro later ran
      change some model = some later at ran
      cases ran
      exact ⟨native, rfl, initial⟩
  | cons stage remaining ih =>
    have rest state current (related : relates state current) :=
      ih state current related
        (fun index member => forward index (List.mem_cons_of_mem _ member))
        (fun index member => backward index (List.mem_cons_of_mem _ member))
    constructor
    · rintro reached ⟨next, invoked, completed⟩
      obtain ⟨later, advanced, related⟩ := forward stage (List.mem_cons_self) native model next initial invoked
      obtain ⟨result, folded, final⟩ := (rest next later related).1 reached completed
      exact ⟨result, by simpa [List.foldlM_cons, advanced] using folded, final⟩
    · intro result folded
      simp only [List.foldlM_cons] at folded
      cases advanced : modelStep model stage with
      | none => rw [advanced] at folded; contradiction
      | some later =>
        rw [advanced] at folded
        obtain ⟨next, invoked, related⟩ := backward stage (List.mem_cons_self) native model later initial advanced
        obtain ⟨reached, completed, final⟩ := (rest next later related).2 result folded
        exact ⟨reached, ⟨next, invoked, completed⟩, final⟩

private theorem runClassicalStages_acceptance {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (finalStage : Std.Usize) (stages : List Std.Usize) (state : F) :
    runClassicalStages call finalStage stages state = ok (.Ok ()) ↔
      ∃ before after, ClassicalStagesSucceeded call stages state before ∧
        call.call_mut before finalStage = ok (.Ok (), after) := by
  induction stages generalizing state with
  | nil =>
    cases invoked : call.call_mut state finalStage with
    | fail error => simp [runClassicalStages, ClassicalStagesSucceeded, invoked]
    | div => simp [runClassicalStages, ClassicalStagesSucceeded, invoked]
    | ok pair =>
      obtain ⟨returned, updated⟩ := pair
      cases returned with
      | Err error => simp [runClassicalStages, ClassicalStagesSucceeded, invoked]
      | Ok success => cases success; simp [runClassicalStages, ClassicalStagesSucceeded, invoked]
  | cons stage remaining ih =>
    cases invoked : call.call_mut state stage with
    | fail error => simp [runClassicalStages, ClassicalStagesSucceeded, invoked]
    | div => simp [runClassicalStages, ClassicalStagesSucceeded, invoked]
    | ok pair =>
      obtain ⟨returned, updated⟩ := pair
      cases returned with
      | Err error =>
        simp [runClassicalStages, ClassicalStagesSucceeded, invoked,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Ok success =>
        cases success
        simpa [runClassicalStages, ClassicalStagesSucceeded, invoked,
          core.result.Result.Insts.CoreOpsTry.branch] using ih updated

theorem classical_stage_calls_acceptance {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (state : F) :
    statement.classical_stage_calls call state = ok (.Ok ()) ↔
      ∃ before after,
        ClassicalStagesSucceeded call [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize] state before ∧
        call.call_mut before 6#usize = ok (.Ok (), after) := by
  rw [classical_stage_calls_exact, runClassicalStages_acceptance]

private theorem classical_stages_final_state_unique {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (stages : List Std.Usize) (initial left right : F)
    (ranLeft : ClassicalStagesSucceeded call stages initial left)
    (ranRight : ClassicalStagesSucceeded call stages initial right) : left = right := by
  induction stages generalizing initial with
  | nil => exact ranLeft.symm.trans ranRight
  | cons stage remaining ih =>
    obtain ⟨nextLeft, readLeft, tailLeft⟩ := ranLeft
    obtain ⟨nextRight, readRight, tailRight⟩ := ranRight
    have same : nextLeft = nextRight := congrArg Prod.snd (Result.ok.inj (readLeft.symm.trans readRight))
    subst nextRight
    exact ih nextLeft tailLeft tailRight

theorem classical_stage_calls_final_verdict {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (initial reached : F)
    (earlierStages : ClassicalStagesSucceeded call [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize]
      initial reached) :
    statement.classical_stage_calls call initial = ok (.Ok ()) ↔
      ∃ updated, call.call_mut reached 6#usize = ok (.Ok (), updated) := by
  rw [classical_stage_calls_acceptance]
  constructor
  · rintro ⟨other, updated, ran, returned⟩
    have same := classical_stages_final_state_unique call _ initial other reached ran earlierStages
    subst other
    exact ⟨updated, returned⟩
  · rintro ⟨updated, returned⟩
    exact ⟨reached, updated, earlierStages, returned⟩

private theorem runClassicalStages_after_prefix {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (finalStage : Std.Usize) (earlier remaining : List Std.Usize) (initial reached : F)
    (ran : ClassicalStagesSucceeded call earlier initial reached) :
    runClassicalStages call finalStage (earlier ++ remaining) initial =
      runClassicalStages call finalStage remaining reached := by
  induction earlier generalizing initial with
  | nil =>
    change initial = reached at ran
    cases ran
    rfl
  | cons stage previous ih =>
    obtain ⟨next, returned, tail⟩ := ran
    simpa [runClassicalStages, returned, core.result.Result.Insts.CoreOpsTry.branch] using ih next tail

/-- After the entry guards pass, a Hadamard error is the guarded
verifier's result and no later stage is invoked. -/
theorem classical_bound_stage_calls_hadamard_error {N R E F : Type}
    (proof : statement.ChildCounts N R) (countError error : E)
    (stages : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (native updated : F) (nttCount : proof.ntt.val.length = 17)
    (decompositionCount : proof.decomposition.val.length = 2)
    (returned : stages.call_mut native 0#usize = ok (.Err error, updated)) :
    statement.classical_bound_stage_calls stages (.Ok ()) proof 8#usize countError (.Ok ()) native =
      ok (.Err error) := by
  rw [classical_bound_stage_calls_exact]
  simp [nttCount, decompositionCount, classical_stage_calls_exact, runClassicalStages, returned,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- A monomial error is returned without invoking the key-switch callback. -/
theorem classical_stage_calls_monomial_error {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (initial beforeMonomial updated : F) (error : E)
    (earlierStages : ClassicalStagesSucceeded call [0#usize, 1#usize, 2#usize, 3#usize, 4#usize]
      initial beforeMonomial)
    (returned : call.call_mut beforeMonomial 5#usize = ok (.Err error, updated)) :
    statement.classical_stage_calls call initial = ok (.Err error) := by
  rw [classical_stage_calls_exact]
  change runClassicalStages call 6#usize
    ([0#usize, 1#usize, 2#usize, 3#usize, 4#usize] ++ [5#usize]) initial = _
  rw [runClassicalStages_after_prefix call 6#usize _ [5#usize] initial beforeMonomial earlierStages]
  simp [runClassicalStages, returned, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

private def classicalShapeStatus {S E : Type} (shape : core.result.Result S E) : core.result.Result Unit E :=
  match shape with | .Ok _ => .Ok () | .Err error => .Err error

/-- The extracted production result propagation returns the first
failure, including NTT shape construction, or the final key-switch result. -/
theorem classical_stage_results_exact {S E : Type}
    (hadamard : core.result.Result Unit E) (shape : core.result.Result S E)
    (ntt radix accumulator monomial keySwitch : core.result.Result Unit E) :
    statement.classical_stage_results hadamard shape ntt radix accumulator monomial keySwitch =
      ok ([hadamard, classicalShapeStatus shape, ntt, radix, accumulator, monomial].foldr (fun current later =>
        match current with | .Ok () => later | .Err error => .Err error) keySwitch) := by
  cases hadamard with
  | Err error => rfl
  | Ok h =>
    cases h
    cases shape with
    | Err error => rfl
    | Ok _ =>
      cases ntt with
      | Err error => rfl
      | Ok n =>
        cases n
        cases radix with
        | Err error => rfl
        | Ok r =>
          cases r
          cases accumulator with
          | Err error => rfl
          | Ok a =>
            cases a
            cases monomial with
            | Err error => rfl
            | Ok m => cases m; rfl

theorem classical_stage_results_acceptance {S E : Type}
    (hadamard : core.result.Result Unit E) (shape : core.result.Result S E)
    (ntt radix accumulator monomial keySwitch : core.result.Result Unit E) :
    statement.classical_stage_results hadamard shape ntt radix accumulator monomial keySwitch = ok (.Ok ()) ↔
      hadamard = .Ok () ∧ (∃ constructed, shape = .Ok constructed) ∧ ntt = .Ok () ∧ radix = .Ok () ∧
        accumulator = .Ok () ∧ monomial = .Ok () ∧ keySwitch = .Ok () := by
  rw [classical_stage_results_exact]
  cases hadamard <;> cases shape <;> cases ntt <;> cases radix <;> cases accumulator <;> cases monomial <;>
    simp [classicalShapeStatus, List.foldr]

/-- Composing the ordered NTT and radix child results with the extracted
parent dispatch preserves the first error across both loops. -/
theorem classical_stage_child_results_exact {S E : Type}
    (hadamard : core.result.Result Unit E) (shape : core.result.Result S E)
    (ntt radix : List (core.result.Result Unit E))
    (accumulator monomial keySwitch : core.result.Result Unit E) :
    let propagate := fun (current later : core.result.Result Unit E) =>
      match current with | .Ok () => later | .Err error => .Err error
    statement.classical_stage_results hadamard shape (ntt.foldr propagate (.Ok ()))
      (radix.foldr propagate (.Ok ())) accumulator monomial keySwitch =
      ok (([hadamard, classicalShapeStatus shape] ++ ntt ++ radix ++ [accumulator, monomial]).foldr
        propagate keySwitch) := by
  dsimp only
  rw [classical_stage_results_exact]
  let propagate := fun (current later : core.result.Result Unit E) =>
    match current with | .Ok () => later | .Err error => .Err error
  have splice (children : List (core.result.Result Unit E)) (next : core.result.Result Unit E) :
      propagate (children.foldr propagate (.Ok ())) next = children.foldr propagate next := by
    induction children with
    | nil => rfl
    | cons first rest ih =>
      cases first with
      | Ok value => cases value; exact ih
      | Err error => rfl
  simp only [List.foldr_append, List.foldr_cons, List.foldr_nil]
  let tail := propagate accumulator (propagate monomial keySwitch)
  change ok (propagate hadamard (propagate (classicalShapeStatus shape)
      (propagate (ntt.foldr propagate (.Ok ())) (propagate (radix.foldr propagate (.Ok ())) tail)))) =
    ok (propagate hadamard (propagate (classicalShapeStatus shape)
      (ntt.foldr propagate (radix.foldr propagate tail))))
  rw [splice ntt, splice radix]

theorem classical_stage_child_results_acceptance {S E : Type}
    (hadamard : core.result.Result Unit E) (shape : core.result.Result S E)
    (ntt radix : List (core.result.Result Unit E))
    (accumulator monomial keySwitch : core.result.Result Unit E) :
    let propagate := fun (current later : core.result.Result Unit E) =>
      match current with | .Ok () => later | .Err error => .Err error
    statement.classical_stage_results hadamard shape (ntt.foldr propagate (.Ok ()))
      (radix.foldr propagate (.Ok ())) accumulator monomial keySwitch = ok (.Ok ()) ↔
      hadamard = .Ok () ∧ (∃ constructed, shape = .Ok constructed) ∧
        (∀ child ∈ ntt, child = .Ok ()) ∧ (∀ child ∈ radix, child = .Ok ()) ∧
        accumulator = .Ok () ∧ monomial = .Ok () ∧ keySwitch = .Ok () := by
  dsimp only
  rw [classical_stage_results_acceptance]
  let propagate := fun (current later : core.result.Result Unit E) =>
    match current with | .Ok () => later | .Err error => .Err error
  have allSucceeded (children : List (core.result.Result Unit E)) :
      children.foldr propagate (.Ok ()) = .Ok () ↔ ∀ child ∈ children, child = .Ok () := by
    induction children with
    | nil => simp
    | cons first rest ih =>
      cases first with
      | Ok value => cases value; simpa [List.foldr_cons, propagate] using ih
      | Err error => simp [List.foldr_cons, propagate]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    and_congr (allSucceeded ntt) (and_congr (allSucceeded radix) Iff.rfl)

/-- An extracted child-loop step reads the current index and advances by
one on success. A failed child returns its error immediately. -/
theorem classical_child_loop_step {E : Type} (results : Slice (core.result.Result Unit E))
    (range : core.ops.range.Range Std.Usize) (nonempty : range.start.val < range.end.val)
    (bounded : range.end.val ≤ results.val.length) :
    ∃ next : core.ops.range.Range Std.Usize, next.start.val = range.start.val + 1 ∧
      next.end = range.end ∧
      statement.classical_child_loop_loop.body results range =
        ok (match results.val[range.start.val]'(nonempty.trans_le bounded) with
          | .Ok () => .cont next
          | .Err error => .done (.Err error)) := by
  obtain ⟨⟨index, next⟩, fetched, indexEq, startEq, endEq⟩ :=
    WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec range nonempty)
  obtain ⟨child, read, value⟩ := WP.spec_imp_exists
    (Slice.index_usize_spec results range.start (nonempty.trans_le bounded))
  refine ⟨next, startEq, endEq, ?_⟩
  subst index
  simp only [statement.classical_child_loop_loop.body, fetched, bind_tc_ok, read, ← value]
  clear value read
  cases child with
  | Ok value => cases value; rfl
  | Err error => rfl

private theorem classical_child_loop_unfold {E : Type}
    (results : Slice (core.result.Result Unit E)) (range : core.ops.range.Range Std.Usize) :
    statement.classical_child_loop_loop range results =
      match statement.classical_child_loop_loop.body results range with
      | ok (.cont next) => statement.classical_child_loop_loop next results
      | ok (.done value) => ok value
      | fail error => fail error
      | div => div := by
  unfold statement.classical_child_loop_loop
  rw [loop]
  cases statement.classical_child_loop_loop.body results range with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- The extracted loop propagates the first error in the selected range,
and succeeds exactly when it reaches the end without an error. -/
theorem classical_child_loop_range_exact {E : Type}
    (results : Slice (core.result.Result Unit E)) (range : core.ops.range.Range Std.Usize)
    (bounded : range.end.val ≤ results.val.length) :
    statement.classical_child_loop_loop range results =
      ok (((results.val.drop range.start.val).take (range.end.val - range.start.val)).foldr
        (fun current later => match current with | .Ok () => later | .Err error => .Err error)
        (.Ok ())) := by
  rw [classical_child_loop_unfold]
  by_cases nonempty : range.start.val < range.end.val
  · obtain ⟨next, startEq, endEq, step⟩ := classical_child_loop_step results range nonempty bounded
    have inside := nonempty.trans_le bounded
    have count : range.end.val - range.start.val = (next.end.val - next.start.val) + 1 := by
      rw [endEq, startEq]
      omega
    have window : (results.val.drop range.start.val).take (range.end.val - range.start.val) =
        results.val[range.start.val]'inside ::
          (results.val.drop next.start.val).take (next.end.val - next.start.val) := by
      rw [List.drop_eq_getElem_cons inside, count, startEq]
      rfl
    rw [step, window]
    cases results.val[range.start.val]'inside with
    | Ok value =>
      cases value
      exact classical_child_loop_range_exact results next (by rwa [endEq])
    | Err error => rfl
  · obtain ⟨⟨index, next⟩, exhausted, indexEq, _⟩ :=
      WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec range (Nat.le_of_not_gt nonempty))
    subst index
    have count : range.end.val - range.start.val = 0 := by omega
    simp only [statement.classical_child_loop_loop.body, exhausted, bind_tc_ok, count,
      List.take_zero, List.foldr_nil]
termination_by range.end.val - range.start.val
decreasing_by rw [endEq, startEq]; omega

theorem classical_child_loop_exact {E : Type} (copy : core.marker.Copy E)
    (results : Slice (core.result.Result Unit E)) (count : Std.Usize)
    (bounded : count.val ≤ results.val.length) :
    statement.classical_child_loop copy results count =
      ok ((results.val.take count.val).foldr
        (fun current later => match current with | .Ok () => later | .Err error => .Err error)
        (.Ok ())) := by
  have zero : (0#usize : Std.Usize).val = 0 := rfl
  simpa only [zero, Nat.sub_zero, List.drop_zero] using
    classical_child_loop_range_exact results ⟨0#usize, count⟩ bounded

/-- The parent result propagation and the two extracted loops agree on
acceptance for the selected child results. -/
theorem classical_stage_extracted_loops_acceptance {S E : Type} (copy : core.marker.Copy E)
    (hadamard : core.result.Result Unit E) (shape : core.result.Result S E)
    (ntt radix : Slice (core.result.Result Unit E)) (nttCount radixCount : Std.Usize)
    (nttFits : nttCount.val ≤ ntt.val.length) (radixFits : radixCount.val ≤ radix.val.length)
    (accumulator monomial keySwitch : core.result.Result Unit E) :
    (do
      let nttResult ← statement.classical_child_loop copy ntt nttCount
      let radixResult ← statement.classical_child_loop copy radix radixCount
      statement.classical_stage_results hadamard shape nttResult radixResult accumulator monomial keySwitch) =
      ok (.Ok ()) ↔
      hadamard = .Ok () ∧ (∃ constructed, shape = .Ok constructed) ∧
        (∀ child ∈ ntt.val.take nttCount.val, child = .Ok ()) ∧
        (∀ child ∈ radix.val.take radixCount.val, child = .Ok ()) ∧
        accumulator = .Ok () ∧ monomial = .Ok () ∧ keySwitch = .Ok () := by
  simp only [classical_child_loop_exact copy ntt nttCount nttFits,
    classical_child_loop_exact copy radix radixCount radixFits, bind_tc_ok]
  exact classical_stage_child_results_acceptance hadamard shape
    (ntt.val.take nttCount.val) (radix.val.take radixCount.val) accumulator monomial keySwitch

/-- The callback form preserves the updated verifier state when it
continues. An error returns before any subsequent child call. -/
theorem classical_child_calls_step {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (range : core.ops.range.Range Std.Usize) (verify : F)
    (nonempty : range.start.val < range.end.val) :
    ∃ next : core.ops.range.Range Std.Usize, next.start.val = range.start.val + 1 ∧
      next.end = range.end ∧
      statement.classical_child_calls_loop.body call range verify = (do
        let (result, updated) ← call.call_mut verify range.start
        match result with
        | .Ok () => ok (.cont (next, updated))
        | .Err error => ok (.done (.Err error))) := by
  obtain ⟨⟨index, next⟩, fetched, indexEq, startEq, endEq⟩ :=
    WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec range nonempty)
  refine ⟨next, startEq, endEq, ?_⟩
  subst index
  simp only [statement.classical_child_calls_loop.body, fetched, bind_tc_ok]
  cases call.call_mut verify range.start with
  | ok pair =>
    obtain ⟨result, updated⟩ := pair
    cases result with
    | Ok value => cases value; rfl
    | Err error => rfl
  | fail _ | div => rfl

private theorem classical_child_calls_unfold {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (range : core.ops.range.Range Std.Usize) (verify : F) :
    statement.classical_child_calls_loop call range verify =
      match statement.classical_child_calls_loop.body call range verify with
      | ok (.cont (next, updated)) => statement.classical_child_calls_loop call next updated
      | ok (.done value) => ok value
      | fail error => fail error
      | div => div := by
  unfold statement.classical_child_calls_loop
  rw [loop]
  dsimp only
  cases statement.classical_child_calls_loop.body call range verify with
  | ok action =>
    cases action with
    | cont pair => cases pair; rfl
    | done value => rfl
  | fail _ | div => rfl

/-- Sequential child calls with the state returned by each successful call.
The remaining count bounds the recursion and no callback follows an error. -/
def runClassicalChildCalls {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) :
    Nat → Std.Usize → F → Result (core.result.Result Unit E)
  | 0, _, _ => ok (.Ok ())
  | remaining + 1, index, verify => do
    let (result, updated) ← call.call_mut verify index
    match result with
    | .Err error => ok (.Err error)
    | .Ok () =>
      let next ← index + 1#usize
      runClassicalChildCalls call remaining next updated

theorem classical_child_calls_range_exact {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (range : core.ops.range.Range Std.Usize) (verify : F)
    (remaining : Nat) (count : range.end.val - range.start.val = remaining) :
    statement.classical_child_calls_loop call range verify =
      runClassicalChildCalls call remaining range.start verify := by
  induction remaining generalizing range verify with
  | zero =>
    have exhausted : range.end.val ≤ range.start.val := by omega
    obtain ⟨⟨index, next⟩, fetched, indexEq, _⟩ :=
      WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec range exhausted)
    subst index
    rw [classical_child_calls_unfold]
    simp only [statement.classical_child_calls_loop.body, fetched, bind_tc_ok, runClassicalChildCalls]
  | succ remaining ih =>
    have nonempty : range.start.val < range.end.val := by omega
    obtain ⟨next, startEq, endEq, step⟩ := classical_child_calls_step call range verify nonempty
    have nextCount : next.end.val - next.start.val = remaining := by rw [endEq, startEq]; omega
    rw [classical_child_calls_unfold, step, runClassicalChildCalls]
    cases called : call.call_mut verify range.start with
    | ok pair =>
      obtain ⟨result, updated⟩ := pair
      cases result with
      | Err error => rfl
      | Ok success =>
        cases success
        have fits : range.start.val + (1#usize : Std.Usize).val ≤ Usize.max := by scalar_tac
        obtain ⟨nextIndex, added, value⟩ := WP.spec_imp_exists
          (Usize.add_spec (x := range.start) (y := 1#usize) fits)
        have same : nextIndex = next.start := by
          apply UScalar.eq_of_val_eq
          exact value.trans startEq.symm
        subst nextIndex
        simp only [bind_tc_ok, added]
        exact ih next updated nextCount
    | fail _ | div => rfl

theorem classical_child_calls_exact {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (verify : F) (count : Std.Usize) :
    statement.classical_child_calls call verify count =
      runClassicalChildCalls call count.val 0#usize verify :=
  classical_child_calls_range_exact call ⟨0#usize, count⟩ verify count.val
    (Nat.sub_zero count.val)

/-- The batch sampler requests field words before preparing the structured
queries, and only success reaches the response binding and index request. -/
theorem batch_sampling_tail_exact {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F) :
    statement.batch_sampling_tail call native = (do
      let (_, afterField) ← call.call_mut native 0#usize
      let (structured, afterStructured) ← call.call_mut afterField 1#usize
      match structured with
      | .Err error => ok (.Err error)
      | .Ok () =>
        let (_, afterResponses) ← call.call_mut afterStructured 2#usize
        let _ ← call.call_mut afterResponses 3#usize
        ok (.Ok ())) := by
  unfold statement.batch_sampling_tail
  cases call.call_mut native 0#usize with
  | fail _ | div => rfl
  | ok first =>
    obtain ⟨_, afterField⟩ := first
    simp only [bind_tc_ok]
    cases call.call_mut afterField 1#usize with
    | fail _ | div => rfl
    | ok second =>
      obtain ⟨result, _⟩ := second
      cases result with
      | Err _ => rfl
      | Ok value => cases value; rfl

open FormalProof4FHE.HasteBoots in
/-- The extracted sampling segment rejects exactly at the modeled structured
query failure. On success it binds the responses and makes the index request,
leaving the distinct-count decision to the following guard. -/
theorem batch_sampling_tail_after_field {E F : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (geometry : NativeBrakedownParameters.Geometry) (binding : NativeGoldBatchBinding.Bound)
    (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (native afterField afterStructured : F) (structuredError : E)
    (field : call.call_mut native 0#usize = ok (.Ok (), afterField))
    (structured : call.call_mut afterField 1#usize = ok
      ((match NativeGoldBatchColumns.structured ctx.parameters binding.queries with
        | none => .Err structuredError
        | some _ => .Ok ()), afterStructured))
    (sampling : ∀ weights, NativeGoldBatchColumns.structured ctx.parameters binding.queries = some weights →
      ∃ afterResponses afterIndices,
        call.call_mut afterStructured 2#usize = ok (.Ok (), afterResponses) ∧
        call.call_mut afterResponses 3#usize = ok (.Ok (), afterIndices)) :
    statement.batch_sampling_tail call native = ok
      (match (OracleProgram.run (NativeGoldBatchColumns.afterField NativeGoldBlockCode.description
        ctx.parameters ctx.opening geometry binding (.finished state next)) world).run.1 with
      | .rejected .structured _ => .Err structuredError
      | _ => .Ok ()) := by
  rw [batch_sampling_tail_exact]
  simp only [field, bind_tc_ok, structured, NativeGoldBatchColumns.run_afterField]
  cases computed : NativeGoldBatchColumns.structured ctx.parameters binding.queries with
  | none => rfl
  | some weights =>
    obtain ⟨afterResponses, afterIndices, responses, indices⟩ := sampling weights computed
    simp only [responses, indices, bind_tc_ok]
    cases (OracleProgram.run (NativeIndexRequest.request
      (NativeGoldBatchOpening.bindResponses next ctx.opening) NativeGoldBatchColumns.label
      (NativeGoldBlockCode.description.row.blocks ctx.parameters.code) ctx.parameters.queries) world).run.1 with
    | none => rfl
    | some sample =>
      by_cases count : ctx.opening.columns.val.length = sample.indices.length <;> simp [count]

open FormalProof4FHE.HasteBoots in
/-- After a successful draw, the extracted distinct-count guard and the
modeled column stage make the same decision about dispatching workers. -/
theorem batch_sampling_distinct_guard_exact {E F : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (geometry : NativeBrakedownParameters.Geometry) (binding : NativeGoldBatchBinding.Bound)
    (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (native : F) (countError : E)
    (weights : List (List NativeFieldRepresentation.GoldWord)) (sample : NativeIndexRequest.Result)
    (structured : NativeGoldBatchColumns.structured ctx.parameters binding.queries = some weights)
    (drawn : (OracleProgram.run (NativeIndexRequest.request (NativeGoldBatchOpening.bindResponses next ctx.opening)
      NativeGoldBatchColumns.label (NativeGoldBlockCode.description.row.blocks ctx.parameters.code)
      ctx.parameters.queries) world).run.1 = some sample)
    (sampled : statement.batch_sampling_tail call native = ok (.Ok ())) :
    (show Result (core.result.Result Unit E) from do
      let status ← statement.batch_sampling_tail call native
      match status with
      | .Err error => ok (.Err error)
      | .Ok () =>
        let rejected ← batchNativeColumnCountMismatch target ctx next world sample drawn
        ok (if rejected then .Err countError else .Ok ())) =
      ok (match (OracleProgram.run (NativeGoldBatchColumns.afterField NativeGoldBlockCode.description
        ctx.parameters ctx.opening geometry binding (.finished state next)) world).run.1 with
        | .columns _ _ _ _ _ => .Ok ()
        | _ => .Err countError) := by
  simp only [sampled, bind_tc_ok, batchNativeColumnCountMismatch, batch_column_count_mismatch_exact,
    Usize.ofNatCore_val_eq, NativeGoldBatchColumns.run_afterField, structured, drawn]
  by_cases same : ctx.opening.columns.val.length = sample.indices.length
  · simp [same]
  · have mismatch : sample.indices.length ≠ ctx.opening.columns.val.length := Ne.symm same
    simp [same, mismatch]

open FormalProof4FHE.HasteBoots in
/-- The extracted count comparison reads the length of the actual
sort-and-deduplicate return, which is the model's distinct draw count. -/
theorem batch_atomic_sort_dedup_count_exact {S D : Type} (target : System.Platform.numBits = 64)
    (chunks : List (Array Std.U8 8#usize)) (domain : Std.Usize) (positive : 0 < domain.val)
    (draws sorted selected : alloc.vec.Vec Std.Usize) (columns : Std.Usize)
    (sort : core.ops.function.FnOnce S (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize))
    (dedup : core.ops.function.FnOnce D (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize))
    (sortState : S) (dedupState : D)
    (decoded : List.Forall₂ (fun bytes index => statement.batch_atomic_index_word bytes domain = ok index)
      chunks draws.val)
    (sortRun : sort.call_once sortState draws = ok sorted)
    (permuted : sorted.val.Perm draws.val)
    (dedupRun : dedup.call_once dedupState sorted = ok selected)
    (ascending : (selected.val.map UScalar.val).Pairwise (· < ·))
    (retained : ∀ index, index ∈ selected.val ↔ index ∈ sorted.val) :
    (do
      let output ← statement.batch_atomic_sort_dedup sort dedup draws sortState dedupState
      statement.batch_column_count_mismatch output.len columns) =
    ok (decide ((NativeIndexRequest.distinct (NativeIndexRequest.ordered domain.val chunks.length
      (chunks.flatMap (fun bytes => bytes.val.map wireByte)))).length ≠ columns.val)) := by
  obtain ⟨returned, indices⟩ := batch_atomic_sort_dedup_exact target chunks domain positive draws sorted selected
    sort dedup sortState dedupState decoded sortRun permuted dedupRun ascending retained
  have count := congrArg List.length indices
  simp only [List.length_map] at count
  simp only [returned, bind_tc_ok, batch_column_count_mismatch_exact, alloc.vec.Vec.len_val,
    alloc.vec.Vec.length, count]

open FormalProof4FHE.HasteBoots in
/-- The worklist returned by the extracted decoder and sorting tail is the
actual response-bound sample, even when its count fails the next guard. -/
theorem batch_atomic_sort_dedup_of_index_request {S D : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (next : NativeTranscript.Transcript) (sample : NativeIndexRequest.Result)
    (drawn : (OracleProgram.run (NativeIndexRequest.request (NativeGoldBatchOpening.bindResponses next ctx.opening)
      NativeGoldBatchColumns.label ctx.parameters.code.blocks ctx.parameters.queries) world).run.1 = some sample)
    (chunks : List (Array Std.U8 8#usize)) (domain : Std.Usize) (positive : 0 < domain.val)
    (domainAt : domain.val = ctx.parameters.code.blocks.val)
    (countAt : chunks.length = ctx.parameters.queries.val)
    (replyAt : chunks.flatMap (fun bytes => bytes.val.map wireByte) =
      InputIndexedOracle.bytes world (NativeTranscript.requestInput
        (NativeIndexRequest.prepare (NativeGoldBatchOpening.bindResponses next ctx.opening) ctx.parameters.code.blocks)
        NativeGoldBatchColumns.label (ctx.parameters.queries.val * 8)) 0 (ctx.parameters.queries.val * 8))
    (draws sorted selected : alloc.vec.Vec Std.Usize)
    (sort : core.ops.function.FnOnce S (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize))
    (dedup : core.ops.function.FnOnce D (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize))
    (sortState : S) (dedupState : D)
    (decoded : List.Forall₂ (fun bytes index => statement.batch_atomic_index_word bytes domain = ok index)
      chunks draws.val)
    (sortRun : sort.call_once sortState draws = ok sorted)
    (permuted : sorted.val.Perm draws.val)
    (dedupRun : dedup.call_once dedupState sorted = ok selected)
    (ascending : (selected.val.map UScalar.val).Pairwise (· < ·))
    (retained : ∀ index, index ∈ selected.val ↔ index ∈ sorted.val) :
    statement.batch_atomic_sort_dedup sort dedup draws sortState dedupState = ok selected ∧
      selected.val.map UScalar.val = sample.indices := by
  obtain ⟨returned, indices⟩ := batch_atomic_sort_dedup_exact target chunks domain positive draws sorted selected
    sort dedup sortState dedupState decoded sortRun permuted dedupRun ascending retained
  let parent := NativeGoldBatchOpening.bindResponses next ctx.opening
  have valid := NativeIndexRequest.accepted_check parent NativeGoldBatchColumns.label
    ctx.parameters.code.blocks ctx.parameters.queries world sample drawn
  have requested := NativeIndexRequest.run_request parent NativeGoldBatchColumns.label
    ctx.parameters.code.blocks ctx.parameters.queries world valid
  rw [requested] at drawn
  rw [domainAt, countAt, replyAt] at indices
  exact ⟨returned, indices.trans (congrArg NativeIndexRequest.Result.indices (Option.some.inj drawn))⟩

/-- The extracted batch finish runs the original-claim loop only after Rayon succeeds. -/
theorem batch_finish_tail_exact {E F : Type}
    (workers : core.result.Result Unit E)
    (checkClaim : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (count : Std.Usize) :
    statement.batch_finish_tail checkClaim workers native count =
      match workers with
      | .Err error => ok (.Err error)
      | .Ok _ => statement.classical_child_calls checkClaim native count := by
  cases workers with
  | Err _ => rfl
  | Ok value => cases value; rfl

/-- The extracted NTT tail runs the coefficient opening before the
evaluation opening, passing the updated callback state and preserving errors. -/
theorem ntt_opening_tail_exact {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F) :
    statement.ntt_opening_tail call native = statement.classical_child_calls call native 2#usize := by
  have increment (i j : Std.Usize) (same : i.val + (1#usize : Std.Usize).val = j.val) :
      i + 1#usize = ok j := by
    have fits : i.val + (1#usize : Std.Usize).val ≤ Std.Usize.max := by rw [same]; scalar_tac
    obtain ⟨next, added, value⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := i) (y := 1#usize) fits)
    have congruent : next = j := UScalar.eq_of_val_eq (value.trans same)
    exact congruent ▸ added
  rw [classical_child_calls_exact]
  change statement.ntt_opening_tail call native = runClassicalChildCalls call 2 0#usize native
  rw [statement.ntt_opening_tail, runClassicalChildCalls]
  cases first : call.call_mut native 0#usize with
  | fail _ | div => rfl
  | ok pair =>
    obtain ⟨returned, updated⟩ := pair
    cases returned with
    | Err _ => rfl
    | Ok success =>
      cases success
      have next := increment 0#usize 1#usize rfl
      simp only [bind_tc_ok, next, runClassicalChildCalls]
      cases call.call_mut updated 1#usize with
      | fail _ | div => rfl
      | ok pair =>
        obtain ⟨returned, updated⟩ := pair
        cases returned with
        | Err _ => rfl
        | Ok success =>
          cases success
          have next := increment 1#usize 2#usize rfl
          rw [next]
          rfl

/-- The callback form preserves the updated verifier state when it
continues. An error returns before any subsequent child call. -/
private theorem classical_child_handoff_step {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (range : core.ops.range.Range Std.Usize) (verify : F)
    (nonempty : range.start.val < range.end.val) :
    ∃ next : core.ops.range.Range Std.Usize, next.start.val = range.start.val + 1 ∧
      next.end = range.end ∧
      statement.classical_child_handoff_loop.body call range verify = (do
        let (result, updated) ← call.call_mut verify range.start
        match result with
        | .Ok () => ok (.cont (next, updated))
        | .Err error => ok (.done (.Err error))) := by
  obtain ⟨⟨index, next⟩, fetched, indexEq, startEq, endEq⟩ :=
    WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec range nonempty)
  refine ⟨next, startEq, endEq, ?_⟩
  subst index
  simp only [statement.classical_child_handoff_loop.body, fetched, bind_tc_ok]
  cases call.call_mut verify range.start with
  | ok pair =>
    obtain ⟨result, updated⟩ := pair
    cases result with
    | Ok value => cases value; rfl
    | Err error => rfl
  | fail _ | div => rfl

private theorem classical_child_handoff_unfold {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (range : core.ops.range.Range Std.Usize) (verify : F) :
    statement.classical_child_handoff_loop call range verify =
      match statement.classical_child_handoff_loop.body call range verify with
      | ok (.cont (next, updated)) => statement.classical_child_handoff_loop call next updated
      | ok (.done value) => ok value
      | fail error => fail error
      | div => div := by
  unfold statement.classical_child_handoff_loop
  rw [loop]
  dsimp only
  cases statement.classical_child_handoff_loop.body call range verify with
  | ok action =>
    cases action with
    | cont pair => cases pair; rfl
    | done value => rfl
  | fail _ | div => rfl

/-- Sequential child calls with the state returned by each successful call.
The remaining count bounds the recursion and no callback follows an error. -/
def runClassicalChildHandoff {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) :
    Nat → Std.Usize → F → Result (core.result.Result F E)
  | 0, _, state => ok (.Ok state)
  | remaining + 1, index, verify => do
    let (result, updated) ← call.call_mut verify index
    match result with
    | .Err error => ok (.Err error)
    | .Ok () =>
      let next ← index + 1#usize
      runClassicalChildHandoff call remaining next updated

private theorem classical_child_handoff_range_exact {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (range : core.ops.range.Range Std.Usize) (verify : F)
    (remaining : Nat) (count : range.end.val - range.start.val = remaining) :
    statement.classical_child_handoff_loop call range verify =
      runClassicalChildHandoff call remaining range.start verify := by
  induction remaining generalizing range verify with
  | zero =>
    have exhausted : range.end.val ≤ range.start.val := by omega
    obtain ⟨⟨index, next⟩, fetched, indexEq, _⟩ :=
      WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec range exhausted)
    subst index
    rw [classical_child_handoff_unfold]
    simp only [statement.classical_child_handoff_loop.body, fetched, bind_tc_ok, runClassicalChildHandoff]
  | succ remaining ih =>
    have nonempty : range.start.val < range.end.val := by omega
    obtain ⟨next, startEq, endEq, step⟩ := classical_child_handoff_step call range verify nonempty
    have nextCount : next.end.val - next.start.val = remaining := by rw [endEq, startEq]; omega
    rw [classical_child_handoff_unfold, step, runClassicalChildHandoff]
    cases called : call.call_mut verify range.start with
    | ok pair =>
      obtain ⟨result, updated⟩ := pair
      cases result with
      | Err error => rfl
      | Ok success =>
        cases success
        have fits : range.start.val + (1#usize : Std.Usize).val ≤ Usize.max := by scalar_tac
        obtain ⟨nextIndex, added, value⟩ := WP.spec_imp_exists
          (Usize.add_spec (x := range.start) (y := 1#usize) fits)
        have same : nextIndex = next.start := by
          apply UScalar.eq_of_val_eq
          exact value.trans startEq.symm
        subst nextIndex
        simp only [bind_tc_ok, added]
        exact ih next updated nextCount
    | fail _ | div => rfl

theorem classical_child_handoff_exact {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (verify : F) (count : Std.Usize) :
    statement.classical_child_handoff call verify count =
      runClassicalChildHandoff call count.val 0#usize verify :=
  classical_child_handoff_range_exact call ⟨0#usize, count⟩ verify count.val
    (Nat.sub_zero count.val)

/-- Exposing the final child state preserves the original Rust loop's
observable result, including the first error. -/
theorem classical_child_handoff_verdict {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (native : F) (count : Std.Usize) :
    (do
      let returned ← statement.classical_child_handoff call native count
      ok (match returned with | .Ok _ => .Ok () | .Err error => .Err error)) =
        statement.classical_child_calls call native count := by
  rw [classical_child_handoff_exact, classical_child_calls_exact]
  have compare (remaining : Nat) (index : Std.Usize) (state : F) :
      (do
        let returned ← runClassicalChildHandoff call remaining index state
        ok (match returned with | .Ok _ => .Ok () | .Err error => .Err error)) =
          runClassicalChildCalls call remaining index state := by
    induction remaining generalizing index state with
    | zero => rfl
    | succ remaining ih =>
      simp only [runClassicalChildHandoff, runClassicalChildCalls]
      cases call.call_mut state index with
      | fail error => simp
      | div => simp
      | ok pair =>
        obtain ⟨result, updated⟩ := pair
        cases result with
        | Err error => simp
        | Ok success =>
          cases success
          cases index + 1#usize with
          | fail error => simp
          | div => simp
          | ok next =>
            simp only [bind_tc_ok]
            exact ih next updated
  exact compare count.val 0#usize native

/-- A loop with exactly one child returns the same result as calling
that child directly at index zero. -/
theorem classical_child_calls_one_exact {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F) :
    statement.classical_child_calls call native 1#usize =
      (do
        let (result, _) ← call.call_mut native 0#usize
        ok result) := by
  rw [classical_child_calls_exact]
  change runClassicalChildCalls call 1 0#usize native = _
  simp only [runClassicalChildCalls]
  cases call.call_mut native 0#usize with
  | ok pair =>
    obtain ⟨result, updated⟩ := pair
    cases result with
    | Err error => rfl
    | Ok value =>
      cases value
      obtain ⟨next, added, _⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
      simp [bind_tc_ok, added]
  | fail _ | div => rfl

/-- When the earlier stages succeed, the extracted parent returns the
final child verdict. The child result carries either success or the Rust error. -/
theorem classical_stage_final_child_acceptance {S E F : Type} (shape : S)
    (child : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (status : core.result.Result Unit E)
    (returned : statement.classical_child_calls child native 1#usize = ok status) :
    statement.classical_stage_results (.Ok ()) (.Ok shape) (.Ok ()) (.Ok ()) (.Ok ()) (.Ok ()) status =
      ok (.Ok ()) ↔ statement.classical_child_calls child native 1#usize = ok (.Ok ()) := by
  rw [returned, classical_stage_results_exact]
  rfl

open NativeGoldNttRelationOpenings in
/-- Relate each native batch return and transcript handoff to the modeled opening step. -/
def NttBatchOpeningCallbackAgreement {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (tables : NativeGoldBlockCode.Tables) (query : NativePrefixCodec.Vector NativeGoldPcsWire.Query)
    (fieldFuel : Nat) (choose : NativeGoldBatchPcsProgram.Scheduler M) (workerFuel : Nat)
    (world : InputIndexedOracle.World) (represents : F → List Item → Progress M → Prop) : Prop :=
    ∀ word native (item : Item) rest before,
      represents native (item :: rest) before →
      let child : Call := ⟨word.val, item.1.1, query, item.1.2, item.2⟩
      let outcome := (OracleProgram.run (NativeGoldBatchPcsProgram.program
        (child.context tables fieldFuel before.parent) choose workerFuel before.memory) world).run.1
      match advance before child outcome with
      | none => ∃ error updated, call.call_mut native word = ok (.Err error, updated)
      | some after => ∃ updated, call.call_mut native word = ok (.Ok (), updated) ∧
        represents updated rest after

open NativeGoldNttRelationOpenings in
private theorem ntt_batch_opening_trace_acceptance {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (tables : NativeGoldBlockCode.Tables) (query : NativePrefixCodec.Vector NativeGoldPcsWire.Query)
    (fieldFuel : Nat) (choose : NativeGoldBatchPcsProgram.Scheduler M) (workerFuel : Nat)
    (world : InputIndexedOracle.World) (represents : F → List Item → Progress M → Prop)
    (agree : NttBatchOpeningCallbackAgreement call tables query fieldFuel choose workerFuel world represents)
    {index items before result log}
    (trace : Trace tables query fieldFuel choose workerFuel world index items before result log) :
    ∀ (word : Std.Usize) native, word.val = index →
      index + items.length ≤ Usize.max → represents native items before →
      (runClassicalChildCalls call items.length word native = ok (.Ok ()) ↔
        ∃ after, result = .done after) := by
  unfold NttBatchOpeningCallbackAgreement at agree
  induction trace with
  | done index before =>
    intro word native atIndex fits related
    simp [runClassicalChildCalls]
  | stopped index item rest before outcome log executed rejected =>
    intro word native atIndex fits related
    have current := agree word native item rest before related
    dsimp only at current
    rw [atIndex, executed, rejected] at current
    obtain ⟨error, updated, called⟩ := current
    simp [runClassicalChildCalls, called, bind_tc_ok]
  | passed index item rest before after outcome log result later executed advanced tail ih =>
    intro word native atIndex fits related
    have current := agree word native item rest before related
    dsimp only at current
    rw [atIndex, executed, advanced] at current
    obtain ⟨updated, called, relatedTail⟩ := current
    have one : (1#usize : Std.Usize).val = 1 := rfl
    obtain ⟨next, added, nextValue⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := word) (y := 1#usize) (by simp only [one, atIndex, List.length_cons] at *; omega))
    simp only [one, atIndex] at nextValue
    simp only [List.length_cons, runClassicalChildCalls, called, bind_tc_ok, added]
    exact ih next updated nextValue (by simp only [List.length_cons] at fits; omega) relatedTail

open NativeGoldNttRelationOpenings in
/-- Per-batch native agreement gives the extracted NTT tail exactly the
success verdict of the checked coefficient and evaluation trace. -/
theorem ntt_opening_tail_acceptance {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (tables : NativeGoldBlockCode.Tables) (query : NativePrefixCodec.Vector NativeGoldPcsWire.Query)
    (fieldFuel : Nat) (choose : NativeGoldBatchPcsProgram.Scheduler M) (workerFuel : Nat)
    (world : InputIndexedOracle.World) (represents : F → List Item → Progress M → Prop)
    (agree : NttBatchOpeningCallbackAgreement call tables query fieldFuel choose workerFuel world represents)
    (coefficient evaluation : Item) (before : Progress M)
    (result : NativeGoldNttRelationOpenings.Result M) (log : List NativeTranscript.Observation)
    (trace : Trace tables query fieldFuel choose workerFuel world 0 [coefficient, evaluation] before result log)
    (related : represents native [coefficient, evaluation] before) :
    statement.ntt_opening_tail call native = ok (.Ok ()) ↔ ∃ after, result = .done after := by
  rw [ntt_opening_tail_exact, classical_child_calls_exact]
  exact ntt_batch_opening_trace_acceptance call tables query fieldFuel choose workerFuel world
    represents agree trace 0#usize native rfl (by scalar_tac) related

open NativeGoldNttRelationOpenings in
/-- An exact callback return, a verified verdict, and the successful
state handoff suffice for every iteration of the ordered PCS loop. -/
theorem ntt_batch_opening_agreement_of_verdict {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (tables : NativeGoldBlockCode.Tables) (query : NativePrefixCodec.Vector NativeGoldPcsWire.Query)
    (fieldFuel : Nat) (choose : NativeGoldBatchPcsProgram.Scheduler M) (workerFuel : Nat)
    (world : InputIndexedOracle.World) (represents : F → List Item → Progress M → Prop)
    (checks : ∀ word native (item : Item) rest before, represents native (item :: rest) before →
      let opening : Call := ⟨word.val, item.1.1, query, item.1.2, item.2⟩
      let outcome := (OracleProgram.run (NativeGoldBatchPcsProgram.program
        (opening.context tables fieldFuel before.parent) choose workerFuel before.memory) world).run.1
      let step := advance before opening outcome
      ∃ returned updated, call.call_mut native word = ok (returned, updated) ∧
        (returned = .Ok () ↔ step.isSome = true) ∧
        (∀ after, step = some after → represents updated rest after)) :
    NttBatchOpeningCallbackAgreement call tables query fieldFuel choose workerFuel world represents := by
  intro word native item rest before related
  obtain ⟨returned, updated, called, verdict, handoff⟩ := checks word native item rest before related
  dsimp only at verdict handoff ⊢
  split
  next failed =>
    cases returned with
    | Ok value => cases value; exact False.elim (by simpa [failed] using verdict.mp rfl)
    | Err error => exact ⟨error, updated, called⟩
  next after advanced =>
    have accepted := verdict.mpr (by simp [advanced])
    exact ⟨updated, by simpa only [accepted] using called, handoff after advanced⟩

open NativeGoldNttRelationOpenings in
/-- After NTT sampling, the extracted opening tail agrees with the
canonical relation program, including a rejection at either batch. -/
theorem ntt_opening_tail_program_acceptance {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M)
    (work : NativeGoldNttRelationSampling.Prepared)
    (sampled : (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work)
    (represents : F → List Item → Progress M → Prop)
    (agree : NttBatchOpeningCallbackAgreement call ctx.tables work.obligations.queries
      ctx.fieldFuel choose ctx.workerFuel world represents)
    (related : represents native (NativeGoldNttRelationProgram.items ctx work)
      ⟨work.compression.parent, memory, []⟩) :
    statement.ntt_opening_tail call native = ok (.Ok ()) ↔
      ∃ after, (OracleProgram.run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 =
        .verification work (.done after) := by
  have trace := NativeGoldNttRelationOpenings.loop_trace ctx.tables work.obligations.queries
    ctx.fieldFuel choose ctx.workerFuel 0 (NativeGoldNttRelationProgram.items ctx work)
    ⟨work.compression.parent, memory, []⟩ world
  have accepted := ntt_opening_tail_acceptance call native ctx.tables work.obligations.queries
    ctx.fieldFuel choose ctx.workerFuel world represents agree
    ((ctx.coefficients, work.obligations.coefficients), ctx.proof.coefficientOpening)
    ((ctx.evaluations, work.obligations.evaluations), ctx.proof.evaluationOpening)
    ⟨work.compression.parent, memory, []⟩ _ _ trace related
  simpa only [NativeGoldNttRelationProgram.program, NativeGoldNttRelationProgram.openings,
    OracleProgram.run_bind, ObservationReplay.run_bind, sampled, OracleProgram.run,
    CanonicalTranscriptSampler.run_pure, NativeGoldNttRelationProgram.Outcome.verification.injEq, true_and]
    using accepted

open NativeGoldPbsNttLoop in
/-- The native callback and the Lean NTT child agree on rejection or on
the state and remaining operands carried into the next iteration. -/
def NttChildCallbackAgreement {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (tables : NativeGoldBlockCode.Tables) (shape : NativeGoldNttRelationWire.Shape)
    (fieldFuel : Nat) (choose : NativeGoldBatchPcsProgram.Scheduler M) (workerFuel : Nat)
    (world : InputIndexedOracle.World) (represents : F → List Item → Progress M → Prop) : Prop :=
    ∀ word native (item : Item) rest before,
      represents native (item :: rest) before →
      let child : Call := ⟨word.val, item.1.1, item.1.2, item.2⟩
      let outcome := (OracleProgram.run (NativeGoldNttRelationProgram.program
        (child.context tables shape fieldFuel workerFuel before.parent) choose before.memory) world).run.1
      match advance before child outcome with
      | none => ∃ error updated, call.call_mut native word = ok (.Err error, updated)
      | some after => ∃ updated, call.call_mut native word = ok (.Ok (), updated) ∧
        represents updated rest after

open NativeGoldPbsNttLoop in
/-- Per-child agreement gives the same verdict on the entire ordered trace. -/
theorem classical_child_calls_ntt_trace_acceptance {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (tables : NativeGoldBlockCode.Tables) (shape : NativeGoldNttRelationWire.Shape)
    (fieldFuel : Nat) (choose : NativeGoldBatchPcsProgram.Scheduler M) (workerFuel : Nat)
    (world : InputIndexedOracle.World) (represents : F → List Item → Progress M → Prop)
    (agree : NttChildCallbackAgreement call tables shape fieldFuel choose workerFuel world represents)
    {index items before result log}
    (trace : Trace tables shape fieldFuel choose workerFuel world index items before result log) :
    ∀ (word : Std.Usize) native, word.val = index →
      index + items.length ≤ Usize.max → represents native items before →
      (runClassicalChildCalls call items.length word native = ok (.Ok ()) ↔
        ∃ after, result = .done after) := by
  unfold NttChildCallbackAgreement at agree
  induction trace with
  | done index before =>
    intro word native atIndex fits related
    simp [runClassicalChildCalls]
  | stopped index item rest before outcome log executed rejected =>
    intro word native atIndex fits related
    have current := agree word native item rest before related
    dsimp only at current
    rw [atIndex, executed, rejected] at current
    obtain ⟨error, updated, called⟩ := current
    simp [runClassicalChildCalls, called, bind_tc_ok]
  | passed index item rest before after outcome log result later executed advanced tail ih =>
    intro word native atIndex fits related
    have current := agree word native item rest before related
    dsimp only at current
    rw [atIndex, executed, advanced] at current
    obtain ⟨updated, called, relatedTail⟩ := current
    have one : (1#usize : Std.Usize).val = 1 := rfl
    obtain ⟨next, added, nextValue⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := word) (y := 1#usize) (by simp only [one, atIndex, List.length_cons] at *; omega))
    simp only [one, atIndex] at nextValue
    simp only [List.length_cons, runClassicalChildCalls, called, bind_tc_ok, added]
    exact ih next updated nextValue (by simp only [List.length_cons] at fits; omega) relatedTail

open NativeGoldPbsNttLoop in
/-- The ordered NTT trace preserves the callback state at the stage boundary
and propagates a rejected child without a successful handoff. -/
theorem classical_child_handoff_ntt_trace {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (tables : NativeGoldBlockCode.Tables) (shape : NativeGoldNttRelationWire.Shape)
    (fieldFuel : Nat) (choose : NativeGoldBatchPcsProgram.Scheduler M) (workerFuel : Nat)
    (world : InputIndexedOracle.World) (represents : F → List Item → Progress M → Prop)
    (agree : NttChildCallbackAgreement call tables shape fieldFuel choose workerFuel world represents)
    {index items before result log}
    (trace : Trace tables shape fieldFuel choose workerFuel world index items before result log) :
    ∀ (word : Std.Usize) native, word.val = index →
      index + items.length ≤ Usize.max → represents native items before →
      match (generalizing := false) result with
      | .done after => ∃ updated,
          runClassicalChildHandoff call items.length word native = ok (.Ok updated) ∧
          represents updated [] after
      | .stopped .. => ∃ error, runClassicalChildHandoff call items.length word native = ok (.Err error) := by
  unfold NttChildCallbackAgreement at agree
  induction trace with
  | done index before =>
    intro word native atIndex fits related
    exact ⟨native, rfl, related⟩
  | stopped index item rest before outcome log executed rejected =>
    intro word native atIndex fits related
    have current := agree word native item rest before related
    dsimp only at current
    rw [atIndex, executed, rejected] at current
    obtain ⟨error, updated, called⟩ := current
    exact ⟨error, by simp [runClassicalChildHandoff, called, bind_tc_ok]⟩
  | passed index item rest before after outcome log result later executed advanced tail ih =>
    intro word native atIndex fits related
    have current := agree word native item rest before related
    dsimp only at current
    rw [atIndex, executed, advanced] at current
    obtain ⟨updated, called, relatedTail⟩ := current
    have one : (1#usize : Std.Usize).val = 1 := rfl
    obtain ⟨next, added, nextValue⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := word) (y := 1#usize) (by simp only [one, atIndex, List.length_cons] at *; omega))
    simp only [one, atIndex] at nextValue
    simp only [List.length_cons, runClassicalChildHandoff, called, bind_tc_ok, added]
    have tailProof := ih next updated nextValue (by simp only [List.length_cons] at fits; omega) relatedTail
    cases result <;> exact tailProof

open NativeGoldPbsNttLoop in
theorem classical_child_calls_ntt_acceptance {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (tables : NativeGoldBlockCode.Tables) (shape : NativeGoldNttRelationWire.Shape)
    (fieldFuel : Nat) (choose : NativeGoldBatchPcsProgram.Scheduler M) (workerFuel : Nat)
    (world : InputIndexedOracle.World) (represents : F → List Item → Progress M → Prop)
    (agree : NttChildCallbackAgreement call tables shape fieldFuel choose workerFuel world represents)
    (native : F) (count : Std.Usize) (items : List Item) (before : Progress M)
    (length : items.length = count.val) (related : represents native items before) :
    statement.classical_child_calls call native count = ok (.Ok ()) ↔
      ∃ after, (OracleProgram.run (loop tables shape fieldFuel choose workerFuel 0 items before)
        world).run.1 = .done after := by
  rw [classical_child_calls_exact, ← length]
  have fits : 0 + items.length ≤ Usize.max := by rw [length]; scalar_tac
  exact classical_child_calls_ntt_trace_acceptance call tables shape fieldFuel choose workerFuel
    world represents agree (loop_trace tables shape fieldFuel choose workerFuel 0 items before world)
    0#usize native rfl fits related

open ConstructedGoldClassicalNttEntry in
/-- The parent's NTT child loop returns the transcript and callback state
corresponding to the modeled progress after all seventeen children. -/
theorem classical_parent_ntt_child_handoff {R E F M : Type}
    (target : System.Platform.numBits = 64) (ctx : Context R M) (prior : Prefix M)
    (memory : M) (world : InputIndexedOracle.World) (shape : NativeGoldNttRelationWire.Shape)
    (hadamard : (OracleProgram.run (prefixProgram ctx memory) world).run.1 = prior.outcome)
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (represents : F → List NativeGoldPbsNttLoop.Item → NativeGoldPbsNttLoop.Progress M → Prop)
    (agree : NttChildCallbackAgreement call ctx.runtime.tables shape ctx.runtime.fieldFuel ctx.batch
      ctx.runtime.workerFuel world represents)
    (related : represents native (items ctx) ⟨prior.progress.parent, prior.progress.memory, []⟩) :
    match (OracleProgram.run (tailProgram ctx prior shape) world).run.1 with
    | .done progress => ∃ updated,
        statement.classical_child_handoff call native 17#usize = ok (.Ok updated) ∧
        represents updated [] progress
    | .stopped .. => ∃ error, statement.classical_child_handoff call native 17#usize = ok (.Err error) := by
  have length := (calibrated_ntt_operands_from_hadamard target ctx memory prior world hadamard).2
  have count : (17#usize : Std.Usize).val = (items ctx).length := length.symm
  have fits : 0 + (items ctx).length ≤ Usize.max := by rw [← count]; scalar_tac
  have threaded := classical_child_handoff_ntt_trace call ctx.runtime.tables shape ctx.runtime.fieldFuel
    ctx.batch ctx.runtime.workerFuel world represents agree
    (NativeGoldPbsNttLoop.loop_trace ctx.runtime.tables shape ctx.runtime.fieldFuel ctx.batch
      ctx.runtime.workerFuel 0 (items ctx) ⟨prior.progress.parent, prior.progress.memory, []⟩ world)
    0#usize native rfl fits related
  simpa only [classical_child_handoff_exact, count, tailProgram] using threaded

open ConstructedGoldClassicalNttEntry in
/-- The parent's seventeen NTT calls use the recorded Hadamard state and
the constructed shape. The call loop accepts exactly when the stage completes. -/
theorem classical_parent_ntt_handoff_acceptance {R E F M : Type}
    (target : System.Platform.numBits = 64) (ctx : Context R M) (prior : Prefix M)
    (memory : M) (world : InputIndexedOracle.World) (shape : NativeGoldNttRelationWire.Shape)
    (hadamard : (OracleProgram.run (prefixProgram ctx memory) world).run.1 = prior.outcome)
    (shapeAt : calibratedNttConstruct target ctx.runtime.tables (NativeGoldPbsParameters.retained ctx.bundle 0)
      1024 = some shape)
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (represents : F → List NativeGoldPbsNttLoop.Item → NativeGoldPbsNttLoop.Progress M → Prop)
    (agree : NttChildCallbackAgreement call ctx.runtime.tables shape ctx.runtime.fieldFuel ctx.batch
      ctx.runtime.workerFuel world represents)
    (related : represents native (items ctx) ⟨prior.progress.parent, prior.progress.memory, []⟩) :
    statement.classical_child_calls call native 17#usize = ok (.Ok ()) ↔
      ∃ after, (OracleProgram.run (calibratedNttAfterPrefix target ctx prior.outcome) world).run.1 =
        .verification prior shape (.done after) := by
  have length := (calibrated_ntt_operands_from_hadamard target ctx memory prior world hadamard).2
  have count : (17#usize : Std.Usize).val = 17 := by decide
  have calls := classical_child_calls_ntt_acceptance call ctx.runtime.tables shape ctx.runtime.fieldFuel
    ctx.batch ctx.runtime.workerFuel world represents agree native 17#usize (items ctx)
    ⟨prior.progress.parent, prior.progress.memory, []⟩ (by rw [count]; exact length) related
  have constructed := (calibrated_ntt_construct_exact target _ _ _).symm.trans shapeAt
  have route := congrArg Prod.fst (calibrated_ntt_starts_from_hadamard target ctx prior shape constructed world)
  dsimp only at route
  refine calls.trans ?_
  simp only [route, calibrated_ntt_loop_exact, Outcome.verification.injEq, eq_self, true_and]

/-- The extracted two-child NTT loop accepts exactly when the
monomial NTT continuation completes, given NTT callback correspondence. -/
theorem classical_monomial_ntt_calls_acceptance {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (ctx : NativeGoldMonomialPreparation.Context) (start : NativeGoldMonomialPreparation.Start)
    (batch : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (represents : F → List NativeGoldPbsNttLoop.Item → NativeGoldPbsNttLoop.Progress M → Prop)
    (agree : NttChildCallbackAgreement call ctx.tables start.shape ctx.fieldFuel
      batch ctx.workerFuel world represents)
    (native : F)
    (prepared : (OracleProgram.run (NativeGoldMonomialPreparation.program ctx) world).run.1 =
      .prepared start)
    (related : represents native (NativeGoldMonomialPreparation.items ctx start) ⟨start.parent, memory, []⟩) :
    statement.classical_child_calls call native 2#usize = ok (.Ok ()) ↔
      ∃ after, (OracleProgram.run (NativeGoldMonomialPreparation.nttProgram ctx start batch memory)
        world).run.1 = .done after := by
  have origin := NativeGoldMonomialPreparation.program_origin ctx world start prepared
  have bound := NativeGoldMonomialWire.binding_origin ctx.tables ctx.parent ctx.plan ctx.evaluations
    ctx.coefficients world start.bound origin.1
  have counts := NativeGoldMonomialWire.counts_spec ctx.evaluations ctx.proof origin.2.1
  have coefficientCount : ctx.coefficients.val.length = 2 := by
    have valid := bound.2.1
    simp only [NativeGoldMonomialWire.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    tauto
  have length : (NativeGoldMonomialPreparation.items ctx start).length = (2#usize : Std.Usize).val := by
    change (NativeGoldMonomialPreparation.items ctx start).length = 2
    simp only [NativeGoldMonomialPreparation.items, List.length_zip, origin.2.2.2.1,
      NativeGoldPbsParameters.publicSources, List.length_map, coefficientCount, counts.1,
      counts.2.1, Nat.min_self]
  exact classical_child_calls_ntt_acceptance call ctx.tables start.shape ctx.fieldFuel
    batch ctx.workerFuel world represents agree native 2#usize _ _ length related

/-- The shared radix verifier requires one more borrow root than digits. -/
theorem radix_wrong_borrow_count_exact (borrowCount digits : Std.Usize)
    (fits : digits.val + 1 ≤ Usize.max) :
    statement.radix_wrong_borrow_count borrowCount digits =
      ok (decide (borrowCount.val ≠ digits.val + 1)) := by
  obtain ⟨expected, added, value⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := digits) (y := 1#usize) fits)
  change expected.val = digits.val + 1 at value
  have wordEq : borrowCount = expected ↔ borrowCount.val = expected.val :=
    ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  simp only [statement.radix_wrong_borrow_count, added, bind_tc_ok]
  apply congrArg ok
  apply Bool.eq_iff_iff.mpr
  simp [ne_eq, wordEq, value]

open NativeGoldRadixProgram in
/-- Once radix binding succeeds, a wrong borrow-root count rejects on both
sides before the borrow-root frame, linear checks, or lookup. -/
theorem radix_borrow_count_rejection {M : Type}
    (ctx : Context) (bound : NativeGoldRadixBinding.Bound)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (observations : List NativeTranscript.Observation)
    (borrowCount digits : Std.Usize) (fits : digits.val + 1 ≤ Usize.max)
    (nativeCount : borrowCount.val = ctx.proof.borrowRoots.val.length)
    (nativeDigits : digits.val = bound.geometry.digits.val)
    (boundAt : (OracleProgram.run (NativeGoldRadixBinding.binding ctx.parent ctx.input) world).run =
      (some bound, observations))
    (mismatch : ctx.proof.borrowRoots.val.length ≠ bound.geometry.digits.val + 1) :
    statement.radix_wrong_borrow_count borrowCount digits = ok true ∧
      (OracleProgram.run (program ctx single batch memory) world).run =
        (.assemblyUnavailable bound, observations) := by
  have assembly : NativeGoldRadixConstruction.assemble ctx.input bound ctx.proof.borrowRoots = none := by
    simp only [NativeGoldRadixConstruction.assemble, ite_eq_right mismatch]
  constructor
  · simp [radix_wrong_borrow_count_exact borrowCount digits fits, nativeCount, nativeDigits, mismatch]
  · simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind, boundAt, afterBinding,
      assembly, OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

open NativeGoldRadixProgram in
/-- A valid borrow-root count after binding supplies the ordered source
lists and the borrow-root frame for the linear continuation. -/
theorem radix_borrow_count_assembly
    (ctx : Context) (bound : NativeGoldRadixBinding.Bound) (world : InputIndexedOracle.World)
    (borrowCount digits : Std.Usize) (fits : digits.val + 1 ≤ Usize.max)
    (nativeCount : borrowCount.val = ctx.proof.borrowRoots.val.length)
    (nativeDigits : digits.val = bound.geometry.digits.val)
    (boundAt : (OracleProgram.run (NativeGoldRadixBinding.binding ctx.parent ctx.input) world).run.1 = some bound)
    (count : ctx.proof.borrowRoots.val.length = bound.geometry.digits.val + 1) :
    statement.radix_wrong_borrow_count borrowCount digits = ok false ∧
      ∃ assembly : NativeGoldRadixConstruction.Assembly,
        NativeGoldRadixConstruction.assemble ctx.input bound ctx.proof.borrowRoots = some assembly ∧
        assembly.borrows = NativeGoldPbsParameters.publicSources ctx.input.borrow ctx.proof.borrowRoots ∧
        assembly.linear.val = ctx.input.source :: (ctx.input.digits.val ++ assembly.borrows.val) ∧
        assembly.registry.val = ctx.input.digits.val ++ assembly.borrows.val ∧
        assembly.parent = NativeGoldRadixConstruction.borrowFrame bound.parent ctx.proof.borrowRoots := by
  refine ⟨by simp [radix_wrong_borrow_count_exact borrowCount digits fits, nativeCount, nativeDigits, count], ?_⟩
  have geometry := NativeGoldRadixBinding.geometry_spec ctx.input bound.geometry
    (NativeGoldRadixBinding.binding_origin ctx.parent ctx.input world bound boundAt).1
  have digitBound := (NativeGoldPbsDigits.count_spec _ _ _ _ geometry.1).choose_spec.2.2
  let borrows := NativeGoldPbsParameters.publicSources ctx.input.borrow ctx.proof.borrowRoots
  have borrowLength : borrows.val.length = bound.geometry.digits.val + 1 := by
    simp only [borrows, NativeGoldPbsParameters.publicSources, List.length_map, count]
  have registryFits : (ctx.input.digits.val ++ borrows.val).length < 2^64 := by
    rw [List.length_append, geometry.2.1, borrowLength]
    omega
  have linearFits : (ctx.input.source :: (ctx.input.digits.val ++ borrows.val)).length < 2^64 := by
    rw [List.length_cons, List.length_append, geometry.2.1, borrowLength]
    omega
  obtain ⟨assembly, assembled⟩ : ∃ assembly,
      NativeGoldRadixConstruction.assemble ctx.input bound ctx.proof.borrowRoots = some assembly := by
    dsimp only [borrows] at linearFits registryFits
    simp only [NativeGoldRadixConstruction.assemble, ite_eq_left count,
      NativeGoldNttRelationData.vector, dite_eq_left linearFits, dite_eq_left registryFits,
      Option.bind_some, Option.map_some]
    exact ⟨_, rfl⟩
  exact ⟨assembly, assembled, (NativeGoldRadixConstruction.assemble_spec _ _ _ _ assembled).2⟩

/-- The widened characteristic guard tests exactly the capacity condition
used by the linear binding. It cannot overflow on a 64-bit target. -/
theorem linear_characteristic_rejects_exact (target : System.Platform.numBits = 64)
    (width : Std.Usize) (characteristic : Std.U128) :
    statement.linear_characteristic_rejects width characteristic =
      ok (decide (characteristic.val ≤ 2 * width.val)) := by
  have limit := width.hmax
  change width.val < 2 ^ System.Platform.numBits at limit
  rw [target] at limit
  have widened : (UScalar.cast .U128 width).val = width.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U128_numBits_eq, Nat.mod_eq_of_lt (by omega)]
  have two : (2#u128 : Std.U128).val = 2 := rfl
  obtain ⟨doubled, multiplied, value⟩ := WP.spec_imp_exists (U128.mul_spec
    (x := UScalar.cast .U128 width) (y := 2#u128) (by
      rw [widened, two, U128.max_eq]
      change width.val * 2 ≤ 2^128 - 1
      omega))
  have doubledValue : doubled.val = 2 * width.val := by
    simpa only [widened, two, Nat.mul_comm] using value
  simp only [statement.linear_characteristic_rejects, lift, bind_tc_ok, multiplied]
  change ok (decide (characteristic.val ≤ doubled.val)) = _
  rw [doubledValue]

/-- The calibrated scalar normalizer preserves the relation coefficients.
Pairing them with the original indices preserves the complete ordered list. -/
theorem linear_normalized_relation_exact {C I : Type} (terms : List (C × I)) :
    (do
      let coefficients ← statement.linear_normalize_values (terms.map Prod.fst)
      ok (coefficients.zip (terms.map Prod.snd))) = ok terms := by
  have paired : (terms.map Prod.fst).zip (terms.map Prod.snd) = terms := by
    induction terms with
    | nil => rfl
    | cons term rest ih =>
      obtain ⟨coefficient, index⟩ := term
      simp only [List.map_cons, List.zip_cons_cons, ih]
  simp only [statement.linear_normalize_values, bind_tc_ok, paired]

/-- The native normalization projection retains every relation in the
order used to construct the common-query frame. -/
theorem linear_normalized_relations_exact {C I : Type} (relations : List (List (C × I))) :
    relations.mapM (fun terms => do
      let coefficients ← statement.linear_normalize_values (terms.map Prod.fst)
      ok (coefficients.zip (terms.map Prod.snd))) = ok relations := by
  induction relations with
  | nil => rfl
  | cons terms rest ih =>
    rw [List.mapM_cons, ih]
    simp only [linear_normalized_relation_exact, bind_tc_ok, pure]

/-- A finished linear draw binds the same receipt as the native accumulator
over all read chunks, including rejected candidates. -/
theorem linear_draw_receipt_exact (width : NativeUsizeMessage.Usize) (fuel : Nat)
    (parent : NativeTranscript.Transcript) (world : InputIndexedOracle.World)
    (state : NativeFieldVector.State) (after : NativeTranscript.Transcript)
    (finished : (OracleProgram.run (NativeGoldNttRelationSampling.sample fuel
      (NativeGoldLinearSampling.request width parent)) world).run.1 = .finished state after)
    (fits : state.phase.consumed.length < 2^128) :
    after.input = state.phase.pending.input ++ TranscriptFrame.encode
      ⟨5, state.phase.label, (CanonicalTranscriptSampler.rustFieldReceipt world [] state.chunks).run.1⟩ := by
  let initial := NativeFieldVector.initial
    (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector
      (NativeTranscript.utf8 "packed linear independent challenges") width) width.val
  let collected := (NativeFieldVector.execute NativeFields.goldilocksModulus fuel initial world).1
  have finalized : (NativeFieldVector.finishExecute world collected).1 = .finished state after := by
    simp only [NativeGoldNttRelationSampling.sample, NativeGoldLinearSampling.request,
      NativePrimeRequest.request_eq_collector, NativeFieldVector.run_request, NativeFieldVector.driveExecute] at finished
    exact finished
  have retainsInitial : NativeFieldVector.Retains [] initial := rfl
  have retained : collected.phase.consumed = collected.chunks.flatten := by
    simpa only [NativeFieldVector.Retains, List.nil_append] using
      NativeFieldVector.retains NativeFields.goldilocksModulus fuel [] initial world retainsInitial
  by_cases complete : collected.remaining = 0
  · simp only [NativeFieldVector.finishExecute, complete, ite_true] at finalized
    obtain ⟨stateEq, afterEq⟩ := NativeFieldVector.Status.finished.inj finalized
    subst state
    subst after
    have receipt := CanonicalTranscriptSampler.rustFieldReceipt_eq world [] collected.chunks
      (by simpa only [List.length_nil, Nat.zero_add, ← retained] using fits)
    rw [List.nil_append, ← retained] at receipt
    rw [receipt]
    rfl
  · simp only [NativeFieldVector.finishExecute, complete, ite_false] at finalized
    cases finalized

theorem linear_wrong_proof_count_exact (sources openings values : Std.Usize) :
    statement.linear_wrong_proof_count sources openings values =
      ok (decide (¬ (openings.val = sources.val ∧ values.val = sources.val))) := by
  have wordEq (x y : Std.Usize) : x = y ↔ x.val = y.val :=
    ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  by_cases same : openings = sources
  · by_cases other : values = sources <;>
      simp [statement.linear_wrong_proof_count, same, other, ← wordEq]
  · simp [statement.linear_wrong_proof_count, same, ← wordEq]

/-- Each scalar in a native linear identity is read at the term's source
index and the current lane, including when a source index is repeated. -/
theorem linear_term_value_exact {T : Type} (values : Slice (alloc.vec.Vec T))
    (source lane : Std.Usize) (sourceAt : source.val < values.val.length)
    (laneAt : lane.val < (values.val[source.val]'sourceAt).val.length) :
    statement.linear_term_value values source lane =
      ok ((values.val[source.val]'sourceAt).val[lane.val]'laneAt) := by
  obtain ⟨row, loaded, rowValue⟩ := WP.spec_imp_exists (Slice.index_usize_spec values source sourceAt)
  subst row
  obtain ⟨word, read, wordValue⟩ := WP.spec_imp_exists
    (alloc.vec.Vec.index_usize_spec (values.val[source.val]'sourceAt) lane laneAt)
  simp only [statement.linear_term_value, loaded, bind_tc_ok, alloc.vec.Vec.index_slice_index, read, wordValue]

/-- The decoded table and native rows select the same word at a valid
source index and lane. -/
theorem linear_term_value_from_wire_rows
    (values : Slice (alloc.vec.Vec Std.U64)) (table : NativeLookupRequestWire.Table)
    (rows : values.val.map (fun row => row.val.map wireWord) = table.val.map Subtype.val)
    (source lane : Std.Usize) (sourceAt : source.val < values.val.length)
    (laneAt : lane.val < (values.val[source.val]'sourceAt).val.length) :
    ∃ word, statement.linear_term_value values source lane = ok word ∧
      (table.val[source.val]?.bind fun row => row.val[lane.val]?) = some (wireWord word) := by
  let word := (values.val[source.val]'sourceAt).val[lane.val]'laneAt
  refine ⟨word, linear_term_value_exact values source lane sourceAt laneAt, ?_⟩
  have rowRead : (table.val[source.val]?).map Subtype.val =
      some ((values.val[source.val]'sourceAt).val.map wireWord) := by
    rw [← List.getElem?_map, ← rows]
    simp only [List.getElem?_map, List.getElem?_eq_getElem sourceAt, Option.map_some]
  obtain ⟨row, atSource, contents⟩ := Option.map_eq_some_iff.mp rowRead
  simp only [atSource, Option.bind_some, contents, List.getElem?_map,
    List.getElem?_eq_getElem laneAt, Option.map_some, word]

noncomputable def extractedLinearResidual (values : Slice (alloc.vec.Vec Std.U64)) (lane : Std.Usize) :
    List (Std.U64 × Std.Usize) → Std.U64 → Result Std.U64
  | [], acc => ok acc
  | (coefficient, source) :: rest, acc => do
    let word ← statement.linear_term_value values source lane
    let next ← singleDotStep acc coefficient word
    extractedLinearResidual values lane rest next

/-- The extracted reads and Goldilocks multiply-add evaluate the same
ordered residual as the linear verifier when the term operands agree. -/
theorem extracted_linear_residual_exact (target : System.Platform.numBits = 64)
    (values : Slice (alloc.vec.Vec Std.U64)) (table : NativeLookupRequestWire.Table) (lane : Std.Usize)
    (terms : List (Std.U64 × NativeUsizeMessage.Usize)) (initial : Std.U64)
    (reads : ∀ term ∈ terms, ∃ word,
      statement.linear_term_value values (nttNativeUsize target term.2) lane = ok word ∧
      (table.val[term.2.val]?.bind fun row => row.val[lane.val]?) = some (wireWord word)) :
    ∃ out, extractedLinearResidual values lane
        (terms.map fun (coefficient, source) => (coefficient, nttNativeUsize target source)) initial = ok out ∧
      NativeGoldLinearWire.residual table lane.val
        (terms.map fun (coefficient, source) => (wireWord coefficient, source)) (wireWord initial) =
        some (wireWord out) := by
  induction terms generalizing initial with
  | nil => exact ⟨initial, rfl, rfl⟩
  | cons term rest ih =>
    obtain ⟨coefficient, source⟩ := term
    obtain ⟨word, loaded, modeled⟩ := reads (coefficient, source) (List.mem_cons_self ..)
    obtain ⟨next, added, nextValue⟩ := single_dot_step_exact initial coefficient word
    have nextWord : wireWord next =
        NativeGoldArithmetic.add (wireWord initial) (NativeGoldArithmetic.mul (wireWord coefficient) (wireWord word)) :=
      nextValue
    obtain ⟨out, executed, residual⟩ := ih next (fun term member => reads term (List.mem_cons_of_mem _ member))
    refine ⟨out, ?_, ?_⟩
    · simpa only [List.map_cons, extractedLinearResidual, loaded, added, bind_tc_ok] using executed
    · obtain ⟨row, rowAt, wordAt⟩ := Option.bind_eq_some_iff.mp modeled
      simpa only [List.map_cons, NativeGoldLinearWire.residual, rowAt, wordAt, Option.bind_some, ← nextWord]
        using residual

/-- Validate the residual's operand agreement from the decoded table, using
only the source and lane bounds required by the native indexed reads. -/
theorem extracted_linear_residual_from_wire_rows (target : System.Platform.numBits = 64)
    (values : Slice (alloc.vec.Vec Std.U64)) (table : NativeLookupRequestWire.Table)
    (rows : values.val.map (fun row => row.val.map wireWord) = table.val.map Subtype.val)
    (lane : Std.Usize) (terms : List (Std.U64 × NativeUsizeMessage.Usize)) (initial : Std.U64)
    (bounds : ∀ term ∈ terms, ∃ sourceAt : term.2.val < values.val.length,
      lane.val < (values.val[term.2.val]'sourceAt).val.length) :
    ∃ out, extractedLinearResidual values lane
        (terms.map fun (coefficient, source) => (coefficient, nttNativeUsize target source)) initial = ok out ∧
      NativeGoldLinearWire.residual table lane.val
        (terms.map fun (coefficient, source) => (wireWord coefficient, source)) (wireWord initial) =
        some (wireWord out) := by
  apply extracted_linear_residual_exact target values table lane terms initial
  intro term member
  obtain ⟨sourceAt, laneAt⟩ := bounds term member
  have index : (nttNativeUsize target term.2).val = term.2.val := Usize.ofNatCore_val_eq _
  have load := linear_term_value_from_wire_rows values table rows (nttNativeUsize target term.2) lane
    (by rw [index]; exact sourceAt) (by simpa only [index] using laneAt)
  simpa only [index] using load

/-- The native field comparison and the modeled canonical-zero test give
the same decision for a lane of the linear identity. -/
noncomputable def extractedLinearLaneZero (target : System.Platform.numBits = 64)
    (values : Slice (alloc.vec.Vec Std.U64)) (lane : Std.Usize)
    (terms : List (Std.U64 × NativeUsizeMessage.Usize)) : Result Bool := do
  let residual ← extractedLinearResidual values lane
    (terms.map fun (coefficient, source) => (coefficient, nttNativeUsize target source)) 0#u64
  statement.native_field.equal_words residual 0#u64

theorem extracted_linear_residual_zero_exact (target : System.Platform.numBits = 64)
    (values : Slice (alloc.vec.Vec Std.U64)) (table : NativeLookupRequestWire.Table)
    (rows : values.val.map (fun row => row.val.map wireWord) = table.val.map Subtype.val)
    (lane : Std.Usize) (width : Nat) (laneAt : lane.val < width)
    (rowWidths : ∀ row ∈ values.val, row.val.length = width)
    (terms : List (Std.U64 × NativeUsizeMessage.Usize))
    (sourceBounds : ∀ term ∈ terms, term.2.val < values.val.length) :
    extractedLinearLaneZero target values lane terms =
      ok (match NativeGoldLinearWire.residual table lane.val
        (terms.map fun (coefficient, source) => (wireWord coefficient, source)) 0 with
        | none => false
        | some residual => decide (NativeFieldRepresentation.goldCanonical residual = 0)) := by
  have bounds (term : Std.U64 × NativeUsizeMessage.Usize) (member : term ∈ terms) :
      ∃ sourceAt : term.2.val < values.val.length, lane.val < (values.val[term.2.val]'sourceAt).val.length := by
    have sourceAt := sourceBounds term member
    refine ⟨sourceAt, ?_⟩
    rw [rowWidths _ (List.getElem_mem sourceAt)]
    exact laneAt
  obtain ⟨out, executed, modeled⟩ :=
    extracted_linear_residual_from_wire_rows target values table rows lane terms 0#u64 bounds
  have zero : wireWord 0#u64 = 0 := rfl
  have zeroCanonical : NativeFieldRepresentation.goldCanonical (wireWord 0#u64) = 0 := rfl
  rw [zero] at modeled
  simp only [extractedLinearLaneZero, executed, bind_tc_ok, modeled, equal_words_exact,
    NativeFieldRepresentation.goldValue_eq_iff, zeroCanonical]

private def linearLaneIndex (width : Std.Usize) (lane : Fin width.val) : Std.Usize :=
  Usize.ofNatCore lane.val (lane.isLt.trans
    (by simpa only [Usize.bv_toNat, UScalarTy.Usize_numBits_eq] using width.bv.isLt))

noncomputable def extractedLinearCheck (target : System.Platform.numBits = 64)
    (values : Slice (alloc.vec.Vec Std.U64)) (width : Std.Usize)
    (relations : List (List (Std.U64 × NativeUsizeMessage.Usize))) : Result Bool :=
  if values.val.all (fun row => decide (row.val.length = width.val)) then
    relations.allM fun terms =>
      (List.finRange width.val).allM fun lane => extractedLinearLaneZero target values (linearLaneIndex width lane) terms
  else ok false

private theorem linear_allM_exact {T : Type} (items : List T)
    (run : T → Result Bool) (check : T → Bool)
    (agree : ∀ item ∈ items, run item = ok (check item)) :
    items.allM run = ok (items.all check) := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    have first := agree item (List.mem_cons_self ..)
    have later := ih (fun next member => agree next (List.mem_cons_of_mem _ member))
    cases result : check item <;> simp [List.allM, first, result, later, bind_tc_ok, pure]

/-- The projected identity check performs the native row-width guard and
agrees with the modeled identity decision across all relations and lanes. -/
theorem extracted_linear_check_exact (target : System.Platform.numBits = 64)
    (values : Slice (alloc.vec.Vec Std.U64)) (width : NativeUsizeMessage.Usize)
    (relations : List (List (Std.U64 × NativeUsizeMessage.Usize)))
    (modelRelations : NativeGoldLinearWire.Relations) (proof : NativeGoldLinearWire.Proof)
    (rows : values.val.map (fun row => row.val.map wireWord) = proof.values.val.map Subtype.val)
    (decoded : relations.map (List.map fun (coefficient, source) => (wireWord coefficient, source)) =
      modelRelations.val.map Subtype.val)
    (sources : ∀ terms ∈ relations, ∀ term ∈ terms, term.2.val < values.val.length) :
    extractedLinearCheck target values (nttNativeUsize target width) relations =
      ok (NativeGoldLinearWire.check width modelRelations proof) := by
  let nativeWidth := nttNativeUsize target width
  have widthValue : nativeWidth.val = width.val := Usize.ofNatCore_val_eq _
  have widthCheck : values.val.all (fun row => decide (row.val.length = nativeWidth.val)) =
      proof.values.val.all (fun row => decide (row.val.length = width.val)) := by
    have same := congrArg (fun rows : List (List NativeFieldRepresentation.GoldWord) =>
      rows.all (fun row => decide (row.length = width.val))) rows
    simpa only [List.all_map, Function.comp_def, List.length_map, widthValue] using same
  by_cases valid : values.val.all (fun row => decide (row.val.length = nativeWidth.val)) = true
  · have modelValid := widthCheck.symm.trans valid
    have widths : ∀ row ∈ values.val, row.val.length = nativeWidth.val := by
      simpa only [List.all_eq_true, decide_eq_true_eq] using valid
    let laneCheck (terms : List (NativeFieldRepresentation.GoldWord × NativeUsizeMessage.Usize)) (lane : Nat) :=
      match NativeGoldLinearWire.residual proof.values lane terms 0 with
      | none => false
      | some residual => decide (NativeFieldRepresentation.goldCanonical residual = 0)
    let wireTerms (terms : List (Std.U64 × NativeUsizeMessage.Usize)) :=
      terms.map fun (coefficient, source) => (wireWord coefficient, source)
    have laneOrder : (List.finRange nativeWidth.val).map Fin.val = List.range nativeWidth.val := by
      apply List.ext_getElem
      · simp
      · intro i _ _
        simp
    have lanes (terms : List (Std.U64 × NativeUsizeMessage.Usize)) (member : terms ∈ relations) :
        (List.finRange nativeWidth.val).allM (fun lane =>
          extractedLinearLaneZero target values (linearLaneIndex nativeWidth lane) terms) =
          ok ((List.range nativeWidth.val).all (laneCheck (wireTerms terms))) := by
      rw [← laneOrder, List.all_map]
      apply linear_allM_exact
      intro lane _
      have index : (linearLaneIndex nativeWidth lane).val = lane.val := Usize.ofNatCore_val_eq _
      simpa only [Function.comp_apply, wireTerms, laneCheck, index] using
        extracted_linear_residual_zero_exact target values proof.values rows (linearLaneIndex nativeWidth lane)
          nativeWidth.val (by rw [index]; exact lane.isLt) widths terms (sources terms member)
    have allRelations := linear_allM_exact relations _ _ lanes
    have wireCheck := congrArg (fun relations =>
      relations.all (fun terms => (List.range width.val).all (laneCheck terms))) decoded
    have nativeValid : values.val.all (fun row => decide (row.val.length = width.val)) = true := by
      simpa only [widthValue] using valid
    simpa only [extractedLinearCheck, NativeGoldLinearWire.check, nativeWidth, nativeValid, ite_true,
      modelValid, Bool.true_and, allRelations, widthValue, List.all_map, Function.comp_def, wireTerms, laneCheck]
      using! congrArg ok wireCheck
  · have modelInvalid : proof.values.val.all (fun row => decide (row.val.length = width.val)) = false := by
      rw [← widthCheck]
      exact Bool.eq_false_iff.mpr valid
    simp [extractedLinearCheck, NativeGoldLinearWire.check, nativeWidth, valid, modelInvalid]

/-- The native PCS loop pairs each source and value with the opening at
that same position in the validated proof. -/
theorem linear_opening_operands_exact {S V P : Type} (sources : Slice S) (values : Slice V)
    (openings : Slice P) (index : Std.Usize)
    (inside : index.val < ((sources.val.zip values.val).zip openings.val).length) :
    statement.linear_opening_operands sources values openings index =
      ok (((sources.val.zip values.val).zip openings.val)[index.val]'inside) := by
  have bounds : index.val < sources.val.length ∧ index.val < values.val.length ∧
      index.val < openings.val.length := by
    simpa only [List.length_zip, Nat.lt_min, and_assoc] using inside
  obtain ⟨source, readSource, rfl⟩ := WP.spec_imp_exists (Slice.index_usize_spec sources index bounds.1)
  obtain ⟨value, readValue, rfl⟩ := WP.spec_imp_exists (Slice.index_usize_spec values index bounds.2.1)
  obtain ⟨opening, readOpening, rfl⟩ := WP.spec_imp_exists (Slice.index_usize_spec openings index bounds.2.2)
  simp only [statement.linear_opening_operands, readSource, readValue, readOpening, bind_tc_ok, List.getElem_zip]

/-- The calibrated Brakedown implementation inherits the identity claim
normalizer. The opening receives the original query and value words. -/
theorem linear_opening_normalized_operands_exact {S V P Q E : Type}
    (sources : Slice S) (values : Slice V) (openings : Slice P) (query : Q) (index : Std.Usize)
    (inside : index.val < ((sources.val.zip values.val).zip openings.val).length) :
    let item := ((sources.val.zip values.val).zip openings.val)[index.val]'inside
    (do
      let ((source, value), opening) ← statement.linear_opening_operands sources values openings index
      let normalized ← statement.linear_normalize_claim (E := E) query value
      ok (source, normalized, opening)) =
      ok (item.1.1, core.result.Result.Ok (query, item.1.2), item.2) := by
  simp only [linear_opening_operands_exact sources values openings index inside, bind_tc_ok,
    statement.linear_normalize_claim]

open NativeGoldRelationOpenings in
/-- The native callback matches a PCS opening's verdict and carries the
updated transcript and remaining operands to the next opening. -/
def PcsOpeningCallbackAgreement {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (tables : NativeGoldBlockCode.Tables) (query : NativeGoldPcsWire.Query)
    (fieldFuel : Nat) (choose : NativeGoldPcsProgram.Scheduler M) (workerFuel : Nat)
    (world : InputIndexedOracle.World) (represents : F → List Item → Progress M → Prop) : Prop :=
  ∀ word native (item : Item) rest before, represents native (item :: rest) before →
    let opening : Call := ⟨word.val, item.1.1, query, item.1.2, item.2⟩
    let outcome := (OracleProgram.run (NativeGoldPcsProgram.program
      (opening.context tables fieldFuel before.parent) choose workerFuel before.memory) world).run.1
    match advance before opening outcome with
    | none => ∃ error updated, call.call_mut native word = ok (.Err error, updated)
    | some after => ∃ updated, call.call_mut native word = ok (.Ok (), updated) ∧ represents updated rest after

open NativeGoldRelationOpenings in
/-- An exact callback return, a verified verdict, and the successful
state handoff suffice for every iteration of the ordered PCS loop. -/
theorem pcs_opening_callback_agreement_of_verdict {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (tables : NativeGoldBlockCode.Tables) (query : NativeGoldPcsWire.Query)
    (fieldFuel : Nat) (choose : NativeGoldPcsProgram.Scheduler M) (workerFuel : Nat)
    (world : InputIndexedOracle.World) (represents : F → List Item → Progress M → Prop)
    (checks : ∀ word native (item : Item) rest before, represents native (item :: rest) before →
      let opening : Call := ⟨word.val, item.1.1, query, item.1.2, item.2⟩
      let outcome := (OracleProgram.run (NativeGoldPcsProgram.program
        (opening.context tables fieldFuel before.parent) choose workerFuel before.memory) world).run.1
      let step := advance before opening outcome
      ∃ returned updated, call.call_mut native word = ok (returned, updated) ∧
        (returned = .Ok () ↔ step.isSome = true) ∧
        (∀ after, step = some after → represents updated rest after)) :
    PcsOpeningCallbackAgreement call tables query fieldFuel choose workerFuel world represents := by
  intro word native item rest before related
  obtain ⟨returned, updated, called, verdict, handoff⟩ := checks word native item rest before related
  dsimp only at verdict handoff ⊢
  split
  next failed =>
    cases returned with
    | Ok value => cases value; exact False.elim (by simpa [failed] using verdict.mp rfl)
    | Err error => exact ⟨error, updated, called⟩
  next after advanced =>
    have accepted := verdict.mpr (by simp [advanced])
    exact ⟨updated, by simpa only [accepted] using called, handoff after advanced⟩

open NativeGoldRelationOpenings in
theorem classical_child_calls_pcs_acceptance {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (tables : NativeGoldBlockCode.Tables) (query : NativeGoldPcsWire.Query)
    (fieldFuel : Nat) (choose : NativeGoldPcsProgram.Scheduler M) (workerFuel : Nat)
    (world : InputIndexedOracle.World) (represents : F → List Item → Progress M → Prop)
    (agree : PcsOpeningCallbackAgreement call tables query fieldFuel choose workerFuel world represents)
    (native : F) (count : Std.Usize) (items : List Item) (before : Progress M)
    (length : items.length = count.val) (related : represents native items before) :
    statement.classical_child_calls call native count = ok (.Ok ()) ↔
      ∃ after, (OracleProgram.run (loop tables query fieldFuel choose workerFuel 0 items before)
        world).run.1 = .done after := by
  unfold PcsOpeningCallbackAgreement at agree
  have traceAccept {index items before result log}
      (trace : Trace tables query fieldFuel choose workerFuel world index items before result log) :
      ∀ (word : Std.Usize) native, word.val = index →
        index + items.length ≤ Usize.max → represents native items before →
        (runClassicalChildCalls call items.length word native = ok (.Ok ()) ↔
          ∃ after, result = .done after) := by
    induction trace with
    | done index before =>
      intro word native atIndex fits relates
      simp [runClassicalChildCalls]
    | stopped index item rest before outcome log executed failed =>
      intro word native atIndex fits relates
      have current := agree word native item rest before relates
      dsimp only at current
      rw [atIndex, executed, failed] at current
      obtain ⟨error, updated, called⟩ := current
      simp [runClassicalChildCalls, called, bind_tc_ok]
    | passed index item rest before after outcome log result later executed advanced tail ih =>
      intro word native atIndex fits relates
      have current := agree word native item rest before relates
      dsimp only at current
      rw [atIndex, executed, advanced] at current
      obtain ⟨updated, called, relatedTail⟩ := current
      have one : (1#usize : Std.Usize).val = 1 := rfl
      obtain ⟨next, added, nextValue⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := word) (y := 1#usize) (by simp only [one, atIndex, List.length_cons] at *; omega))
      simp only [one, atIndex] at nextValue
      simp only [List.length_cons, runClassicalChildCalls, called, bind_tc_ok, added]
      exact ih next updated nextValue (by simp only [List.length_cons] at fits; omega) relatedTail
  rw [classical_child_calls_exact, ← length]
  exact traceAccept (loop_trace tables query fieldFuel choose workerFuel 0 items before world) 0#usize native
    rfl (by rw [length]; scalar_tac) related

open NativeGoldRelationVerification in
/-- After the extracted zerocheck and terminal check, the ordered native
PCS calls decide the relation verdict. The relation retains preflight,
zerocheck, and opening observations in execution order. -/
theorem calibrated_relation_opening_calls_acceptance {E F M : Type}
    (ctx : Context) (single : NativeGoldPcsProgram.Scheduler M) (memory : M)
    (world : InputIndexedOracle.World) (before : NativeTranscript.Transcript)
    (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (count : Std.Usize) (countAt : count.val = ctx.shape.numFactors.val)
    (represents : F → List NativeGoldRelationOpenings.Item → NativeGoldRelationOpenings.Progress M → Prop) :
    let start := (OracleProgram.run (NativeGoldRelationPreflight.begin NativeGoldBlockCode.description.row
      ctx.parent ctx.shape ctx.sources ctx.proof.values ctx.proof.openings.val.length) world).run
    let checked := (OracleProgram.run (calibratedSingleZeroSteps ctx.shape ctx.proof.zero ctx.zeroFuel
      (calibratedSingleZeroInitial prepared.parent ctx.shape ctx.proof.zero)) world).run
    let parent := NativeGoldRelationTerminal.bindValues machine.inner.state.transcript ctx.proof.values
    start.1 = (before, some prepared) →
    checked.1 = machine →
    machine.inner.control = .finished [claim] →
    packedTerminalCheck ctx.shape claim ctx.proof.values.val = ok true →
    (∀ query : NativeGoldPcsWire.Query, query.models = claim.query →
      PcsOpeningCallbackAgreement call ctx.tables query ctx.fieldFuel single ctx.workerFuel world represents) →
    represents native (items ctx) ⟨parent, memory, []⟩ →
    ∃ query : NativeGoldPcsWire.Query, query.models = claim.query ∧
      let opened := (OracleProgram.run (NativeGoldRelationOpenings.loop ctx.tables query ctx.fieldFuel single ctx.workerFuel
        0 (items ctx) ⟨parent, memory, []⟩) world).run
      (OracleProgram.run (calibratedRelationProgram ctx single memory) world).run =
        (.verification prepared machine claim query parent opened.1, start.2 ++ (checked.2 ++ opened.2)) ∧
      (statement.classical_child_calls call native count = ok (.Ok ()) ↔ ∃ after, opened.1 = .done after) := by
  dsimp only
  intro bound completed finished terminal callbacks related
  have origin := NativeGoldRelationPreflight.begin_origin NativeGoldBlockCode.description.row
    ctx.parent ctx.shape ctx.sources ctx.proof.values ctx.proof.openings.val.length world before prepared bound
  obtain ⟨_, _, sourceCount, valueCount, openingCount, _⟩ :=
    (NativeGoldRelationPreflight.initialCheck_iff ctx.shape ctx.sources ctx.proof.values
      ctx.proof.openings.val.length).mp origin.1
  have length : (items ctx).length = count.val := by
    simp only [items, List.length_zip, sourceCount, valueCount, openingCount, Nat.min_self, countAt]
  obtain ⟨query, models, executed⟩ := calibrated_relation_terminal_openings ctx single memory world
    before prepared machine claim bound completed finished terminal
  refine ⟨query, models, executed, ?_⟩
  exact classical_child_calls_pcs_acceptance call ctx.tables query ctx.fieldFuel single ctx.workerFuel
    world represents (callbacks query models) native count (items ctx)
    ⟨NativeGoldRelationTerminal.bindValues machine.inner.state.transcript ctx.proof.values, memory, []⟩ length related

open NativeGoldRelationOpenings in
/-- A successful sequence of PCS openings preserves the native state for
the parent continuation, including the modeled opening progress. -/
theorem classical_child_handoff_pcs {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (tables : NativeGoldBlockCode.Tables) (query : NativeGoldPcsWire.Query)
    (fieldFuel : Nat) (choose : NativeGoldPcsProgram.Scheduler M) (workerFuel : Nat)
    (world : InputIndexedOracle.World) (represents : F → List Item → Progress M → Prop)
    (agree : PcsOpeningCallbackAgreement call tables query fieldFuel choose workerFuel world represents)
    (native : F) (count : Std.Usize) (items : List Item) (before : Progress M)
    (length : items.length = count.val) (related : represents native items before) :
    match (OracleProgram.run (loop tables query fieldFuel choose workerFuel 0 items before)
      world).run.1 with
    | .done progress => ∃ updated, statement.classical_child_handoff call native count = ok (.Ok updated) ∧
        represents updated [] progress
    | .stopped .. => ∃ error, statement.classical_child_handoff call native count = ok (.Err error) := by
  unfold PcsOpeningCallbackAgreement at agree
  have traceAccept {index items before result log}
      (trace : Trace tables query fieldFuel choose workerFuel world index items before result log) :
      ∀ (word : Std.Usize) native, word.val = index →
        index + items.length ≤ Usize.max → represents native items before →
        match (generalizing := false) result with
        | .done progress => ∃ updated, runClassicalChildHandoff call items.length word native = ok (.Ok updated) ∧
            represents updated [] progress
        | .stopped .. => ∃ error, runClassicalChildHandoff call items.length word native = ok (.Err error) := by
    induction trace with
    | done index before =>
      intro word native atIndex fits relates
      exact ⟨native, rfl, relates⟩
    | stopped index item rest before outcome log executed failed =>
      intro word native atIndex fits relates
      have current := agree word native item rest before relates
      dsimp only at current
      rw [atIndex, executed, failed] at current
      obtain ⟨error, updated, called⟩ := current
      exact ⟨error, by simp [runClassicalChildHandoff, called, bind_tc_ok]⟩
    | passed index item rest before after outcome log result later executed advanced tail ih =>
      intro word native atIndex fits relates
      have current := agree word native item rest before relates
      dsimp only at current
      rw [atIndex, executed, advanced] at current
      obtain ⟨updated, called, relatedTail⟩ := current
      have one : (1#usize : Std.Usize).val = 1 := rfl
      obtain ⟨next, added, nextValue⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := word) (y := 1#usize) (by simp only [one, atIndex, List.length_cons] at *; omega))
      simp only [one, atIndex] at nextValue
      simp only [List.length_cons, runClassicalChildHandoff, called, bind_tc_ok, added]
      have tailProof := ih next updated nextValue (by simp only [List.length_cons] at fits; omega) relatedTail
      cases result <;> exact tailProof
  simp only [classical_child_handoff_exact, ← length]
  exact traceAccept (loop_trace tables query fieldFuel choose workerFuel 0 items before world) 0#usize native
    rfl (by rw [length]; scalar_tac) related

/-- The accumulator's binding, compression, count and identity checks
suffice to reach the recorded opening result. -/
theorem accumulator_result_of_origin {M : Type} (ctx : NativeGoldAccumulatorProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (work : NativeGoldAccumulatorProgram.Prepared) (result : NativeGoldNttRelationOpenings.Result M)
    (origin : NativeGoldAccumulatorProgram.Origin ctx choose memory world work result) :
    (OracleProgram.run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.1 =
      .verification work result := by
  rcases work with ⟨⟨bound, compression, raw, packed⟩, expected⟩
  rcases origin with ⟨binding, sampled, families, encoded, counts, prepared, checked, opened⟩
  dsimp only at binding sampled families encoded counts prepared checked opened
  simp only [NativeGoldAccumulatorProgram.program, OracleProgram.run_bind, ObservationReplay.run_bind,
    binding, sampled, NativeGoldAccumulatorProgram.afterBase, families, encoded, counts, ite_true,
    prepared, checked, opened, OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- The checked prefix fixes all seven accumulator calls even when one
of the subsequent batch openings rejects. -/
theorem accumulator_call_count_of_origin {M : Type} (ctx : NativeGoldAccumulatorProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (work : NativeGoldAccumulatorProgram.Prepared) (result : NativeGoldNttRelationOpenings.Result M)
    (origin : NativeGoldAccumulatorProgram.Origin ctx choose memory world work result) :
    (NativeGoldAccumulatorProgram.calls ctx work.queries).length = 7 := by
  have binding := NativeGoldAccumulatorWire.binding_origin ctx.parent ctx.shape ctx.initial ctx.final ctx.sources
    world work.queries.bound origin.bound
  have valid := binding.2.1
  have sourceLength : ctx.sources.val.length = 7 := by
    simp only [NativeGoldAccumulatorWire.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    tauto
  have queryCounts := (NativeGoldAccumulatorProgram.packed_counts _ _ origin.packed).trans
    (NativeGoldAccumulatorQueries.families_counts _ _ _ _ origin.families)
  have queryLength : work.queries.packed.val.length = 7 := by
    have length := congrArg List.length queryCounts
    simpa only [List.length_map, List.length_cons, List.length_nil] using length
  have counts := origin.counts
  simp only [NativeGoldAccumulatorProgram.proofCounts, Bool.and_eq_true, decide_eq_true_eq] at counts
  simp only [NativeGoldAccumulatorProgram.calls, List.length_map, List.length_zipIdx, List.length_zip,
    sourceLength, queryLength, counts.1.1, counts.1.2, Nat.min_self]

open NativeGoldNttRelationOpenings in
/-- The accumulator's callback consumes its assigned batch and threads
the returned transcript into the next batch on success. -/
def AccumulatorOpeningCallbackAgreement {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (ctx : NativeGoldAccumulatorProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (world : InputIndexedOracle.World) (represents : F → Nat → List Call → Progress M → Prop) : Prop :=
  ∀ slot native opening rest before, represents native slot.val (opening :: rest) before →
    let outcome := (OracleProgram.run (NativeGoldBatchPcsProgram.program
      (opening.context ctx.tables ctx.fieldFuel before.parent) choose ctx.workerFuel before.memory) world).run.1
    match advance before opening outcome with
    | none => ∃ error updated, call.call_mut native slot = ok (.Err error, updated)
    | some after => ∃ updated, call.call_mut native slot = ok (.Ok (), updated) ∧
      represents updated (slot.val + 1) rest after

open NativeGoldNttRelationOpenings in
theorem classical_accumulator_opening_calls_acceptance {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (ctx : NativeGoldAccumulatorProgram.Context) (work : NativeGoldAccumulatorProgram.Prepared)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (represents : F → Nat → List Call → Progress M → Prop)
    (agree : AccumulatorOpeningCallbackAgreement call ctx choose world represents)
    (native : F) (length : (NativeGoldAccumulatorProgram.calls ctx work.queries).length = 7)
    (related : represents native 0 (NativeGoldAccumulatorProgram.calls ctx work.queries)
      ⟨work.queries.compression.parent, memory, []⟩) :
    statement.classical_child_calls call native 7#usize = ok (.Ok ()) ↔
      ∃ after, (OracleProgram.run (NativeGoldAccumulatorProgram.openings ctx work choose memory)
        world).run.1 = .done after := by
  unfold AccumulatorOpeningCallbackAgreement at agree
  have acceptTrace {calls before result log}
      (trace : NativeGoldAccumulatorOpenings.Trace ctx.tables ctx.fieldFuel choose ctx.workerFuel world
        calls before result log) :
      ∀ (slot : Std.Usize) native, slot.val + calls.length ≤ Usize.max →
        represents native slot.val calls before →
        (runClassicalChildCalls call calls.length slot native = ok (.Ok ()) ↔
          ∃ after, result = .done after) := by
    induction trace with
    | done before =>
      intro slot native fits related
      simp [runClassicalChildCalls]
    | stopped opening rest before outcome log executed failed =>
      intro slot native fits related
      have current := agree slot native opening rest before related
      dsimp only at current
      rw [executed, failed] at current
      obtain ⟨error, updated, returned⟩ := current
      simp [runClassicalChildCalls, returned, bind_tc_ok]
    | passed opening rest before after outcome observed later result executed advanced tail ih =>
      intro slot native fits related
      have current := agree slot native opening rest before related
      dsimp only at current
      rw [executed, advanced] at current
      obtain ⟨updated, returned, continued⟩ := current
      have one : (1#usize : Std.Usize).val = 1 := rfl
      obtain ⟨next, added, nextValue⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := slot) (y := 1#usize) (by simp only [one, List.length_cons] at *; omega))
      simp only [one] at nextValue
      simp only [List.length_cons, runClassicalChildCalls, returned, bind_tc_ok, added]
      apply ih next updated
      · simp only [nextValue, List.length_cons] at fits ⊢
        omega
      · simpa only [nextValue] using continued
  have count : (7#usize : Std.Usize).val = 7 := by decide
  rw [classical_child_calls_exact, count, ← length]
  exact acceptTrace (NativeGoldAccumulatorOpenings.loop_trace ctx.tables ctx.fieldFuel choose ctx.workerFuel
    (NativeGoldAccumulatorProgram.calls ctx work.queries) ⟨work.queries.compression.parent, memory, []⟩ world)
    0#usize native (by rw [length]; scalar_tac) related

open NativeGoldNttRelationOpenings in
/-- Successful accumulator openings preserve the final callback state,
related to the modeled progress at the end of the seven-call sequence. -/
theorem classical_accumulator_opening_child_handoff {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (ctx : NativeGoldAccumulatorProgram.Context) (work : NativeGoldAccumulatorProgram.Prepared)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (represents : F → Nat → List Call → Progress M → Prop)
    (agree : AccumulatorOpeningCallbackAgreement call ctx choose world represents)
    (native : F) (length : (NativeGoldAccumulatorProgram.calls ctx work.queries).length = 7)
    (related : represents native 0 (NativeGoldAccumulatorProgram.calls ctx work.queries)
      ⟨work.queries.compression.parent, memory, []⟩) :
    match (OracleProgram.run (NativeGoldAccumulatorProgram.openings ctx work choose memory) world).run.1 with
    | .done progress => ∃ updated, statement.classical_child_handoff call native 7#usize = ok (.Ok updated) ∧
        represents updated 7 [] progress
    | .stopped .. => ∃ error, statement.classical_child_handoff call native 7#usize = ok (.Err error) := by
  unfold AccumulatorOpeningCallbackAgreement at agree
  have acceptTrace {calls before result log}
      (trace : NativeGoldAccumulatorOpenings.Trace ctx.tables ctx.fieldFuel choose ctx.workerFuel world
        calls before result log) :
      ∀ (slot : Std.Usize) native, slot.val + calls.length ≤ Usize.max →
        represents native slot.val calls before →
        match (generalizing := false) result with
        | .done progress => ∃ updated, runClassicalChildHandoff call calls.length slot native = ok (.Ok updated) ∧
            represents updated (slot.val + calls.length) [] progress
        | .stopped .. => ∃ error, runClassicalChildHandoff call calls.length slot native = ok (.Err error) := by
    induction trace with
    | done before =>
      intro slot native fits related
      exact ⟨native, rfl, by simpa using related⟩
    | stopped opening rest before outcome log executed failed =>
      intro slot native fits related
      have current := agree slot native opening rest before related
      dsimp only at current
      rw [executed, failed] at current
      obtain ⟨error, updated, returned⟩ := current
      exact ⟨error, by simp [runClassicalChildHandoff, returned, bind_tc_ok]⟩
    | passed opening rest before after outcome observed later result executed advanced tail ih =>
      intro slot native fits related
      have current := agree slot native opening rest before related
      dsimp only at current
      rw [executed, advanced] at current
      obtain ⟨updated, returned, continued⟩ := current
      have one : (1#usize : Std.Usize).val = 1 := rfl
      obtain ⟨next, added, nextValue⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := slot) (y := 1#usize) (by simp only [one, List.length_cons] at *; omega))
      simp only [one] at nextValue
      simp only [List.length_cons, runClassicalChildHandoff, returned, bind_tc_ok, added]
      have endSlot : next.val + rest.length = slot.val + (opening :: rest).length := by
        simp only [nextValue, List.length_cons]
        omega
      have tailFits : next.val + rest.length ≤ Usize.max := by
        rw [endSlot]
        exact fits
      have tailRelated : represents updated next.val rest after := by
        simpa only [nextValue] using continued
      have tailProof := ih next updated tailFits tailRelated
      cases result <;> simpa only [endSlot, List.length_cons] using tailProof
  have count : (7#usize : Std.Usize).val = 7 := by decide
  have result := acceptTrace (NativeGoldAccumulatorOpenings.loop_trace ctx.tables ctx.fieldFuel choose ctx.workerFuel
    (NativeGoldAccumulatorProgram.calls ctx work.queries) ⟨work.queries.compression.parent, memory, []⟩ world)
    0#usize native (by rw [length]; scalar_tac) related
  have zero : (0#usize : Std.Usize).val = 0 := rfl
  simpa only [classical_child_handoff_exact, NativeGoldAccumulatorProgram.openings,
    count, length, zero, Nat.zero_add] using result

open ConstructedGoldClassicalAccumulatorEntry in
/-- The parent's accumulator continuation keeps the accepted radix
transcript and succeeds exactly when its seven extracted opening calls do. -/
theorem classical_parent_accumulator_handoff_acceptance {E F M : Type}
    (ctx : Context M) (prior : ConstructedGoldClassicalNttEntry.Prefix M)
    (shape : NativeGoldNttRelationWire.Shape) (ntt : NativeGoldPbsNttLoop.Progress M)
    (radix : NativeGoldPbsRadixLoop.Progress M) (built : Built)
    (builtAt : build ctx prior = some built)
    (world : InputIndexedOracle.World) (work : NativeGoldAccumulatorProgram.Prepared)
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (represents : F → Nat → List NativeGoldNttRelationOpenings.Call → NativeGoldNttRelationOpenings.Progress M → Prop) :
    let accumulator := nativeContext ctx built radix
    let result := (OracleProgram.run
      (NativeGoldAccumulatorProgram.openings accumulator work ctx.radix.ntt.batch radix.memory) world).run.1
    NativeGoldAccumulatorProgram.Origin accumulator ctx.radix.ntt.batch radix.memory world work result →
    AccumulatorOpeningCallbackAgreement call accumulator ctx.radix.ntt.batch world represents →
    represents native 0 (NativeGoldAccumulatorProgram.calls accumulator work.queries)
      ⟨work.queries.compression.parent, radix.memory, []⟩ →
    (statement.classical_child_calls call native 7#usize = ok (.Ok ()) ↔
      ∃ after, (OracleProgram.run (afterRadix ctx (.verification prior shape ntt (.done radix))) world).run.1 =
        .verification prior shape ntt radix built (.verification work (.done after))) := by
  intro accumulator result origin agrees related
  have length := accumulator_call_count_of_origin accumulator ctx.radix.ntt.batch radix.memory world work result origin
  have verification := accumulator_result_of_origin accumulator ctx.radix.ntt.batch radix.memory world
    work result origin
  dsimp only [accumulator] at verification
  have stage : (OracleProgram.run (afterRadix ctx (.verification prior shape ntt (.done radix))) world).run.1 =
      .verification prior shape ntt radix built (.verification work result) := by
    simp only [afterRadix, builtAt, OracleProgram.run_bind, ObservationReplay.run_bind, verification,
      OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]
  have calls := classical_accumulator_opening_calls_acceptance call accumulator work ctx.radix.ntt.batch
    radix.memory world represents agrees native length related
  refine calls.trans ?_
  simp only [stage, result, Outcome.verification.injEq, NativeGoldAccumulatorProgram.Outcome.verification.injEq,
    eq_self, true_and]

open ConstructedGoldClassicalAccumulatorEntry in
/-- A successful return from the seven native openings preserves the
accumulator progress needed to construct the monomial continuation. -/
theorem classical_parent_accumulator_child_handoff {E F M : Type}
    (ctx : Context M) (prior : ConstructedGoldClassicalNttEntry.Prefix M)
    (shape : NativeGoldNttRelationWire.Shape) (ntt : NativeGoldPbsNttLoop.Progress M)
    (radix : NativeGoldPbsRadixLoop.Progress M) (built : Built)
    (builtAt : build ctx prior = some built) (world : InputIndexedOracle.World)
    (work : NativeGoldAccumulatorProgram.Prepared)
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (represents : F → Nat → List NativeGoldNttRelationOpenings.Call → NativeGoldNttRelationOpenings.Progress M → Prop) :
    let accumulator := nativeContext ctx built radix
    let result := (OracleProgram.run
      (NativeGoldAccumulatorProgram.openings accumulator work ctx.radix.ntt.batch radix.memory) world).run.1
    NativeGoldAccumulatorProgram.Origin accumulator ctx.radix.ntt.batch radix.memory world work result →
    AccumulatorOpeningCallbackAgreement call accumulator ctx.radix.ntt.batch world represents →
    represents native 0 (NativeGoldAccumulatorProgram.calls accumulator work.queries)
      ⟨work.queries.compression.parent, radix.memory, []⟩ →
    (OracleProgram.run (afterRadix ctx (.verification prior shape ntt (.done radix))) world).run.1 =
      .verification prior shape ntt radix built (.verification work result) ∧
    (match result with
      | .done progress => ∃ updated, statement.classical_child_handoff call native 7#usize = ok (.Ok updated) ∧
          represents updated 7 [] progress
      | .stopped .. => ∃ error, statement.classical_child_handoff call native 7#usize = ok (.Err error)) := by
  intro accumulator result origin agrees related
  have length := accumulator_call_count_of_origin accumulator ctx.radix.ntt.batch radix.memory world work result origin
  have verification := accumulator_result_of_origin accumulator ctx.radix.ntt.batch radix.memory world
    work result origin
  dsimp only [accumulator] at verification
  refine ⟨?_, classical_accumulator_opening_child_handoff call accumulator work ctx.radix.ntt.batch
    radix.memory world represents agrees native length related⟩
  simp only [afterRadix, builtAt, OracleProgram.run_bind, ObservationReplay.run_bind, verification,
    OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- The output opening uses the coefficient root at the digit-count
slot. Its extracted call accepts exactly when the modeled opening completes,
given PCS callback correspondence. -/
theorem classical_key_switch_output_opening_acceptance {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (ctx : NativeGoldKeySwitchExtraction.Context) (work : NativeGoldKeySwitchExtraction.Work)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (represents : F → List NativeGoldRelationOpenings.Item → NativeGoldRelationOpenings.Progress M → Prop)
    (agree : PcsOpeningCallbackAgreement call ctx.tables work.terminal.query ctx.fieldFuel
      single ctx.workerFuel world represents)
    (native : F)
    (prepared : NativeGoldKeySwitchExtraction.prepare ctx work.tables work.claim = some work.terminal)
    (related : represents native (NativeGoldKeySwitchExtraction.items ctx work)
      ⟨work.machine.inner.state.transcript, memory, []⟩) :
    ctx.input.proof.coefficients.val[ctx.digits.val]? = some work.terminal.source.root ∧
      ((do
        let (result, _) ← call.call_mut native 0#usize
        ok result) = ok (.Ok ()) ↔
        ∃ after, (OracleProgram.run (NativeGoldKeySwitchExtraction.openings ctx work single memory)
          world).run.1 = .done after) := by
  have terminal := NativeGoldKeySwitchExtraction.prepare_spec ctx work.tables work.claim work.terminal prepared
  refine ⟨terminal.2.2.2.2.2, ?_⟩
  rw [← classical_child_calls_one_exact call native]
  exact classical_child_calls_pcs_acceptance call ctx.tables work.terminal.query ctx.fieldFuel
    single ctx.workerFuel world represents agree native 1#usize _ _ rfl related

private theorem monomial_opening_count {M : Type}
    (ctx : NativeGoldMonomialPreparation.Context) (work : NativeGoldMonomialProgram.Work M)
    (world : InputIndexedOracle.World)
    (prepared : (OracleProgram.run (NativeGoldMonomialPreparation.program ctx) world).run.1 =
      .prepared work.start) :
    (NativeGoldMonomialProgram.items ctx work).length = 2 := by
  have start := NativeGoldMonomialPreparation.program_origin ctx world work.start prepared
  have counts := NativeGoldMonomialWire.counts_spec ctx.evaluations ctx.proof start.2.1
  simp only [NativeGoldMonomialProgram.items, List.length_zip, start.2.2.2.1,
    NativeGoldPbsParameters.publicSources, List.length_map, counts.1, counts.2.2.1,
    counts.2.2.2.1, Nat.min_self]

/-- The count guard makes both native PCS calls safe to index. Each call
uses the corresponding model item, in the order of the committed roots. -/
theorem classical_monomial_opening_operands_exact {M : Type}
    (ctx : NativeGoldMonomialPreparation.Context) (work : NativeGoldMonomialProgram.Work M)
    (world : InputIndexedOracle.World)
    (prepared : (OracleProgram.run (NativeGoldMonomialPreparation.program ctx) world).run.1 =
      .prepared work.start)
    (sources : Slice (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored))
    (values : Slice NativeLookupRequestWire.Row) (openings : Slice NativeGoldPcsOpening.Opening)
    (sourceList : sources.val = work.start.evaluations.val)
    (valueList : values.val = ctx.proof.values.val)
    (openingList : openings.val = ctx.proof.openings.val)
    (index : Std.Usize) (inLoop : index.val < 2) :
    ∃ item : NativeGoldRelationOpenings.Item,
      (NativeGoldMonomialProgram.items ctx work)[index.val]? = some item ∧
      statement.linear_opening_operands sources values openings index = ok item := by
  have inside : index.val < (NativeGoldMonomialProgram.items ctx work).length := by
    rw [monomial_opening_count ctx work world prepared]
    exact inLoop
  have paired : ((sources.val.zip values.val).zip openings.val) =
      NativeGoldMonomialProgram.items ctx work := by
    simp only [sourceList, valueList, openingList, NativeGoldMonomialProgram.items]
  have nativeInside : index.val < ((sources.val.zip values.val).zip openings.val).length :=
    by simpa only [paired] using inside
  refine ⟨_, List.getElem?_eq_getElem inside, ?_⟩
  rw [linear_opening_operands_exact sources values openings index nativeInside]
  have same := congrArg (fun (items : List NativeGoldRelationOpenings.Item) => items[index.val]?) paired
  rw [List.getElem?_eq_getElem nativeInside, List.getElem?_eq_getElem inside] at same
  exact congrArg ok (Option.some.inj same)

/-- At the monomial terminal the extracted two-call loop accepts exactly
when the modeled PCS opening loop completes, given callback correspondence. -/
theorem classical_monomial_opening_calls_acceptance {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (ctx : NativeGoldMonomialPreparation.Context) (work : NativeGoldMonomialProgram.Work M)
    (single : NativeGoldPcsProgram.Scheduler M) (world : InputIndexedOracle.World)
    (represents : F → List NativeGoldRelationOpenings.Item → NativeGoldRelationOpenings.Progress M → Prop)
    (agree : PcsOpeningCallbackAgreement call ctx.tables work.terminal.query ctx.fieldFuel
      single ctx.workerFuel world represents)
    (native : F)
    (prepared : (OracleProgram.run (NativeGoldMonomialPreparation.program ctx) world).run.1 =
      .prepared work.start)
    (related : represents native (NativeGoldMonomialProgram.items ctx work)
      ⟨work.machine.inner.state.transcript, work.ntt.memory, []⟩) :
    statement.classical_child_calls call native 2#usize = ok (.Ok ()) ↔
      ∃ after, (OracleProgram.run (NativeGoldMonomialProgram.openings ctx work single) world).run.1 =
        .done after := by
  have length : (NativeGoldMonomialProgram.items ctx work).length = (2#usize : Std.Usize).val :=
    monomial_opening_count ctx work world prepared
  exact classical_child_calls_pcs_acceptance call ctx.tables work.terminal.query ctx.fieldFuel
    single ctx.workerFuel world represents agree native 2#usize _ _ length related

open ConstructedGoldClassicalMonomialEntry in
/-- After the accumulator hands off its transcript, the checked
monomial prefix and the two extracted opening calls determine the stage verdict. -/
theorem classical_parent_monomial_handoff_acceptance {E F M : Type}
    (ctx : Context M) (prior : Prefix M) (context : NativeGoldMonomialPreparation.Context)
    (contextAt : nativeContext ctx prior = some context)
    (work : NativeGoldMonomialProgram.Work M) (world : InputIndexedOracle.World)
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (represents : F → List NativeGoldRelationOpenings.Item → NativeGoldRelationOpenings.Progress M → Prop) :
    let ntt := ctx.accumulator.radix.ntt
    let result := (OracleProgram.run (NativeGoldMonomialProgram.openings context work ntt.single) world).run.1
    NativeGoldMonomialProgram.Origin context ntt.batch ntt.single prior.progress.memory world work result →
    PcsOpeningCallbackAgreement call context.tables work.terminal.query context.fieldFuel
      ntt.single context.workerFuel world represents →
    represents native (NativeGoldMonomialProgram.items context work)
      ⟨work.machine.inner.state.transcript, work.ntt.memory, []⟩ →
    (statement.classical_child_calls call native 2#usize = ok (.Ok ()) ↔
      ∃ after, (OracleProgram.run (afterAccumulator ctx prior.outcome) world).run.1 =
        .verification prior context (.verification work (.done after))) := by
  rcases prior with ⟨earlier, shape, nttProgress, radix, built, accWork, accProgress⟩
  intro ntt result origin agrees related
  have verified := (NativeGoldMonomialProgram.program_verification_iff context ntt.batch ntt.single
    accProgress.memory world work result).mpr origin
  dsimp only [ntt] at verified
  have stage : (OracleProgram.run (afterAccumulator ctx
      (Prefix.outcome ⟨earlier, shape, nttProgress, radix, built, accWork, accProgress⟩)) world).run.1 =
      .verification ⟨earlier, shape, nttProgress, radix, built, accWork, accProgress⟩ context
        (.verification work result) := by
    simp only [Prefix.outcome, afterAccumulator, contextAt, OracleProgram.run_bind, ObservationReplay.run_bind,
      verified, OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]
  have calls := classical_monomial_opening_calls_acceptance call context work ntt.single world
    represents agrees native origin.prepared related
  refine calls.trans ?_
  simp only [stage, result, Outcome.verification.injEq, NativeGoldMonomialProgram.Outcome.verification.injEq,
    eq_self, true_and]

open ConstructedGoldClassicalMonomialEntry in
/-- The two native monomial openings hand their updated state to key
switching, with the same opening progress as the composed model. -/
theorem classical_parent_monomial_child_handoff {E F M : Type}
    (ctx : Context M) (prior : Prefix M) (context : NativeGoldMonomialPreparation.Context)
    (contextAt : nativeContext ctx prior = some context)
    (work : NativeGoldMonomialProgram.Work M) (world : InputIndexedOracle.World)
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (represents : F → List NativeGoldRelationOpenings.Item → NativeGoldRelationOpenings.Progress M → Prop) :
    let ntt := ctx.accumulator.radix.ntt
    let result := (OracleProgram.run (NativeGoldMonomialProgram.openings context work ntt.single) world).run.1
    NativeGoldMonomialProgram.Origin context ntt.batch ntt.single prior.progress.memory world work result →
    PcsOpeningCallbackAgreement call context.tables work.terminal.query context.fieldFuel
      ntt.single context.workerFuel world represents →
    represents native (NativeGoldMonomialProgram.items context work)
      ⟨work.machine.inner.state.transcript, work.ntt.memory, []⟩ →
    (OracleProgram.run (afterAccumulator ctx prior.outcome) world).run.1 =
      .verification prior context (.verification work result) ∧
    (match result with
      | .done progress => ∃ updated, statement.classical_child_handoff call native 2#usize = ok (.Ok updated) ∧
          represents updated [] progress
      | .stopped .. => ∃ error, statement.classical_child_handoff call native 2#usize = ok (.Err error)) := by
  rcases prior with ⟨earlier, shape, nttProgress, radix, built, accWork, accProgress⟩
  intro ntt result origin agrees related
  have verified := (NativeGoldMonomialProgram.program_verification_iff context ntt.batch ntt.single
    accProgress.memory world work result).mpr origin
  dsimp only [ntt] at verified
  have length : (NativeGoldMonomialProgram.items context work).length = (2#usize : Std.Usize).val :=
    monomial_opening_count context work world origin.prepared
  refine ⟨?_, classical_child_handoff_pcs call context.tables work.terminal.query context.fieldFuel
    ntt.single context.workerFuel world represents agrees native 2#usize _ _ length related⟩
  simp only [Prefix.outcome, afterAccumulator, contextAt, OracleProgram.run_bind, ObservationReplay.run_bind,
    verified, OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]


open NativeGoldLinearProgram in
/-- The binding validates every trusted term index, and the proof-count
gate supplies a value row for every source. Together they justify all of
the indexed reads in the extracted linear identity check. -/
theorem extracted_linear_check_after_binding (target : System.Platform.numBits = 64)
    (ctx : Context) (bound : NativeGoldLinearWire.Bound) (world : InputIndexedOracle.World)
    (values : Slice (alloc.vec.Vec Std.U64))
    (relations : List (List (Std.U64 × NativeUsizeMessage.Usize)))
    (rows : values.val.map (fun row => row.val.map wireWord) = ctx.proof.values.val.map Subtype.val)
    (decoded : relations.map (List.map fun (coefficient, source) => (wireWord coefficient, source)) =
      ctx.relations.val.map Subtype.val)
    (binding : (OracleProgram.run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations)
      world).run.1 = some bound)
    (counts : NativeGoldLinearWire.counts ctx.sources ctx.proof = true) :
    extractedLinearCheck target values (nttNativeUsize target bound.first.parameters.width) relations =
      ok (NativeGoldLinearWire.check bound.first.parameters.width ctx.relations ctx.proof) := by
  have validated := (NativeGoldLinearWire.binding_origin _ _ _ _ _ binding).2.1
  simp only [NativeGoldLinearWire.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at validated
  have valueCount := (NativeGoldLinearWire.counts_spec _ _ counts).2
  have rowCount : values.val.length = ctx.proof.values.val.length := by
    simpa only [List.length_map] using congrArg List.length rows
  apply extracted_linear_check_exact target values bound.first.parameters.width relations ctx.relations ctx.proof rows decoded
  intro terms member term termAt
  let toWire (entry : Std.U64 × NativeUsizeMessage.Usize) := (wireWord entry.1, entry.2)
  have mapped : terms.map toWire ∈ ctx.relations.val.map Subtype.val := by
    rw [← decoded]
    exact List.mem_map_of_mem member
  obtain ⟨relation, atRelation, same⟩ := List.mem_map.mp mapped
  have atTerm : toWire term ∈ relation.val := by
    rw [same]
    exact List.mem_map_of_mem termAt
  rw [rowCount, valueCount]
  exact (validated.1.1.2 relation atRelation).2 _ atTerm

open NativeGoldLinearProgram in
/-- After the common query and proof counts are checked, the projected
identity gate and PCS loop agree with the modeled linear continuation. -/
theorem linear_after_query_acceptance {E F M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context) (bound : NativeGoldLinearWire.Bound) (world : InputIndexedOracle.World)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M)
    (sampled : NativeGoldNttRelationSampling.Compression) (query : NativeGoldPcsWire.Query)
    (values : Slice (alloc.vec.Vec Std.U64)) (relations : List (List (Std.U64 × NativeUsizeMessage.Usize)))
    (rows : values.val.map (fun row => row.val.map wireWord) = ctx.proof.values.val.map Subtype.val)
    (decoded : relations.map (List.map fun (coefficient, source) => (wireWord coefficient, source)) =
      ctx.relations.val.map Subtype.val)
    (binding : (OracleProgram.run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations)
      world).run.1 = some bound)
    (counts : NativeGoldLinearWire.counts ctx.sources ctx.proof = true)
    (queryAt : NativeGoldPcsWire.fromPairs sampled.pairs = some query)
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (count : Std.Usize) (sourceCount : count.val = ctx.sources.val.length) (identityError : E)
    (represents : F → List NativeGoldRelationOpenings.Item → NativeGoldRelationOpenings.Progress M → Prop)
    (agree : PcsOpeningCallbackAgreement call ctx.tables query ctx.fieldFuel choose ctx.workerFuel world represents)
    (related : represents native (items ctx) ⟨sampled.parent, memory, []⟩) :
    (do
      let checked ← extractedLinearCheck target values (nttNativeUsize target bound.first.parameters.width) relations
      if checked then statement.classical_child_calls call native count else ok (.Err identityError)) =
      ok (.Ok ()) ↔
      ∃ after, (OracleProgram.run (afterQuery ctx bound choose memory (.done sampled)) world).run.1 =
        .verification ⟨bound, sampled, query⟩ (.done after) := by
  have sizes := NativeGoldLinearWire.counts_spec _ _ counts
  have length : (items ctx).length = count.val := by
    simp only [items, List.length_zip, sizes.1, sizes.2, Nat.min_self, sourceCount]
  have openingsAgree := classical_child_calls_pcs_acceptance call ctx.tables query ctx.fieldFuel choose
    ctx.workerFuel world represents agree native count (items ctx) ⟨sampled.parent, memory, []⟩ length related
  rw [extracted_linear_check_after_binding target ctx bound world values relations rows decoded binding counts, bind_tc_ok]
  cases checked : NativeGoldLinearWire.check bound.first.parameters.width ctx.relations ctx.proof
  · simp [checked, afterQuery, queryAt, counts, OracleProgram.run]
  · simpa only [checked, ite_true, afterQuery, queryAt, counts, OracleProgram.run_bind, ObservationReplay.run_bind,
      OracleProgram.run, CanonicalTranscriptSampler.run_pure, Outcome.verification.injEq, true_and, openings]
      using openingsAgree

open NativeGoldLinearProgram in
/-- The extracted proof-count check rejects the same malformed source
lists as the modeled continuation after common-query sampling. -/
theorem linear_proof_count_rejection {M : Type}
    (ctx : Context) (bound : NativeGoldLinearWire.Bound)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M)
    (sampled : NativeGoldNttRelationSampling.Compression) (query : NativeGoldPcsWire.Query)
    (sources openings values : Std.Usize)
    (sourceCount : sources.val = ctx.sources.val.length)
    (openingCount : openings.val = ctx.proof.openings.val.length)
    (valueCount : values.val = ctx.proof.values.val.length)
    (queryAt : NativeGoldPcsWire.fromPairs sampled.pairs = some query)
    (wrong : ¬ (openings.val = sources.val ∧ values.val = sources.val)) :
    statement.linear_wrong_proof_count sources openings values = ok true ∧
      afterQuery ctx bound choose memory (.done sampled) =
        .pure (.countsRejected ⟨bound, sampled, query⟩) := by
  have wrongModel : ¬ (ctx.proof.openings.val.length = ctx.sources.val.length ∧
      ctx.proof.values.val.length = ctx.sources.val.length) := by
    simpa only [sourceCount, openingCount, valueCount] using wrong
  exact ⟨by simp [linear_wrong_proof_count_exact, wrong],
    by simp [afterQuery, queryAt, NativeGoldLinearWire.counts, wrongModel]⟩

open NativeGoldPbsRadixLoop in
/-- Radix callbacks agree on unavailable preparation, rejection, or
the state passed to the next half. -/
def RadixChildCallbackAgreement {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (input : Input) (single : NativeGoldPcsProgram.Scheduler M)
    (batch : NativeGoldBatchPcsProgram.Scheduler M) (world : InputIndexedOracle.World)
    (represents : F → Progress M → Prop) : Prop :=
  ∀ word native before, represents native before →
    let advanced := (prepare input word.val).bind fun child =>
      let outcome := (OracleProgram.run (NativeGoldRadixProgram.program
        (child.context input.runtime before.parent) single batch before.memory) world).run.1
      advance before child outcome
    match advanced with
    | none => ∃ error updated, call.call_mut native word = ok (.Err error, updated)
    | some after => ∃ updated, call.call_mut native word = ok (.Ok (), updated) ∧ represents updated after

open NativeGoldPbsRadixLoop in
theorem classical_child_calls_radix_acceptance {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (input : Input) (single : NativeGoldPcsProgram.Scheduler M)
    (batch : NativeGoldBatchPcsProgram.Scheduler M) (world : InputIndexedOracle.World)
    (represents : F → Progress M → Prop)
    (agree : RadixChildCallbackAgreement call input single batch world represents)
    (native : F) (count : Std.Usize) (before : Progress M) (related : represents native before) :
    statement.classical_child_calls call native count = ok (.Ok ()) ↔
      ∃ after, (OracleProgram.run (loop input single batch 0 count.val before) world).run.1 = .done after := by
  unfold RadixChildCallbackAgreement at agree
  have traceAccept {half remaining before result log}
      (trace : Trace input single batch world half remaining before result log) :
      ∀ (word : Std.Usize) native, word.val = half →
        half + remaining ≤ Usize.max → represents native before →
        (runClassicalChildCalls call remaining word native = ok (.Ok ()) ↔
          ∃ after, result = .done after) := by
    induction trace with
    | done half before =>
      intro word native atHalf fits relates
      simp [runClassicalChildCalls]
    | unavailable half remaining before failed =>
      intro word native atHalf fits relates
      have current := agree word native before relates
      dsimp only at current
      rw [atHalf, failed] at current
      obtain ⟨error, updated, called⟩ := current
      simp [runClassicalChildCalls, called, bind_tc_ok]
    | stopped half remaining before child outcome log prepared executed failed =>
      intro word native atHalf fits relates
      have current := agree word native before relates
      dsimp only at current
      rw [atHalf, prepared] at current
      simp only [Option.bind_some, executed, failed] at current
      obtain ⟨error, updated, called⟩ := current
      simp [runClassicalChildCalls, called, bind_tc_ok]
    | passed half remaining before after child outcome log later result prepared executed advanced tail ih =>
      intro word native atHalf fits relates
      have current := agree word native before relates
      dsimp only at current
      rw [atHalf, prepared] at current
      simp only [Option.bind_some, executed, advanced] at current
      obtain ⟨updated, called, relatedTail⟩ := current
      have one : (1#usize : Std.Usize).val = 1 := rfl
      obtain ⟨next, added, nextValue⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := word) (y := 1#usize) (by rw [one, atHalf]; omega))
      simp only [one, atHalf] at nextValue
      simp only [runClassicalChildCalls, called, bind_tc_ok, added]
      exact ih next updated nextValue (by omega) relatedTail
  rw [classical_child_calls_exact]
  exact traceAccept (loop_trace input single batch 0 count.val before world) 0#usize native
    rfl (by scalar_tac) related

open NativeGoldPbsRadixLoop in
/-- Preserve the final callback state on both radix halves and return the
first error on unavailable preparation or a rejected child. -/
theorem classical_child_handoff_radix {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (input : Input) (single : NativeGoldPcsProgram.Scheduler M)
    (batch : NativeGoldBatchPcsProgram.Scheduler M) (world : InputIndexedOracle.World)
    (represents : F → Progress M → Prop)
    (agree : RadixChildCallbackAgreement call input single batch world represents)
    (native : F) (count : Std.Usize) (before : Progress M) (related : represents native before) :
    match (OracleProgram.run (loop input single batch 0 count.val before) world).run.1 with
    | .done progress => ∃ updated, statement.classical_child_handoff call native count = ok (.Ok updated) ∧
        represents updated progress
    | _ => ∃ error, statement.classical_child_handoff call native count = ok (.Err error) := by
  unfold RadixChildCallbackAgreement at agree
  have traceAccept {half remaining before result log}
      (trace : Trace input single batch world half remaining before result log) :
      ∀ (word : Std.Usize) native, word.val = half →
        half + remaining ≤ Usize.max → represents native before →
        match (generalizing := false) result with
        | .done progress => ∃ updated, runClassicalChildHandoff call remaining word native = ok (.Ok updated) ∧
            represents updated progress
        | _ => ∃ error, runClassicalChildHandoff call remaining word native = ok (.Err error) := by
    induction trace with
    | done half before =>
      intro word native atHalf fits relates
      exact ⟨native, rfl, relates⟩
    | unavailable half remaining before failed =>
      intro word native atHalf fits relates
      have current := agree word native before relates
      dsimp only at current
      rw [atHalf, failed] at current
      obtain ⟨error, updated, called⟩ := current
      exact ⟨error, by simp [runClassicalChildHandoff, called, bind_tc_ok]⟩
    | stopped half remaining before child outcome log prepared executed failed =>
      intro word native atHalf fits relates
      have current := agree word native before relates
      dsimp only at current
      rw [atHalf, prepared] at current
      simp only [Option.bind_some, executed, failed] at current
      obtain ⟨error, updated, called⟩ := current
      exact ⟨error, by simp [runClassicalChildHandoff, called, bind_tc_ok]⟩
    | passed half remaining before after child outcome log later result prepared executed advanced tail ih =>
      intro word native atHalf fits relates
      have current := agree word native before relates
      dsimp only at current
      rw [atHalf, prepared] at current
      simp only [Option.bind_some, executed, advanced] at current
      obtain ⟨updated, called, relatedTail⟩ := current
      have one : (1#usize : Std.Usize).val = 1 := rfl
      obtain ⟨next, added, nextValue⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := word) (y := 1#usize) (by rw [one, atHalf]; omega))
      simp only [one, atHalf] at nextValue
      simp only [runClassicalChildHandoff, called, bind_tc_ok, added]
      have tailProof := ih next updated nextValue (by omega) relatedTail
      cases result <;> exact tailProof
  simp only [classical_child_handoff_exact]
  exact traceAccept (loop_trace input single batch 0 count.val before world) 0#usize native
    rfl (by scalar_tac) related

open ConstructedGoldClassicalRadixEntry in
/-- The state returned by the two radix calls is the state used by the
accumulator stage after the modeled radix continuation completes. -/
theorem classical_parent_radix_child_handoff {E F M : Type}
    (ctx : Context M) (ntt : NativeGoldPbsNttLoop.Progress M) (world : InputIndexedOracle.World)
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (represents : F → NativeGoldPbsRadixLoop.Progress M → Prop)
    (agree : RadixChildCallbackAgreement call (loopInput ctx) ctx.ntt.single ctx.ntt.batch world represents)
    (related : represents native ⟨ntt.parent, ntt.memory, []⟩) :
    match (OracleProgram.run (tailProgram ctx ntt) world).run.1 with
    | .done progress => ∃ updated, statement.classical_child_handoff call native 2#usize = ok (.Ok updated) ∧
        represents updated progress
    | _ => ∃ error, statement.classical_child_handoff call native 2#usize = ok (.Err error) :=
  classical_child_handoff_radix call (loopInput ctx) ctx.ntt.single ctx.ntt.batch world
    represents agree native 2#usize ⟨ntt.parent, ntt.memory, []⟩ related

open ConstructedGoldClassicalRadixEntry in
/-- The two extracted radix calls resume from the accepted NTT state.
Their verdict agrees with completion of the modeled radix continuation. -/
theorem classical_parent_radix_handoff_acceptance {E F M : Type}
    (target : System.Platform.numBits = 64) (ctx : Context M)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (shape : NativeGoldNttRelationWire.Shape)
    (ntt : NativeGoldPbsNttLoop.Progress M) (world : InputIndexedOracle.World)
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (represents : F → NativeGoldPbsRadixLoop.Progress M → Prop)
    (agree : RadixChildCallbackAgreement call (loopInput ctx) ctx.ntt.single ctx.ntt.batch world represents)
    (related : represents native ⟨ntt.parent, ntt.memory, []⟩) :
    statement.classical_child_calls call native 2#usize = ok (.Ok ()) ↔
      ∃ after, (OracleProgram.run (calibratedRadixAfterNtt target ctx
        (.verification prior shape (.done ntt))) world).run.1 = .verification prior shape ntt (.done after) := by
  have calls := classical_child_calls_radix_acceptance call (loopInput ctx) ctx.ntt.single ctx.ntt.batch
    world represents agree native 2#usize ⟨ntt.parent, ntt.memory, []⟩ related
  have count : (2#usize : Std.Usize).val = 2 := by decide
  rw [count] at calls
  refine calls.trans ?_
  simp only [calibrated_radix_after_ntt_exact, afterNtt, tailProgram, OracleProgram.run_bind,
    ObservationReplay.run_bind, OracleProgram.run, CanonicalTranscriptSampler.run_pure,
    List.append_nil, Outcome.verification.injEq, eq_self, true_and]

open ConstructedGoldClassicalNttEntry NativeGoldPbsParameters in
/-- With the corresponding NTT shape construction rejected, the Rust
result is the shape error and the modeled NTT continuation performs no
child verification or oracle work. -/
theorem classical_ntt_shape_rejection {S E R M : Type} (target : System.Platform.numBits = 64)
    (ctx : Context R M) (prior : Prefix M) (world : InputIndexedOracle.World)
    (shapeError : E) (ntt radix accumulator monomial keySwitch : core.result.Result Unit E)
    (unavailable : NativeGoldNttRelationWire.construct ctx.runtime.tables (retained ctx.bundle 0) 1024 = none) :
    statement.classical_stage_results (.Ok ()) (.Err shapeError : core.result.Result S E)
      ntt radix accumulator monomial keySwitch = ok (.Err shapeError) ∧
    (OracleProgram.run (calibratedNttAfterPrefix target ctx prior.outcome) world).run =
      (.shapeUnavailable prior, []) := by
  refine ⟨rfl, ?_⟩
  have taken : handoff prior.outcome = some prior := by cases prior; rfl
  simp only [calibrated_ntt_after_prefix_exact, afterPrefix, taken, unavailable,
    OracleProgram.run, CanonicalTranscriptSampler.run_pure]

/-- Once the proof scanner supplies the section boundaries, finishing
the extracted stage results preserves the first Rust error and returns
the measured lengths when the stages all accept. -/
theorem classical_stage_finish_scanned {S E : Type}
    (proofFile : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (boundaries : Std.Usize × Std.Usize × Std.Usize)
    (scanned : statement.proof proofFile profile 12#u32 = ok (some boundaries))
    (hadamard : core.result.Result Unit E) (shape : core.result.Result S E)
    (ntt radix accumulator monomial keySwitch : core.result.Result Unit E) :
    let combined := (do
      let verdict ← statement.classical_stage_results hadamard shape ntt radix accumulator monomial keySwitch
      statement.finish_request verdict boundaries.1 boundaries.2.1 boundaries.2.2)
    ∃ h n : Std.Usize,
      h.val = boundaries.2.1.val - boundaries.1.val ∧ n.val = boundaries.2.2.val - boundaries.2.1.val ∧
      combined = ok (match [hadamard, classicalShapeStatus shape, ntt, radix, accumulator, monomial].foldr (fun current later =>
        match current with | .Ok () => later | .Err error => .Err error) keySwitch with
        | .Ok () => .Ok (h, n)
        | .Err error => .Err error) ∧
      ((∃ lengths, combined = ok (.Ok lengths)) ↔
        hadamard = .Ok () ∧ (∃ constructed, shape = .Ok constructed) ∧ ntt = .Ok () ∧ radix = .Ok () ∧
          accumulator = .Ok () ∧ monomial = .Ok () ∧ keySwitch = .Ok ()) := by
  obtain ⟨h, n, hAt, nAt, finish⟩ := native_request_finish_scanned proofFile profile 12#u32 boundaries scanned
  dsimp only
  rw [classical_stage_results_exact, bind_tc_ok, finish]
  refine ⟨h, n, hAt, nAt, rfl, ?_⟩
  have accepted := classical_stage_results_acceptance hadamard shape ntt radix accumulator monomial keySwitch
  rw [classical_stage_results_exact] at accepted
  rw [← accepted]
  generalize [hadamard, classicalShapeStatus shape, ntt, radix, accumulator, monomial].foldr (fun current later =>
    match current with | .Ok () => later | .Err error => .Err error) keySwitch = verdict
  cases verdict with
  | Err error => simp
  | Ok value => cases value; simp

theorem calibrated_finish_request_exact (accepted : Bool) (relation ntt radix : Std.Usize) :
    calibratedFinishRequest accepted relation ntt radix =
      if accepted then some <$> statement.section_lengths relation ntt radix else ok none := by
  cases accepted with
  | false => rfl
  | true =>
    unfold calibratedFinishRequest observeRequestFinish
    simp only [ite_true, native_request_finish_accepted, bind_assoc_eq, bind_tc_ok]
    cases statement.section_lengths relation ntt radix <;> rfl

/-- Run the extracted joined frontend and return gate around a supplied
verifier decision. The decision is used only after all extracted scans pass. -/
def calibratedJoinedReturnWith (accepts : Slice Std.U8 → Slice Std.U8 → Bool)
    (input : Slice Std.U8) (profile : Array Std.U8 64#usize) :
    Result (Option (Std.Usize × Std.Usize)) :=
  match statement.joined_files input with
  | ok (some (s,b)) =>
    match statement.statement s, statement.proof b profile 12#u32 with
    | ok (some _), ok (some (relation,ntt,radix)) =>
      calibratedFinishRequest (accepts s b) relation ntt radix
    | _, _ => ok none
  | _ => ok none

/-- Observe the joined wrapper with a typed verifier result at its call site. -/
def observeJoinedRequest {E : Type} (core : Slice Std.U8 → Slice Std.U8 → core.result.Result Unit E)
    (input : Slice Std.U8) (profile : Array Std.U8 64#usize) :
    Result (Option (Std.Usize × Std.Usize)) :=
  match statement.joined_files input with
  | ok (some (s,b)) =>
    match statement.statement s, statement.proof b profile 12#u32 with
    | ok (some _), ok (some (relation,ntt,radix)) =>
      observeRequestFinish (core s b) relation ntt radix
    | _, _ => ok none
  | _ => ok none

theorem native_joined_observation_exact {E : Type}
    (core : Slice Std.U8 → Slice Std.U8 → core.result.Result Unit E)
    (input : Slice Std.U8) (profile : Array Std.U8 64#usize) :
    observeJoinedRequest core input profile =
      calibratedJoinedReturnWith
        (fun s b => match core s b with | .Ok () => true | .Err _ => false) input profile := by
  cases joinedAt : statement.joined_files input with
  | fail _ | div => simp only [observeJoinedRequest, calibratedJoinedReturnWith, joinedAt]
  | ok joined =>
    cases joined with
    | none => simp only [observeJoinedRequest, calibratedJoinedReturnWith, joinedAt]
    | some files =>
      obtain ⟨s,b⟩ := files
      cases statementAt : statement.statement s <;>
        cases proofAt : statement.proof b profile 12#u32 <;>
        simp only [observeJoinedRequest, calibratedJoinedReturnWith, joinedAt, statementAt, proofAt]
      rename_i parsed counts
      cases parsed <;> cases counts
      all_goals try rfl
      rename_i parsed layout
      obtain ⟨relation,ntt,radix⟩ := layout
      exact native_finish_observation_exact (core s b) relation ntt radix

/-- A successful joined return comes from the exact scanned statement and
proof slices and a successful verifier decision on those slices. The proof
scanner guarantees the two length subtractions are defined. -/
theorem calibrated_joined_return_with_acceptance
    (accepts : Slice Std.U8 → Slice Std.U8 → Bool)
    (input : Slice Std.U8) (profile : Array Std.U8 64#usize) :
    (∃ lengths, calibratedJoinedReturnWith accepts input profile = ok (some lengths)) ↔
      ∃ s b, statement.joined_files input = ok (some (s,b)) ∧
        calibratedJoinedScans input profile = true ∧ accepts s b = true := by
  constructor
  · rintro ⟨lengths, returned⟩
    unfold calibratedJoinedReturnWith at returned
    split at returned
    next s b joined =>
      split at returned
      next parsed relation ntt radix parsedAt proofAt =>
        have accepted : accepts s b = true := by
          cases verdict : accepts s b with
          | false => simp [calibrated_finish_request_exact, verdict] at returned
          | true => rfl
        exact ⟨s,b,joined,by simp [calibratedJoinedScans,joined,parsedAt,proofAt],accepted⟩
      next => simp at returned
    next => simp at returned
  · rintro ⟨s,b,joined,scanned,accepted⟩
    unfold calibratedJoinedScans at scanned
    rw [joined] at scanned
    change (match statement.statement s, statement.proof b profile 12#u32 with
      | ok (some _), ok (some _) => true
      | _, _ => false) = true at scanned
    split at scanned
    next parsed layout parsedAt proofAt =>
      obtain ⟨relation,ntt,radix⟩ := layout
      obtain ⟨h,n,measured,_,_⟩ := proof_section_lengths b profile 12#u32 (relation,ntt,radix) proofAt
      exact ⟨(h,n),by
        simp [calibratedJoinedReturnWith,joined,parsedAt,proofAt,
          calibrated_finish_request_exact,accepted,measured]
        rfl⟩
    next => simp at scanned

/-- Agreement on inputs reaching the verifier suffices for equality
of the complete observable return, including frontend rejection. -/
theorem calibrated_joined_return_with_congr (left right : Slice Std.U8 → Slice Std.U8 → Bool)
    (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (agree : ∀ s b, statement.joined_files input = ok (some (s, b)) →
      calibratedJoinedScans input profile = true → left s b = right s b) :
    calibratedJoinedReturnWith left input profile = calibratedJoinedReturnWith right input profile := by
  cases joinedAt : statement.joined_files input with
  | fail _ | div => simp only [calibratedJoinedReturnWith, joinedAt]
  | ok joined =>
    cases joined with
    | none => simp only [calibratedJoinedReturnWith, joinedAt]
    | some files =>
      obtain ⟨s, b⟩ := files
      cases statementAt : statement.statement s <;>
        cases proofAt : statement.proof b profile 12#u32 <;>
        simp only [calibratedJoinedReturnWith, joinedAt, statementAt, proofAt]
      rename_i parsed counts
      cases parsed <;> cases counts
      all_goals try rfl
      rw [agree s b joinedAt (by simp only [calibratedJoinedScans, joinedAt, statementAt, proofAt])]

open ConstructedGoldPbsExternalSetup in
/-- The joined verifier returns the two checked native section lengths
only after the composed verifier accepts. -/
noncomputable def calibratedJoinedReturn {M : Type} (target : System.Platform.numBits = 64)
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : Key) (initial : M) (roots : Roots)
    (input : Slice Std.U8) (profile : Array Std.U8 64#usize) (world : InputIndexedOracle.World) :
    Result (Option (Std.Usize × Std.Usize)) :=
  calibratedJoinedReturnWith
    (fun _ _ => calibratedCoreResponse target trusted key initial roots (input.val.map wireByte) world)
    input profile

open ConstructedGoldPbsExternalSetup in
/-- The return agreement required by the adaptive transfer follows from
verifier acceptance agreement on requests that pass the extracted scans. -/
theorem calibrated_joined_body_return_eq {M : Type} (target : System.Platform.numBits = 64)
    (trusted : ConstructedGoldClassicalStandardEntry.Context M) (key : Key)
    (initial : M) (roots : Roots) (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World) (accepts : Slice Std.U8 → Slice Std.U8 → Bool)
    (agree : ∀ s b, statement.joined_files input = ok (some (s, b)) →
      calibratedJoinedScans input profile = true → accepts s b =
      calibratedCoreResponse target trusted key initial roots (input.val.map wireByte) world) :
    calibratedJoinedReturnWith accepts input profile =
      calibratedJoinedReturn target trusted key initial roots input profile world := by
  exact calibrated_joined_return_with_congr _ _ input profile agree

open ConstructedGoldPbsExternalSetup ConstructedGoldPbsExternalVerifier in
/-- Agreement at the typed verifier call gives the same complete joined
return. The core correspondence applies to the packet obtained from
the exact statement and proof slices that reach that call. -/
theorem calibrated_joined_typed_body_return_eq {M E : Type} (target : System.Platform.numBits = 64)
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : Key) (initial : M) (roots : Roots)
    (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World) (pinned : roots.id = profileDigest profile)
    (verify : Slice Std.U8 → Slice Std.U8 → core.result.Result Unit E)
    (coreEq : ∀ s b l r o (packet : Packet M),
      statement.statement s = ok (some (Array.make 3#usize [l,r,o])) →
      packet.statement = statementOf l r o →
      ConstructedGoldPbsExternalPacketCodec.decodeFiles initial (s.val.map wireByte) (b.val.map wireByte) = some packet →
      typedProof (b.val.map wireByte) = some (proofFields
        (packet.proof,packet.accumulator,packet.monomial,packet.switching),[]) →
      packet.proof.profileId = roots.id →
      packet.proof.protocolVersion = 12 →
      (verify s b = .Ok () ↔
        ConstructedGoldPbsExperiment.Accepted (requestContext trusted roots packet) packet.memory world)) :
    observeJoinedRequest verify input profile =
      calibratedJoinedReturn target trusted key initial roots input profile world := by
  rw [native_joined_observation_exact]
  let core (s b : Slice Std.U8) := match verify s b with | .Ok () => true | .Err _ => false
  change calibratedJoinedReturnWith core input profile =
    calibratedJoinedReturn target trusted key initial roots input profile world
  have accepts (s b : Slice Std.U8) : core s b = true ↔ verify s b = .Ok () := by
    unfold core
    cases verify s b with
    | Ok value => cases value; simp
    | Err _ => simp
  have dispatch := calibrated_typed_dispatch_response_eq trusted key roots initial input world profile pinned core
    (fun s b l r o packet fields statementEq decoded proofEq id version => by
      apply Bool.eq_iff_iff.mpr
      exact (accepts s b).trans <|
        (coreEq s b l r o packet fields statementEq decoded proofEq id version).trans
        (response_of_decoded_packet trusted key
          (ConstructedGoldPbsExternalPacketCodec.decodeFiles initial (s.val.map wireByte)) roots
          (b.val.map wireByte) world packet decoded).symm)
  apply calibrated_joined_body_return_eq
  intro s b joined scans
  rw [calibrated_core_response_exact, ← dispatch, joined]
  simp only [calibratedJoinedScans, joined] at scans
  change (match statement.statement s, statement.proof b profile 12#u32 with
    | ok (some _), ok (some _) => true
    | _, _ => false) = true at scans
  cases statementAt : statement.statement s with
  | ok parsed =>
    cases parsed with
    | some parsed =>
      cases proofAt : statement.proof b profile 12#u32 with
      | ok layout => cases layout <;> simp_all
      | fail _ | div => simp_all
    | none => simp_all
  | fail _ | div => simp_all

open ConstructedGoldPbsExternalSetup ConstructedGoldPbsExternalVerifier in
/-- A decoded request with a rejecting verifier outcome returns no section lengths. -/
theorem calibrated_joined_return_rejection {M : Type} (target : System.Platform.numBits = 64)
    (trusted ctx : ConstructedGoldClassicalStandardEntry.Context M) (key : Key)
    (initial memory : M) (roots : Roots) (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World)
    (decoded : (deploy trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial) roots).decode
      (input.val.map wireByte) = some (ctx, memory))
    (rejected : ¬ ConstructedGoldPbsExperiment.Accepted ctx memory world) :
    calibratedJoinedReturn target trusted key initial roots input profile world = ok none := by
  have responseRejected : response trusted.bundle
      (deploy trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial) roots)
      (input.val.map wireByte) world = false := by
    simp [response, decoded, passes, rejected]
  unfold calibratedJoinedReturn calibratedJoinedReturnWith
  simp only [calibrated_finish_request_exact]
  rw [calibrated_core_response_exact, responseRejected]
  split
  · split <;> rfl
  · rfl

open ConstructedGoldPbsExternalSetup ConstructedGoldPbsExternalVerifier in
/-- A joined request that rejects before the key-switch stage returns no section lengths. -/
theorem calibrated_joined_return_prior_rejection {M : Type} (target : System.Platform.numBits = 64)
    (trusted ctx : ConstructedGoldClassicalStandardEntry.Context M) (key : Key)
    (initial memory : M) (roots : Roots) (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World) (rejection : ConstructedGoldClassicalMonomialEntry.Outcome M)
    (decoded : (deploy trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial) roots).decode
      (input.val.map wireByte) = some (ctx, memory))
    (stopped : (OracleProgram.run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .prior rejection) :
    calibratedJoinedReturn target trusted key initial roots input profile world = ok none := by
  apply calibrated_joined_return_rejection target trusted ctx key initial memory roots input profile world decoded
  simp [ConstructedGoldPbsExperiment.Accepted, stopped]

open ConstructedGoldPbsExternalSetup in
/-- A failing native key-switch source count guard rejects the joined
request before either section length is returned. -/
theorem calibrated_joined_return_key_switch_count_rejection {Root M : Type}
    (target : System.Platform.numBits = 64)
    (trusted ctx : ConstructedGoldClassicalStandardEntry.Context M) (key : Key)
    (initial memory : M) (roots : Roots) (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World) (co ev : Slice Root)
    (decoded : (deploy trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial) roots).decode
      (input.val.map wireByte) = some (ctx, memory))
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (verified : (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program
      (ConstructedGoldClassicalStandardEntry.original ctx).monomial memory) world).run.1 = prior.outcome) :
    let keySwitch := ConstructedGoldClassicalKeySwitchEntry.nativeContext
      (ConstructedGoldClassicalStandardEntry.original ctx) prior
    co.val.length = keySwitch.front.input.proof.coefficients.val.length →
    ev.val.length = keySwitch.front.input.proof.evaluations.val.length →
    (OracleProgram.run (NativeGoldKeySwitchBinding.preflight keySwitch.front.input) world).run.1 = some 13 →
    NativeGoldKeySwitchWire.digits keySwitch.front.input.key.config = some 13 →
    statement.wrong_key_switch_counts co ev 13#usize ≠ ok false →
    calibratedJoinedReturn target trusted key initial roots input profile world = ok none := by
  intro keySwitch coefficients evaluations ready digits rejected
  have result := standard_key_switch_binding_count_rejection ctx co ev memory world prior verified
    coefficients evaluations ready digits rejected
  have stopped := congrArg Prod.fst result
  apply calibrated_joined_return_rejection target trusted ctx key initial memory roots input profile world decoded
  simp [ConstructedGoldPbsExperiment.Accepted, stopped]

open ConstructedGoldPbsExternalSetup in
/-- A failed key-switch product terminal returns no section lengths.
The observations end at the key-switch prefix, before any radix work. -/
theorem calibrated_joined_return_key_switch_product_rejection {M : Type}
    (target : System.Platform.numBits = 64)
    (trusted ctx : ConstructedGoldClassicalStandardEntry.Context M) (key : Key)
    (initial memory : M) (roots : Roots) (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World)
    (decoded : (deploy trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial) roots).decode
      (input.val.map wireByte) = some (ctx, memory))
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (prepared : NativeGoldKeySwitchPrefix.Prepared M) (ntt : NativeGoldPbsNttLoop.Progress M)
    (product : NativeGoldRelationVerification.Context) (relation : NativeGoldRelationPreflight.Prepared)
    (zero : NativeGoldSingleZeroVerifier.Machine)
    (verified : (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program
      (ConstructedGoldClassicalStandardEntry.original ctx).monomial memory) world).run.1 = prior.outcome) :
    let original := ConstructedGoldClassicalStandardEntry.original ctx
    let keySwitch := ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior
    let nttContext := original.monomial.accumulator.radix.ntt
    let prefixRun := (OracleProgram.run
      (calibratedKeySwitchPrefix target keySwitch.front nttContext.single nttContext.batch prior.progress.memory) world).run
    prefixRun.1 = .verification prepared ntt product (.terminalRejected relation zero) →
    calibratedJoinedReturn target trusted key initial roots input profile world = ok none ∧
      (OracleProgram.run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2 =
        (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program original.monomial memory) world).run.2 ++
          prefixRun.2 := by
  intro original keySwitch nttContext prefixRun rejected
  let failure : NativeGoldKeySwitchPrefix.Outcome M :=
    .verification prepared ntt product (.terminalRejected relation zero)
  have prefixAt : (OracleProgram.run
      (NativeGoldKeySwitchPrefix.program keySwitch.front nttContext.single nttContext.batch prior.progress.memory) world).run.1 =
        failure := by
    simpa only [prefixRun, calibrated_key_switch_prefix_exact, failure] using rejected
  have native : (OracleProgram.run
      (NativeGoldKeySwitchProgram.program keySwitch nttContext.single nttContext.batch prior.progress.memory) world).run =
        (.front failure, prefixRun.2) := by
    simp only [NativeGoldKeySwitchProgram.program, OracleProgram.run_bind, ObservationReplay.run_bind,
      prefixAt, failure, NativeGoldKeySwitchProgram.afterPrefix, OracleProgram.run,
      CanonicalTranscriptSampler.run_pure, List.append_nil, prefixRun, calibrated_key_switch_prefix_exact]
  have standard : (OracleProgram.run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run =
      (.verification prior (.front failure),
        (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program original.monomial memory) world).run.2 ++
          prefixRun.2) := by
    have handoff := key_switch_starts_after_monomial original memory world prior verified
    change (OracleProgram.run (ConstructedGoldClassicalKeySwitchEntry.program original memory) world).run = _
    exact handoff.2.trans (by rw [native])
  refine ⟨?_, congrArg Prod.snd standard⟩
  apply calibrated_joined_return_rejection target trusted ctx key initial memory roots input profile world decoded
  have stopped := congrArg Prod.fst standard
  simp [ConstructedGoldPbsExperiment.Accepted, stopped]

open ConstructedGoldPbsExternalSetup in
/-- The extracted product terminal can reject a joined request directly
from the preceding stage results, while accounting for every observation
through the final ZeroCheck step. -/
theorem calibrated_joined_return_product_arithmetic_rejection {M : Type}
    (target : System.Platform.numBits = 64)
    (trusted ctx : ConstructedGoldClassicalStandardEntry.Context M) (key : Key)
    (initial memory : M) (roots : Roots) (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World)
    (decoded : (deploy trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial) roots).decode
      (input.val.map wireByte) = some (ctx, memory))
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (prepared : NativeGoldKeySwitchPrefix.Prepared M) (ntt : NativeGoldPbsNttLoop.Progress M)
    (product : NativeGoldRelationVerification.Context) (relation : NativeGoldRelationPreflight.Prepared)
    (zero : NativeGoldSingleZeroVerifier.Machine) (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (before : NativeTranscript.Transcript) :
    let original := ConstructedGoldClassicalStandardEntry.original ctx
    let keySwitch := (ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior).front
    let nttContext := original.monomial.accumulator.radix.ntt
    let monomialRun := (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program original.monomial memory) world).run
    let bindingRun := (OracleProgram.run (NativeGoldKeySwitchBinding.binding keySwitch.parent keySwitch.input) world).run
    let inputRun := (OracleProgram.run (NativeGoldKeySwitchInput.program
      (NativeGoldKeySwitchPrefix.inputContext keySwitch prepared.bound prepared.table)
      nttContext.single prior.progress.memory) world).run
    let linkRun := (OracleProgram.run (NativeGoldKeySwitchPrefix.links keySwitch
      prepared.bound prepared.table prepared.work prepared.input) world).run
    let nttRun := (OracleProgram.run (NativeGoldKeySwitchPrefix.nttProgram keySwitch prepared nttContext.batch) world).run
    let preflightRun := (OracleProgram.run (NativeGoldRelationPreflight.begin NativeGoldBlockCode.description.row
      product.parent product.shape product.sources product.proof.values product.proof.openings.val.length) world).run
    let zeroRun := (OracleProgram.run (calibratedSingleZeroSteps product.shape product.proof.zero product.zeroFuel
      (calibratedSingleZeroInitial relation.parent product.shape product.proof.zero)) world).run
    monomialRun.1 = prior.outcome →
    bindingRun.1 = some prepared.bound →
    NativeGoldKeySwitchWire.nttCounts keySwitch.input prepared.bound.digits = true →
    NativeGoldKeySwitchTables.input keySwitch.input = some prepared.table →
    inputRun.1 = .verification prepared.work (.done prepared.input) →
    linkRun.1 = some prepared →
    nttRun.1 = .done ntt →
    NativeGoldKeySwitchPrefix.productContext keySwitch prepared ntt = some product →
    preflightRun.1 = (before, some relation) →
    zeroRun.1 = zero →
    zero.inner.control = .finished [claim] →
    packedTerminalCheck product.shape claim product.proof.values.val = ok false →
    calibratedJoinedReturn target trusted key initial roots input profile world = ok none ∧
      (OracleProgram.run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2 =
        monomialRun.2 ++ (bindingRun.2 ++ (inputRun.2 ++ (linkRun.2 ++
          (nttRun.2 ++ (preflightRun.2 ++ zeroRun.2))))) := by
  intro original keySwitch nttContext monomialRun bindingRun inputRun linkRun nttRun preflightRun zeroRun
    monomial bound counts table knownInput linked transformed assembled preflight zeroAt finished rejected
  have terminal := calibrated_relation_terminal_rejection product nttContext.single ntt.memory world
    before relation zero claim preflight zeroAt finished rejected
  have throughProduct := calibrated_key_switch_product_outcome target keySwitch nttContext.single nttContext.batch
    prior.progress.memory world prepared ntt product (.terminalRejected relation zero)
    bound counts table knownInput linked transformed assembled (congrArg Prod.fst terminal)
  have returned := calibrated_joined_return_key_switch_product_rejection target trusted ctx key initial memory roots
    input profile world decoded prior prepared ntt product relation zero monomial (congrArg Prod.fst throughProduct)
  refine ⟨returned.1, returned.2.trans ?_⟩
  change monomialRun.2 ++ (OracleProgram.run
    (calibratedKeySwitchPrefix target keySwitch nttContext.single nttContext.batch prior.progress.memory) world).run.2 = _
  rw [congrArg Prod.snd throughProduct, congrArg Prod.snd terminal]

open ConstructedGoldPbsExternalSetup in
/-- A failed final key-switch opening cannot produce an accepting joined return. -/
theorem calibrated_joined_return_final_opening_rejection {M : Type} (target : System.Platform.numBits = 64)
    (trusted ctx : ConstructedGoldClassicalStandardEntry.Context M) (key : Key)
    (initial memory : M) (roots : Roots) (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World)
    (decoded : (deploy trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial) roots).decode
      (input.val.map wireByte) = some (ctx, memory))
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) (reached : NativeGoldKeySwitchProgram.Reached M)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress M)
    (call : NativeGoldRelationOpenings.Call) (failure : NativeGoldPcsProgram.Outcome M)
    (verified : (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program
      (ConstructedGoldClassicalStandardEntry.original ctx).monomial memory) world).run.1 = prior.outcome) :
    let keySwitch := ConstructedGoldClassicalKeySwitchEntry.nativeContext
      (ConstructedGoldClassicalStandardEntry.original ctx) prior
    (OracleProgram.run (NativeGoldKeySwitchPrefix.program keySwitch.front ctx.single ctx.batch
      prior.progress.memory) world).run.1 = reached.product.outcome →
    NativeGoldKeySwitchProgram.radixContext keySwitch reached.product = some reached.context →
    (OracleProgram.run (NativeGoldRadixProgram.program reached.context ctx.single ctx.batch
      reached.product.progress.memory) world).run.1 = .lookup reached.radix reached.lookup →
    NativeGoldRadixProgram.completion reached.lookup = some reached.completed →
    (OracleProgram.run (NativeGoldKeySwitchExtraction.program
      (NativeGoldKeySwitchProgram.extractionContext keySwitch reached) ctx.single
      reached.completed.batches.memory) world).run.1 = .verification work (.stopped progress call failure) →
    calibratedJoinedReturn target trusted key initial roots input profile world = ok none := by
  intro keySwitch product constructed radix completed rejected
  have stopped := standard_key_switch_extraction_outcome ctx memory world prior reached verified
    product constructed radix completed _ rejected
  apply calibrated_joined_return_rejection target trusted ctx key initial memory roots input profile world decoded
  simp [ConstructedGoldPbsExperiment.Accepted, stopped]

open ConstructedGoldPbsExternalSetup in
/-- A joined request with a failed radix child returns rejection without
passing either section length through the native return gate. -/
theorem calibrated_joined_return_radix_rejection {M : Type} (target : System.Platform.numBits = 64)
    (trusted ctx : ConstructedGoldClassicalStandardEntry.Context M) (key : Key)
    (initial memory : M) (roots : Roots) (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World)
    (decoded : (deploy trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial) roots).decode
      (input.val.map wireByte) = some (ctx, memory))
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (shape : NativeGoldNttRelationWire.Shape)
    (ntt : NativeGoldPbsNttLoop.Progress M) (progress : NativeGoldPbsRadixLoop.Progress M)
    (call : NativeGoldPbsRadixLoop.Call) (failed : NativeGoldRadixProgram.Outcome M)
    (rejected : (OracleProgram.run (ConstructedGoldClassicalRadixEntry.program
      (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix memory) world).run.1 =
      .verification prior shape ntt (.stopped progress call failed)) :
    calibratedJoinedReturn target trusted key initial roots input profile world = ok none := by
  have stopped := standard_radix_rejection ctx memory world prior shape ntt progress call failed rejected
  exact calibrated_joined_return_prior_rejection target trusted ctx key initial memory roots input profile world
    _ decoded (congrArg Prod.fst stopped)

open ConstructedGoldPbsExternalSetup in
/-- An accumulator opening failure after both radix children succeed
rejects the joined request before either section length is returned. -/
theorem calibrated_joined_return_accumulator_rejection {M : Type} (target : System.Platform.numBits = 64)
    (trusted ctx : ConstructedGoldClassicalStandardEntry.Context M) (key : Key)
    (initial memory : M) (roots : Roots) (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World)
    (decoded : (deploy trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial) roots).decode
      (input.val.map wireByte) = some (ctx, memory))
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (shape : NativeGoldNttRelationWire.Shape)
    (ntt : NativeGoldPbsNttLoop.Progress M) (radix : NativeGoldPbsRadixLoop.Progress M)
    (built : ConstructedGoldClassicalAccumulatorEntry.Built) (work : NativeGoldAccumulatorProgram.Prepared)
    (progress : NativeGoldNttRelationOpenings.Progress M) (call : NativeGoldNttRelationOpenings.Call)
    (failed : NativeGoldBatchPcsProgram.Outcome M)
    (verified : (OracleProgram.run (ConstructedGoldClassicalRadixEntry.program
      (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix memory) world).run.1 =
      .verification prior shape ntt (.done radix))
    (builtFrom : ConstructedGoldClassicalAccumulatorEntry.build
      (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator prior = some built)
    (rejected : (OracleProgram.run (NativeGoldAccumulatorProgram.program
      (ConstructedGoldClassicalAccumulatorEntry.nativeContext
        (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator built radix)
      (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix.ntt.batch
      radix.memory) world).run.1 = .verification work (.stopped progress call failed)) :
    calibratedJoinedReturn target trusted key initial roots input profile world = ok none := by
  have handoff := accumulator_starts_after_two_radix_children
    (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator
    memory world prior shape ntt radix built verified builtFrom
  have accumulatorRejected := congrArg Prod.fst handoff.2
  simp only [rejected] at accumulatorRejected
  have stopped := standard_accumulator_rejection ctx memory world prior shape ntt radix built work
    progress call failed accumulatorRejected
  exact calibrated_joined_return_prior_rejection target trusted ctx key initial memory roots input profile world
    _ decoded (congrArg Prod.fst stopped)

open ConstructedGoldPbsExternalSetup ConstructedGoldPbsExternalVerifier in
/-- An accepting decoded run returns the two measured section lengths
from the extracted scanner on the exact joined proof slice. -/
theorem calibrated_joined_return_measured {M : Type} (target : System.Platform.numBits = 64)
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : Key) (initial : M) (roots : Roots)
    (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World) (pinned : roots.id = profileDigest profile)
    (accepted : response trusted.bundle
      (deploy trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial) roots)
      (input.val.map wireByte) world = true) :
    ∃ (s b : Slice Std.U8) (relation ntt stop h n : Std.Usize), statement.joined_files input = ok (some (s, b)) ∧
      statement.proof b profile 12#u32 = ok (some (relation, ntt, stop)) ∧
      h.val = ntt.val - relation.val ∧ n.val = stop.val - ntt.val ∧
      calibratedJoinedReturn target trusted key initial roots input profile world = ok (some (h, n)) := by
  obtain ⟨s, b, _, relation, ntt, stop, split, ⟨_, st⟩, _, _, _, _, pr⟩ :=
    calibrated_response_implies_proof_scan trusted key roots initial input world profile pinned accepted
  obtain ⟨h, n, measured, hAt, nAt⟩ := proof_section_lengths b profile 12#u32 (relation, ntt, stop) pr
  refine ⟨s, b, relation, ntt, stop, h, n, split, pr, hAt, nAt, ?_⟩
  simp [calibratedJoinedReturn, calibratedJoinedReturnWith, calibrated_finish_request_exact,
    calibrated_core_response_exact, split, st, pr, accepted, measured]
  rfl

/-- Acceptance of a decoded request is exactly successful monomial
handoff followed by completion of the calibrated key-switch program. -/
theorem calibrated_acceptance_iff_monomial_and_key_switch {M : Type}
    (target : System.Platform.numBits = 64)
    (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M)
    (world : InputIndexedOracle.World) :
    ConstructedGoldPbsExperiment.Accepted ctx memory world ↔
      let original := ConstructedGoldClassicalStandardEntry.original ctx
      let ntt := original.monomial.accumulator.radix.ntt
      ∃ (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
        (reached : NativeGoldKeySwitchProgram.Reached M) (work : NativeGoldKeySwitchExtraction.Work)
        (progress : NativeGoldRelationOpenings.Progress M),
        (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program original.monomial memory)
          world).run.1 = prior.outcome ∧
        (OracleProgram.run (calibratedKeySwitchProgram target
          (ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior) ntt.single ntt.batch
          prior.progress.memory) world).run.1 =
            .verification reached (.verification work (.done progress)) := by
  dsimp only
  constructor
  · rintro ⟨prior, reached, work, progress, accepted⟩
    obtain ⟨monomial, keySwitch⟩ := ConstructedGoldClassicalKeySwitchEntry.program_origin
      (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior _ accepted
    exact ⟨prior, reached, work, progress, monomial, by
      simpa only [calibrated_key_switch_program_exact] using keySwitch⟩
  · rintro ⟨prior, reached, work, progress, monomial, keySwitch⟩
    apply (standard_acceptance_after_monomial ctx memory world prior monomial).2
    exact ⟨reached, work, progress, by
      simpa only [calibrated_key_switch_program_exact] using keySwitch⟩

open ConstructedGoldPbsExternalSetup in
/-- Completing the final key-switch opening after monomial verification
produces the joined success return and preserves both stages' observations. -/
theorem calibrated_joined_return_completed_key_switch {M : Type}
    (target : System.Platform.numBits = 64)
    (trusted : ConstructedGoldClassicalStandardEntry.Context M) (key : Key) (initial : M)
    (roots : Roots) (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World) (pinned : roots.id = profileDigest profile)
    (packet : Packet M)
    (decoded : ConstructedGoldPbsExternalPacketCodec.decode initial (input.val.map wireByte) = some packet)
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) (reached : NativeGoldKeySwitchProgram.Reached M)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress M) :
    let ctx := requestContext trusted roots packet
    let original := ConstructedGoldClassicalStandardEntry.original ctx
    let ntt := original.monomial.accumulator.radix.ntt
    let monomialRun := (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program
      original.monomial packet.memory) world).run
    let keySwitchRun := (OracleProgram.run (calibratedKeySwitchProgram target
      (ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior) ntt.single ntt.batch
      prior.progress.memory) world).run
    monomialRun.1 = prior.outcome →
    keySwitchRun.1 = .verification reached (.verification work (.done progress)) →
    (OracleProgram.run (ConstructedGoldClassicalStandardEntry.program ctx packet.memory) world).run.2 =
      monomialRun.2 ++ keySwitchRun.2 ∧
    ∃ (s b : Slice Std.U8) (relation nttEnd stop h n : Std.Usize), statement.joined_files input = ok (some (s, b)) ∧
      statement.proof b profile 12#u32 = ok (some (relation, nttEnd, stop)) ∧
      h.val = nttEnd.val - relation.val ∧ n.val = stop.val - nttEnd.val ∧
      calibratedJoinedReturn target trusted key initial roots input profile world = ok (some (h, n)) := by
  intro ctx original ntt monomialRun keySwitchRun monomial finished
  have accepted : ConstructedGoldPbsExperiment.Accepted ctx packet.memory world :=
    (calibrated_acceptance_iff_monomial_and_key_switch target ctx packet.memory world).2
      ⟨prior, reached, work, progress, monomial, finished⟩
  have verdict := (response_of_decoded_packet trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial)
    roots (input.val.map wireByte) world packet decoded).2 accepted
  have handoff := key_switch_starts_after_monomial original packet.memory world prior monomial
  refine ⟨?_, calibrated_joined_return_measured target trusted key initial roots input profile world pinned verdict⟩
  simpa only [ConstructedGoldClassicalStandardEntry.program, keySwitchRun, calibrated_key_switch_program_exact,
    monomialRun] using congrArg Prod.snd handoff.2

open ConstructedGoldPbsExternalSetup ConstructedGoldPbsExternalVerifier in
theorem calibrated_joined_return_iff {M : Type} (target : System.Platform.numBits = 64)
    (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : Key) (initial : M) (roots : Roots)
    (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World) (pinned : roots.id = profileDigest profile) :
    (∃ lengths, calibratedJoinedReturn target trusted key initial roots input profile world = ok (some lengths)) ↔
      response trusted.bundle
        (deploy trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial) roots)
        (input.val.map wireByte) world = true := by
  constructor
  · rintro ⟨lengths, returned⟩
    unfold calibratedJoinedReturn calibratedJoinedReturnWith at returned
    simp only [calibrated_finish_request_exact] at returned
    rw [calibrated_core_response_exact] at returned
    split at returned
    · split at returned
      · split at returned
        · assumption
        · simp at returned
      · simp at returned
    · simp at returned
  · intro accepted
    obtain ⟨_, _, _, _, _, h, n, _, _, _, _, returned⟩ :=
      calibrated_joined_return_measured target trusted key initial roots input profile world pinned accepted
    exact ⟨(h, n), returned⟩

open ConstructedGoldPbsExternalSetup in
/-- For a decoded joined request, the successful modeled return is equivalent
to the monomial handoff and the final key-switch opening completing. -/
theorem calibrated_joined_return_iff_completed_key_switch {M : Type}
    (target : System.Platform.numBits = 64)
    (trusted : ConstructedGoldClassicalStandardEntry.Context M) (key : Key) (initial : M)
    (roots : Roots) (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World) (pinned : roots.id = profileDigest profile)
    (packet : Packet M)
    (decoded : ConstructedGoldPbsExternalPacketCodec.decode initial (input.val.map wireByte) = some packet) :
    (∃ lengths, calibratedJoinedReturn target trusted key initial roots input profile world = ok (some lengths)) ↔
      let original := ConstructedGoldClassicalStandardEntry.original (requestContext trusted roots packet)
      let ntt := original.monomial.accumulator.radix.ntt
      ∃ (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
        (reached : NativeGoldKeySwitchProgram.Reached M) (work : NativeGoldKeySwitchExtraction.Work)
        (progress : NativeGoldRelationOpenings.Progress M),
        (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program original.monomial packet.memory)
          world).run.1 = prior.outcome ∧
        (OracleProgram.run (calibratedKeySwitchProgram target
          (ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior) ntt.single ntt.batch
          prior.progress.memory) world).run.1 =
            .verification reached (.verification work (.done progress)) := by
  exact (calibrated_joined_return_iff target trusted key initial roots input profile world pinned).trans
    ((response_of_decoded_packet trusted key (ConstructedGoldPbsExternalPacketCodec.decode initial)
      roots (input.val.map wireByte) world packet decoded).trans
      (calibrated_acceptance_iff_monomial_and_key_switch target
        (requestContext trusted roots packet) packet.memory world))

open ConstructedGoldPbsExternalSetup in
/-- Once the monomial and key-switch handoffs fix the reached terminal,
the joined return succeeds exactly when that terminal completes. -/
theorem calibrated_joined_return_iff_reached_terminal {M : Type} (target : System.Platform.numBits = 64)
    (trusted : ConstructedGoldClassicalStandardEntry.Context M) (key : Key) (initial : M)
    (roots : Roots) (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World) (pinned : roots.id = profileDigest profile)
    (packet : Packet M)
    (decoded : ConstructedGoldPbsExternalPacketCodec.decode initial (input.val.map wireByte) = some packet)
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (terminal : NativeGoldKeySwitchExtraction.Outcome M) :
    let original := ConstructedGoldClassicalStandardEntry.original (requestContext trusted roots packet)
    let ntt := original.monomial.accumulator.radix.ntt
    (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program original.monomial packet.memory)
      world).run.1 = prior.outcome →
    (OracleProgram.run (calibratedKeySwitchProgram target
      (ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior) ntt.single ntt.batch
      prior.progress.memory) world).run.1 = .verification reached terminal →
    ((∃ lengths, calibratedJoinedReturn target trusted key initial roots input profile world = ok (some lengths)) ↔
      ∃ work progress, terminal = .verification work (.done progress)) := by
  intro original ntt monomialAt terminalAt
  have verifier := calibrated_joined_return_iff_completed_key_switch target trusted key initial roots input
    profile world pinned packet decoded
  dsimp only at verifier
  rw [verifier]
  constructor
  · rintro ⟨otherPrior, otherReached, work, progress, otherMonomial, otherTerminal⟩
    have samePrior : otherPrior = prior := by
      rcases otherPrior with ⟨previous, context, work, openings⟩
      rcases prior with ⟨priorPrevious, priorContext, priorWork, priorOpenings⟩
      have equal := otherMonomial.symm.trans monomialAt
      change ConstructedGoldClassicalMonomialEntry.Outcome.verification previous context
          (.verification work (.done openings)) =
        .verification priorPrevious priorContext (.verification priorWork (.done priorOpenings)) at equal
      cases equal
      rfl
    subst otherPrior
    have sameTerminal := NativeGoldKeySwitchProgram.Outcome.verification.inj (terminalAt.symm.trans otherTerminal)
    exact ⟨work, progress, sameTerminal.2⟩
  · rintro ⟨work, progress, finished⟩
    exact ⟨prior, reached, work, progress, monomialAt,
      terminalAt.trans (congrArg (NativeGoldKeySwitchProgram.Outcome.verification reached) finished)⟩

open ConstructedGoldPbsExternalSetup in
/-- When both verifiers reach the final key-switch child, its verdict
agreement suffices for the extracted parent and modeled joined return. -/
theorem classical_parent_iff_joined_at_key_switch {M E F : Type}
    (target : System.Platform.numBits = 64)
    (trusted : ConstructedGoldClassicalStandardEntry.Context M) (key : Key) (initial : M)
    (roots : Roots) (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World) (pinned : roots.id = profileDigest profile)
    (packet : Packet M)
    (decoded : ConstructedGoldPbsExternalPacketCodec.decode initial (input.val.map wireByte) = some packet)
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (work : NativeGoldKeySwitchExtraction.Work)
    (opening : NativeGoldRelationOpenings.Result M)
    (stages : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native beforeKeySwitch : F)
    (earlierStages : ClassicalStagesSucceeded stages [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize]
      native beforeKeySwitch)
    (agrees : (∃ updated, stages.call_mut beforeKeySwitch 6#usize = ok (.Ok (), updated)) ↔
      ∃ progress, opening = .done progress) :
    let original := ConstructedGoldClassicalStandardEntry.original (requestContext trusted roots packet)
    let ntt := original.monomial.accumulator.radix.ntt
    (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program original.monomial packet.memory)
      world).run.1 = prior.outcome →
    (OracleProgram.run (calibratedKeySwitchProgram target
      (ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior) ntt.single ntt.batch
      prior.progress.memory) world).run.1 = .verification reached (.verification work opening) →
    (statement.classical_stage_calls stages native = ok (.Ok ()) ↔
      ∃ lengths, calibratedJoinedReturn target trusted key initial roots input profile world = ok (some lengths)) := by
  intro original ntt monomialAt terminalAt
  have joined := calibrated_joined_return_iff_reached_terminal target trusted key initial roots input profile
    world pinned packet decoded prior reached (.verification work opening) monomialAt terminalAt
  have opened : (∃ other progress,
      NativeGoldKeySwitchExtraction.Outcome.verification work opening = .verification other (.done progress)) ↔
      ∃ progress, opening = .done progress := by
    constructor
    · rintro ⟨other, progress, verified⟩
      exact ⟨progress, (NativeGoldKeySwitchExtraction.Outcome.verification.inj verified).2⟩
    · rintro ⟨progress, rfl⟩
      exact ⟨work, progress, rfl⟩
  exact (classical_stage_calls_final_verdict stages native beforeKeySwitch earlierStages).trans
    (agrees.trans (opened.symm.trans joined.symm))

/-- The modeled handoff to key switching is equivalent to the six checks in
the extracted parent, using the same states at each continuation. -/
theorem modeled_monomial_handoff_iff_stages {M : Type}
    (ctx : ConstructedGoldClassicalMonomialEntry.Context M) (memory : M)
    (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) :
    let acc := ctx.accumulator
    let radix := acc.radix
    let ntt := radix.ntt
    let done := prior.prior
    ((OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program ctx memory) world).run.1 =
      prior.outcome) ↔
    (OracleProgram.run (ConstructedGoldClassicalNttEntry.prefixProgram ntt memory) world).run.1 =
      done.prior.outcome ∧
    NativeGoldNttRelationWire.construct ntt.runtime.tables (NativeGoldPbsParameters.retained ntt.bundle 0) 1024 =
      some done.shape ∧
    (OracleProgram.run (ConstructedGoldClassicalNttEntry.tailProgram ntt done.prior done.shape) world).run.1 =
      .done done.ntt ∧
    (OracleProgram.run (ConstructedGoldClassicalRadixEntry.tailProgram radix done.ntt) world).run.1 =
      .done done.radix ∧
    (ConstructedGoldClassicalAccumulatorEntry.build acc done.prior = some done.built ∧
      (OracleProgram.run (NativeGoldAccumulatorProgram.program
        (ConstructedGoldClassicalAccumulatorEntry.nativeContext acc done.built done.radix)
        ntt.batch done.radix.memory) world).run.1 = .verification done.work (.done done.progress)) ∧
    (ConstructedGoldClassicalMonomialEntry.nativeContext ctx done = some prior.context ∧
      (OracleProgram.run (NativeGoldMonomialProgram.program prior.context ntt.batch ntt.single
        done.progress.memory) world).run.1 = .verification prior.work (.done prior.progress)) := by
  intro acc radix ntt done
  constructor
  · intro reached
    obtain ⟨accAt, monomialContext, monomialAt⟩ :=
      ConstructedGoldClassicalMonomialEntry.program_origin ctx memory world done prior.context _ reached
    obtain ⟨radixAt, built, accumulated⟩ := ConstructedGoldClassicalAccumulatorEntry.program_origin
      acc memory world done.prior done.shape done.ntt done.radix done.built _ accAt
    obtain ⟨nttAt, compared⟩ := ConstructedGoldClassicalRadixEntry.program_origin
      radix memory world done.prior done.shape done.ntt _ radixAt
    obtain ⟨hadamard, shape, linked⟩ := ConstructedGoldClassicalNttEntry.program_origin
      ntt memory world done.prior done.shape _ nttAt
    exact ⟨hadamard, shape, linked, compared, ⟨built, accumulated⟩, monomialContext, monomialAt⟩
  · rintro ⟨hadamard, shape, linked, compared, ⟨built, accumulated⟩, monomialContext, monomialAt⟩
    have handoffOf (earlier : ConstructedGoldClassicalNttEntry.Prefix M) :
        ConstructedGoldClassicalNttEntry.handoff earlier.outcome = some earlier := by
      cases earlier
      rfl
    have handoff := handoffOf done.prior
    have nttAt : (OracleProgram.run (ConstructedGoldClassicalNttEntry.program ntt memory) world).run.1 =
        .verification done.prior done.shape (.done done.ntt) := by
      simp only [ConstructedGoldClassicalNttEntry.program, OracleProgram.run_bind, ObservationReplay.run_bind,
        hadamard, ConstructedGoldClassicalNttEntry.afterPrefix, handoff, shape, linked,
        OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]
    dsimp only [ntt] at nttAt
    have radixAt : (OracleProgram.run (ConstructedGoldClassicalRadixEntry.program radix memory) world).run.1 =
        .verification done.prior done.shape done.ntt (.done done.radix) := by
      simp only [ConstructedGoldClassicalRadixEntry.program, OracleProgram.run_bind, ObservationReplay.run_bind,
        nttAt, ConstructedGoldClassicalRadixEntry.afterNtt, compared,
        OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]
    dsimp only [radix] at radixAt
    dsimp only [ntt, radix] at accumulated
    have accAt : (OracleProgram.run (ConstructedGoldClassicalAccumulatorEntry.program acc memory) world).run.1 =
        done.outcome := by
      simp only [ConstructedGoldClassicalAccumulatorEntry.program, OracleProgram.run_bind,
        ObservationReplay.run_bind, radixAt, ConstructedGoldClassicalAccumulatorEntry.afterRadix,
        built, accumulated, ConstructedGoldClassicalMonomialEntry.Prefix.outcome,
        OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]
    dsimp only [acc] at accAt
    dsimp only [ntt, radix, acc] at monomialAt
    change ConstructedGoldClassicalMonomialEntry.nativeContext ctx
      ⟨done.prior, done.shape, done.ntt, done.radix, done.built, done.work, done.progress⟩ =
      some prior.context at monomialContext
    simp only [ConstructedGoldClassicalMonomialEntry.program, OracleProgram.run_bind, ObservationReplay.run_bind,
      accAt, ConstructedGoldClassicalMonomialEntry.Prefix.outcome, ConstructedGoldClassicalMonomialEntry.afterAccumulator,
      monomialContext, monomialAt, ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome,
      OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]
    have reconstruct (state : ConstructedGoldClassicalMonomialEntry.Prefix M) :
        (⟨state.prior, state.shape, state.ntt, state.radix, state.built, state.work, state.progress⟩ :
          ConstructedGoldClassicalMonomialEntry.Prefix M) = state := by
      cases state
      rfl
    exact congrArg (fun before => ConstructedGoldClassicalMonomialEntry.Outcome.verification
      before prior.context (.verification prior.work (.done prior.progress))) (reconstruct done)

/-- The intermediate values carried between the six callbacks before
key switching. Each state retains the data needed by its successor. -/
inductive ClassicalPrefixStage (M : Type) where
  | start (memory : M)
  | hadamard (prior : ConstructedGoldClassicalNttEntry.Prefix M)
  | shape (prior : ConstructedGoldClassicalNttEntry.Prefix M) (shape : NativeGoldNttRelationWire.Shape)
  | ntt (prior : ConstructedGoldClassicalNttEntry.Prefix M) (shape : NativeGoldNttRelationWire.Shape)
      (ntt : NativeGoldPbsNttLoop.Progress M)
  | radix (prior : ConstructedGoldClassicalNttEntry.Prefix M) (shape : NativeGoldNttRelationWire.Shape)
      (ntt : NativeGoldPbsNttLoop.Progress M) (radix : NativeGoldPbsRadixLoop.Progress M)
  | accumulator (prior : ConstructedGoldClassicalMonomialEntry.Prefix M)
  | monomial (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)

/-- Execute the corresponding model continuation for a native callback
index. A failed check produces no handoff. -/
noncomputable def classicalPrefixStageStep {M : Type} (ctx : ConstructedGoldClassicalMonomialEntry.Context M)
    (world : InputIndexedOracle.World) :
    ClassicalPrefixStage M → Std.Usize → Option (ClassicalPrefixStage M) :=
  let acc := ctx.accumulator
  let radix := acc.radix
  let ntt := radix.ntt
  fun state index =>
    match state, index.val with
    | .start memory, 0 =>
      (ConstructedGoldClassicalNttEntry.handoff
        (OracleProgram.run (ConstructedGoldClassicalNttEntry.prefixProgram ntt memory) world).run.1).map
        .hadamard
    | .hadamard prior, 1 =>
      (NativeGoldNttRelationWire.construct ntt.runtime.tables
        (NativeGoldPbsParameters.retained ntt.bundle 0) 1024).map (.shape prior)
    | .shape prior shape, 2 =>
      match (OracleProgram.run (ConstructedGoldClassicalNttEntry.tailProgram ntt prior shape) world).run.1 with
      | .done progress => some (.ntt prior shape progress)
      | _ => none
    | .ntt prior shape progress, 3 =>
      match (OracleProgram.run (ConstructedGoldClassicalRadixEntry.tailProgram radix progress) world).run.1 with
      | .done next => some (.radix prior shape progress next)
      | _ => none
    | .radix prior shape transforms digits, 4 => do
      let built ← ConstructedGoldClassicalAccumulatorEntry.build acc prior
      match (OracleProgram.run (NativeGoldAccumulatorProgram.program
        (ConstructedGoldClassicalAccumulatorEntry.nativeContext acc built digits)
        ntt.batch digits.memory) world).run.1 with
      | .verification work (.done progress) =>
        some (.accumulator ⟨prior, shape, transforms, digits, built, work, progress⟩)
      | _ => none
    | .accumulator prior, 5 => do
      let context ← ConstructedGoldClassicalMonomialEntry.nativeContext ctx prior
      match (OracleProgram.run (NativeGoldMonomialProgram.program context ntt.batch ntt.single
        prior.progress.memory) world).run.1 with
      | .verification work (.done progress) => some (.monomial ⟨prior, context, work, progress⟩)
      | _ => none
    | _, _ => none

/-- The first guarded stage advances exactly when the ordered Hadamard
openings accept. Its successor retains the accepted transcript and
scheduler memory for NTT. -/
theorem classical_hadamard_opening_stage_verdict {E M : Type}
    (ctx : ConstructedGoldClassicalMonomialEntry.Context M) (memory : M)
    (world : InputIndexedOracle.World)
    (profile : NativeGoldProfileWire.Profile) (parent : NativeTranscript.Transcript)
    (inputs : NativeGoldPbsPublicInputs.Output) (binding : NativeGoldPbsInnerBinding.Output)
    (keys : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored))
    (built : NativeGoldPbsHadamardContext.Built) (prepared : NativeGoldRelationPreflight.Prepared)
    (machine : NativeGoldSingleZeroVerifier.Machine) (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (query : NativeGoldPcsWire.Query) (terminal : NativeTranscript.Transcript)
    (result : NativeGoldRelationOpenings.Result M)
    (entered : (OracleProgram.run
      (ConstructedGoldClassicalNttEntry.prefixProgram ctx.accumulator.radix.ntt memory) world).run.1 =
        .ran profile (.entered parent inputs (.entered binding keys built
          (.verification prepared machine claim query terminal result))))
    (returned : Result (core.result.Result Unit E))
    (agrees : returned = ok (.Ok ()) ↔ ∃ progress, result = .done progress) :
    let step := classicalPrefixStageStep ctx world (.start memory) 0#usize
    step = (match (generalizing := false) result with
      | .done progress => some (.hadamard
          ⟨profile, parent, inputs, binding, keys, built, prepared, machine, claim, query, terminal, progress⟩)
      | .stopped .. => none) ∧
      (returned = ok (.Ok ()) ↔ step.isSome = true) := by
  dsimp only
  have stage : classicalPrefixStageStep ctx world (.start memory) 0#usize =
      (match (generalizing := false) result with
       | .done progress => some (.hadamard
           ⟨profile, parent, inputs, binding, keys, built, prepared, machine, claim, query, terminal, progress⟩)
       | .stopped .. => none) := by
    change (ConstructedGoldClassicalNttEntry.handoff
      (OracleProgram.run (ConstructedGoldClassicalNttEntry.prefixProgram ctx.accumulator.radix.ntt memory)
        world).run.1).map ClassicalPrefixStage.hadamard = _
    refine (congrArg (fun outcome =>
      (ConstructedGoldClassicalNttEntry.handoff outcome).map ClassicalPrefixStage.hadamard) entered).trans ?_
    cases result <;> rfl
  refine ⟨stage, agrees.trans ?_⟩
  rw [stage]
  cases result <;> simp

/-- A checked callback verdict and its updated native state give both
directions of the guarded dispatch's stage handoff. -/
theorem classical_stage_callback_handoff {E F M : Type}
    (stages : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (state updated : F) (index : Std.Usize) (returned : core.result.Result Unit E)
    (step : Option (ClassicalPrefixStage M)) (related : F → ClassicalPrefixStage M → Prop)
    (invoked : stages.call_mut state index = ok (returned, updated))
    (verdict : returned = .Ok () ↔ step.isSome = true)
    (handoff : ∀ later, step = some later → related updated later) :
    (∀ after, stages.call_mut state index = ok (.Ok (), after) →
      ∃ later, step = some later ∧ related after later) ∧
    (∀ later, step = some later →
      ∃ after, stages.call_mut state index = ok (.Ok (), after) ∧ related after later) := by
  constructor
  · intro after accepted
    obtain ⟨agrees, same⟩ := Prod.mk.inj (Result.ok.inj (invoked.symm.trans accepted))
    subst after
    obtain ⟨later, stepAt⟩ := Option.isSome_iff_exists.mp (verdict.mp agrees)
    exact ⟨later, stepAt, handoff later stepAt⟩
  · intro later advances
    have accepted : returned = .Ok () := verdict.mpr (by simp [advances])
    exact ⟨updated, by simpa only [accepted] using invoked, handoff later advances⟩

/-- The projected NTT constructor returns its computed count only after
table generation and initialization both succeed on the threaded state. -/
theorem ntt_shape_handoff_acceptance {E F : Type}
    (table : core.ops.function.FnMut F Bool (core.result.Result Unit E))
    (numVars width : Std.Usize) (geometryError : E) (native : F) (count : Std.Usize) :
    statement.ntt_shape_handoff table numVars width geometryError native = ok (.Ok count) ↔
      ∃ shifted generated initialized,
        statement.ntt_constructor_shift numVars = ok shifted ∧
        statement.ntt_constructor_count width 1024#usize shifted = ok (some count) ∧
        table.call_mut native false = ok (.Ok (), generated) ∧
        table.call_mut generated true = ok (.Ok (), initialized) := by
  unfold statement.ntt_shape_handoff
  cases shifted : statement.ntt_constructor_shift numVars with
  | fail error => simp
  | div => simp
  | ok shift =>
    cases geometry : statement.ntt_constructor_count width 1024#usize shift with
    | fail error => simp [bind_tc_ok, geometry]
    | div => simp [bind_tc_ok, geometry]
    | ok found =>
      cases found with
      | none => simp [bind_tc_ok, geometry]
      | some actual =>
        cases generation : table.call_mut native false with
        | fail error => simp [bind_tc_ok, geometry]
        | div => simp [bind_tc_ok, geometry]
        | ok pair =>
          obtain ⟨result, generated⟩ := pair
          cases result with
          | Err error =>
            simp [bind_tc_ok, geometry, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          | Ok success =>
            cases success
            cases initialization : table.call_mut generated true with
            | fail error => simp [bind_tc_ok, geometry, initialization,
                core.result.Result.Insts.CoreOpsTry.branch]
            | div => simp [bind_tc_ok, geometry, initialization,
                core.result.Result.Insts.CoreOpsTry.branch]
            | ok pair =>
              obtain ⟨result, initialized⟩ := pair
              cases result with
              | Err error =>
                simp [bind_tc_ok, geometry, initialization, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
              | Ok success =>
                cases success
                simp [bind_tc_ok, geometry, initialization, core.result.Result.Insts.CoreOpsTry.branch]

/-- The extracted constructor propagates the first table error. A failed
generation returns before the initialization callback can run. -/
theorem ntt_shape_handoff_generation_error {E F : Type}
    (table : core.ops.function.FnMut F Bool (core.result.Result Unit E))
    (numVars width : Std.Usize) (geometryError error : E) (native updated : F)
    (shifted : Option Std.Usize) (count : Std.Usize)
    (shift : statement.ntt_constructor_shift numVars = ok shifted)
    (geometry : statement.ntt_constructor_count width 1024#usize shifted = ok (some count))
    (failed : table.call_mut native false = ok (.Err error, updated)) :
    statement.ntt_shape_handoff table numVars width geometryError native = ok (.Err error) := by
  simp [statement.ntt_shape_handoff, shift, bind_tc_ok, geometry, failed,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- For the calibrated coefficient role, the extracted geometry succeeds
and computes exactly 2048 polynomial blocks before either table callback. -/
theorem calibrated_ntt_shape_geometry (target : System.Platform.numBits = 64)
    (bundle : ClassicalGoldRoleBundle.Bundle) :
    let params := NativeGoldPbsParameters.retained bundle 0
    let numVars := nttNativeUsize target params.numVariables
    let width := nttNativeUsize target params.width
    ∃ shifted, statement.ntt_constructor_shift numVars = ok shifted ∧
      statement.ntt_constructor_count width 1024#usize shifted = ok (some 2048#usize) := by
  intro params numVars width
  have coefficients := ClassicalGoldRoleBundle.stage_geometry bundle .coefficients
  have varsAt : numVars.val = 19 := (Usize.ofNatCore_val_eq _).trans coefficients.1
  have widthAt : width.val = 4 := (Usize.ofNatCore_val_eq _).trans coefficients.2.1
  have sizeAt : (1024#usize : Std.Usize).val = 1024 := rfl
  have fits : 2 ^ 19 * 4 ≤ Usize.max := by
    rw [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, target]
    decide
  have valid : (4 : Nat).isPowerOfTwo ∧ (1024 : Nat).isPowerOfTwo ∧ 4 ≤ 1024 ∧ 19 < 64 := by decide
  have length : 2 ^ 19 * 4 ≤ Usize.max ∧ 1024 ≤ 2 ^ 19 * 4 ∧ 2 ^ 19 * 4 % 1024 = 0 :=
    ⟨fits, by decide, by decide⟩
  obtain ⟨shifted, shift, _⟩ := ntt_constructor_shift_exact target numVars
  obtain ⟨result, ran, measured⟩ := ntt_constructor_geometry_exact target numVars width 1024#usize
  simp only [varsAt, widthAt, sizeAt, ite_eq_left valid, ite_eq_left length] at measured
  obtain ⟨count, present, value⟩ := Option.map_eq_some_iff.mp measured
  have exactCount : count = 2048#usize := UScalar.eq_of_val_eq value
  rw [shift, bind_tc_ok, present, exactCount] at ran
  exact ⟨shifted, shift, ran⟩

/-- With checked geometry, the extracted constructor returns the count
exactly when both native table operations produce the modeled shape. -/
theorem ntt_shape_handoff_matches_model {E F : Type}
    (target : System.Platform.numBits = 64) (tables : NativeGoldBlockCode.Tables)
    (params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (table : core.ops.function.FnMut F Bool (core.result.Result Unit E))
    (geometryError : E) (native : F) (shifted : Option Std.Usize) (count : Std.Usize)
    (shift : statement.ntt_constructor_shift (nttNativeUsize target params.numVariables) = ok shifted)
    (geometry : statement.ntt_constructor_count (nttNativeUsize target params.width) 1024#usize shifted =
      ok (some count))
    (generation : (∃ generated, table.call_mut native false = ok (.Ok (), generated)) ↔
      tables.generate (NativeGoldNttRelationWire.log 1024) = true)
    (initialization : ∀ generated, table.call_mut native false = ok (.Ok (), generated) →
      ((∃ initialized, table.call_mut generated true = ok (.Ok (), initialized)) ↔
        tables.initTable (NativeGoldNttRelationWire.log 1024) = true)) :
    statement.ntt_shape_handoff table (nttNativeUsize target params.numVariables)
      (nttNativeUsize target params.width) geometryError native = ok (.Ok count) ↔
      ∃ shape, NativeGoldNttRelationWire.construct tables params 1024 = some shape ∧
        shape.polynomialSize = 1024 ∧ shape.width = params.width ∧ shape.numPolynomials.val = count.val := by
  have fits : count.val < 2 ^ 64 := by
    simpa only [Usize.bv_toNat, UScalarTy.Usize_numBits_eq, target] using count.bv.isLt
  have size : nttNativeUsize target 1024 = 1024#usize := by
    apply UScalar.eq_of_val_eq
    exact Usize.ofNatCore_val_eq _
  have nativeStatus :
      statement.ntt_shape_handoff table (nttNativeUsize target params.numVariables)
        (nttNativeUsize target params.width) geometryError native = ok (.Ok count) ↔
      tables.generate (NativeGoldNttRelationWire.log 1024) = true ∧
        tables.initTable (NativeGoldNttRelationWire.log 1024) = true := by
    rw [ntt_shape_handoff_acceptance]
    constructor
    · rintro ⟨_, generated, initialized, _, _, made, ready⟩
      exact ⟨generation.mp ⟨generated, made⟩, (initialization generated made).mp ⟨initialized, ready⟩⟩
    · rintro ⟨make, init⟩
      obtain ⟨generated, made⟩ := generation.mpr make
      obtain ⟨initialized, ready⟩ := (initialization generated made).mpr init
      exact ⟨shifted, generated, initialized, shift, geometry, made, ready⟩
  rw [nativeStatus, ← calibrated_ntt_construct_exact target]
  have checked :
      (do
        let shifted ← statement.ntt_constructor_shift (nttNativeUsize target params.numVariables)
        statement.ntt_constructor_count (nttNativeUsize target params.width)
          (nttNativeUsize target 1024) shifted) = ok (some count) := by
    rw [size, shift, bind_tc_ok, geometry]
  simp only [calibratedNttConstruct, checked, Option.map_some, nttShapeFromCount, Option.bind_some,
    dite_eq_left fits]
  cases made : tables.generate (NativeGoldNttRelationWire.log 1024) <;>
    cases ready : tables.initTable (NativeGoldNttRelationWire.log 1024) <;> simp [made, ready]

/-- The calibrated stage can use the native constructor's return directly.
Its count and the trusted coefficient geometry uniquely fix the shape. -/
theorem classical_prefix_calibrated_shape_handoff {M E F : Type}
    (target : System.Platform.numBits = 64) (ctx : ConstructedGoldClassicalMonomialEntry.Context M)
    (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalNttEntry.Prefix M)
    (table : core.ops.function.FnMut F Bool (core.result.Result Unit E))
    (geometryError : E) (native : F) :
    let ntt := ctx.accumulator.radix.ntt
    let params := NativeGoldPbsParameters.retained ntt.bundle 0
    let shape : NativeGoldNttRelationWire.Shape := ⟨1024, 4, 2048⟩
    ((∃ generated, table.call_mut native false = ok (.Ok (), generated)) ↔
      ntt.runtime.tables.generate (NativeGoldNttRelationWire.log 1024) = true) →
    (∀ generated, table.call_mut native false = ok (.Ok (), generated) →
      ((∃ initialized, table.call_mut generated true = ok (.Ok (), initialized)) ↔
        ntt.runtime.tables.initTable (NativeGoldNttRelationWire.log 1024) = true)) →
    (statement.ntt_shape_handoff table (nttNativeUsize target params.numVariables)
      (nttNativeUsize target params.width) geometryError native = ok (.Ok 2048#usize) ↔
      classicalPrefixStageStep ctx world (.hadamard prior) 1#usize = some (.shape prior shape)) := by
  intro ntt params shape generation initialization
  obtain ⟨shifted, shift, geometry⟩ := calibrated_ntt_shape_geometry target ntt.bundle
  have width : params.width = 4 :=
    Fin.ext (ClassicalGoldRoleBundle.stage_geometry ntt.bundle .coefficients).2.1
  rw [ntt_shape_handoff_matches_model target ntt.runtime.tables params table geometryError native
    shifted 2048#usize shift geometry generation initialization]
  change _ ↔ (NativeGoldNttRelationWire.construct ntt.runtime.tables params 1024).map
    (ClassicalPrefixStage.shape prior) = some (.shape prior shape)
  constructor
  · rintro ⟨actual, built, size, packing, blocks⟩
    have same : actual = shape := by
      cases actual
      simp only [shape, NativeGoldNttRelationWire.Shape.mk.injEq]
      exact ⟨size, packing.trans width, Fin.ext blocks⟩
    simp [built, same]
  · intro advanced
    obtain ⟨actual, built, same⟩ := Option.map_eq_some_iff.mp advanced
    have sameShape : actual = shape := (ClassicalPrefixStage.shape.inj same).2
    rw [sameShape] at built
    exact ⟨shape, built, rfl, width.symm, rfl⟩

/-- The extracted shape constructor determines which shape a successful
native callback can pass to the NTT loop. -/
theorem classical_prefix_shape_callback {M E F : Type}
    (target : System.Platform.numBits = 64)
    (ctx : ConstructedGoldClassicalMonomialEntry.Context M) (world : InputIndexedOracle.World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M)
    (stages : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (state : F)
    (readShape : F → NativeGoldNttRelationWire.Shape)
    (returned : (do
      let (result, after) ← stages.call_mut state 1#usize
      ok (match result with | .Ok () => some (readShape after) | .Err _ => none)) =
        ok (calibratedNttConstruct target ctx.accumulator.radix.ntt.runtime.tables
          (NativeGoldPbsParameters.retained ctx.accumulator.radix.ntt.bundle 0) 1024))
    (shape : NativeGoldNttRelationWire.Shape) :
    (∃ after, stages.call_mut state 1#usize = ok (.Ok (), after) ∧ readShape after = shape) ↔
      classicalPrefixStageStep ctx world (.hadamard prior) 1#usize = some (.shape prior shape) := by
  rw [calibrated_ntt_construct_exact] at returned
  change (∃ after, stages.call_mut state 1#usize = ok (.Ok (), after) ∧ readShape after = shape) ↔
    (NativeGoldNttRelationWire.construct ctx.accumulator.radix.ntt.runtime.tables
      (NativeGoldPbsParameters.retained ctx.accumulator.radix.ntt.bundle 0) 1024).map
        (ClassicalPrefixStage.shape prior) = some (.shape prior shape)
  cases called : stages.call_mut state 1#usize with
  | fail error => simp [called] at returned
  | div => simp [called] at returned
  | ok pair =>
    obtain ⟨result, after⟩ := pair
    cases result with
    | Err error =>
      rw [called, bind_tc_ok] at returned
      have rejected := Result.ok.inj returned
      simp [← rejected]
    | Ok success =>
      cases success
      rw [called, bind_tc_ok] at returned
      have accepted := Result.ok.inj returned
      simp [← accepted]

/-- A modeled handoff supplies a successful execution of all six
callback-indexed transitions in their native order. -/
theorem modeled_monomial_handoff_stage_fold {M : Type}
    (ctx : ConstructedGoldClassicalMonomialEntry.Context M) (memory : M)
    (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (modeled : (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program ctx memory)
      world).run.1 = prior.outcome) :
    [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize].foldlM
      (classicalPrefixStageStep ctx world) (.start memory) = some (ClassicalPrefixStage.monomial prior) := by
  obtain ⟨hadamard, shape, ntt, radix, ⟨built, accumulator⟩, context, monomial⟩ :=
    (modeled_monomial_handoff_iff_stages ctx memory world prior).mp modeled
  let done := prior.prior
  have prefixHandoff (p : ConstructedGoldClassicalNttEntry.Prefix M) :
      ConstructedGoldClassicalNttEntry.handoff p.outcome = some p := by
    cases p
    rfl
  have first : classicalPrefixStageStep ctx world (.start memory) 0#usize =
      some (.hadamard done.prior) := by
    change (ConstructedGoldClassicalNttEntry.handoff
      (OracleProgram.run (ConstructedGoldClassicalNttEntry.prefixProgram ctx.accumulator.radix.ntt memory)
        world).run.1).map ClassicalPrefixStage.hadamard = _
    rw [hadamard, prefixHandoff]
    rfl
  have second : classicalPrefixStageStep ctx world (.hadamard done.prior) 1#usize =
      some (ClassicalPrefixStage.shape done.prior done.shape) := by
    change (NativeGoldNttRelationWire.construct ctx.accumulator.radix.ntt.runtime.tables
      (NativeGoldPbsParameters.retained ctx.accumulator.radix.ntt.bundle 0) 1024).map
      (ClassicalPrefixStage.shape done.prior) = _
    rw [shape]
    rfl
  have third : classicalPrefixStageStep ctx world (ClassicalPrefixStage.shape done.prior done.shape) 2#usize =
      some (ClassicalPrefixStage.ntt done.prior done.shape done.ntt) := by
    change (match (OracleProgram.run (ConstructedGoldClassicalNttEntry.tailProgram
      ctx.accumulator.radix.ntt done.prior done.shape) world).run.1 with
      | .done progress => some (ClassicalPrefixStage.ntt done.prior done.shape progress)
      | _ => none) = _
    rw [ntt]
  have fourth : classicalPrefixStageStep ctx world (ClassicalPrefixStage.ntt done.prior done.shape done.ntt) 3#usize =
      some (ClassicalPrefixStage.radix done.prior done.shape done.ntt done.radix) := by
    change (match (OracleProgram.run (ConstructedGoldClassicalRadixEntry.tailProgram
      ctx.accumulator.radix done.ntt) world).run.1 with
      | .done progress => some (ClassicalPrefixStage.radix done.prior done.shape done.ntt progress)
      | _ => none) = _
    rw [radix]
  have fifth : classicalPrefixStageStep ctx world (ClassicalPrefixStage.radix done.prior done.shape done.ntt done.radix) 4#usize =
      some (ClassicalPrefixStage.accumulator done) := by
    change (do
      let setup ← ConstructedGoldClassicalAccumulatorEntry.build ctx.accumulator done.prior
      match (OracleProgram.run (NativeGoldAccumulatorProgram.program
        (ConstructedGoldClassicalAccumulatorEntry.nativeContext ctx.accumulator setup done.radix)
        ctx.accumulator.radix.ntt.batch done.radix.memory) world).run.1 with
      | .verification work (.done progress) =>
        some (ClassicalPrefixStage.accumulator ⟨done.prior, done.shape, done.ntt, done.radix, setup, work, progress⟩)
      | _ => none) = _
    rw [built]
    change (match (OracleProgram.run (NativeGoldAccumulatorProgram.program
      (ConstructedGoldClassicalAccumulatorEntry.nativeContext ctx.accumulator done.built done.radix)
      ctx.accumulator.radix.ntt.batch done.radix.memory) world).run.1 with
      | .verification work (.done progress) =>
        some (ClassicalPrefixStage.accumulator ⟨done.prior, done.shape, done.ntt, done.radix, done.built, work, progress⟩)
      | _ => none) = _
    rw [accumulator]
  have sixth : classicalPrefixStageStep ctx world (ClassicalPrefixStage.accumulator done) 5#usize = some (ClassicalPrefixStage.monomial prior) := by
    change (do
      let candidate ← ConstructedGoldClassicalMonomialEntry.nativeContext ctx done
      match (OracleProgram.run (NativeGoldMonomialProgram.program candidate
        ctx.accumulator.radix.ntt.batch ctx.accumulator.radix.ntt.single done.progress.memory) world).run.1 with
      | .verification work (.done progress) => some (ClassicalPrefixStage.monomial ⟨done, candidate, work, progress⟩)
      | _ => none) = _
    rw [context]
    change (match (OracleProgram.run (NativeGoldMonomialProgram.program prior.context
      ctx.accumulator.radix.ntt.batch ctx.accumulator.radix.ntt.single done.progress.memory) world).run.1 with
      | .verification work (.done progress) => some (ClassicalPrefixStage.monomial ⟨done, prior.context, work, progress⟩)
      | _ => none) = _
    rw [monomial]
  have bindSome {A B : Type} (x : A) (k : A → Option B) :
      (some x >>= k) = k x := rfl
  simp only [List.foldlM_cons, List.foldlM_nil, first, second, third, fourth, fifth, sixth, bindSome]
  rfl

/-- The model fold cannot manufacture a terminal handoff. Each successful
transition supplies the corresponding premise of the composed verifier. -/
theorem modeled_monomial_handoff_of_stage_fold {M : Type}
    (ctx : ConstructedGoldClassicalMonomialEntry.Context M) (memory : M)
    (world : InputIndexedOracle.World) (final : ClassicalPrefixStage M)
    (folded : [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize].foldlM
      (classicalPrefixStageStep ctx world) (.start memory) = some final) :
    ∃ prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M, final = .monomial prior ∧
    (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program ctx memory)
      world).run.1 = prior.outcome := by
  let acc := ctx.accumulator
  let radix := acc.radix
  let ntt := radix.ntt
  have bindSome {A B : Type} (x : A) (k : A → Option B) :
      (some x >>= k) = k x := rfl
  have bindTail {A : Type} (value : Option A) :
      (value >>= fun x => pure x) = value := by cases value <;> rfl
  simp only [List.foldlM_cons, List.foldlM_nil, bindTail] at folded
  let previous := (OracleProgram.run (ConstructedGoldClassicalNttEntry.prefixProgram ntt memory) world).run.1
  have first : classicalPrefixStageStep ctx world (.start memory) 0#usize =
      (ConstructedGoldClassicalNttEntry.handoff previous).map ClassicalPrefixStage.hadamard := rfl
  simp only [first] at folded
  cases hadamard : ConstructedGoldClassicalNttEntry.handoff previous with
  | none => simp [hadamard] at folded
  | some before =>
    simp only [hadamard, Option.map_some, bindSome] at folded
    let constructed := NativeGoldNttRelationWire.construct ntt.runtime.tables
      (NativeGoldPbsParameters.retained ntt.bundle 0) 1024
    have second : classicalPrefixStageStep ctx world (.hadamard before) 1#usize =
        constructed.map (ClassicalPrefixStage.shape before) := rfl
    simp only [second] at folded
    cases shapeAt : constructed with
    | none => simp [shapeAt] at folded
    | some shape =>
      simp only [shapeAt, Option.map_some, bindSome] at folded
      let linked := (OracleProgram.run (ConstructedGoldClassicalNttEntry.tailProgram ntt before shape) world).run.1
      have third : classicalPrefixStageStep ctx world (ClassicalPrefixStage.shape before shape) 2#usize =
          (match linked with
          | .done progress => some (ClassicalPrefixStage.ntt before shape progress)
          | _ => none) := rfl
      simp only [third] at folded
      cases nttAt : linked with
      | stopped => simp [nttAt] at folded
      | done transformed =>
        simp only [nttAt, bindSome] at folded
        let compared := (OracleProgram.run (ConstructedGoldClassicalRadixEntry.tailProgram radix transformed) world).run.1
        have fourth : classicalPrefixStageStep ctx world (ClassicalPrefixStage.ntt before shape transformed) 3#usize =
            (match compared with
            | .done progress => some (ClassicalPrefixStage.radix before shape transformed progress)
            | _ => none) := rfl
        simp only [fourth] at folded
        cases radixAt : compared with
        | unavailable => simp [radixAt] at folded
        | stopped => simp [radixAt] at folded
        | done digits =>
          simp only [radixAt, bindSome] at folded
          let setup := ConstructedGoldClassicalAccumulatorEntry.build acc before
          let runAccumulator := fun built => (OracleProgram.run (NativeGoldAccumulatorProgram.program
            (ConstructedGoldClassicalAccumulatorEntry.nativeContext acc built digits)
            ntt.batch digits.memory) world).run.1
          have fifth : classicalPrefixStageStep ctx world (ClassicalPrefixStage.radix before shape transformed digits) 4#usize = (do
              let built ← setup
              match runAccumulator built with
              | .verification work (.done progress) =>
                some (ClassicalPrefixStage.accumulator ⟨before, shape, transformed, digits, built, work, progress⟩)
              | _ => none) := rfl
          simp only [fifth] at folded
          cases builtAt : setup with
          | none => simp [builtAt] at folded
          | some built =>
            simp only [builtAt, bindSome] at folded
            cases accAt : runAccumulator built <;> simp only [accAt] at folded
            all_goals try contradiction
            rename_i work result
            cases result <;> simp only [bindSome] at folded
            all_goals try contradiction
            rename_i progress
            let done : ConstructedGoldClassicalMonomialEntry.Prefix M :=
              ⟨before, shape, transformed, digits, built, work, progress⟩
            let runMonomial := fun context => (OracleProgram.run (NativeGoldMonomialProgram.program
              context ntt.batch ntt.single done.progress.memory) world).run.1
            have sixth : classicalPrefixStageStep ctx world (ClassicalPrefixStage.accumulator done) 5#usize = (do
                let context ← ConstructedGoldClassicalMonomialEntry.nativeContext ctx done
                match runMonomial context with
                | .verification work (.done progress) => some (ClassicalPrefixStage.monomial ⟨done, context, work, progress⟩)
                | _ => none) := rfl
            change classicalPrefixStageStep ctx world (ClassicalPrefixStage.accumulator done) 5#usize = _ at folded
            simp only [sixth] at folded
            cases contextAt : ConstructedGoldClassicalMonomialEntry.nativeContext ctx done with
            | none => simp [contextAt] at folded
            | some context =>
              simp only [contextAt, bindSome] at folded
              cases monomialAt : runMonomial context <;> simp only [monomialAt] at folded
              all_goals try contradiction
              rename_i monoWork result
              cases result <;> try contradiction
              rename_i monoProgress
              let handoff : ConstructedGoldClassicalKeySwitchEntry.Prefix M :=
                ⟨done, context, monoWork, monoProgress⟩
              refine ⟨handoff, (Option.some.inj folded).symm, ?_⟩
              exact (modeled_monomial_handoff_iff_stages ctx memory world handoff).mpr
                ⟨ConstructedGoldClassicalNttEntry.handoff_spec previous before hadamard,
                  shapeAt, nttAt, radixAt, ⟨builtAt, accAt⟩, contextAt, monomialAt⟩

/-- Callback correspondence at each index supplies both directions of
the handoff relation used by the parent verifier. -/
theorem classical_prefix_stage_handoffs {M E F : Type}
    (ctx : ConstructedGoldClassicalMonomialEntry.Context M) (memory : M)
    (world : InputIndexedOracle.World)
    (stages : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (related : F → ClassicalPrefixStage M → Prop)
    (initial : related native (.start memory)) :
    let indices := [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize]
    let step := classicalPrefixStageStep ctx world
    let modeled := (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program ctx memory) world).run.1
    let nativeReady := ClassicalStagesSucceeded stages indices native
    (∀ index ∈ indices, ∀ state current after, related state current →
      stages.call_mut state index = ok (.Ok (), after) →
      ∃ later, step current index = some later ∧ related after later) →
    (∀ index ∈ indices, ∀ state current later, related state current →
      step current index = some later →
      ∃ after, stages.call_mut state index = ok (.Ok (), after) ∧ related after later) →
    (∀ state, nativeReady state → ∃ prior, modeled = prior.outcome ∧ related state (.monomial prior)) ∧
    (∀ prior, modeled = prior.outcome → ∃ state, nativeReady state ∧ related state (.monomial prior)) := by
  intro indices step modeled nativeReady forward backward
  have correspondence := classical_stages_correspond stages step related indices native
    (.start memory) initial forward backward
  constructor
  · intro state executed
    obtain ⟨later, folded, paired⟩ := correspondence.1 state executed
    obtain ⟨prior, rfl, reached⟩ := modeled_monomial_handoff_of_stage_fold ctx memory world later folded
    exact ⟨prior, reached, paired⟩
  · intro prior reached
    exact correspondence.2 (.monomial prior) (modeled_monomial_handoff_stage_fold ctx memory world prior reached)

/-- The stateful core returns the modeled packet verdict when the native
and modeled handoffs correspond in both directions and the last call agrees. -/
theorem classical_stateful_parent_core_acceptance {M E F : Type}
    (target : System.Platform.numBits = 64)
    (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M)
    (world : InputIndexedOracle.World)
    (stages : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (related : F → ConstructedGoldClassicalKeySwitchEntry.Prefix M → Prop) :
    let original := ConstructedGoldClassicalStandardEntry.original ctx
    let ntt := original.monomial.accumulator.radix.ntt
    let modeled := (OracleProgram.run
      (ConstructedGoldClassicalMonomialEntry.program original.monomial memory) world).run.1
    let nativeReady := ClassicalStagesSucceeded stages [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize] native
    (∀ state, nativeReady state → ∃ prior, modeled = prior.outcome ∧ related state prior) →
    (∀ prior, modeled = prior.outcome → ∃ state, nativeReady state ∧ related state prior) →
    (∀ state prior, related state prior →
      ((∃ updated, stages.call_mut state 6#usize = ok (.Ok (), updated)) ↔
        ∃ reached work progress, (OracleProgram.run (calibratedKeySwitchProgram target
          (ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior) ntt.single ntt.batch
          prior.progress.memory) world).run.1 = .verification reached (.verification work (.done progress)))) →
    (statement.classical_stage_calls stages native = ok (.Ok ()) ↔
      ConstructedGoldPbsExperiment.Accepted ctx memory world) := by
  intro original ntt modeled nativeReady nativeToModel modelToNative finalAgrees
  have coreAccept := classical_stage_calls_acceptance stages native
  have modeledAccept := calibrated_acceptance_iff_monomial_and_key_switch target ctx memory world
  dsimp only at modeledAccept
  rw [coreAccept, modeledAccept]
  constructor
  · rintro ⟨state, updated, ran, returned⟩
    obtain ⟨prior, monomialAt, stateRelated⟩ := nativeToModel state ran
    obtain ⟨reached, work, progress, terminalAt⟩ := (finalAgrees state prior stateRelated).mp ⟨updated, returned⟩
    exact ⟨prior, reached, work, progress, monomialAt, terminalAt⟩
  · rintro ⟨prior, reached, work, progress, monomialAt, terminalAt⟩
    obtain ⟨state, ran, stateRelated⟩ := modelToNative prior monomialAt
    obtain ⟨updated, returned⟩ := (finalAgrees state prior stateRelated).mpr ⟨reached, work, progress, terminalAt⟩
    exact ⟨state, updated, ran, returned⟩

/-- The typed parent and the guarded Rust dispatch agree once the binding
and key results agree and the prepared stage callbacks refine the model. -/
theorem classical_bound_parent_core_acceptance {M N R E F : Type}
    (target : System.Platform.numBits = 64) (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (proof : statement.ChildCounts N R)
    (countError : E) (binding publicKey : core.result.Result Unit E)
    (stages : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F) :
    let original := ConstructedGoldClassicalStandardEntry.original ctx
    let ntt := original.monomial.accumulator.radix.ntt
    let pp := NativeGoldPbsParameters.retained ntt.bundle
    let setup := (ConstructedGoldClassicalPbsEntry.expected ntt.id ntt.lutStep ntt.repetitions
      ntt.binary ntt.switching).inner
    proof.ntt.val.length = ntt.proof.payload.ntt.val.length →
    proof.decomposition.val.length = ntt.proof.payload.decomposition.val.length →
    (∀ parent bound, (OracleProgram.run
      (NativeGoldPbsInnerBinding.start pp setup ntt.statement ntt.proof.payload.sources parent)
      world).run.1 = some bound → binding = .Ok ()) →
    (∀ keys, (OracleProgram.run (NativeGoldPbsParameters.publicKey (pp 2) setup.br.context setup.br.roots)
      world).run.1 = some keys → publicKey = .Ok ()) →
    (binding = .Ok () → publicKey = .Ok () → proof.ntt.val.length = 17 →
      proof.decomposition.val.length = 2 →
      (statement.classical_stage_calls stages native = ok (.Ok ()) ↔
        ConstructedGoldPbsExperiment.Accepted ctx memory world)) →
    (statement.classical_bound_stage_calls stages binding proof 8#usize countError publicKey native = ok (.Ok ()) ↔
      ConstructedGoldPbsExperiment.Accepted ctx memory world) := by
  intro original ntt pp setup nttLength radixLength bindingAgrees keyAgrees stagesAgree
  rw [classical_bound_stage_calls_acceptance]
  constructor
  · rintro ⟨bound, nttCount, radixCount, key, accepted⟩
    exact (stagesAgree bound key nttCount radixCount).mp accepted
  · intro accepted
    obtain ⟨prior, _, _, _, monomialAt, _⟩ :=
      (calibrated_acceptance_iff_monomial_and_key_switch target ctx memory world).mp accepted
    have hadamard := ((modeled_monomial_handoff_iff_stages original.monomial memory world prior).mp monomialAt).1
    obtain ⟨boundAt, keyAt, nttCount, radixCount⟩ :=
      modeled_hadamard_entry_guards ntt memory world prior.prior.prior hadamard
    have bound := bindingAgrees _ _ boundAt
    have key := keyAgrees _ keyAt
    have nativeNtt := nttLength.trans nttCount
    have nativeRadix := radixLength.trans radixCount
    exact ⟨bound, nativeNtt, nativeRadix, key, (stagesAgree bound key nativeNtt nativeRadix).mpr accepted⟩

/-- The extracted binding projection and key-context comparison supply
the successful guard premises of the typed parent theorem. -/
theorem calibrated_bound_parent_core_acceptance {M N R E F : Type}
    (target : System.Platform.numBits = 64) (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (proof : statement.ChildCounts N R)
    (countError mismatchError : E) (binding publicKey : core.result.Result Unit E)
    (parent : NativeTranscript.Transcript)
    (stages : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F) :
    let ntt := (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix.ntt
    let role := constructedRole ntt.bundle
    let key := NativeGoldPbsParameters.retained ntt.bundle 2
    let setup := (ConstructedGoldClassicalPbsEntry.expected ntt.id ntt.lutStep ntt.repetitions
      ntt.binary ntt.switching).inner
    setup.config = ⟨1024, 728, 8, 5, 1, 1⟩ →
    proof.ntt.val.length = ntt.proof.payload.ntt.val.length →
    proof.decomposition.val.length = ntt.proof.payload.decomposition.val.length →
    (binding = .Ok () ↔ (OracleProgram.run
      (calibratedParentBinding target role setup ntt.statement ntt.proof.payload.sources parent) world).run.1.isSome = true) →
    statement.bootstrap_key_context_result
      (.Ok (nativeProfileDigest (InputIndexedOracle.sha512 world (NativeGoldPbsParameters.contextInput key))))
      (nativeProfileDigest setup.br.context) mismatchError = ok publicKey →
    (binding = .Ok () → publicKey = .Ok () → proof.ntt.val.length = 17 →
      proof.decomposition.val.length = 2 →
      (statement.classical_stage_calls stages native = ok (.Ok ()) ↔
        ConstructedGoldPbsExperiment.Accepted ctx memory world)) →
    (statement.classical_bound_stage_calls stages binding proof 8#usize countError publicKey native = ok (.Ok ()) ↔
      ConstructedGoldPbsExperiment.Accepted ctx memory world) := by
  intro ntt role key setup config nttLength radixLength bindingStatus nativeKey stagesAgree
  apply classical_bound_parent_core_acceptance target ctx memory world proof countError binding publicKey
    stages native nttLength radixLength ?_ ?_ stagesAgree
  · intro actualParent bound boundAt
    apply bindingStatus.mpr
    rw [calibrated_parent_binding_status_parent_independent target role setup ntt.statement
      ntt.proof.payload.sources parent actualParent world]
    rw [calibrated_parent_binding_exact target role setup ntt.statement ntt.proof.payload.sources actualParent config]
    change (OracleProgram.run (NativeGoldPbsInnerBinding.start
      (NativeGoldPbsParameters.retained ntt.bundle) setup ntt.statement ntt.proof.payload.sources actualParent)
      world).run.1.isSome = true
    exact (congrArg Option.isSome boundAt).trans rfl
  · intro sources keyAt
    have agreed := (bootstrap_key_result_iff_modeled_sources key setup.br.context setup.br.roots world mismatchError).mpr
      ⟨sources, keyAt⟩
    exact Result.ok.inj (nativeKey.symm.trans agreed)

/-- Express the guarded parent correspondence at the returned verifier verdict,
as required by the typed entrypoint transfer. -/
theorem calibrated_bound_parent_return_acceptance {M N R E F : Type}
    (target : System.Platform.numBits = 64) (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (proof : statement.ChildCounts N R)
    (countError mismatchError : E) (binding publicKey : core.result.Result Unit E)
    (parent : NativeTranscript.Transcript)
    (stages : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (verdict : core.result.Result Unit E) :
    let ntt := (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix.ntt
    let role := constructedRole ntt.bundle
    let key := NativeGoldPbsParameters.retained ntt.bundle 2
    let setup := (ConstructedGoldClassicalPbsEntry.expected ntt.id ntt.lutStep ntt.repetitions
      ntt.binary ntt.switching).inner
    setup.config = ⟨1024, 728, 8, 5, 1, 1⟩ →
    proof.ntt.val.length = ntt.proof.payload.ntt.val.length →
    proof.decomposition.val.length = ntt.proof.payload.decomposition.val.length →
    (binding = .Ok () ↔ (OracleProgram.run
      (calibratedParentBinding target role setup ntt.statement ntt.proof.payload.sources parent) world).run.1.isSome = true) →
    statement.bootstrap_key_context_result
      (.Ok (nativeProfileDigest (InputIndexedOracle.sha512 world (NativeGoldPbsParameters.contextInput key))))
      (nativeProfileDigest setup.br.context) mismatchError = ok publicKey →
    (binding = .Ok () → publicKey = .Ok () → proof.ntt.val.length = 17 →
      proof.decomposition.val.length = 2 →
      (statement.classical_stage_calls stages native = ok (.Ok ()) ↔
        ConstructedGoldPbsExperiment.Accepted ctx memory world)) →
    statement.classical_bound_stage_calls stages binding proof 8#usize countError publicKey native = ok verdict →
    (verdict = .Ok () ↔ ConstructedGoldPbsExperiment.Accepted ctx memory world) := by
  intro ntt role key setup config nttLength radixLength bindingStatus nativeKey stagesAgree returned
  have agrees := calibrated_bound_parent_core_acceptance target ctx memory world proof countError
    mismatchError binding publicKey parent stages native config nttLength radixLength bindingStatus
    nativeKey stagesAgree
  simpa only [returned, Result.ok.injEq] using agrees

open ConstructedGoldPbsExternalSetup in
/-- A rejected first stage propagates its native error through the
guarded dispatch and rules out acceptance by the joined verifier model. -/
theorem classical_parent_rejects_with_hadamard {M N R E F : Type}
    (target : System.Platform.numBits = 64)
    (trusted : ConstructedGoldClassicalStandardEntry.Context M) (key : Key) (initial : M)
    (roots : Roots) (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World) (pinned : roots.id = profileDigest profile)
    (packet : Packet M)
    (decoded : ConstructedGoldPbsExternalPacketCodec.decode initial (input.val.map wireByte) = some packet)
    (proof : statement.ChildCounts N R) (countError error : E)
    (nttCount : proof.ntt.val.length = 17) (decompositionCount : proof.decomposition.val.length = 2)
    (stages : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (native updated : F)
    (returned : stages.call_mut native 0#usize = ok (.Err error, updated)) :
    let original := ConstructedGoldClassicalStandardEntry.original (requestContext trusted roots packet)
    classicalPrefixStageStep original.monomial world (.start packet.memory) 0#usize = none →
    statement.classical_bound_stage_calls stages (.Ok ()) proof 8#usize countError (.Ok ()) native =
      ok (.Err error) ∧
    ¬ ∃ lengths, calibratedJoinedReturn target trusted key initial roots input profile world = ok (some lengths) := by
  intro original stopped
  refine ⟨classical_bound_stage_calls_hadamard_error proof countError error stages native updated
    nttCount decompositionCount returned, ?_⟩
  intro accepted
  obtain ⟨prior, _, _, _, monomialAt, _⟩ :=
    (calibrated_joined_return_iff_completed_key_switch target trusted key initial roots input profile
      world pinned packet decoded).mp accepted
  have finished := modeled_monomial_handoff_stage_fold original.monomial packet.memory world prior monomialAt
  simp only [List.foldlM_cons, stopped] at finished
  cases finished

open ConstructedGoldPbsExternalSetup in
/-- An error in the extracted monomial stage and the absence of a modeled
monomial handoff force rejection before the final child in both verifiers. -/
theorem classical_parent_rejects_with_monomial {M E F : Type}
    (target : System.Platform.numBits = 64)
    (trusted : ConstructedGoldClassicalStandardEntry.Context M) (key : Key) (initial : M)
    (roots : Roots) (input : Slice Std.U8) (profile : Array Std.U8 64#usize)
    (world : InputIndexedOracle.World) (pinned : roots.id = profileDigest profile)
    (packet : Packet M)
    (decoded : ConstructedGoldPbsExternalPacketCodec.decode initial (input.val.map wireByte) = some packet)
    (stages : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (native beforeMonomial updated : F) (error : E)
    (earlierStages : ClassicalStagesSucceeded stages [0#usize, 1#usize, 2#usize, 3#usize, 4#usize]
      native beforeMonomial)
    (returned : stages.call_mut beforeMonomial 5#usize = ok (.Err error, updated)) :
    let original := ConstructedGoldClassicalStandardEntry.original (requestContext trusted roots packet)
    (∀ prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M,
      (OracleProgram.run (ConstructedGoldClassicalMonomialEntry.program original.monomial packet.memory)
        world).run.1 ≠ prior.outcome) →
    statement.classical_stage_calls stages native = ok (.Err error) ∧
      ¬ ∃ lengths, calibratedJoinedReturn target trusted key initial roots input profile world = ok (some lengths) := by
  intro original noHandoff
  refine ⟨?_, ?_⟩
  · exact classical_stage_calls_monomial_error stages native beforeMonomial updated error earlierStages returned
  · intro accepted
    obtain ⟨prior, _, _, _, monomialAt, _⟩ :=
      (calibrated_joined_return_iff_completed_key_switch target trusted key initial roots input profile
        world pinned packet decoded).mp accepted
    exact noHandoff prior monomialAt

open ConstructedGoldClassicalStandardEntry ConstructedGoldPbsExternalSetup
  ConstructedGoldPbsExternalVerifier InputIndexedOracle PrivateCoinReplay OracleProgram MeasureTheory in
/-- Transfer the adaptive bound when the execution and the joined verifier
agree on acceptance. The adaptive caller observes a Boolean verdict. -/
theorem calibrated_observed_acceptance_adaptive_work_128 {M : Type}
    (target : System.Platform.numBits = 64) (ctx : Context M) (key : Key)
    (initial : M) (a : Machine) (coins : Measure Tape)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (calibrated : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)
    (publicFile : World → Slice Std.U8)
    (publicDecoded : ∀ world, decodePublicSetup ((publicFile world).val.map wireByte) =
      some (calibratedSetupRoots ctx key world))
    (profile : World → Array Std.U8 64#usize)
    (pinned : ∀ world, sha512 world
      (NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description ctx.bundle.specification)) =
      profileDigest (profile world))
    (observedReturn : World → Slice Std.U8 → Result (Option (Std.Usize × Std.Usize)))
    (acceptance : ∀ world request,
      (∃ lengths, observedReturn world request = ok (some lengths)) ↔
      (∃ lengths, calibratedJoinedReturn target ctx key initial (calibratedSetupRoots ctx key world)
        request (profile world) world = ok (some lengths))) :
    let verdict := fun (world : World) (bytes : Input) =>
      if fits : bytes.length ≤ Std.Usize.max then
        match observedReturn world (requestSlice bytes fits) with
        | ok (some _) => true
        | _ => false
      else false
    let publicBytes := fun world => (publicFile world).val.map wireByte
    (∀ e n, let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true → (s.machine.tapes 0).length ≤ Std.Usize.max) →
    let μ := coins.prod law
    (2 : ENNReal)^128 * μ {e | ∃ n,
      let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true ∧ verdict e.2 (s.machine.tapes 0) = true ∧
        calibratedJoinedByteIncorrect key (s.machine.tapes 0)} ≤
      ∫⁻ e, ⨆ n : Nat, ((entrypointCallerState a publicBytes verdict e n).work : ENNReal) ∂μ := by
  intro verdict publicBytes submittedFits
  have publicEq : ∀ world, publicBytes world =
      (run (setup ctx key (ConstructedGoldPbsExternalPacketCodec.decode initial)) world).run.1.publicData :=
    fun world => (calibrated_setup_public_file_iff ctx key initial world (publicFile world)).mp (publicDecoded world)
  have verdictAt (world : World) (bytes : Input) (fits : bytes.length ≤ Std.Usize.max) :
      verdict world bytes =
        response ctx.bundle
          (run (setup ctx key (ConstructedGoldPbsExternalPacketCodec.decode initial)) world).run.1
          bytes world := by
    have accepted := (acceptance world (requestSlice bytes fits)).trans
      (calibrated_joined_return_iff target ctx key initial (calibratedSetupRoots ctx key world)
        (requestSlice bytes fits) (profile world) world (pinned world))
    rw [requestSlice_bytes, ← calibrated_setup_deployment] at accepted
    show verdict world bytes = _
    dsimp only [verdict]
    rw [dite_eq_left fits]
    cases returned : observedReturn world (requestSlice bytes fits) with
    | ok output =>
        rw [returned] at accepted
        cases output with
        | none =>
            have rejected : ¬ _ := fun h => by
              obtain ⟨_, impossible⟩ := accepted.mpr h
              simp at impossible
            exact (Bool.eq_false_of_not_eq_true rejected).symm
        | some lengths => exact (accepted.mp ⟨lengths,rfl⟩).symm
    | fail _ | div =>
        rw [returned] at accepted
        have rejected : ¬ _ := fun h => by
          obtain ⟨_, impossible⟩ := accepted.mpr h
          cases impossible
        exact (Bool.eq_false_of_not_eq_true rejected).symm
  apply calibrated_entrypoint_adaptive_work_128_on_calls ctx key initial a coins cache reachable backend
    calibrated single batch small publicBytes verdict (fun _ => calibratedJoinedByteIncorrect key) publicEq
  · intro e n _ sent
    exact verdictAt e.2 _ (submittedFits e n sent)
  · intro world bytes accepted incorrect
    unfold calibratedJoinedByteIncorrect at incorrect
    split at incorrect
    next fits =>
      exact calibrated_joined_bytes_claim_refinement ctx key initial bytes world (profile world) (pinned world)
        ((verdictAt world bytes fits).symm.trans accepted) (by
          simp only [calibratedJoinedByteIncorrect, dite_eq_left fits]
          exact incorrect)
    next => exact False.elim incorrect

open ConstructedGoldClassicalStandardEntry ConstructedGoldPbsExternalSetup
  ConstructedGoldPbsExternalVerifier InputIndexedOracle PrivateCoinReplay OracleProgram MeasureTheory in
/-- Transfer the adaptive bound to an execution whose observable returns
agree with the composed joined verifier on representable requests. -/
theorem calibrated_observed_return_adaptive_work_128 {M : Type}
    (target : System.Platform.numBits = 64) (ctx : Context M) (key : Key)
    (initial : M) (a : Machine) (coins : Measure Tape)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (calibrated : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)
    (publicFile : World → Slice Std.U8)
    (publicDecoded : ∀ world, decodePublicSetup ((publicFile world).val.map wireByte) =
      some (calibratedSetupRoots ctx key world))
    (profile : World → Array Std.U8 64#usize)
    (pinned : ∀ world, sha512 world
      (NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description ctx.bundle.specification)) =
      profileDigest (profile world))
    (observedReturn : World → Slice Std.U8 → Result (Option (Std.Usize × Std.Usize)))
    (returnEq : ∀ world request, observedReturn world request =
      calibratedJoinedReturn target ctx key initial (calibratedSetupRoots ctx key world) request (profile world) world) :
    let verdict := fun (world : World) (bytes : Input) =>
      if fits : bytes.length ≤ Std.Usize.max then
        match observedReturn world (requestSlice bytes fits) with
        | ok (some _) => true
        | _ => false
      else false
    let publicBytes := fun world => (publicFile world).val.map wireByte
    (∀ e n, let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true → (s.machine.tapes 0).length ≤ Std.Usize.max) →
    let μ := coins.prod law
    (2 : ENNReal)^128 * μ {e | ∃ n,
      let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true ∧ verdict e.2 (s.machine.tapes 0) = true ∧
        calibratedJoinedByteIncorrect key (s.machine.tapes 0)} ≤
      ∫⁻ e, ⨆ n : Nat, ((entrypointCallerState a publicBytes verdict e n).work : ENNReal) ∂μ := by
  exact calibrated_observed_acceptance_adaptive_work_128 target ctx key initial a coins cache reachable
    backend calibrated single batch small publicFile publicDecoded profile pinned observedReturn
    (fun world request => by rw [returnEq world request])

/-- Profile bytes for the joined scan, derived from the same ideal oracle
world as the calibrated setup and verifier execution. -/
def oracleProfileWire {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (world : InputIndexedOracle.World) : Array Std.U8 64#usize :=
  profileWire (InputIndexedOracle.sha512 world
    (NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description ctx.bundle.specification)))

theorem oracleProfileWire_pinned {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (world : InputIndexedOracle.World) :
    InputIndexedOracle.sha512 world
      (NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description ctx.bundle.specification)) =
      profileDigest (oracleProfileWire ctx world) :=
  (profileDigest_profileWire _).symm

/-- A proof accepted by the joined scan carries the same profile identifier
as the calibrated public setup and the expected protocol version.
The extracted field, identifier and version checks all pass. -/
theorem scanned_oracle_profile_passes_parent_gate {M : Type}
    (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (key : ConstructedGoldPbsExternalSetup.Key)
    (world : InputIndexedOracle.World) (input : Slice Std.U8)
    (layout : Std.Usize × Std.Usize × Std.Usize)
    (scanned : statement.proof input (oracleProfileWire ctx world) 12#u32 = ok (some layout)) :
    nativeProfileFieldValid (NativeGoldProfileConstruction.description ctx.bundle.specification) = true ∧
    ∃ proof : ConstructedGoldPbsExternalPacketCodec.Proof,
      typedProof (input.val.map wireByte) = some (proofFields proof, []) ∧
      nativeClassicalVersionRejected proof.1.protocolVersion = false ∧
      nativeClassicalProfileRejected
        (profileDigest (oracleProfileWire ctx world))
        (calibratedSetupRoots ctx key world).id proof.1.profileId = false := by
  obtain ⟨proof, id, version, typed⟩ := scanned_typed_proof input _ _ layout scanned
  refine ⟨?_, proof, typed, ?_, ?_⟩
  · exact (native_profile_field_exact _).trans
      (NativeGoldProfileConstruction.description_field ctx.bundle.specification)
  · have wireVersion : proof.1.protocolVersion = 12 := version
    calc
      nativeClassicalVersionRejected proof.1.protocolVersion =
          decide (proof.1.protocolVersion ≠ 12) := native_classical_version_exact _
      _ = false := by simp [wireVersion]
  · rw [native_classical_profile_rejection_exact, id, ← oracleProfileWire_pinned ctx world]
    simp [calibratedSetupRoots]

/-- A fixed profile digest cannot satisfy the pinning premise for every
ideal oracle world. The theorem's profile argument must be instantiated
with the digest calculated in the execution's oracle world. -/
theorem no_fixed_profile_digest_for_all_worlds (input : InputIndexedOracle.Input)
    (digest : NativeRootMessage.Digest) :
    ¬ ∀ world : InputIndexedOracle.World, InputIndexedOracle.sha512 world input = digest := by
  intro pinned
  have both := (pinned (fun _ => 0)).trans (pinned (fun _ => 1)).symm
  have first : (0 : InputIndexedOracle.Byte) = 1 := congrFun both 0
  exact (by decide : (0 : InputIndexedOracle.Byte) ≠ 1) first

open ConstructedGoldClassicalStandardEntry ConstructedGoldPbsExternalSetup
  ConstructedGoldPbsExternalVerifier InputIndexedOracle PrivateCoinReplay OracleProgram MeasureTheory in
/-- Transfer the adaptive bound through the joined Rust wrapper from a
typed verifier call that agrees with verification of the decoded packet.
The joined scan uses the profile identifier computed in that oracle world. -/
theorem calibrated_typed_verifier_adaptive_work_128 {M E : Type}
    (target : System.Platform.numBits = 64) (ctx : Context M) (key : Key)
    (initial : M) (a : Machine) (coins : Measure Tape)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (calibrated : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)
    (publicFile : World → Slice Std.U8)
    (publicDecoded : ∀ world, decodePublicSetup ((publicFile world).val.map wireByte) =
      some (calibratedSetupRoots ctx key world))
    (verify : World → Slice Std.U8 → Slice Std.U8 → core.result.Result Unit E)
    (coreEq : ∀ world s b l r o (packet : Packet M),
      statement.statement s = ok (some (Array.make 3#usize [l,r,o])) →
      packet.statement = statementOf l r o →
      ConstructedGoldPbsExternalPacketCodec.decodeFiles initial (s.val.map wireByte) (b.val.map wireByte) = some packet →
      typedProof (b.val.map wireByte) = some (proofFields
        (packet.proof,packet.accumulator,packet.monomial,packet.switching),[]) →
      packet.proof.profileId = (calibratedSetupRoots ctx key world).id →
      packet.proof.protocolVersion = 12 →
      (verify world s b = .Ok () ↔ ConstructedGoldPbsExperiment.Accepted
        (requestContext ctx (calibratedSetupRoots ctx key world) packet) packet.memory world)) :
    let verdict := fun (world : World) (bytes : Input) =>
      if fits : bytes.length ≤ Std.Usize.max then
        match observeJoinedRequest (verify world) (requestSlice bytes fits) (oracleProfileWire ctx world) with
        | ok (some _) => true
        | _ => false
      else false
    let publicBytes := fun world => (publicFile world).val.map wireByte
    (∀ e n, let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true → (s.machine.tapes 0).length ≤ Std.Usize.max) →
    let μ := coins.prod law
    (2 : ENNReal)^128 * μ {e | ∃ n,
      let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true ∧ verdict e.2 (s.machine.tapes 0) = true ∧
        calibratedJoinedByteIncorrect key (s.machine.tapes 0)} ≤
      ∫⁻ e, ⨆ n : Nat, ((entrypointCallerState a publicBytes verdict e n).work : ENNReal) ∂μ := by
  apply calibrated_observed_return_adaptive_work_128 target ctx key initial a coins cache reachable
    backend calibrated single batch small publicFile publicDecoded
    (oracleProfileWire ctx) (oracleProfileWire_pinned ctx)
    (fun world input => observeJoinedRequest (verify world) input (oracleProfileWire ctx world))
  intro world input
  exact calibrated_joined_typed_body_return_eq target ctx key initial (calibratedSetupRoots ctx key world)
    input (oracleProfileWire ctx world) world (oracleProfileWire_pinned ctx world) (verify world) (coreEq world)

open ConstructedGoldClassicalStandardEntry ConstructedGoldPbsExternalSetup
  ConstructedGoldPbsExternalVerifier InputIndexedOracle PrivateCoinReplay OracleProgram MeasureTheory in
/-- Per-request evidence for the guarded verifier call, from native
parent binding and key validation through the final stage result. -/
def CalibratedGuardedExecution {M N R E F G : Type}
    (target : System.Platform.numBits = 64) (ctx : Context M) (key : Key)
    (initial : M)
    (verify : World → Slice Std.U8 → Slice Std.U8 → core.result.Result Unit E) : Prop :=
  ∀ world s b l r o (packet : Packet M),
      statement.statement s = ok (some (Array.make 3#usize [l,r,o])) →
      packet.statement = statementOf l r o →
      ConstructedGoldPbsExternalPacketCodec.decodeFiles initial (s.val.map wireByte) (b.val.map wireByte) = some packet →
      typedProof (b.val.map wireByte) = some (proofFields
        (packet.proof,packet.accumulator,packet.monomial,packet.switching),[]) →
      packet.proof.profileId = (calibratedSetupRoots ctx key world).id →
      packet.proof.protocolVersion = 12 →
      let request := requestContext ctx (calibratedSetupRoots ctx key world) packet
      let ntt := (original request).monomial.accumulator.radix.ntt
      let role := constructedRole ntt.bundle
      let sources := ntt.proof.payload.sources
      let roleKey := NativeGoldPbsParameters.retained ntt.bundle 2
      let setup := (ConstructedGoldClassicalPbsEntry.expected ntt.id ntt.lutStep ntt.repetitions
        ntt.binary ntt.switching).inner
      ∃ (proof : statement.ChildCounts N R) (countError mismatchError sourceCountError : E)
        (binding publicKey : core.result.Result Unit E) (parent : NativeTranscript.Transcript)
        (stages : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
        (guards : core.ops.function.FnMut G Std.Usize (core.result.Result Unit E)) (bindingState : G),
        (typedProof (b.val.map wireByte)).map (fun fields =>
          let ((_, _, _, _, ntt, decomposition), _, _, _) := fields.1
          (ntt.length, decomposition.length)) =
            some (proof.ntt.val.length, proof.decomposition.val.length) ∧
        statement.parent_binding_guard guards
          (parentWireSlice target sources.coefficients) (parentWireSlice target sources.evaluations)
          (parentWireSlice target sources.inputs) (parentWireSlice target sources.accumulators)
          (parentWireSlice target sources.finalAccumulator) sourceCountError bindingState = ok binding ∧
        ((∃ validated, guards.call_mut bindingState 0#usize = ok (.Ok (), validated)) ↔
          (OracleProgram.run (calibratedValidate (parentRoles role) setup) world).run.1 = true) ∧
        (∀ validated, guards.call_mut bindingState 0#usize = ok (.Ok (), validated) →
          ((∃ collected, guards.call_mut validated 1#usize = ok (.Ok (), collected)) ↔
            ∃ digests, (OracleProgram.run (parentRoleContexts role) world).run.1 = some digests)) ∧
        statement.bootstrap_key_context_result
          (.Ok (nativeProfileDigest (InputIndexedOracle.sha512 world (NativeGoldPbsParameters.contextInput roleKey))))
          (nativeProfileDigest setup.br.context) mismatchError = ok publicKey ∧
        (binding = .Ok () → publicKey = .Ok () → proof.ntt.val.length = 17 →
          proof.decomposition.val.length = 2 →
          let indices := [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize]
          let step := classicalPrefixStageStep (original request).monomial world
          ∃ related : F → ClassicalPrefixStage M → Prop,
            related native (.start packet.memory) ∧
            (∀ index ∈ indices, ∀ state current after, related state current →
              stages.call_mut state index = ok (.Ok (), after) →
              ∃ later, step current index = some later ∧ related after later) ∧
            (∀ index ∈ indices, ∀ state current later, related state current →
              step current index = some later →
              ∃ after, stages.call_mut state index = ok (.Ok (), after) ∧ related after later) ∧
            (∀ state prior, related state (.monomial prior) →
              ((∃ updated, stages.call_mut state 6#usize = ok (.Ok (), updated)) ↔
                ∃ reached work progress, (OracleProgram.run (calibratedKeySwitchProgram target
                  (ConstructedGoldClassicalKeySwitchEntry.nativeContext (original request) prior)
                  ntt.single ntt.batch prior.progress.memory) world).run.1 =
                    .verification reached (.verification work (.done progress))))) ∧
        statement.classical_bound_stage_calls stages binding proof 8#usize countError publicKey native = ok (verify world s b)

open ConstructedGoldClassicalStandardEntry ConstructedGoldPbsExternalSetup
  ConstructedGoldPbsExternalVerifier InputIndexedOracle PrivateCoinReplay OracleProgram MeasureTheory in
/-- Transfer the adaptive bound from per-request evidence for the guarded
dispatch, including the return of the verifier invoked by the joined entrypoint. -/
theorem calibrated_guarded_verifier_adaptive_work_128 {M N R E F G : Type}
    (target : System.Platform.numBits = 64) (ctx : Context M) (key : Key)
    (initial : M) (a : Machine) (coins : Measure Tape)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (calibrated : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)
    (publicFile : World → Slice Std.U8)
    (publicDecoded : ∀ world, decodePublicSetup ((publicFile world).val.map wireByte) =
      some (calibratedSetupRoots ctx key world))
    (verify : World → Slice Std.U8 → Slice Std.U8 → core.result.Result Unit E)
    (execution : CalibratedGuardedExecution (N := N) (R := R) (F := F) (G := G)
      target ctx key initial verify) :
    let verdict := fun (world : World) (bytes : Input) =>
      if fits : bytes.length ≤ Std.Usize.max then
        match observeJoinedRequest (verify world) (requestSlice bytes fits) (oracleProfileWire ctx world) with
        | ok (some _) => true
        | _ => false
      else false
    let publicBytes := fun world => (publicFile world).val.map wireByte
    (∀ e n, let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true → (s.machine.tapes 0).length ≤ Std.Usize.max) →
    let μ := coins.prod law
    (2 : ENNReal)^128 * μ {e | ∃ n,
      let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true ∧ verdict e.2 (s.machine.tapes 0) = true ∧
        calibratedJoinedByteIncorrect key (s.machine.tapes 0)} ≤
      ∫⁻ e, ⨆ n : Nat, ((entrypointCallerState a publicBytes verdict e n).work : ENNReal) ∂μ := by
  apply calibrated_typed_verifier_adaptive_work_128 target ctx key initial a coins cache reachable
    backend calibrated single batch small publicFile publicDecoded verify
  intro world s b l r o packet scanned statementEq decoded typed profile version
  obtain ⟨proof, countError, mismatchError, sourceCountError, binding, publicKey, parent, stages,
    native, guards, bindingState, readCounts, bindingReturned, validation,
    contexts, nativeKey, handoffs, returned⟩ :=
    execution world s b l r o packet scanned statementEq decoded typed profile version
  let request := requestContext ctx (calibratedSetupRoots ctx key world) packet
  obtain ⟨nttLength, radixLength⟩ := native_parent_child_lengths_of_typed_proof
    (b.val.map wireByte) (packet.proof,packet.accumulator,packet.monomial,packet.switching)
    proof typed readCounts
  have config :
      let ntt := (original request).monomial.accumulator.radix.ntt
      (ConstructedGoldClassicalPbsEntry.expected ntt.id ntt.lutStep ntt.repetitions
        ntt.binary ntt.switching).inner.config = ⟨1024, 728, 8, 5, 1, 1⟩ := rfl
  have stagesAgree (bound : binding = .Ok ()) (validKey : publicKey = .Ok ())
      (nttCount : proof.ntt.val.length = 17) (radixCount : proof.decomposition.val.length = 2) :
      statement.classical_stage_calls stages native = ok (.Ok ()) ↔
        ConstructedGoldPbsExperiment.Accepted request packet.memory world := by
    obtain ⟨related, initial, forward, backward, final⟩ := handoffs bound validKey nttCount radixCount
    obtain ⟨nativeToModel, modelToNative⟩ := classical_prefix_stage_handoffs
      (original request).monomial packet.memory world stages native related initial forward backward
    exact classical_stateful_parent_core_acceptance target request packet.memory world stages native
      (fun state prior => related state (.monomial prior)) nativeToModel modelToNative final
  refine calibrated_bound_parent_return_acceptance target
    request packet.memory world proof
    countError mismatchError binding publicKey parent stages native (verify world s b)
    config nttLength radixLength ?_ nativeKey stagesAgree returned
  let ntt := (original request).monomial.accumulator.radix.ntt
  let setup := (ConstructedGoldClassicalPbsEntry.expected ntt.id ntt.lutStep ntt.repetitions
    ntt.binary ntt.switching).inner
  have status := parent_binding_guard_status target (constructedRole ntt.bundle) setup ntt.statement
    ntt.proof.payload.sources parent world guards sourceCountError bindingState config validation contexts
  let sources := ntt.proof.payload.sources
  have guardReturn : statement.parent_binding_guard guards
      (parentWireSlice target sources.coefficients) (parentWireSlice target sources.evaluations)
      (parentWireSlice target sources.inputs) (parentWireSlice target sources.accumulators)
      (parentWireSlice target sources.finalAccumulator) sourceCountError bindingState = ok binding :=
    bindingReturned
  rw [guardReturn, Result.ok.injEq] at status
  exact status

open ConstructedGoldClassicalStandardEntry ConstructedGoldPbsExternalSetup
  ConstructedGoldPbsExternalVerifier InputIndexedOracle PrivateCoinReplay MeasureTheory in
/-- Transfer the guarded Rust verifier's adaptive bound to a deployment
distribution using the false-acceptance event of the same joined entrypoint. -/
theorem calibrated_guarded_verifier_deployment_risk {M E : Type}
    (ctx : Context M) (key : Key) (a : Machine) (coins : Measure Tape)
    (publicFile : World → Slice Std.U8)
    (verify : World → Slice Std.U8 → Slice Std.U8 → core.result.Result Unit E)
    (deploymentWorlds : Measure World) (advantage budget : ENNReal) :
    let verdict := fun (world : World) (bytes : Input) =>
      if fits : bytes.length ≤ Std.Usize.max then
        match observeJoinedRequest (verify world) (requestSlice bytes fits) (oracleProfileWire ctx world) with
        | ok (some _) => true
        | _ => false
      else false
    let publicBytes := fun world => (publicFile world).val.map wireByte
    let ideal := coins.prod law
    let deployment := coins.prod deploymentWorlds
    let bad : Set (Tape × World) := {e | ∃ n,
      let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true ∧ verdict e.2 (s.machine.tapes 0) = true ∧
        calibratedJoinedByteIncorrect key (s.machine.tapes 0)}
    let expectedWork := ∫⁻ e, ⨆ n : Nat,
      ((entrypointCallerState a publicBytes verdict e n).work : ENNReal) ∂ideal
    (2 : ENNReal)^128 * ideal bad ≤ expectedWork →
    deployment bad ≤ ideal bad + advantage →
    expectedWork ≤ budget →
    deployment bad ≤ budget / (2 : ENNReal)^128 + advantage := by
  intro verdict publicBytes ideal deployment bad expectedWork bound comparison workBound
  refine comparison.trans (add_le_add ?_ le_rfl)
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))).2
  simpa only [mul_comm] using bound.trans workBound

open ConstructedGoldClassicalStandardEntry ConstructedGoldPbsExternalSetup
  ConstructedGoldPbsExternalVerifier InputIndexedOracle PrivateCoinReplay MeasureTheory in
/-- The concretely instantiated joined verifier inherits the ideal work
bound plus the two hash-substitution advantages for false acceptance. -/
theorem calibrated_guarded_verifier_concrete_hash_risk {M E : Type}
    (ctx : Context M) (key : Key) (a : Machine) (coins : Measure Tape)
    (publicFile : World → Slice Std.U8)
    (verify : World → Slice Std.U8 → Slice Std.U8 → core.result.Result Unit E)
    (digest : Input → Fin 64 → InputIndexedOracle.Byte)
    (squeeze : Input → Nat → InputIndexedOracle.Byte)
    (sha512Advantage shakeAdvantage budget : ENNReal) :
    let verdict := fun (world : World) (bytes : Input) =>
      if fits : bytes.length ≤ Std.Usize.max then
        match observeJoinedRequest (verify world) (requestSlice bytes fits) (oracleProfileWire ctx world) with
        | ok (some _) => true
        | _ => false
      else false
    let publicBytes := fun world => (publicFile world).val.map wireByte
    let ideal := coins.prod law
    let hybrid := coins.prod (law.map (replaceSha512 digest))
    let deployment := coins.prod (Measure.dirac (concreteHashWorld digest squeeze))
    let bad : Set (Tape × World) := {e | ∃ n,
      let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true ∧ verdict e.2 (s.machine.tapes 0) = true ∧
        calibratedJoinedByteIncorrect key (s.machine.tapes 0)}
    let expectedWork := ∫⁻ e, ⨆ n : Nat,
      ((entrypointCallerState a publicBytes verdict e n).work : ENNReal) ∂ideal
    (2 : ENNReal)^128 * ideal bad ≤ expectedWork →
    hybrid bad ≤ ideal bad + sha512Advantage →
    deployment bad ≤ hybrid bad + shakeAdvantage →
    expectedWork ≤ budget →
    deployment bad ≤ budget / (2 : ENNReal)^128 + (sha512Advantage + shakeAdvantage) := by
  intro verdict publicBytes ideal hybrid deployment bad expectedWork bound sha512Comparison shakeComparison workBound
  have comparison := concrete_hash_event_comparison coins digest squeeze bad sha512Advantage shakeAdvantage
    sha512Comparison shakeComparison
  exact calibrated_guarded_verifier_deployment_risk ctx key a coins publicFile verify
    (Measure.dirac (concreteHashWorld digest squeeze)) (sha512Advantage + shakeAdvantage) budget
    bound comparison workBound

open ConstructedGoldClassicalStandardEntry ConstructedGoldPbsExternalSetup
  ConstructedGoldPbsExternalVerifier InputIndexedOracle PrivateCoinReplay OracleProgram MeasureTheory in
/-- Apply the adaptive bound to the composed joined verifier's returned
section lengths. The tape adapter rejects lengths that cannot form a Rust slice. -/
theorem calibrated_joined_return_adaptive_work_128 {M : Type}
    (target : System.Platform.numBits = 64) (ctx : Context M) (key : Key)
    (initial : M) (a : Machine) (coins : Measure Tape)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (calibrated : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)
    (publicFile : World → Slice Std.U8)
    (publicDecoded : ∀ world, decodePublicSetup ((publicFile world).val.map wireByte) =
      some (calibratedSetupRoots ctx key world))
    (profile : World → Array Std.U8 64#usize)
    (pinned : ∀ world, sha512 world
      (NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description ctx.bundle.specification)) =
      profileDigest (profile world)) :
    let verdict := fun (world : World) (bytes : Input) =>
      if fits : bytes.length ≤ Std.Usize.max then
        match calibratedJoinedReturn target ctx key initial (calibratedSetupRoots ctx key world)
            (requestSlice bytes fits) (profile world) world with
        | ok (some _) => true
        | _ => false
      else false
    let publicBytes := fun world => (publicFile world).val.map wireByte
    (∀ e n, let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true → (s.machine.tapes 0).length ≤ Std.Usize.max) →
    let μ := coins.prod law
    (2 : ENNReal)^128 * μ {e | ∃ n,
      let s := entrypointCallerState a publicBytes verdict e n
      calls a s = true ∧ verdict e.2 (s.machine.tapes 0) = true ∧
        calibratedJoinedByteIncorrect key (s.machine.tapes 0)} ≤
      ∫⁻ e, ⨆ n : Nat, ((entrypointCallerState a publicBytes verdict e n).work : ENNReal) ∂μ := by
  exact calibrated_observed_return_adaptive_work_128 target ctx key initial a coins cache reachable
    backend calibrated single batch small publicFile publicDecoded profile pinned
    (fun world request =>
      calibratedJoinedReturn target ctx key initial (calibratedSetupRoots ctx key world) request (profile world) world)
    (fun _ _ => rfl)

theorem packed_constant_cell (row first : Slice Std.U64) :
    let canonical := fun x : Std.U64 => NativeFieldRepresentation.goldCanonical (wireWord x)
    claim_compare.constant_cell statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks row first =
      ok (decide (row.val.map canonical = first.val.map canonical)) := by
  intro canonical
  let cmp := statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
  have pair (a b : Std.U64) : cmp.ne a b = ok (decide (canonical a ≠ canonical b)) := by
    change (do let eq ← statement.native_field.equal_words a b; ok (!eq)) = _
    rw [equal_words_exact]
    simp [canonical,NativeFieldRepresentation.goldValue_eq_iff]
  have zipped (xs ys : List Std.U64) (len : xs.length = ys.length) :
      (xs.zip ys).allM (fun p => do let ne ← cmp.ne p.1 p.2; ok (decide (¬ ne = true))) =
        ok (decide (xs.map canonical = ys.map canonical)) := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all [pure]
    | cons a xs ih =>
      cases ys with
      | nil => simp at len
      | cons b ys =>
        have rest : xs.length = ys.length := by simpa using len
        by_cases h : canonical a = canonical b
        · simpa [pair,h,pure] using ih ys rest
        · simp [pair,h,pure]
  change (if row.val.length = first.val.length then _ else ok false) = _
  split
  · exact zipped _ _ ‹_›
  · rename_i diff
    have unequal : row.val.map canonical ≠ first.val.map canonical := fun eq =>
      diff (by simpa using congrArg List.length eq)
    simp [unequal]

theorem packed_constant_scan (table : NativeGoldPackedFold.Table) (rows : Nat → Slice Std.U64)
    (origin : ∀ i < 2^table.numVars, (rows i).val.map wireWord = NativeGoldPackedFold.cell table i) :
    (List.range (2^table.numVars)).allM (fun i => claim_compare.constant_cell
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks (rows i) (rows 0)) =
      ok (NativeGoldPackedFold.constant table) := by
  unfold NativeGoldPackedFold.constant
  apply single_all_exact
  intro i member
  rw [packed_constant_cell,← origin i (List.mem_range.mp member),← origin 0 (by positivity)]
  simp only [List.map_map,Function.comp_def]

def packedChunk (raw : Slice Std.U64) (width index : Nat) : Slice Std.U64 :=
  ⟨raw.val.slice (index*width) ((index+1)*width),
    (List.slice_length_le _ _ raw.val).trans raw.property⟩

theorem packed_chunk_cell (raw : Slice Std.U64) (table : NativeGoldPackedFold.Table)
    (valid : NativeGoldPackedFold.validate table = true) (contents : table.values = raw.val.map wireWord)
    (i : Nat) (hi : i < 2^table.numVars) :
    (packedChunk raw table.width i).val.map wireWord = NativeGoldPackedFold.cell table i := by
  have size := ((NativeGoldPackedFold.validate_iff table).mp valid).2.2.2
  rw [contents,List.length_map] at size
  have endFits := Nat.mul_le_mul_right table.width (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul,← size] at endFits
  apply List.ext_getElem
  · simp only [packedChunk,List.length_map,List.slice_length,Nat.succ_mul,NativeGoldPackedFold.at_length]
    omega
  · intro k hk hb
    have inside : k < table.width := by rwa [NativeGoldPackedFold.at_length] at hb
    simp only [packedChunk,List.getElem_map,NativeGoldPackedFold.cell,List.getElem_ofFn,contents,
      List.getElem?_map,List.getElem?_eq_getElem (by omega : i*table.width+k < raw.val.length),
      Option.map_some,Option.getD_some]
    congr 1
    apply List.getElem_slice
    rw [Nat.succ_mul]
    omega

theorem packed_flat_constant_scan (raw : Slice Std.U64) (table : NativeGoldPackedFold.Table)
    (valid : NativeGoldPackedFold.validate table = true) (contents : table.values = raw.val.map wireWord) :
    (List.range (2^table.numVars)).allM (fun i => claim_compare.constant_cell
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
        (packedChunk raw table.width i) (packedChunk raw table.width 0)) =
      ok (NativeGoldPackedFold.constant table) := by
  apply packed_constant_scan
  intro i hi
  exact packed_chunk_cell raw table valid contents i hi

theorem packed_flat_fold_rows (raw : Slice Std.U64) (table : NativeGoldPackedFold.Table)
    (pair : NativeGoldCoefficientsQuery.Pair) (positive : table.numVars ≠ 0)
    (valid : NativeGoldPackedFold.validate table = true) (contents : table.values = raw.val.map wireWord) :
    (do let constant ← (List.range (2^table.numVars)).allM (fun i => claim_compare.constant_cell
          statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
          (packedChunk raw table.width i) (packedChunk raw table.width 0))
        ok (packedFoldRowsWithFlag constant table pair)) = ok (NativeGoldPackedFold.foldedValues table pair) := by
  rw [packed_flat_constant_scan raw table valid contents]
  exact congrArg Result.ok (packed_fold_rows_exact table pair positive)

theorem single_column_checks_from_arrays (g : NativeBrakedownParameters.Geometry)
    (random structured test evaluation values : List Std.U64) (width index : Nat)
    (shape : NativeGoldColumnChecks.Shape g width index (random.map wireWord)
      (structured.map wireWord) (test.map wireWord) (evaluation.map wireWord) (values.map wireWord)) :
    (List.range width).allM (fun lane => (List.range g.blockWidth).allM
      (singleCoordinate g random structured test evaluation values index lane)) =
      ok (NativeGoldColumnChecks.check g width (random.map wireWord) (structured.map wireWord)
        (test.map wireWord) (evaluation.map wireWord) (values.map wireWord) index) := by
  obtain ⟨layout,bound,hr,hs,ht,he,hv⟩ := shape
  simp only [List.length_map] at hr hs ht he hv
  unfold NativeGoldColumnChecks.check
  apply single_all_exact
  intro lane hl
  apply single_all_exact
  intro component hc
  exact single_coordinate_from_arrays g random structured test evaluation values width index lane component
    layout bound (List.mem_range.mp hl) (List.mem_range.mp hc) hr hs ht he hv


/-- The shared random test and each structured batch response use the same
extracted dot and field comparison at the same encoded address. -/
private def batchWordComparison (g : NativeBrakedownParameters.Geometry)
    (weights encoded values : List Std.U64) (index lane component : Nat) : Result Bool := do
  let out ← singleDotFromRows g weights values lane component
  statement.native_field.equal_words out (encoded[lane*g.stride+index*g.blockWidth+component]?.getD 0#u64)

private theorem batch_word_comparison_exact (g : NativeBrakedownParameters.Geometry)
    (weights encoded values : List Std.U64) (width index lane component : Nat)
    (layout : g.stride = g.blocks*g.blockWidth) (inColumn : index < g.blocks)
    (inLane : lane < width) (inBlock : component < g.blockWidth)
    (weightSize : weights.length = width*g.rows) (encodedSize : encoded.length = width*g.stride)
    (columnSize : values.length = g.rows*g.blockWidth) :
    batchWordComparison g weights encoded values index lane component =
      ok (NativeGoldColumnChecks.equal
        (NativeGoldColumnChecks.dot g.rows g.blockWidth (weights.map wireWord) (values.map wireWord) lane component)
        ((encoded.map wireWord)[lane*g.stride+index*g.blockWidth+component]?.getD 0)) := by
  let address := lane*g.stride+index*g.blockWidth+component
  obtain ⟨out,executed,result⟩ := single_dot_coordinate g.rows g.blockWidth lane component width
    weights values inLane inBlock weightSize columnSize
  have endColumn := Nat.mul_le_mul_right g.blockWidth (Nat.succ_le_of_lt inColumn)
  have endLane := Nat.mul_le_mul_right g.stride (Nat.succ_le_of_lt inLane)
  rw [Nat.succ_mul,← layout] at endColumn
  rw [Nat.succ_mul] at endLane
  have inside : address < encoded.length := by dsimp [address]; omega
  let word := encoded[address]?.getD 0#u64
  have read : (encoded.map wireWord)[address]?.getD 0 = wireWord word := by
    simp only [word,List.getElem?_map,List.getElem?_eq_getElem inside,Option.getD_some,Option.map_some]
  change (do let out ← singleDotFromRows g weights values lane component
             statement.native_field.equal_words out word) = _
  have dotAt : wireWord out = NativeGoldColumnChecks.dot g.rows g.blockWidth
      (weights.map wireWord) (values.map wireWord) lane component := result
  rw [singleDotFromRows,executed,bind_tc_ok,equal_words_exact,read,← dotAt]
  simp only [NativeGoldColumnChecks.equal,NativeFieldRepresentation.goldValue_eq_iff]

private def batchRawCoordinate (g : NativeBrakedownParameters.Geometry) (random test values : List Std.U64)
    (groups : List (List Std.U64 × List Std.U64)) (index lane component : Nat) : Result Bool := do
  let passed ← batchWordComparison g random test values index lane component
  if passed then
    groups.allM (fun group => batchWordComparison g group.1 group.2 values index lane component)
  else ok false

private def batchGroupWords (groups : List (List Std.U64 × List Std.U64)) :
    List NativeGoldBatchColumnWorker.Response :=
  groups.map (fun group => (group.1.map wireWord,group.2.map wireWord))

theorem batch_coordinate_from_arrays (g : NativeBrakedownParameters.Geometry) (random test values : List Std.U64)
    (groups : List (List Std.U64 × List Std.U64)) (width index lane component : Nat)
    (layout : g.stride = g.blocks*g.blockWidth) (inColumn : index < g.blocks)
    (inLane : lane < width) (inBlock : component < g.blockWidth)
    (randomSize : random.length = width*g.rows) (testSize : test.length = width*g.stride)
    (columnSize : values.length = g.rows*g.blockWidth)
    (groupSizes : ∀ group ∈ groups, group.1.length = width*g.rows ∧ group.2.length = width*g.stride) :
    batchRawCoordinate g random test values groups index lane component =
      ok (NativeGoldBatchColumnWorker.coordinate g (random.map wireWord) (test.map wireWord)
        (values.map wireWord) (batchGroupWords groups) index lane component) := by
  let check := fun response : NativeGoldBatchColumnWorker.Response =>
    NativeGoldColumnChecks.equal
      (NativeGoldColumnChecks.dot g.rows g.blockWidth response.1 (values.map wireWord) lane component)
      (response.2[lane*g.stride+index*g.blockWidth+component]?.getD 0)
  have all : groups.allM (fun group => batchWordComparison g group.1 group.2 values index lane component) =
      ok ((batchGroupWords groups).all check) := by
    rw [batchGroupWords,List.all_map]
    apply single_all_exact
    intro group member
    exact batch_word_comparison_exact g group.1 group.2 values width index lane component layout inColumn inLane inBlock
      (groupSizes group member).1 (groupSizes group member).2 columnSize
  unfold batchRawCoordinate NativeGoldBatchColumnWorker.coordinate
  rw [batch_word_comparison_exact g random test values width index lane component layout inColumn inLane inBlock
    randomSize testSize columnSize,bind_tc_ok,all]
  dsimp only
  cases NativeGoldColumnChecks.equal
    (NativeGoldColumnChecks.dot g.rows g.blockWidth (random.map wireWord) (values.map wireWord) lane component)
    ((test.map wireWord)[lane*g.stride+index*g.blockWidth+component]?.getD 0) <;> simp [check]

/-- Once the native worker has read the checked arrays, its extracted
coordinate loop executes the random test first and all structured checks
in order, including an empty structured-response list. -/
theorem batch_column_checks_from_arrays (g : NativeBrakedownParameters.Geometry) (random test values : List Std.U64)
    (groups : List (List Std.U64 × List Std.U64)) (width index : Nat)
    (layout : g.stride = g.blocks*g.blockWidth) (inColumn : index < g.blocks)
    (randomSize : random.length = width*g.rows) (testSize : test.length = width*g.stride)
    (columnSize : values.length = g.rows*g.blockWidth)
    (groupSizes : ∀ group ∈ groups, group.1.length = width*g.rows ∧ group.2.length = width*g.stride) :
    ((List.range width).allM (fun lane => (List.range g.blockWidth).allM
      (batchRawCoordinate g random test values groups index lane))) =
      ok (NativeGoldBatchColumnWorker.check g width (random.map wireWord) (test.map wireWord)
        (values.map wireWord) (batchGroupWords groups) index) := by
  unfold NativeGoldBatchColumnWorker.check
  apply single_all_exact
  intro lane laneAt
  apply single_all_exact
  intro component componentAt
  exact batch_coordinate_from_arrays g random test values groups width index lane component layout inColumn
    (List.mem_range.mp laneAt) (List.mem_range.mp componentAt) randomSize testSize columnSize groupSizes

open OracleSpec OracleComp

/-- Hash-cache replay authenticates the original column once, then the
extracted arithmetic checks all response groups without further oracle reads. -/
theorem batch_authenticated_worker (g : NativeBrakedownParameters.Geometry) (random test values : List Std.U64)
    (groups : List (List Std.U64 × List Std.U64)) (width index : Nat)
    (layout : g.stride = g.blocks*g.blockWidth) (inColumn : index < g.blocks)
    (randomSize : random.length = width*g.rows) (testSize : test.length = width*g.stride)
    (columnSize : values.length = g.rows*g.blockWidth)
    (groupSizes : ∀ group ∈ groups, group.1.length = width*g.rows ∧ group.2.length = width*g.stride)
    (root : NativeRootMessage.Digest) (column : NativeGoldColumnAuthentication.Column)
    (payload : column.values.val = values.map wireWord)
    (cache : (InputIndexedOracle.Input →ₒ NativeRootMessage.Digest).QueryCache)
    (auth : Bool)
    (observed : simulateQ cache.toPartialImpl
      (NativeGoldColumnWorker.authentication g.height index root column) = some auth) :
    ∃ verdict, (if auth then (List.range width).allM (fun lane => (List.range g.blockWidth).allM
      (batchRawCoordinate g random test values groups index lane)) else ok false) = ok verdict ∧
      simulateQ cache.toPartialImpl (NativeGoldBatchColumnWorker.worker g width (random.map wireWord)
        (test.map wireWord) (batchGroupWords groups) root index column) = some verdict := by
  rw [NativeGoldBatchColumnWorker.worker,simulateQ_bind,observed]
  cases auth <;> simp [simulateQ_pure,Option.pure_def,payload,
    batch_column_checks_from_arrays g random test values groups width index layout inColumn
      randomSize testSize columnSize groupSizes]

theorem single_authenticated_worker (g : NativeBrakedownParameters.Geometry)
    (random structured test evaluation values : List Std.U64) (width index : Nat)
    (root : NativeRootMessage.Digest) (column : NativeGoldColumnAuthentication.Column)
    (payload : column.values.val = values.map wireWord)
    (shape : NativeGoldColumnChecks.Shape g width index (random.map wireWord)
      (structured.map wireWord) (test.map wireWord) (evaluation.map wireWord) (values.map wireWord))
    (cache : (InputIndexedOracle.Input →ₒ NativeRootMessage.Digest).QueryCache)
    (auth : Bool)
    (observed : simulateQ cache.toPartialImpl
      (NativeGoldColumnWorker.authentication g.height index root column) = some auth) :
    ∃ verdict, (if auth then (List.range width).allM (fun lane => (List.range g.blockWidth).allM
      (singleCoordinate g random structured test evaluation values index lane)) else ok false) = ok verdict ∧
      simulateQ cache.toPartialImpl (NativeGoldColumnWorker.worker g width (random.map wireWord)
        (structured.map wireWord) (test.map wireWord) (evaluation.map wireWord) root index column) =
        some verdict := by
  rw [NativeGoldColumnWorker.worker,simulateQ_bind,observed]
  cases auth <;> simp [simulateQ_pure,Option.pure_def,payload,
    single_column_checks_from_arrays g random structured test evaluation values width index shape]

end HasteBootsExtractedStatement
