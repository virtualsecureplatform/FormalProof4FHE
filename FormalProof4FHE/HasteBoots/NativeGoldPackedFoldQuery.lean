module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPacking
@[expose] public section

/-! Successful native folding derives the validity and length of the actual
query. Its typed semantic query retains every original matrix, in order.
No separate matrix-validity or query-conversion certificate is input. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery
open NativeGoldPackedFold (Table)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldMatrixWeights (QueryValid)
open NativeGoldPackedMeaning (pairValue value)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks)
open PackedSumcheckSubclaim (Query)

theorem loop_valid (table next : Table) (pairs : List Pair)
    (computed : NativeGoldPackedFold.loop table pairs = some next) : QueryValid table.width pairs := by
  induction pairs generalizing table with
  | nil => intro pair member; cases member
  | cons pair rest ih =>
      obtain ⟨middle,first,later⟩ := Option.bind_eq_some_iff.mp computed
      have preserved := NativeGoldPackedFold.fold_spec table middle pair first
      unfold NativeGoldPackedFold.fold at first
      split at first
      · rename_i guards
        simp only [Bool.and_eq_true,decide_eq_true_eq] at guards
        intro selected member
        rcases List.mem_cons.mp member with same | member
        · subst selected
          exact ⟨guards.1.1.2,guards.1.2⟩
        · simpa only [preserved.2.2] using ih middle later selected member
      · cases first
theorem domain (table : Table) (pairs : List Pair) (result : List GoldWord)
    (computed : NativeGoldPackedFold.evaluate table pairs = some result) :
    NativeGoldPackedFold.validate table = true ∧ pairs.length = table.numVars ∧ QueryValid table.width pairs := by
  unfold NativeGoldPackedFold.evaluate at computed
  split at computed
  · rename_i guards
    have guards := Bool.and_eq_true_iff.mp guards
    obtain ⟨next,read,_⟩ := Option.map_eq_some_iff.mp computed
    exact ⟨guards.1,of_decide_eq_true guards.2,loop_valid table next pairs read⟩
  · cases computed
def query (width : ℕ) : (pairs : List Pair) → Query Goldilocks width pairs.length
  | [] => .nil
  | pair::rest => .cons (pairValue width pair) (query width rest)
theorem query_list (width : ℕ) (pairs : List Pair) : (query width pairs).toList = pairs.map (pairValue width) := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih => simp only [query,Query.toList,List.map_cons,ih]
theorem query_fold (width : ℕ) (pairs : List Pair) (source : ℕ → Fin width → Goldilocks) :
    (query width pairs).fold (fun position => source (FlatMatrixFold.index pairs.length position).val) =
      FlatMatrixFold.foldAll (pairs.map (pairValue width)) (fun position => source position.val) := by
  rw [Query.fold_eq_list]
  have reindexed : (fun position => source (FlatMatrixFold.index pairs.length ((query width pairs).cubeEquiv.symm position)).val) =
      (fun position => source (FlatMatrixFold.index (query width pairs).toList.length position).val) := by
    funext position
    have indexed := (query width pairs).index_cubeEquiv ((query width pairs).cubeEquiv.symm position)
    rw [Equiv.apply_symm_apply] at indexed
    exact congrArg source indexed.symm
  rw [reindexed]
  refine (FlatMatrixFold.foldAll_eq_cube (query width pairs).toList (fun position => source position.val)).symm.trans ?_
  rw [query_list]
theorem evaluation (table : Table) (pairs : List Pair) (result : List GoldWord)
    (computed : NativeGoldPackedFold.evaluate table pairs = some result) :
    result.map goldValue = List.ofFn ((query table.width pairs).fold
      (fun position => value table (FlatMatrixFold.index pairs.length position).val)) := by
  have facts := domain table pairs result computed
  cases table with
  | mk vars width words =>
      dsimp only at facts
      have same := facts.2.1
      subst vars
      have native := NativeGoldPackedMeaning.evaluate_value width pairs words result facts.2.2 computed
      exact native.trans (congrArg List.ofFn (query_fold width pairs (value ⟨pairs.length,width,words⟩)).symm)
theorem packed (c lanes : ℕ) (words result : List GoldWord) (size : words.length = 2*(2^(c+lanes))) (pairs : List Pair)
    (computed : NativeGoldPackedFold.evaluate ⟨c+1,2^lanes,words⟩ pairs = some result) :
    ∃ actual : Query Goldilocks (2^lanes) (c+1), actual.toList = pairs.map (pairValue (2^lanes)) ∧
      result.map goldValue = List.ofFn (actual.fold (KeySwitchExtraction.pack
        (NativeGoldKeySwitchMeaning.cipher (2^(c+lanes)) words size))) := by
  have count := (domain _ _ _ computed).2.1
  let actual := QueryReindex.query count (query (2^lanes) pairs)
  have packing := (NativeGoldKeySwitchPacking.source_eq c lanes words size).symm.trans
    (NativeGoldKeySwitchPacking.source_eq_native c lanes words size)
  have reindexed : QueryReindex.source count (KeySwitchExtraction.pack (NativeGoldKeySwitchMeaning.cipher (2^(c+lanes)) words size)) =
      (fun position => value ⟨c+1,2^lanes,words⟩ (FlatMatrixFold.index pairs.length position).val) := by
    funext position
    simp only [QueryReindex.source,packing,NativeGoldKeySwitchPacking.index_transport]
  refine ⟨actual,?_,?_⟩
  · simpa only [actual,QueryReindex.toList] using query_list (2^lanes) pairs
  · have projected := evaluation _ _ _ computed
    rw [←reindexed,QueryReindex.fold] at projected
    exact projected

end FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery
