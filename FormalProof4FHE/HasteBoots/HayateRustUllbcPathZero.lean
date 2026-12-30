module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathSingleton

@[expose] public section
/-!
# Identify the final Merkle row index with zero in every accepted run
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathZero

open HayateRustSource (sourceBody count siteHooks)
open HayateRustUllbc (BasicBlock End Invocation Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Root Address)
open HayateRustUllbcMerkleEntry (Layout method raw Context Accept proceed tested top)
open HayateRustUllbcMerkleQueries (Validated)
open HayateRustUllbcMerkleCursor (Cursor)
open HayateRustUllbcHashState (digest Output Read)
open HayateRustUllbcFixedVisible (Visible visible)
open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcRelocate (address value push map_eq)
open HayateRustUllbcMirror (Mirror mirror enter)
open HayateRustUllbcStore (replace write store load_store)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcDriver (Handler Next Receipt block run invoke call answer)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcStack (Imports handler)
open HayateRustUllbcCall (Request Reply Service prepare)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcFixedServices (Codec)
open HayateRustUllbcTableServices (Eval)
open HayateRustUllbcNodeServices (libraryAt)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcBranchReads (present read_slot)
open HayateRustUllbcPathData (Row Rows row vector path digests Tree Valid vector_owned
  owned_value path_owned digests_owned digest_owned pointed)
open HayateRustUllbcPathPlan (Event pair single single_fields Separate Pairs Layers TreePlan parents)
open HayateRustUllbcPathOrder (Sorted Small Earlier successors ordered parents_sorted
  parents_small levels bounded distinct)
open HayateRustUllbcPathKeys (Fits faithful unique)
open HayateRustUllbcPhases (phases instructions Phase)
open HayateRustUllbcBlock (tick)
open HayateRustUllbcNodeFields (Args)
open HayateRustUllbcFixedCalls (site)
open HayateRustUllbcPathWalk (PathRun Walk Facts Copied Recorded Emits plain)
open HayateRustUllbcPathStart (Leads follow)
open HayateRustUllbcFixedResponses (local_write)
open HayateRustUllbcVectors (items element push_iff)
open HayateRustUllbcEval (vectorLen)
open HayateRustUllbcDigestAdapters (equal)
open HayateRustUllbcFixedFrame (rootAt ptr)
open HayateRustUllbcMerkleEntry (end_value)
open HayateRustUllbcMerkleTests (word_lt)
open HayateRustUllbcLeafCounter (nonwrapping)
open HayateRustUllbcPathCalls (Operation info localCalls shape request moves moved respond
  observed responding)
open HayateRustUllbcPathVectors (assigned indexed reserved appended)
open HayateRustUllbcMerkleCursor (saved)
open HayateRustUllbcMerkleBounds (guarded)
open HayateRustUllbcMerkleRead (index_read copied)
open HayateRustUllbcMove (take)
open HayateRustUllbcPathScan (validated_walk)
open HayateRustUllbcPathAllocate (Filling)
open HayateRustUllbcPathFill (initial_rows)
open HayateRustUllbcPathKeys (small_zip)
open HayateRustUllbcPathVectors (length)
open HayateRustUllbcPathOuter (Ready outer first_layer test_layer)
open HayateRustUllbcMerkleLengths (word_ne)
open HayateRustUllbcPathLevel (rows_length refRow indexed_row word_eq prepare_level reserve_level)
open HayateRustUllbcPathInner (Busy inner begin_layer measure test_row)
open HayateRustUllbcPathFields (checked part row_load row_part copy_part elementAt pick)
open HayateRustUllbcPathSelected (Selected selected select_row)
open HayateRustUllbcPathParity (parity test_even measure_next test_next)
open HayateRustUllbcPathSibling (pick_next pick_sibling test_sibling)
open HayateRustUllbcPathJoin (Combined jumped joined)
open HayateRustUllbcFixedDestructors (vacant dropped)
open HayateRustUllbcMerkleRead (word_ge)
open HayateRustUllbcPathReject (drop_rows cleanup_vote reject54 reject61 reject72 reject81)
open HayateRustUllbcPathStopped (height_required failed_layer)
open HayateRustUllbcPathComplete (complete exhausted)
open HayateRustUllbcPathAdvance (advance finished)
open HayateRustUllbcPathAvailable (siblings aux_load aux_length available)
open HayateRustUllbcPathConsume (Pending pick_aux consume)
open HayateRustUllbcPathOrderChildren (ordered_children)
open HayateRustUllbcPathLone (lone)
open HayateRustUllbcPathPrefix (Extends Assembled front from_pair from_lone)
open HayateRustUllbcPathAdjacent (skip77 skip89 compare_next)
open HayateRustUllbcPathAssemble (prepare_row)
open HayateRustUllbcStackReturn (performed Returned)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcPathOperands (Operands operands operands_ready arguments nodeRequest divide
  prepare_node)
open HayateRustUllbcPathNested (parent_return)
open HayateRustUllbcPathParent (hash_pair)
open HayateRustUllbcPathTraverse (layer_step)
open HayateRustUllbcPathConsumed (consumed_all)
open HayateRustUllbcPathSingleton (singleton_row read71 read80)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n m d u t₀ x y z fuel depth gas ix : Nat}
    {bb : BasicBlock} {inv : Invocation} {l : Layout} {req : Request} {ans : Reply}
    {base mem post after out cur changed : Heap} {r : Next S} {s t : S} {pc : Option Nat}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {eval : Eval} {codec : Codec} {read : Read} {addr a b : Address}
    {vs xs₀ : List Datum} {val : Datum} {rc : Option Receipt}
    {a₀ b₀ g first second root parent : Output} {aux restAux leaves : List Output}
variable {q : Tree} {e e' : Row} {xs ys rows current prev todo : Rows}
    {level height layer idx pos start seen size : Nat}
variable {ev ev' : Event} {es events more later past : List Event}
local notation "run₀" => PathRun codec eval p orders read env cleanup fuel depth
variable {i₀ j₀ k₀ : Nat} {next : Rows}
theorem test_zero (c : Ready base q layer pos [(x,g)] mem)
    (ptr₀ : mem (.localSlot 156) = refRow 0)
    (ran : block h cleanup method (raw 75) mem s = some r) :
    r.pc = some (if x = 0 then 80 else 81) ∧ Ready base q layer pos [(x,g)] r.heap ∧
      Copied 75 0 155 mem := by
  let m := edit (outer mem q layer pos [(x,g)]) [(156,refRow 0)]
  have installed : m = mem := by
    unfold m
    rw [c.values]
    simp only [edit,List.foldl_cons,List.foldl_nil,overwrite ptr₀]
  let prior := replace m (.localSlot 157) .vacant
  let fst := replace prior (.localSlot 155) (.bits x)
  let post := (((raw 75).body.drop 2).foldlM step fst).getD mem
  have hit : [(x,g)][0]? = some (x,g) := rfl
  have left : step prior (copy_part 156 74853 0 827 155) = some fst :=
    part rfl hit rfl _ _ _ _ (.inl rfl) rfl
  have body : (raw 75).body.foldlM step mem = some post := by
    conv => lhs; rw [← installed]
    change (copy_part 156 74853 0 827 155 :: (raw 75).body.drop 2).foldlM step prior = _
    rw [List.foldlM_cons,left]
    rfl
  have lim : x < 2^32 := c.small (x,g) List.mem_cons_self
  have bit : post (.localSlot 154) = .bits (decide (x = 0)).toNat := by
    rw [← word_eq (show x < 2^64 by omega) (show 0 < 2^64 by decide)]
    rfl
  obtain ⟨go,heap,_⟩ := tested (d := 154) (x := 80) (y := 81) rfl body bit ran
  rw [heap]
  refine ⟨by simpa only [decide_eq_true_eq] using go,c.keep _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl,?_⟩
  intro svc out run
  rw [← installed] at run
  change [copy_part 156 74853 0 827 155].foldlM step prior = some out at run
  rw [List.foldlM_cons,left] at run
  cases run
  exact ⟨x,rfl⟩
theorem zero_index (c : Ready base q layer pos [(x,g)] mem)
    (ok : Accept run₀ cleanup gas (some 71) mem s) :
    x = 0 ∧ ∃ n after t, Ready base q layer pos [(x,g)] after ∧
      after (.localSlot 159) = refRow 0 ∧ Accept run₀ cleanup n (some 87) after t ∧
      Leads run₀ cleanup 71 mem s 87 after t := by
  obtain ⟨_,r,_,ran,tail⟩ := proceed ok
  obtain ⟨go,c,ptr₀⟩ := read71 c ran
  obtain ⟨tail,l₇₁⟩ := follow ran tail go trivial (by decide)
  obtain ⟨_,r,_,ran,tail⟩ := proceed tail
  obtain ⟨go,c,fact⟩ := test_zero c ptr₀ ran
  by_cases zero : x = 0
  · rw [ite_eq_left zero] at go
    obtain ⟨tail,l₇₅⟩ := follow ran tail go fact (by decide)
    obtain ⟨n,r,_,ran,tail⟩ := proceed tail
    obtain ⟨go,c,ptr₀⟩ := read80 c ran
    obtain ⟨tail,l₈₀⟩ := follow ran tail go trivial (by decide)
    exact ⟨zero,n,r.heap,r.state,c,ptr₀,tail,fun w => l₇₁ (l₇₅ (l₈₀ w))⟩
  rw [ite_eq_right zero] at go
  rw [go] at tail
  exact (reject81 c.rows tail).elim
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathZero
