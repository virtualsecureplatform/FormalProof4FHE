module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathConsumed

@[expose] public section
/-!
# Force a singleton before either root field can be read
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathSingleton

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
theorem measure_rows (c : Ready base q layer pos xs mem)
    (ran : block run₀ cleanup method (raw 60) mem s = some r) :
    r.pc = some 66 ∧ Ready base q layer pos xs r.heap ∧
      r.heap (.localSlot 152) = .bits xs.length := by
  let m := outer mem q layer pos xs
  rw [← c.values] at ran
  have mv : moves 60 m = some (request 60 [ptr 42],moved 60 m) := rfl
  obtain ⟨go,heap⟩ := rows_length (xs := xs) (by decide +kernel) rfl ran mv rfl
  rw [heap]
  exact ⟨go,c.keep _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl,rfl⟩

theorem test_single (c : Ready base q layer pos xs mem)
    (size : mem (.localSlot 152) = .bits xs.length)
    (ran : block h cleanup method (raw 66) mem s = some r) :
    r.pc = some (if xs.length = 1 then 71 else 72) ∧ Ready base q layer pos xs r.heap := by
  let m := edit (outer mem q layer pos xs) [(152,.bits xs.length)]
  have installed : m = mem := by
    unfold m
    rw [c.values]
    simp only [edit,List.foldl_cons,List.foldl_nil,overwrite size]
  let post := ((raw 66).body.foldlM step m).getD mem
  have body : (raw 66).body.foldlM step mem = some post := by
    conv => lhs; rw [← installed]
    rfl
  have bit : post (.localSlot 151) = .bits (decide (xs.length = 1)).toNat := by
    rw [← word_eq c.size (show 1 < 2^64 by decide)]
    rfl
  obtain ⟨go,heap,_⟩ := tested (d := 151) (x := 71) (y := 72) rfl body bit ran
  rw [heap]
  exact ⟨by simpa only [decide_eq_true_eq] using go,c.keep _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl⟩

theorem singleton_row (c : Ready base q layer pos xs mem)
    (ok : Accept run₀ cleanup gas (some 60) mem s) :
    xs.length = 1 ∧ ∃ n after t, Ready base q layer pos xs after ∧
      Accept run₀ cleanup n (some 71) after t ∧ Leads run₀ cleanup 60 mem s 71 after t := by
  obtain ⟨_,r,_,ran,tail⟩ := proceed ok
  obtain ⟨go,c,size⟩ := measure_rows c ran
  obtain ⟨tail,l₆₀⟩ := follow ran tail go trivial (by decide)
  obtain ⟨n,r,_,ran,tail⟩ := proceed tail
  obtain ⟨go,c⟩ := test_single c size ran
  by_cases one : xs.length = 1
  · rw [ite_eq_left one] at go
    obtain ⟨tail,l₆₆⟩ := follow ran tail go trivial (by decide)
    exact ⟨one,n,r.heap,r.state,c,tail,fun w => l₆₀ (l₆₆ w)⟩
  rw [ite_eq_right one] at go
  rw [go] at tail
  exact (reject72 c.rows tail).elim
theorem read71 (c : Ready base q layer pos [(x,g)] mem)
    (ran : block run₀ cleanup method (raw 71) mem s = some r) :
    r.pc = some 75 ∧ Ready base q layer pos [(x,g)] r.heap ∧
      r.heap (.localSlot 156) = refRow 0 := by
  let m := outer mem q layer pos [(x,g)]
  rw [← c.values] at ran
  have mv : moves 71 m = some (request 71 [ptr 42,.bits 0],moved 71 m) := rfl
  obtain ⟨go,heap⟩ := indexed_row (by decide +kernel) rfl ran mv rfl c.size (by simp)
  rw [heap]
  exact ⟨go,c.keep _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl,rfl⟩

theorem read80 (c : Ready base q layer pos [(x,g)] mem)
    (ran : block run₀ cleanup method (raw 80) mem s = some r) :
    r.pc = some 87 ∧ Ready base q layer pos [(x,g)] r.heap ∧
      r.heap (.localSlot 159) = refRow 0 := by
  let m := outer mem q layer pos [(x,g)]
  rw [← c.values] at ran
  have mv : moves 80 m = some (request 80 [ptr 42,.bits 0],moved 80 m) := rfl
  obtain ⟨go,heap⟩ := indexed_row (by decide +kernel) rfl ran mv rfl c.size (by simp)
  rw [heap]
  exact ⟨go,c.keep _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl,rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathSingleton
