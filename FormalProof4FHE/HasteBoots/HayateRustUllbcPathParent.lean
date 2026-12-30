module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathNested

@[expose] public section
/-!
# Append the actual returned parent and extend the walk by its single receipt
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathParent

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
theorem push_parent (c : Busy base q layer pos xs k ys mem)
    (space : ys.length < k) (ix : mem (.localSlot 123) = .bits idx)
    (ret : mem (.localSlot 126) = digest g)
    (ran : block run₀ cleanup method (raw 105) mem s = some r) :
    r.pc = some 106 ∧ Busy base q layer pos xs k (ys ++ [(idx,g)]) r.heap := by
  let m := edit (inner mem q layer pos xs k ys) [(123,.bits idx),(126,digest g)]
  have installed : m = mem := by
    unfold m
    rw [c.live]
    simp only [edit,List.foldl_cons,List.foldl_nil,overwrite ix,overwrite ret]
  rw [← installed] at ran
  have mv : moves 105 m = some (request 105 [ptr 67,row (idx,g)],moved 105 m) := rfl
  obtain ⟨go,heap⟩ := appended (xs := ys) (by decide +kernel) rfl ran mv rfl
    (Nat.lt_of_le_of_lt space c.fits)
  rw [heap]
  exact ⟨go,c.keep _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl,c.active,rfl,rfl,rfl,c.bound,
    by rw [List.length_append]; exact space⟩

theorem appended_parent (c : Busy base q layer pos xs k ys mem)
    (space : ys.length < k) (ix : mem (.localSlot 123) = .bits idx)
    (ret : mem (.localSlot 126) = digest g)
    (ok : Accept run₀ cleanup gas (some 105) mem s) :
    ∃ n after t, n < gas ∧ Busy base q layer pos xs k (ys ++ [(idx,g)]) after ∧
      Accept run₀ cleanup n (some 55) after t ∧ Leads run₀ cleanup 105 mem s 55 after t := by
  obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
  obtain ⟨go,c⟩ := push_parent c space ix ret ran
  obtain ⟨tail,l₁₀₅⟩ := follow ran tail go trivial (by decide)
  obtain ⟨n,r,h₂,ran,tail⟩ := proceed tail
  have props : r.pc = some 55 ∧ Busy base q layer pos xs k (ys ++ [(idx,g)]) r.heap := by
    cases ran
    exact ⟨rfl,c.preserve _ (by intro a; cases a <;> rfl) c.root c.height c.proof c.rows c.aux c.counter
      c.level c.next c.index⟩
  obtain ⟨tail,l₁₀₆⟩ := follow ran tail props.1 trivial (by decide)
  exact ⟨n,r.heap,r.state,by omega,props.2,tail,fun w => l₁₀₅ (l₁₀₆ w)⟩
/-- The only log extension at this site is the actual returned node. -/
theorem hash_pair (safe : SafeDrop cleanup)
    (c : Combined base q layer pos xs k ys x first second mem)
    (ok : Accept run₀ cleanup gas (some 100) mem s) :
    ∃ g n after t, n < gas ∧ Busy base q layer pos xs k (ys ++ [(x/2,g)]) after ∧
      Accept run₀ cleanup n (some 55) after t ∧
      ∀ {es}, Walk run₀ cleanup (some 55) after t es →
        Walk run₀ cleanup (some 100) mem s (pair (layer+1) x first second g :: es) := by
  obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
  obtain ⟨go,c⟩ := operands_ready c ran
  obtain ⟨tail,l₁₀₀⟩ := follow ran tail go trivial (by decide)
  obtain ⟨_,r,h₂,ran,tail⟩ := proceed tail
  obtain ⟨g,go,busy,ix,ret,record⟩ := parent_return safe c ran
  rw [go] at tail
  obtain ⟨n,after,t,h₃,c,tail,l₁₀₅⟩ := appended_parent busy c.space ix ret tail
  refine ⟨g,n,after,t,by omega,c,tail,?_⟩
  intro es walk
  apply l₁₀₀
  refine Walk.step (here := [pair (layer+1) x first second g]) ran trivial ?_ ?_
  · rw [Emits,ite_eq_left rfl]
    exact ⟨_,rfl,record⟩
  rw [go]
  exact l₁₀₅ walk
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathParent
