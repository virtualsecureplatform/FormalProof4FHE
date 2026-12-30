module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathOperands

@[expose] public section
/-!
# Read the returned hash from the private child frame and record its exact inputs
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathNested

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
abbrev node := HayateRustUllbcNodeServices.method

theorem target_node (a : Args) :
    implementation method (raw 103).number (nodeRequest a).func = some node :=
  HayateRustUllbcTargets.of_body (i := node) (by decide +kernel)

theorem invoke_node (safe : SafeDrop cleanup) (a : Args)
    (args : moves 103 mem = some (nodeRequest a,after)) (refs : a.references after)
    (ran : block run₀ cleanup method (raw 103) mem s = some r) :
    r.pc = some 105 ∧
      r.heap = replace after (.localSlot 126) (digest (read .shake a.packet)) ∧
      r.receipt = some ⟨after,nodeRequest a,⟨digest (read .shake a.packet),[]⟩⟩ := by
  have src : source method 103 = some (raw 103) := rfl
  have term : (raw 103).exit = .call (site method 103) 105 58 := rfl
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [moves,body,Option.bind_eq_bind,Option.bind_some] at args
  rw [term,call] at called
  obtain ⟨d,final,changed,ans,ret⟩ := performed (lib := libraryAt codec eval p orders read env)
    (cleanup := cleanup) (depth := depth) (fuel := fuel) top (source_mem src)
    term args (target_node a) called
  have result := HayateRustUllbcNodeExecution.returned (codec := codec) (eval := eval)
    (p := p) (orders := orders) (read := read) (env := env) (fuel := fuel)
    (depth := d) safe refs ret.frame.executed
  have answer := ret.frame.returned
  rw [HayateRustUllbcDigestReturns.exported (i := node) (by decide +kernel) result] at answer
  cases answer
  have updates := ret.updates
  cases updates
  rw [term,leave] at go
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj go)
  rw [← heap]
  exact ⟨pc.symm,local_write (d := 126) rfl ret.assigned,ret.record⟩
theorem parent_return (safe : SafeDrop cleanup) (c : Operands base q layer pos xs k ys x first second mem)
    (ran : block run₀ cleanup method (raw 103) mem s = some r) :
    ∃ result, r.pc = some 105 ∧ Busy base q layer pos xs k ys r.heap ∧
      r.heap (.localSlot 123) = .bits (x/2) ∧ r.heap (.localSlot 126) = digest result ∧
      Recorded r (pair (layer+1) x first second result) := by
  let m := operands mem q layer pos xs k ys x first second
  let a := arguments layer x first second
  have refs : a.references (moved 103 m) := ⟨rfl,rfl⟩
  rw [← c.values] at ran
  obtain ⟨go,heap,record⟩ := invoke_node safe a (prepare_node c) refs ran
  refine ⟨read .shake a.packet,go,?_,?_,?_,moved 103 m,nodeRequest a,a,record,
    rfl,refs,rfl,rfl,rfl,rfl⟩
  · rw [heap]
    exact c.preserve _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rw [heap]
    exact congrArg Datum.bits (divide c.limit)
  rw [heap]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathNested
