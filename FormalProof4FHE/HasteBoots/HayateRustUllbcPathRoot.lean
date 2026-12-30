module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathZero

@[expose] public section
/-!
# Derive the singleton-at-zero root check from Rust digest comparison and return
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathRoot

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
open HayateRustUllbcPathZero (zero_index)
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
theorem compare_root (c : Ready base q layer pos [(x,g)] mem)
    (ptr₀ : mem (.localSlot 159) = refRow 0)
    (ran : block run₀ cleanup method (raw 87) mem s = some r) :
    r.pc = some 91 ∧ r.heap (.localSlot 42) = vector [(x,g)] ∧
      r.heap (.localSlot 0) = .bits (decide (g = q.root)).toNat := by
  let m := edit (outer mem q layer pos [(x,g)]) [(159,refRow 0)]
  have installed : m = mem := by
    unfold m
    rw [c.values]
    simp only [edit,List.foldl_cons,List.foldl_nil,overwrite ptr₀]
  let a := Address.field (elementAt 0) (.tuple 2) 1
  let b := address push q.layout.root
  let vs := [Datum.pointer a none,.pointer b none]
  let after := moved 87 m
  have mv : moves 87 m = some (request 87 vs,after) := rfl
  have vis : Visible base after := c.vis.change (by intro a; cases a <;> rfl)
  have left : a.load after = some (digest g) := rfl
  have right : b.load after = some (digest q.root) := pointed vis c.valid.root (digest_owned _)
  have found : respond after vs (info 87).op =
      some ⟨.bits (decide (g = q.root)).toNat,[]⟩ := by
    change (equal after [.pointer a none,.pointer b none]).map _ = _
    rw [HayateRustUllbcDigestAdapters.compared left right,Option.map_some]
    by_cases eq : g = q.root
    · simp only [eq,decide_true]
    simp only [eq,decide_false]
  rw [← installed] at ran
  obtain ⟨go,heap,_⟩ := assigned (changed := after) (by decide +kernel) ran mv found rfl
  rw [heap]
  exact ⟨go,rfl,rfl⟩
theorem root_required (c : Ready base q layer pos [(x,g)] mem)
    (ptr₀ : mem (.localSlot 159) = refRow 0)
    (ok : Accept run₀ cleanup gas (some 87) mem s) :
    g = q.root ∧ Walk run₀ cleanup (some 87) mem s [] := by
  obtain ⟨_,r,_,ran,tail⟩ := proceed ok
  obtain ⟨go,rows,bit⟩ := compare_root c ptr₀ ran
  obtain ⟨tail,l₈₇⟩ := follow ran tail go trivial (by decide)
  obtain ⟨_,r,_,ran,tail⟩ := proceed tail
  have props : r.pc = some 62 ∧ r.heap (.localSlot 42) = vector [(x,g)] ∧
      r.heap (.localSlot 0) = .bits (decide (g = q.root)).toNat := by
    cases ran
    exact ⟨rfl,rows,bit⟩
  obtain ⟨tail,l₉₁⟩ := follow ran tail props.1 trivial (by decide)
  obtain ⟨yes,w⟩ := cleanup_vote props.2.1 tail
  refine ⟨?_,l₈₇ (l₉₁ w)⟩
  have eq := props.2.2.symm.trans yes
  by_contra ne
  rw [decide_eq_false ne] at eq
  cases eq

theorem final_layer (c : Ready base q layer pos xs mem)
    (ok : Accept run₀ cleanup gas (some 48) mem s) :
    Layers q.layout.height q.root layer xs (q.aux.drop pos) [] ∧
      Walk run₀ cleanup (some 48) mem s [] := by
  obtain ⟨height,used,_,_,_,c,tail,l₄₈⟩ := consumed_all c ok
  obtain ⟨one,_,_,_,c,tail,l₆₀⟩ := singleton_row c tail
  obtain ⟨x,g,rfl⟩ : ∃ x g, xs = [(x,g)] := by
    rcases xs with _|⟨⟨x,g⟩,rest⟩
    · contradiction
    have empty : rest = [] := by simpa using one
    exact ⟨x,g,by rw [empty]⟩
  obtain ⟨zero,_,_,_,c,ptr₀,tail,l₇₁⟩ := zero_index c tail
  obtain ⟨same,w⟩ := root_required c ptr₀ tail
  refine ⟨?_,l₄₈ (l₆₀ (l₇₁ w))⟩
  rw [height,used,List.drop_length,zero,same]
  exact .done
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathRoot
