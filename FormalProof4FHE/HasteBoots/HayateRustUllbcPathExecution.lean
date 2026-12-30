module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathRoot

@[expose] public section
/-!
# Derive the Merkle plan and its exact call log from arbitrary accepted execution
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathExecution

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
open HayateRustUllbcPathRoot (final_layer)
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
theorem layers (safe : SafeDrop cleanup) (c : Ready base q layer pos xs mem)
    (ok : Accept run₀ cleanup gas (some 43) mem s) :
    ∃ es, Layers q.layout.height q.root layer xs (q.aux.drop pos) es ∧
      Walk run₀ cleanup (some 43) mem s es := by
  induction gas using Nat.strongRecOn generalizing layer pos xs mem s with
  | ind gas ih =>
    obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
    obtain ⟨go,c⟩ := test_layer c ran
    by_cases lt : layer < q.layout.height
    · rw [ite_eq_left lt] at go
      obtain ⟨tail,l₄₃⟩ := follow ran tail go trivial (by decide)
      obtain ⟨_,_,n,_,_,h₂,pairs,out,tail,l₄₇⟩ := layer_step safe c lt tail
      obtain ⟨_,rest,w⟩ := ih n (by omega) out tail
      exact ⟨_,.more lt pairs rest,l₄₃ (l₄₇ w)⟩
    rw [ite_eq_right lt] at go
    obtain ⟨tail,l₄₃⟩ := follow ran tail go trivial (by decide)
    obtain ⟨last,w⟩ := final_layer c tail
    exact ⟨[],last,l₄₃ w⟩

/-- Extract a complete pairing plan and the matching ordered walk
    from the same arbitrary accepted release execution. No plan,
    successful subcall result or trace is assumed at entry. -/
theorem accepted (safe : SafeDrop cleanup) (valid : Valid q base)
    (ok : Accept run₀ cleanup gas (some 0) (enter method base q.layout.args) s) :
    ∃ es, TreePlan q es ∧
      Walk run₀ cleanup (some 0) (enter method base q.layout.args) s es := by
  obtain ⟨_,_,_,c,tail,link⟩ := first_layer valid ok
  obtain ⟨es,plan,w⟩ := layers safe c tail
  rw [List.drop_zero] at plan
  exact ⟨es,⟨c.checks,plan⟩,link w⟩
/-- Direct interface for callers with the raw evaluator result.
    The same events are well formed, ordered, and distinct even
    after the release casts to u8 and u32. -/
theorem execution (safe : SafeDrop cleanup) (valid : Valid q base)
    (ran : run run₀ cleanup method gas (some 0) (enter method base q.layout.args) s =
      some (post,t))
    (yes : post (.localSlot 0) = .bits 1) :
    ∃ es, TreePlan q es ∧ Walk run₀ cleanup (some 0) (enter method base q.layout.args) s es ∧
      (∀ ev ∈ es, Fits ev) ∧ es.Pairwise Earlier ∧
      (es.map fun ev => (ev.level % 256,ev.index % 2^32)).Nodup := by
  obtain ⟨es,plan,w⟩ := accepted (codec := codec) (eval := eval) (p := p) (orders := orders)
    (read := read) (env := env) (fuel := fuel) (depth := depth) (gas := gas)
    safe valid (s := s) ⟨post,t,ran,yes⟩
  obtain ⟨fits,sorted⟩ := faithful plan
  exact ⟨es,plan,w,fits,sorted,unique plan⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathExecution
