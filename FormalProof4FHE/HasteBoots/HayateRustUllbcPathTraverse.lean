module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathParent

@[expose] public section
/-!
# Recover an entire Merkle layer and its ordered parent log by induction
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathTraverse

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
theorem traverse (safe : SafeDrop cleanup) (c : Busy base q layer pos xs k ys mem)
    (ok : Accept run₀ cleanup gas (some 55) mem s) :
    ∃ pos' here n after t, n < gas ∧
      Pairs (layer+1) (xs.drop k) (q.aux.drop pos) here (q.aux.drop pos') ∧
      Busy base q layer pos' xs xs.length (ys ++ parents here) after ∧
      Accept run₀ cleanup n (some 79) after t ∧
      ∀ {es}, Walk run₀ cleanup (some 79) after t es →
        Walk run₀ cleanup (some 55) mem s (here ++ es) := by
  induction gas using Nat.strongRecOn generalizing pos k ys mem s with
  | ind gas ih =>
    obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
    obtain ⟨go,c,i,last⟩ := measure c ran
    obtain ⟨tail,l₅₅⟩ := follow ran tail go trivial (by decide)
    obtain ⟨_,r,h₂,ran,tail⟩ := proceed tail
    obtain ⟨go,c⟩ := test_row c i last ran
    by_cases lt : k < xs.length
    · rw [ite_eq_left lt] at go
      obtain ⟨tail,l₅₉⟩ := follow ran tail go trivial (by decide)
      obtain ⟨k',pos',x,a,b,_,_,_,h₃,ext,c,tail,l₆₄⟩ := prepare_row c lt tail
      obtain ⟨g,n,_,_,h₄,c,tail,l₁₀₀⟩ := hash_pair safe c tail
      obtain ⟨p',more,n',after,t,h₅,rest,out,tail,back⟩ := ih n (by omega) c tail
      refine ⟨p',pair (layer+1) x a b g :: more,n',after,t,by omega,ext g rest,?_,tail,?_⟩
      · rw [List.append_assoc] at out
        exact out
      intro es walk
      exact l₅₅ (l₅₉ (l₆₄ (l₁₀₀ (back walk))))
    rw [ite_eq_right lt] at go
    obtain ⟨tail,l₅₉⟩ := follow ran tail go trivial (by decide)
    obtain ⟨eq,n,after,t,h₃,c,tail,l₆₅⟩ := finished c tail
    subst k
    refine ⟨pos,[],n,after,t,by omega,?_,?_,tail,fun walk => l₅₅ (l₅₉ (l₆₅ walk))⟩
    · rw [List.drop_length]
      exact .done
    simpa only [parents,List.map_nil,List.append_nil] using c
/-- One whole layer processes a prefix of the
    remaining proof and produces precisely the recorded parent rows. -/
theorem layer_step (safe : SafeDrop cleanup) (c : Ready base q layer pos xs mem)
    (lt : layer < q.layout.height) (ok : Accept run₀ cleanup gas (some 47) mem s) :
    ∃ pos' here n after t, n < gas ∧
      Pairs (layer+1) xs (q.aux.drop pos) here (q.aux.drop pos') ∧
      Ready base q (layer+1) pos' (parents here) after ∧
      Accept run₀ cleanup n (some 43) after t ∧
      ∀ {es}, Walk run₀ cleanup (some 43) after t es →
        Walk run₀ cleanup (some 47) mem s (here ++ es) := by
  obtain ⟨_,_,_,h₁,busy,tail,l₄₇⟩ := begin_layer c lt ok
  obtain ⟨pos',here,_,_,_,h₂,pairs,out,tail,l₅₅⟩ := traverse safe busy tail
  rw [List.drop_zero] at pairs
  rw [List.nil_append] at out
  obtain ⟨n,after,t,h₃,out,tail,l₇₉⟩ := advance out (parents_small pairs c.small) tail
  exact ⟨pos',here,n,after,t,by omega,pairs,out,tail,fun w => l₄₇ (l₅₅ (l₇₉ w))⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathTraverse
