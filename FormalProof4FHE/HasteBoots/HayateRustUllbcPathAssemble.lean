module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathAdjacent

@[expose] public section
/-!
# Derive the next pairing event from any nonempty row suffix
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathAssemble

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
theorem even_row (c : Selected base q layer pos xs k ys x g mem)
    (even : x%2 = 0) (ok : Accept run₀ cleanup gas (some 76) mem s) :
    Assembled run₀ cleanup gas base q layer pos xs k ys 76 mem s := by
  obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
  obtain ⟨go,c,i,last⟩ := measure_next c ran
  obtain ⟨tail,l₇₆⟩ := follow ran tail go trivial (by decide)
  obtain ⟨_,r,h₂,ran,tail⟩ := proceed tail
  obtain ⟨go,c⟩ := test_next c i last ran
  by_cases lt : k+1 < xs.length
  · rw [ite_eq_left lt] at go
    obtain ⟨tail,link⟩ := follow ran tail go trivial (by decide)
    exact ((compare_next c even lt tail).before h₂ link).before h₁ l₇₆
  rw [ite_eq_right lt] at go
  obtain ⟨tail,link⟩ := follow ran tail go trivial (by decide)
  have apart : Separate x (xs.drop (k+1)) := by
    intro _ y b rest same
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt lt)] at same
    contradiction
  exact ((skip89 c apart tail).before h₂ link).before h₁ l₇₆

theorem choose (c : Selected base q layer pos xs k ys x g mem)
    (index : mem (.localSlot 85) = .bits x)
    (ok : Accept run₀ cleanup gas (some 73) mem s) :
    Assembled run₀ cleanup gas base q layer pos xs k ys 73 mem s := by
  obtain ⟨_,r,lt,ran,tail⟩ := proceed ok
  obtain ⟨go,c⟩ := test_even c index ran
  by_cases even : x%2 = 0
  · rw [ite_eq_left even] at go
    obtain ⟨tail,link⟩ := follow ran tail go trivial (by decide)
    exact (even_row c even tail).before lt link
  rw [ite_eq_right even] at go
  obtain ⟨tail,link⟩ := follow ran tail go trivial (by decide)
  exact (skip77 c (fun e => (even e).elim) tail).before lt link
/-- A nonempty unprocessed suffix forces a node invocation.
    The actual argument order determines the next pairing event. -/
theorem prepare_row (c : Busy base q layer pos xs k ys mem) (lt : k < xs.length)
    (ok : Accept run₀ cleanup gas (some 64) mem s) :
    Assembled run₀ cleanup gas base q layer pos xs k ys 64 mem s := by
  obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
  obtain ⟨go,c,ptr₀⟩ := pick c lt ran
  obtain ⟨tail,l₆₄⟩ := follow ran tail go trivial (by decide)
  obtain ⟨_,r,h₂,ran,tail⟩ := proceed tail
  obtain ⟨x,g,hit⟩ : ∃ x g, xs[k]? = some (x,g) := ⟨_,_,List.getElem?_eq_getElem lt⟩
  obtain ⟨go,c,i,fact⟩ := select_row c ptr₀ hit ran
  obtain ⟨tail,l₆₉⟩ := follow ran tail go fact (by decide)
  exact ((choose c i tail).before h₂ l₆₉).before h₁ l₆₄
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathAssemble
