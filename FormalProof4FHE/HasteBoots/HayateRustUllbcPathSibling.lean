module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathParity

@[expose] public section
/-!
# Match the next row only when its full index is the sibling index
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathSibling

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
theorem pick_next (c : Selected base q layer pos xs k ys x g mem)
    (lt : k+1 < xs.length)
    (ran : block run₀ cleanup method (raw 88) mem s = some r) :
    r.pc = some 92 ∧ Selected base q layer pos xs k ys x g r.heap ∧
      r.heap (.localSlot 94) = refRow (k+1) := by
  let m := selected mem q layer pos xs k ys x g
  rw [← c.values] at ran
  have mv : moves 88 m = some (request 88 [ptr 42,.bits (k+1)],moved 88 m) := by
    rw [← nonwrapping c.succ]
    rfl
  obtain ⟨go,heap⟩ := indexed_row (by decide +kernel) rfl ran mv rfl c.size lt
  rw [heap]
  exact ⟨go,⟨c.preserve _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl,c.hit,rfl,rfl⟩,rfl⟩

theorem pick_sibling (c : Selected base q layer pos xs k ys x g mem)
    (lt : k+1 < xs.length)
    (ran : block run₀ cleanup method (raw 95) mem s = some r) :
    r.pc = some 98 ∧ Selected base q layer pos xs k ys x g r.heap ∧
      r.heap (.localSlot 101) = refRow (k+1) := by
  let m := selected mem q layer pos xs k ys x g
  rw [← c.values] at ran
  have mv : moves 95 m = some (request 95 [ptr 42,.bits (k+1)],moved 95 m) := by
    rw [← nonwrapping c.succ]
    rfl
  obtain ⟨go,heap⟩ := indexed_row (by decide +kernel) rfl ran mv rfl c.size lt
  rw [heap]
  exact ⟨go,⟨c.preserve _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl,c.hit,rfl,rfl⟩,rfl⟩
theorem test_sibling (c : Selected base q layer pos xs k ys x g mem)
    (ptr₀ : mem (.localSlot 94) = refRow (k+1)) (hit : xs[k+1]? = some (y,b₀))
    (ran : block h cleanup method (raw 92) mem s = some r) :
    r.pc = some (if y = x+1 then 95 else 96) ∧ Selected base q layer pos xs k ys x g r.heap ∧
      Copied 92 0 93 mem := by
  let m := edit (selected mem q layer pos xs k ys x g) [(94,refRow (k+1))]
  have installed : m = mem := by
    unfold m
    rw [c.values]
    simp only [edit,List.foldl_cons,List.foldl_nil,overwrite ptr₀]
  let prior := edit m [(96,.vacant),(95,.vacant)]
  let fst := replace prior (.localSlot 93) (.bits y)
  let post := (((raw 92).body.drop 3).foldlM step fst).getD mem
  have left : step prior (copy_part 94 74841 0 827 93) = some fst :=
    part rfl hit rfl _ _ _ _ (.inl rfl) rfl
  have body : (raw 92).body.foldlM step mem = some post := by
    conv => lhs; rw [← installed]
    change (copy_part 94 74841 0 827 93 :: (raw 92).body.drop 3).foldlM step prior = _
    rw [List.foldlM_cons,left]
    rfl
  have right : y < 2^32 := c.small (y,b₀) (List.mem_of_getElem? hit)
  have add : x+1 < 2^64 := by have := c.limit; omega
  have bit : post (.localSlot 92) = .bits (decide (y = x+1)).toNat := by
    rw [← word_eq (show y < 2^64 by omega) add,← nonwrapping add]
    rfl
  obtain ⟨go,heap,_⟩ := tested (d := 92) (x := 95) (y := 96) rfl body bit ran
  rw [heap]
  refine ⟨by simpa only [decide_eq_true_eq] using go,
    ⟨c.preserve _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl,c.hit,rfl,rfl⟩,?_⟩
  intro svc out run
  rw [← installed] at run
  change [copy_part 94 74841 0 827 93].foldlM step prior = some out at run
  rw [List.foldlM_cons,left] at run
  cases run
  exact ⟨y,rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathSibling
