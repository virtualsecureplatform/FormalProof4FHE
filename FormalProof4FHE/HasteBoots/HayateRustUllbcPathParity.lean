module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathSelected

@[expose] public section
/-!
# Resolve the parity and successor bounds tests in check_multi
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathParity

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
theorem parity (limit : x < 2^32) :
    (HayateRustWordEval.apply
      (BitVec.ofNat 64 (BitVec.ofNat 64 x % BitVec.ofNat 64 2).toNat)
      (BitVec.ofNat 64 0) .eq).toNat = (decide (x % 2 = 0)).toNat := by
  rw [BitVec.toNat_umod,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show x < 2^64 by omega),Nat.mod_eq_of_lt (show 2 < 2^64 by decide)]
  exact word_eq (by omega) (by decide)

theorem test_even (c : Selected base q layer pos xs k ys x g mem)
    (index : mem (.localSlot 85) = .bits x)
    (ran : block h cleanup method (raw 73) mem s = some r) :
    r.pc = some (if x%2 = 0 then 76 else 77) ∧ Selected base q layer pos xs k ys x g r.heap := by
  let m := edit (selected mem q layer pos xs k ys x g) [(85,.bits x)]
  have installed : m = mem := by
    unfold m
    rw [c.values]
    simp only [edit,List.foldl_cons,List.foldl_nil,overwrite index]
  let post := ((raw 73).body.foldlM step m).getD mem
  have body : (raw 73).body.foldlM step mem = some post := by
    conv => lhs; rw [← installed]
    rfl
  have bit : post (.localSlot 83) = .bits (decide (x%2 = 0)).toNat := by
    rw [← parity c.limit]
    rfl
  obtain ⟨go,heap,_⟩ := tested (d := 83) (x := 76) (y := 77) rfl body bit ran
  rw [heap]
  exact ⟨by simpa only [decide_eq_true_eq] using go,
    ⟨c.preserve _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl,c.hit,rfl,rfl⟩⟩
theorem measure_next (c : Selected base q layer pos xs k ys x g mem)
    (ran : block run₀ cleanup method (raw 76) mem s = some r) :
    r.pc = some 82 ∧ Selected base q layer pos xs k ys x g r.heap ∧
      r.heap (.localSlot 88) = .bits (k+1) ∧ r.heap (.localSlot 90) = .bits xs.length := by
  let m := selected mem q layer pos xs k ys x g
  rw [← c.values] at ran
  have mv : moves 76 m = some (request 76 [ptr 42],moved 76 m) := rfl
  obtain ⟨go,heap⟩ := rows_length (xs := xs) (by decide +kernel) rfl ran mv rfl
  rw [heap]
  exact ⟨go,⟨c.preserve _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl,c.hit,rfl,rfl⟩,
    congrArg Datum.bits (nonwrapping c.succ),rfl⟩

theorem test_next (c : Selected base q layer pos xs k ys x g mem)
    (index : mem (.localSlot 88) = .bits (k+1)) (size : mem (.localSlot 90) = .bits xs.length)
    (ran : block h cleanup method (raw 82) mem s = some r) :
    r.pc = some (if k+1 < xs.length then 88 else 89) ∧
      Selected base q layer pos xs k ys x g r.heap := by
  let m := edit (selected mem q layer pos xs k ys x g) [(88,.bits (k+1)),(90,.bits xs.length)]
  have installed : m = mem := by
    unfold m
    rw [c.values]
    simp only [edit,List.foldl_cons,List.foldl_nil,overwrite index,overwrite size]
  let post := ((raw 82).body.foldlM step m).getD mem
  have body : (raw 82).body.foldlM step mem = some post := by
    conv => lhs; rw [← installed]
    rfl
  have bit : post (.localSlot 87) = .bits (decide (k+1 < xs.length)).toNat := by
    rw [← word_lt c.succ c.size]
    rfl
  obtain ⟨go,heap,_⟩ := tested (d := 87) (x := 88) (y := 89) rfl body bit ran
  rw [heap]
  exact ⟨by simpa only [decide_eq_true_eq] using go,
    ⟨c.preserve _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl,c.hit,rfl,rfl⟩⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathParity
