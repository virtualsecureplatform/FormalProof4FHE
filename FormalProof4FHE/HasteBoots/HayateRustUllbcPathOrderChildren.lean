module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathConsume

@[expose] public section
/-!
# Select the exact left and right hash inputs for a missing sibling
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathOrderChildren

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
def pending (mem : Heap) (q : Tree) (layer pos : Nat) (xs : Rows)
    (k : Nat) (ys : Rows) (x : Nat) (g b₀ : Output) :=
  edit (inner mem q layer pos xs k ys) [(75,.bits x),(76,digest g),(111,digest b₀)]

theorem pending_values (c : Pending base q layer pos xs k ys x g b₀ mem) :
    pending mem q layer pos xs k ys x g b₀ = mem := by
  rw [pending,c.live]
  simp only [edit,List.foldl_cons,List.foldl_nil,overwrite c.key,overwrite c.node,
    overwrite c.sibling]

theorem test_order (c : Pending base q layer pos xs k ys x g b₀ mem)
    (index : mem (.localSlot 117) = .bits x)
    (ran : block h cleanup method (raw 99) mem s = some r) :
    r.pc = some (if x%2 = 0 then 101 else 102) ∧ Pending base q layer pos xs k ys x g b₀ r.heap := by
  let m := edit (pending mem q layer pos xs k ys x g b₀) [(117,.bits x)]
  have installed : m = mem := by
    unfold m
    rw [pending_values c]
    simp only [edit,List.foldl_cons,List.foldl_nil,overwrite index]
  let post := ((raw 99).body.foldlM step m).getD mem
  have body : (raw 99).body.foldlM step mem = some post := by
    conv => lhs; rw [← installed]
    rfl
  have bit : post (.localSlot 115) = .bits (decide (x%2 = 0)).toNat := by
    rw [← parity c.limit]
    rfl
  obtain ⟨go,heap,_⟩ := tested (d := 115) (x := 101) (y := 102) rfl body bit ran
  rw [heap]
  exact ⟨by simpa only [decide_eq_true_eq] using go,
    ⟨c.preserve _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl,c.space,c.limit,rfl,rfl,rfl⟩⟩
theorem order101 (c : Pending base q layer pos xs k ys x g b₀ mem)
    (ran : block h cleanup method (raw 101) mem s = some r) :
    r.pc = some 104 ∧ Combined base q layer pos xs k ys x g b₀ r.heap := by
  rw [← pending_values c] at ran
  cases ran
  exact ⟨rfl,c.preserve _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl,c.space,c.limit,rfl,rfl⟩

theorem order102 (c : Pending base q layer pos xs k ys x g b₀ mem)
    (ran : block h cleanup method (raw 102) mem s = some r) :
    r.pc = some 104 ∧ Combined base q layer pos xs k ys x b₀ g r.heap := by
  rw [← pending_values c] at ran
  cases ran
  exact ⟨rfl,c.preserve _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl,c.space,c.limit,rfl,rfl⟩

theorem ordered_children (c : Pending base q layer pos xs k ys x g b₀ mem)
    (index : mem (.localSlot 117) = .bits x)
    (ok : Accept h cleanup gas (some 99) mem s) :
    ∃ n after t, n < gas ∧ Combined base q layer pos xs k ys x
      (if x%2 = 0 then g else b₀) (if x%2 = 0 then b₀ else g) after ∧
      Accept h cleanup n (some 104) after t ∧ Leads h cleanup 99 mem s 104 after t := by
  obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
  obtain ⟨go,c⟩ := test_order c index ran
  by_cases even : x%2 = 0
  · rw [ite_eq_left even] at go
    rw [ite_eq_left even,ite_eq_left even]
    obtain ⟨tail,l₉₉⟩ := follow ran tail go trivial (by decide)
    obtain ⟨n,r,h₂,ran,tail⟩ := proceed tail
    obtain ⟨go,c⟩ := order101 c ran
    obtain ⟨tail,l₁₀₁⟩ := follow ran tail go trivial (by decide)
    exact ⟨n,r.heap,r.state,by omega,c,tail,fun w => l₉₉ (l₁₀₁ w)⟩
  rw [ite_eq_right even] at go
  rw [ite_eq_right even,ite_eq_right even]
  obtain ⟨tail,l₉₉⟩ := follow ran tail go trivial (by decide)
  obtain ⟨n,r,h₂,ran,tail⟩ := proceed tail
  obtain ⟨go,c⟩ := order102 c ran
  obtain ⟨tail,l₁₀₂⟩ := follow ran tail go trivial (by decide)
  exact ⟨n,r.heap,r.state,by omega,c,tail,fun w => l₉₉ (l₁₀₂ w)⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathOrderChildren
