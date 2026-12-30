module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathReject

@[expose] public section
/-!
# Exclude an early break by following the height test through cleanup
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathStopped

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
theorem height_check (c : Ready base q layer pos xs mem)
    (ran : block h cleanup method (raw 51) mem s = some r) :
    r.pc = some (if layer = q.layout.height then 53 else 54) ∧ Ready base q layer pos xs r.heap := by
  let m := ((raw 51).body.foldlM step (outer mem q layer pos xs)).getD mem
  have body : (raw 51).body.foldlM step mem = some m := by
    conv => lhs; rw [← c.values]
    rfl
  have bit : m (.localSlot 144) = .bits (decide (layer = q.layout.height)).toNat := by
    rw [← word_eq c.count c.short]
    rfl
  obtain ⟨go,heap,_⟩ := tested (d := 144) (x := 53) (y := 54) rfl body bit ran
  rw [heap]
  exact ⟨by simpa only [decide_eq_true_eq] using go,c.keep _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl⟩

theorem height_required (c : Ready base q layer pos xs mem)
    (ok : Accept run₀ cleanup gas (some 51) mem s) :
    layer = q.layout.height ∧ ∃ n after t, Ready base q layer pos xs after ∧
      Accept run₀ cleanup n (some 53) after t ∧ Leads run₀ cleanup 51 mem s 53 after t := by
  obtain ⟨n,r,_,ran,tail⟩ := proceed ok
  obtain ⟨go,c⟩ := height_check c ran
  by_cases eq : layer = q.layout.height
  · rw [ite_eq_left eq] at go
    obtain ⟨tail,l₅₁⟩ := follow ran tail go trivial (by decide)
    exact ⟨eq,n,r.heap,r.state,c,tail,fun w => l₅₁ w⟩
  rw [ite_eq_right eq] at go
  rw [go] at tail
  exact (reject54 c.rows tail).elim
theorem failed_layer (c : Busy base q layer pos xs k ys mem)
    (ok : Accept run₀ cleanup gas (some 78) mem s) : False := by
  obtain ⟨_,r,_,ran,tail⟩ := proceed ok
  let m := ((raw 78).body.foldlM step mem).getD mem
  have body : (raw 78).body.foldlM step mem = some m := rfl
  obtain ⟨go,same,vis⟩ := drop_rows (d := 67) (k := 84) (u := 41) ran rfl body (xs := ys) c.next
  rw [go] at tail
  have frame : Ready base q layer pos xs r.heap :=
    ⟨c.valid,c.checks,vis base (c.vis.change (by intro a; cases a <;> rfl)),
      (same 1).trans c.root,(same 2).trans c.height,(same 5).trans c.proof,
      (same 42).trans c.rows,(same 59).trans c.aux,(same 60).trans c.counter,
      c.size,c.small,c.fit,c.le⟩
  have lt := c.active
  obtain ⟨_,r,_,ran,tail⟩ := proceed tail
  have props : r.pc = some 51 ∧ Ready base q layer pos xs r.heap := by
    cases ran
    exact ⟨rfl,frame.keep _ (by intro a; cases a <;> rfl) frame.root frame.height frame.proof frame.rows frame.aux frame.counter⟩
  rw [props.1] at tail
  exact Nat.ne_of_lt lt (height_required props.2 tail).1
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathStopped
