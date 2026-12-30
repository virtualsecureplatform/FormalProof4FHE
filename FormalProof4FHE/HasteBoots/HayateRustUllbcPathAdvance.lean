module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathComplete

@[expose] public section
/-!
# Replace the consumed layer across the actual Rust drop and loop back
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathAdvance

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
theorem advance (c : Busy base q layer pos xs k ys mem)
    (small : Small ys) (ok : Accept run₀ cleanup gas (some 79) mem s) :
    ∃ n after t, n < gas ∧ Ready base q (layer+1) pos ys after ∧
      Accept run₀ cleanup n (some 43) after t ∧ Leads run₀ cleanup 79 mem s 43 after t := by
  obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
  let before := inner mem q layer pos xs k ys
  let m := ((raw 79).body.foldlM step before).getD mem
  have body : (raw 79).body.foldlM step mem = some m := by
    conv => lhs; rw [← c.live]
    rfl
  obtain ⟨go,same,vis⟩ := drop_rows (d := 42) (k := 85) (u := 86) ran rfl body (xs := xs) rfl
  have kept := vis base (c.vis.change (by intro a; cases a <;> rfl))
  have fact : Facts 79 mem r.heap := by
    intro d live
    rw [same]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at live
    rcases live with rfl|rfl|rfl
    · exact c.height.symm
    · exact c.aux.symm
    exact c.counter.symm
  obtain ⟨tail,l₇₉⟩ := follow ran tail go fact (by decide)
  let stage := edit r.heap [(60,.bits layer),(143,vector ys)]
  have counter : r.heap (.localSlot 60) = .bits layer := same 60
  have stored : r.heap (.localSlot 143) = vector ys := same 143
  have installed : stage = r.heap := by
    simp only [stage,edit,List.foldl_cons,List.foldl_nil,overwrite counter,overwrite stored]
  obtain ⟨n,r',h₂,ran',tail⟩ := proceed tail
  have props : r'.pc = some 43 ∧ Ready base q (layer+1) pos ys r'.heap := by
    rw [← installed] at ran'
    cases ran'
    exact ⟨rfl,c.valid,c.checks,kept.change (by intro a; cases a <;> rfl),
      same 1,same 2,same 5,rfl,same 59,
      congrArg Datum.bits (nonwrapping (Nat.lt_of_le_of_lt c.active c.short)),
      Nat.lt_of_le_of_lt c.capacity c.fits,small,c.fit,c.active⟩
  obtain ⟨tail,l₈₅⟩ := follow ran' tail props.1 trivial (by decide)
  exact ⟨n,r'.heap,r'.state,by omega,props.2,tail,fun w => l₇₉ (l₈₅ w)⟩
theorem finished (c : Busy base q layer pos xs k ys mem)
    (ok : Accept run₀ cleanup gas (some 65) mem s) :
    k = xs.length ∧ ∃ n after t, n < gas ∧ Busy base q layer pos xs k ys after ∧
      Accept run₀ cleanup n (some 79) after t ∧ Leads run₀ cleanup 65 mem s 79 after t := by
  obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
  have props : r.pc = some 70 ∧ Busy base q layer pos xs k ys r.heap := by
    cases ran
    exact ⟨rfl,c.preserve _ (by intro a; cases a <;> rfl) c.root c.height c.proof c.rows c.aux c.counter
      c.level c.next c.index⟩
  obtain ⟨tail,l₆₅⟩ := follow ran tail props.1 trivial (by decide)
  obtain ⟨eq,n,after,t,h₂,c,tail,l₇₀⟩ := complete props.2 tail
  exact ⟨eq,n,after,t,by omega,c,tail,fun w => l₆₅ (l₇₀ w)⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathAdvance
