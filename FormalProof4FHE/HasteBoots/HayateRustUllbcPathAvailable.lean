module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathAdvance

@[expose] public section
/-!
# Derive the auxiliary-vector bound for an unpaired row
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathAvailable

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
def siblings (q : Tree) := Address.field (address push q.layout.proof) (.adt 92 none) 0

theorem aux_load (valid : Valid q base) (vis : Visible base mem) :
    (siblings q).load mem = some (.vector (q.aux.map digest)) := by
  rw [siblings,Address.load,pointed vis valid.proof (path_owned _)]
  rfl

theorem aux_length (valid : Valid q base) (vis : Visible base after)
    (loc : j ∈ localCalls) (op : (info j).op = .length)
    (ran : block run₀ cleanup method (raw j) mem s = some r)
    (mv : moves j mem = some (request j [.pointer (siblings q) none],after)) :
    r.pc = some (info j).next ∧
      r.heap = replace after (.localSlot (info j).dst) (.bits q.aux.length) := by
  simpa only [List.length_map] using length loc op ran mv (aux_load valid vis)

theorem measure_aux (c : Selected base q layer pos xs k ys x g mem)
    (ran : block run₀ cleanup method (raw 83) mem s = some r) :
    r.pc = some 90 ∧ Selected base q layer pos xs k ys x g r.heap ∧
      r.heap (.localSlot 108) = .bits pos ∧ r.heap (.localSlot 109) = .bits q.aux.length := by
  let m := selected mem q layer pos xs k ys x g
  rw [← c.values] at ran
  have mv : moves 83 m = some (request 83 [.pointer (siblings q) none],moved 83 m) := rfl
  have vis : Visible base (moved 83 m) := c.vis.change (by intro a; cases a <;> rfl)
  obtain ⟨go,heap⟩ := aux_length c.valid vis (by decide +kernel) rfl ran mv
  rw [heap]
  exact ⟨go,⟨c.preserve _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl,c.hit,rfl,rfl⟩,rfl,rfl⟩
theorem test_aux (c : Selected base q layer pos xs k ys x g mem)
    (index : mem (.localSlot 108) = .bits (pos)) (size : mem (.localSlot 109) = .bits q.aux.length)
    (ran : block h cleanup method (raw 90) mem s = some r) :
    r.pc = some (if pos ≥ q.aux.length then 93 else 94) ∧
      Selected base q layer pos xs k ys x g r.heap := by
  let m := edit (selected mem q layer pos xs k ys x g) [(108,.bits (pos)),(109,.bits q.aux.length)]
  have installed : m = mem := by
    unfold m
    rw [c.values]
    simp only [edit,List.foldl_cons,List.foldl_nil,overwrite index,overwrite size]
  let post := ((raw 90).body.foldlM step m).getD mem
  have body : (raw 90).body.foldlM step mem = some post := by
    conv => lhs; rw [← installed]
    rfl
  have bit : post (.localSlot 107) = .bits (decide (pos ≥ q.aux.length)).toNat := by
    rw [← word_ge c.used c.valid.size]
    rfl
  obtain ⟨go,heap,_⟩ := tested (d := 107) (x := 93) (y := 94) rfl body bit ran
  rw [heap]
  exact ⟨by simpa only [decide_eq_true_eq] using go,
    ⟨c.preserve _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl,c.hit,rfl,rfl⟩⟩

theorem available (c : Selected base q layer pos xs k ys x g mem)
    (ok : Accept run₀ cleanup gas (some 83) mem s) :
    pos < q.aux.length ∧ ∃ n after t, n < gas ∧ Selected base q layer pos xs k ys x g after ∧
      Accept run₀ cleanup n (some 94) after t ∧ Leads run₀ cleanup 83 mem s 94 after t := by
  obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
  obtain ⟨go,c,i,end₀⟩ := measure_aux c ran
  obtain ⟨tail,l₈₃⟩ := follow ran tail go trivial (by decide)
  obtain ⟨n,r,h₂,ran,tail⟩ := proceed tail
  obtain ⟨go,c⟩ := test_aux c i end₀ ran
  by_cases ge : pos ≥ q.aux.length
  · rw [ite_eq_left ge] at go
    rw [go] at tail
    exact (exhausted c tail).elim
  rw [ite_eq_right ge] at go
  obtain ⟨tail,l₉₀⟩ := follow ran tail go trivial (by decide)
  exact ⟨by omega,n,r.heap,r.state,by omega,c,tail,fun w => l₈₃ (l₉₀ w)⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathAvailable
