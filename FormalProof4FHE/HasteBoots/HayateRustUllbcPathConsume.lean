module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathAvailable

@[expose] public section
/-!
# Read one proof digest and increment both cursors without wraparound
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathConsume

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
def aux_ref (q : Tree) (pos : Nat) := Datum.pointer (.element (siblings q) pos) none

theorem pick_aux (c : Selected base q layer pos xs k ys x g mem)
    (lt : pos < q.aux.length) (ran : block run₀ cleanup method (raw 94) mem s = some r) :
    r.pc = some 97 ∧ Selected base q layer pos xs k ys x g r.heap ∧
      r.heap (.localSlot 112) = aux_ref q pos := by
  let m := selected mem q layer pos xs k ys x g
  rw [← c.values] at ran
  have mv : moves 94 m =
      some (request 94 [.pointer (siblings q) none,.bits pos],moved 94 m) := rfl
  have vis : Visible base (moved 94 m) := c.vis.change (by intro a; cases a <;> rfl)
  have hit : (q.aux.map digest)[pos]?.bind Datum.present = some (digest q.aux[pos]) := by
    rw [List.getElem?_map,List.getElem?_eq_getElem lt]
    rfl
  obtain ⟨go,heap⟩ := indexed (by decide +kernel) rfl ran mv (aux_load c.valid vis)
    (by rw [List.length_map]; exact c.valid.size) hit
  rw [heap]
  exact ⟨go,⟨c.preserve _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl,c.hit,rfl,rfl⟩,rfl⟩

def fromAux := Place.deref (.slot 112 74846) 1221

theorem read_aux (c : Ready base q layer pos xs mem)
    (ptr₀ : mem (.localSlot 112) = aux_ref q pos) (lt : pos < q.aux.length) :
    step mem (.assign (.slot 111 1221) (.use (.copy fromAux) true)) =
      some (replace mem (.localSlot 111) (digest q.aux[pos])) := by
  have addr : HayateRustUllbcHeap.address mem fromAux = some (.element (siblings q) pos) := by
    simp only [fromAux,HayateRustUllbcHeap.address,Address.load,ptr₀,aux_ref,
      Datum.present,Datum.target,Option.bind_eq_bind,Option.bind_some]
  have seen : HayateRustUllbcHeap.read mem fromAux = some (digest q.aux[pos]) := by
    rw [HayateRustUllbcHeap.read,addr,Option.bind_eq_bind,Option.bind_some,Address.load,
      aux_load c.valid c.vis]
    simp only [Option.bind_eq_bind,Option.bind_some,Datum.elements,List.getElem?_map,
      List.getElem?_eq_getElem lt,Option.map_some]
    rfl
  have got : take mem (.copy fromAux) = some (digest q.aux[pos],mem) := by
    change (HayateRustUllbcHeap.read mem fromAux).bind _ = _
    rw [seen]
    rfl
  rw [step,assign,evaluate,got]
  rfl
structure Pending (base : Heap) (q : Tree) (layer pos : Nat) (xs : Rows)
    (k : Nat) (ys : Rows) (x : Nat) (g b₀ : Output) (mem : Heap) : Prop
    extends Busy base q layer pos xs k ys mem where
  space : ys.length < k
  limit : x < 2^32
  key : mem (.localSlot 75) = .bits x
  node : mem (.localSlot 76) = digest g
  sibling : mem (.localSlot 111) = digest b₀

theorem consume (c : Selected base q layer pos xs k ys x g mem)
    (ptr₀ : mem (.localSlot 112) = aux_ref q pos) (lt : pos < q.aux.length)
    (ran : block h cleanup method (raw 97) mem s = some r) :
    r.pc = some 99 ∧ Pending base q layer (pos+1) xs (k+1) ys x g q.aux[pos] r.heap ∧
      r.heap (.localSlot 117) = .bits x := by
  let m := selected mem q layer pos xs k ys x g
  let fst := replace m (.localSlot 111) (digest q.aux[pos])
  let post := (((raw 97).body.drop 1).foldlM step fst).getD mem
  have body : (raw 97).body.foldlM step mem = some post := by
    let op := Step.assign (.slot 111 1221) (.use (.copy fromAux) true)
    change (op :: (raw 97).body.drop 1).foldlM step mem = _
    rw [List.foldlM_cons,show step mem op = _ from read_aux c.toReady ptr₀ lt]
    conv => lhs; rw [← c.values]
    rfl
  obtain ⟨go,heap⟩ := checked (j := 99) (u := 58) (d := 118)
    (reason := .remainder (.copy (.slot 136 827))) rfl body ran
  rw [heap]
  have cap := c.capacity
  exact ⟨go,⟨⟨⟨c.valid,c.checks,c.vis.change (by intro a; cases a <;> rfl),rfl,rfl,rfl,rfl,
    congrArg Datum.bits (nonwrapping (Nat.lt_of_le_of_lt lt c.valid.size)),rfl,
    c.size,c.small,lt,c.le⟩,c.active,rfl,rfl,congrArg Datum.bits (nonwrapping c.succ),
    c.lt,by omega⟩,by omega,c.limit,rfl,rfl,rfl⟩,rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathConsume
