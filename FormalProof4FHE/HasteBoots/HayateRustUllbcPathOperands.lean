module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathAssemble

@[expose] public section
/-!
# Identify division, casts, and references in the nested Rust node call
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathOperands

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
/-- Values just before the division, integer casts, and reborrows
    at the private call site. -/
structure Operands (base : Heap) (q : Tree) (layer pos : Nat) (xs : Rows)
    (k : Nat) (ys : Rows) (x : Nat) (first second : Output) (mem : Heap) : Prop
    extends Busy base q layer pos xs k ys mem where
  space : ys.length < k
  limit : x < 2^32
  key : mem (.localSlot 124) = .bits x
  left : mem (.localSlot 80) = digest first
  right : mem (.localSlot 81) = digest second

def operands (mem : Heap) (q : Tree) (layer pos : Nat) (xs : Rows)
    (k : Nat) (ys : Rows) (x : Nat) (first second : Output) :=
  edit (inner mem q layer pos xs k ys) [(124,.bits x),(80,digest first),(81,digest second)]

theorem Operands.values (c : Operands base q layer pos xs k ys x first second mem) :
    operands mem q layer pos xs k ys x first second = mem := by
  rw [operands,c.live]
  simp only [edit,List.foldl_cons,List.foldl_nil,overwrite c.key,overwrite c.left,overwrite c.right]

theorem operands_ready (c : Combined base q layer pos xs k ys x first second mem)
    (ran : block h cleanup method (raw 100) mem s = some r) :
    r.pc = some 103 ∧ Operands base q layer pos xs k ys x first second r.heap := by
  let m := edit (inner mem q layer pos xs k ys)
    [(75,.bits x),(82,.tuple [digest first,digest second])]
  have installed : m = mem := by
    unfold m
    rw [c.live]
    simp only [edit,List.foldl_cons,List.foldl_nil,overwrite c.key,overwrite c.children]
  let post := ((raw 100).body.foldlM step m).getD mem
  have body : (raw 100).body.foldlM step mem = some post := by
    conv => lhs; rw [← installed]
    rfl
  obtain ⟨go,heap⟩ := checked (j := 103) (u := 58) (d := 125)
    (reason := .division (.copy (.slot 143 827))) rfl body ran
  rw [heap]
  exact ⟨go,c.preserve _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl,c.space,c.limit,rfl,rfl,rfl⟩
theorem divide (limit : x < 2^32) :
    (BitVec.ofNat 64 x / BitVec.ofNat 64 2).toNat = x/2 := by
  rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show x < 2^64 by omega),Nat.mod_eq_of_lt (show 2 < 2^64 by decide)]

def arguments (layer x : Nat) (first second : Output) : Args :=
  ⟨Fin.ofNat 256 (layer+1),Fin.ofNat (2^32) (x/2),rootAt 80,rootAt 81,first,second⟩

def nodeRequest (a : Args) : Request := ⟨site method 103,.direct 2677,a.values⟩

theorem prepare_node (c : Operands base q layer pos xs k ys x first second mem) :
    moves 103 (operands mem q layer pos xs k ys x first second) =
      some (nodeRequest (arguments layer x first second),
        moved 103 (operands mem q layer pos xs k ys x first second)) := by
  have bound : layer + 1 < 256 := by have := c.active; have := c.checks.shallow; omega
  have fit : x / 2 < 2^64 := by have := c.limit; omega
  have cast : ((BitVec.ofNat 64 x / BitVec.ofNat 64 2).toNat % 2^64) % 2^32 =
      x/2 % 2^32 := by rw [divide c.limit,Nat.mod_eq_of_lt fit]
  unfold nodeRequest Args.values arguments
  simp only [Fin.val_ofNat,Nat.mod_eq_of_lt bound]
  rw [← cast]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathOperands
