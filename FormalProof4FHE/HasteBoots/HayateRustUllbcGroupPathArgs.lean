module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGroupPathBound

@[expose] public section
/-!
# Identify the root, queries, full borrowed digest slice and proof in the Merkle request
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupPathArgs

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Operand Place)
open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcSlotEffects (intact arguments moved body exit)
open HayateRustUllbcReadOnlyCalls (Quiet keeps)
open HayateRustUllbcGuards (separate avoids follow need)
open HayateRustUllbcSeparate (writing taking)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuardTail (SafeDrop dropped later)
open HayateRustUllbcHashState (Output digest Read service Bytes)
open HayateRustUllbcCall (Reply Request prepare prepared)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcDriver (Handler Receipt call invoke block run Next)
open HayateRustUllbcStack (Frame Imports Child handler children)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcTableServices (Eval helpers)
open HayateRustUllbcReplay (Good completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcStackReturn (at_site Returned)
open HayateRustUllbcGuardMoves (original transferred)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcDigestReturns (Produced library)
open HayateRustUllbcStore (replace root_eq write)
open HayateRustUllbcVectorSites (raw)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcGroupSlice (firstBlock flag flag_lt)
open HayateRustUllbcRelocate (value push address map_eq)
open HayateRustUllbcMirror (enter mirror Mirror)
open HayateRustUllbcLeafSlots (result vector each)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcExit (asserted)
open HayateRustUllbcRvalue (borrow)
open HayateRustUllbcCallbackChild (forwarded)
open HayateRustUllbcCallbackFrame (twice)
open HayateRustUllbcGroupLayout
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcGroupFirst (measured)
open HayateRustUllbcGroupSelect
open HayateRustUllbcGroupMembers (borrowed withMembers)
open HayateRustUllbcGroupMembers (asking)
open HayateRustUllbcGroupLeafArgs
open HayateRustUllbcExit (success)
open HayateRustUllbcLeafSlots (handlerFor)
open HayateRustUllbcGroupHashed
open HayateRustUllbcGroupUnwrap (continued)
open HayateRustUllbcGroupLayout.Layout (digests)
open HayateRustUllbcGroupDigests (sliced sliced_image collected)
open HayateRustUllbcGroupPathBound (validated image checked)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u fuel depth gas : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {a : Reply} {ev : Option Receipt} {xs : List Datum}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {child : Child S} {read : Read} {e : End} {v : Datum} {z : Output}
variable {eval : Eval} {req : Request} {cur : Heap}
variable {ds : List Output} {msg : Bytes}
variable {addr : Address} {cap len : Nat}
variable {base prior : Heap} {index : Nat}
variable {l : Layout} {changes : List (Nat × Datum)}
    {ty src dst dest arg f q field inner : Nat} {mode : Bool}
variable {members : List Datum} {ans : Reply} {final changed : Heap}
def pathCall : Invocation :=
  ⟨.slot 29 2098,.direct 2340 "pcs::utils::merkle_tree::impl::check_multi",
    [.move (.slot 30 3082),.move (.slot 31 827),.move (.slot 32 69449),
     .move (.slot 33 85872),.move (.slot 37 85875)]⟩

def pathRequest (l : Layout) (k : Nat) (ds : List Output) : Request :=
  ⟨pathCall,.direct 2340,l.shift.merkle k ds.length⟩

def chosen (mem : Heap) (l : Layout) (k : Nat) (ds : List Output) :=
  let path := Datum.pointer (l.shift.proof k) none
  edit (validated mem l k ds) [(53,.pointer l.shift.paths (some l.np)),(38,path),(37,path)]

def checking (mem : Heap) (l : Layout) (k : Nat) (ds : List Output) :=
  edit (chosen mem l k ds) [(30,.vacant),(31,.vacant),(32,.vacant),(33,.vacant),(37,.vacant)]

theorem choosing (loaded : l.Loaded base) (im : Mirror base mem) (k : Nat)
    (ds : List Output) :
    checkPath.body.foldlM step (validated mem l k ds) = some (chosen mem l k ds) := by
  let m := validated mem l k ds
  have load : step m (copyField 53 85884 4 112061 false) =
      some (replace m (.localSlot 53) (.pointer l.shift.paths (some l.np))) :=
    copy (image im l k ds) loaded rfl rfl rfl
  change (step m (copyField 53 85884 4 112061 false)).bind _ = _
  rw [load]
  rfl
theorem sent (mem : Heap) (l : Layout) (k : Nat) (ds : List Output) :
    prepare (chosen mem l k ds) pathCall =
      some (pathRequest l k ds,checking mem l k ds) := rfl

theorem outside (im : Mirror base mem) (l : Layout) (k : Nat) (ds : List Output) :
    Mirror base (checking mem l k ds) :=
  edited (edited (image im l k ds) _) _

theorem original_vector (mem : Heap) (l : Layout) (k : Nat) (ds : List Output) :
    (Address.slice digests ds.length).load (checking mem l k ds) =
      some (.array (ds.map digest)) := by
  have load : digests.load (checking mem l k ds) = some (vector ds) := rfl
  simp only [Address.load,load,vector,Datum.elements,Option.bind_eq_bind,Option.bind_some,
    List.length_map,Nat.le_refl,ite_true]
  rw [List.take_of_length_le (by simp only [List.length_map,Nat.le_refl])]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupPathArgs
