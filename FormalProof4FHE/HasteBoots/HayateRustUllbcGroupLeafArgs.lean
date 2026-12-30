module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGroupMembers

@[expose] public section
/-!
# Recover all seven table_hashes arguments after Rust moves
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupLeafArgs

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
open HayateRustUllbcDriver (Receipt)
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
def hashCall : Invocation :=
  ⟨.slot 15 19293,.direct 3240 "pcs::whir::table_hashes",
    [.move (.slot 16 55708),.move (.slot 17 42451),.move (.slot 18 49976),
     .move (.slot 19 2098),.move (.slot 20 49977),.move (.slot 21 827),.move (.slot 22 44725)]⟩

def borrowing (mem : Heap) (l : Layout) (k n : Nat) :=
  replace (replace (withMembers mem l k n) (.localSlot 22)
    (.pointer (l.shift.members k) (some n))) (.localSlot 24) .vacant

def request (l : Layout) (k n : Nat) : Request :=
  ⟨hashCall,.direct 3240,l.shift.leaves k n⟩

def transferredArgs (mem : Heap) (l : Layout) (k n : Nat) :=
  edit (borrowing mem l k n)
    [(16,.vacant),(17,.vacant),(18,.vacant),(19,.vacant),(20,.vacant),(21,.vacant),(22,.vacant)]

theorem reborrowed (mem : Heap) (l : Layout) (k n : Nat) :
    hashes.body.foldlM step (withMembers mem l k n) = some (borrowing mem l k n) := by
  let m := withMembers mem l k n
  have eq := reborrow (dst := 22) (dest := 44725) (ty := 44726) (inner := 30708) (word := 827)
    (show m (.localSlot 23) = .pointer (l.shift.members k) (some n) from rfl)
  change (step m (.assign (.slot 22 44725) (.ref .shared (.deref (.slot 23 44726) 30708)
    (.copy (.metadata (.slot 23 44726) 827))))).bind _ = _
  rw [eq]
  rfl
theorem values (mem : Heap) (l : Layout) (k n : Nat) :
    prepare (borrowing mem l k n) hashCall =
      some (request l k n,transferredArgs mem l k n) := by
  rfl

theorem held_image (image : Mirror base mem) (l : Layout) (k n : Nat) :
    Mirror base (transferredArgs mem l k n) := by
  unfold transferredArgs borrowing withMembers asking
  exact edited (Layout.updated (Layout.updated (Layout.updated (Layout.updated
    (assembled_image image l k) _ _) _ _) _ _) _ _) _

structure Selected (base : Heap) (l : Layout) (k : Nat) (members : List Datum) (mem : Heap) :
    Prop where
  loaded : l.Loaded base
  get : (l.members k).load base = some (.vector members)
  len : members.length < 2^64
  slots : ∃ old, Mirror base old ∧ mem = withMembers old l k members.length

theorem selection (ctx : Context base l k mem) (ix : mem (.localSlot 9) = .bits k)
    (ran : block (handler (libraryFor (helpers eval p) orders env) cleanup fuel depth)
      cleanup worker select mem s = some r) :
    r.pc = some 4 ∧ ∃ members, Selected base l k members r.heap := by
  obtain ⟨pc,xs,get,len,eq⟩ := borrowed ctx ix ran
  exact ⟨pc,xs,ctx.loaded,get,len,mem,ctx.image,eq⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupLeafArgs
