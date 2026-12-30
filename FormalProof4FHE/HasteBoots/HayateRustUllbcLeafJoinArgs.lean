module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafPosition

@[expose] public section
/-!
# Derive all seven arguments of join_table_blocks, including the moved scratch buffer
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafJoinArgs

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
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcGroupSlice (firstBlock flag flag_lt)
open HayateRustUllbcRelocate (value push address map_eq)
open HayateRustUllbcMirror (enter mirror Mirror)
open HayateRustUllbcLeafSlots (result vector each Run handlerFor method top ticket)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcExit (asserted)
open HayateRustUllbcCallbackChild (forwarded)
open HayateRustUllbcCallbackFrame (twice)
open HayateRustUllbcGroupFields (edit edited)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcExit (success)
open HayateRustUllbcGuardRun (continuation)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (scheduled)
open HayateRustUllbcLocalLibrary (restrict)
open HayateRustUllbcLeafLayout
open HayateRustUllbcLeafStart
open HayateRustUllbcLeafCounts
open HayateRustUllbcLeafBuffers
open HayateRustUllbcLeafPosition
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
variable {ans : Reply} {row scratch : List Datum} {x : Nat}
variable {l : Layout}
def beforeCols (mem : Heap) (l : Layout) (k : Nat) (ds : List Output) (scratch : List Datum) :=
  let start := replace (saved mem l k ds) (.localSlot 22) (.vector scratch)
  edit start [(26,.vacant),(25,.vacant),(28,.vacant),(29,.vacant),(30,.vacant),(31,.vacant)]

def beforeHeights (mem : Heap) (l : Layout) :=
  edit mem [(31,.pointer l.shift.columns (some l.nc)),(32,.vacant)]

def beforeMembers (mem : Heap) (l : Layout) :=
  edit mem [(32,.pointer l.shift.heights (some l.nh)),(33,.vacant),(33,.bits l.mode),(34,.vacant)]

def beforeJoin (mem : Heap) (l : Layout) (k : Nat) (ds : List Output) (scratch : List Datum) :=
  let m := beforeMembers (beforeHeights (beforeCols mem l k ds scratch) l) l
  edit m [(34,.pointer l.shift.members (some l.nm)),(35,.vacant),(35,.bits k),
    (36,.vacant),(36,.bits l.width),(37,.vacant),(58,.bits 0),(22,.vacant),(37,.vector scratch)]

theorem preparing_join (c : Cursor base l k ds mem)
    (tmp : mem (.localSlot 22) = .vector scratch) :
    (raw 25).body.foldlM step mem = some (beforeJoin mem l k ds scratch) := by
  let start := replace (saved mem l k ds) (.localSlot 22) (.vector scratch)
  let m₁ := beforeCols mem l k ds scratch
  let m₂ := beforeHeights m₁ l
  let m₃ := beforeMembers m₂ l
  have eq : start = mem := by unfold start; rw [c.saved_eq,overwrite tmp]
  have a1 := reborrow (mem := m₁) (dst := 31) (dest := 30717) (ty := 23696)
    (inner := 12115) (word := 827) (src := 2)
    (show m₁ (.localSlot 2) = .pointer l.shift.columns (some l.nc) from rfl)
  have a2 := reborrow (mem := m₂) (dst := 32) (dest := 49977) (ty := 43438)
    (inner := 30708) (word := 827) (src := 3)
    (show m₂ (.localSlot 3) = .pointer l.shift.heights (some l.nh) from rfl)
  have a3 := reborrow (mem := m₃) (dst := 34) (dest := 44725) (ty := 56190)
    (inner := 30708) (word := 827) (src := 7)
    (show m₃ (.localSlot 7) = .pointer l.shift.members (some l.nm) from rfl)
  have seg₀ : ((raw 25).body.take 6).foldlM step mem = some m₁ := by
    conv => lhs; rw [← eq]
    rfl
  have seg₁ : (((raw 25).body.drop 6).take 2).foldlM step m₁ = some m₂ := by
    change (step m₁ (.assign (.slot 31 30717) (.ref .shared (.deref (.slot 2 23696) 12115)
      (.copy (.metadata (.slot 2 23696) 827))))).bind _ = _
    rw [a1]
    rfl
  have seg₂ : (((raw 25).body.drop 8).take 4).foldlM step m₂ = some m₃ := by
    change (step m₂ (.assign (.slot 32 49977) (.ref .shared (.deref (.slot 3 43438) 30708)
      (.copy (.metadata (.slot 3 43438) 827))))).bind _ = _
    rw [a2]
    rfl
  have seg₃ : ((raw 25).body.drop 12).foldlM step m₃ =
      some (beforeJoin mem l k ds scratch) := by
    change (step m₃ (.assign (.slot 34 44725) (.ref .shared (.deref (.slot 7 56190) 30708)
      (.copy (.metadata (.slot 7 56190) 827))))).bind _ = _
    rw [a3]
    rfl
  have plan : (raw 25).body = (raw 25).body.take 6 ++ (((raw 25).body.drop 6).take 2 ++
      (((raw 25).body.drop 8).take 4 ++ (raw 25).body.drop 12)) := rfl
  rw [plan]
  simp only [List.foldlM_append,seg₀,seg₁,seg₂,seg₃,Option.bind_eq_bind,Option.bind_some]
def joinCall : Invocation :=
  ⟨.slot 30 69660,.direct 3339 "pcs::whir::join_table_blocks",
    [.move (.slot 31 30717),.move (.slot 32 49977),.move (.slot 33 2098),.move (.slot 34 44725),
      .move (.slot 35 827),.move (.slot 36 827),.move (.slot 37 2095)]⟩

def afterJoin (mem : Heap) (l : Layout) (k : Nat) (ds : List Output) (scratch : List Datum) :=
  edit (beforeJoin mem l k ds scratch) [(31,.vacant),(32,.vacant),(33,.vacant),
    (34,.vacant),(35,.vacant),(36,.vacant),(37,.vacant)]

theorem joined_args (mem : Heap) (l : Layout) (k : Nat) (ds : List Output) (scratch : List Datum) :
    prepare (beforeJoin mem l k ds scratch) joinCall =
      some (⟨joinCall,.direct 3339,l.joinArgs k scratch⟩,afterJoin mem l k ds scratch) := rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafJoinArgs
