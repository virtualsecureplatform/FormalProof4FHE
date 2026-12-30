module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafLayout

@[expose] public section
/-!
# Construct check_table_counts operands from the seven Rust arguments
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafStart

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
def head (mem : Heap) (l : Layout) :=
  (((raw 0).body.take 15).foldlM step (edit mem l.params)).getD mem

def cols (mem : Heap) (l : Layout) :=
  edit (head mem l) [(10,.pointer l.shift.columns (some l.nc)),(11,.vacant),
    (11,.bits l.mode),(12,.vacant)]

def indices (mem : Heap) (l : Layout) :=
  edit (cols mem l) [(12,.pointer l.shift.members (some l.nm)),(13,.vacant),(14,.vacant)]

def query (mem : Heap) (l : Layout) :=
  replace (indices mem l) (.localSlot 14) (.pointer l.shift.queries (some l.ids.length))

theorem preparing (ctx : Context base l mem) :
    (raw 0).body.foldlM step mem = some (query mem l) := by
  let m₁ := head mem l
  let m₂ := cols mem l
  let m₃ := indices mem l
  have a1 := reborrow (mem := m₁) (dst := 10) (dest := 30714) (ty := 23696)
    (inner := 12115) (word := 827) (src := 2)
    (show m₁ (.localSlot 2) = .pointer l.shift.columns (some l.nc) from rfl)
  have a2 := reborrow (mem := m₂) (dst := 12) (dest := 54849) (ty := 56190)
    (inner := 30708) (word := 827) (src := 7)
    (show m₂ (.localSlot 7) = .pointer l.shift.members (some l.nm) from rfl)
  have a3 := reborrow (mem := m₃) (dst := 14) (dest := 60089) (ty := 43439)
    (inner := 30708) (word := 827) (src := 5)
    (show m₃ (.localSlot 5) = .pointer l.shift.queries (some l.ids.length) from rfl)
  have seg₀ : ((raw 0).body.take 15).foldlM step mem = some m₁ := by
    conv => lhs; rw [← ctx.ready]
    rfl
  have seg₁ : (((raw 0).body.drop 15).take 4).foldlM step m₁ = some m₂ := by
    change (step m₁ (.assign (.slot 10 30714) (.ref .shared (.deref (.slot 2 23696) 12115)
      (.copy (.metadata (.slot 2 23696) 827))))).bind _ = _
    rw [a1]
    rfl
  have seg₂ : (((raw 0).body.drop 19).take 3).foldlM step m₂ = some m₃ := by
    change (step m₂ (.assign (.slot 12 54849) (.ref .shared (.deref (.slot 7 56190) 30708)
      (.copy (.metadata (.slot 7 56190) 827))))).bind _ = _
    rw [a2]
    rfl
  have seg₃ : ((raw 0).body.drop 22).foldlM step m₃ = some (query mem l) := by
    change (step m₃ (.assign (.slot 14 60089) (.ref .shared (.deref (.slot 5 43439) 30708)
      (.copy (.metadata (.slot 5 43439) 827))))).bind _ = _
    rw [a3]
    rfl
  have plan : (raw 0).body = (raw 0).body.take 15 ++ (((raw 0).body.drop 15).take 4 ++
      (((raw 0).body.drop 19).take 3 ++ (raw 0).body.drop 22)) := rfl
  rw [plan]
  simp only [List.foldlM_append,seg₀,seg₁,seg₂,seg₃,Option.bind_eq_bind,Option.bind_some]
def ready (mem : Heap) (l : Layout) :=
  edit (query mem l) [(14,.vacant),(13,.bits l.ids.length)]

theorem prepared_count (ctx : Context base l mem)
    (ran : block h cleanup method (raw 0) mem s = some r) :
    r.pc = some 2 ∧ r.heap = ready mem l := by
  rw [block,preparing ctx] at ran
  cases ran
  exact ⟨rfl,rfl⟩

def countCall : Invocation :=
  ⟨.slot 9 8008,.direct 3338 "pcs::whir::check_table_counts",
    [.move (.slot 10 30714),.move (.slot 11 2098),.move (.slot 12 54849),.move (.slot 13 827)]⟩

def afterCount (mem : Heap) (l : Layout) :=
  edit (ready mem l) [(14,.vacant),(10,.vacant),(11,.vacant),(12,.vacant),(13,.vacant)]

theorem operands (mem : Heap) (l : Layout) :
    prepare (replace (ready mem l) (.localSlot 14) .vacant) countCall =
      some (⟨countCall,.direct 3338,l.countArgs⟩,afterCount mem l) := rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafStart
