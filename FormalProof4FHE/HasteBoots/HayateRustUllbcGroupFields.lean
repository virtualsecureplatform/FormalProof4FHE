module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGroupLayout

@[expose] public section
/-!
# Read table fields through the caller heap while preserving worker parameters
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupFields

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
/-- Record writes to local slots in execution order. This is only a
    description of the heap. Each block proof relates it to step. -/
def edit (mem : Heap) (changes : List (Nat × Datum)) :=
  changes.foldl (fun m p => replace m (.localSlot p.1) p.2) mem

theorem edited (outside : Mirror base mem) (changes : List (Nat × Datum)) :
    Mirror base (edit mem changes) := by
  induction changes generalizing mem with
  | nil => exact outside
  | cons p changes ih => exact ih (Layout.updated outside p.1 p.2)

def inputs (l : Layout) (k : Nat) : List (Nat × Datum) :=
  [(1,.pointer l.shift.table none),(2,.pointer l.shift.queries (some l.nq)),
    (3,.bits l.depth),(4,.bits l.width),(5,.bits k)]

structure Context (base : Heap) (l : Layout) (k : Nat) (mem : Heap) : Prop where
  loaded : l.Loaded base
  image : Mirror base mem
  table : mem (.localSlot 1) = .pointer l.shift.table none
  queries : mem (.localSlot 2) = .pointer l.shift.queries (some l.nq)
  depth : mem (.localSlot 3) = .bits l.depth
  width : mem (.localSlot 4) = .bits l.width
  index : mem (.localSlot 5) = .bits k

theorem initial (loaded : l.Loaded base) :
    Context base l k (enter worker base (l.args k)) :=
  ⟨loaded,mirror _ _ _,rfl,rfl,rfl,rfl,rfl⟩

theorem Context.install (ctx : Context base l k mem) : edit mem (inputs l k) = mem := by
  simp only [edit,inputs,List.foldl_cons,List.foldl_nil]
  rw [overwrite ctx.table,overwrite ctx.queries,overwrite ctx.depth,
    overwrite ctx.width,overwrite ctx.index]

theorem Context.put (ctx : Context base l k mem) (m : Heap)
    (im : Mirror base m)
    (h₁ : m (.localSlot 1) = .pointer l.shift.table none)
    (h₂ : m (.localSlot 2) = .pointer l.shift.queries (some l.nq))
    (h₃ : m (.localSlot 3) = .bits l.depth)
    (h₄ : m (.localSlot 4) = .bits l.width)
    (h₅ : m (.localSlot 5) = .bits k) : Context base l k m :=
  ⟨ctx.loaded,im,h₁,h₂,h₃,h₄,h₅⟩

def copyField (dst dest f field : Nat) (mode : Bool) :=
  Step.assign (.slot dst dest) (.use (.copy
    (.field (.deref (.slot 1 73996) 65129) (.adt 1108 none) f field)) mode)

theorem copy (outside : Mirror base mem) (loaded : l.Loaded base)
    (ptr : mem (.localSlot 1) = .pointer l.shift.table none)
    (get : ((l.shift.header.fields (.adt 1108 none)).bind fun fields =>
      fields[f]?.bind Datum.present) = some v)
    (cast : HayateRustUllbcRvalue.ascribe dest (.use (.copy
      (.field (.deref (.slot 1 73996) 65129) (.adt 1108 none) f field)) mode) v = some v) :
    step mem (copyField dst dest f field mode) = some (replace mem (.localSlot dst) v) := by
  let p := Place.field (.deref (.slot 1 73996) 65129) (.adt 1108 none) f field
  have take₀ : take mem (.copy p) = some (v,mem) := by
    have read₀ : HayateRustUllbcHeap.read mem p = some v := by
      have hdr : l.shift.table.load mem = some l.shift.header := l.relocated outside loaded
      simp only [HayateRustUllbcHeap.read,p,HayateRustUllbcHeap.address,Address.load,
        ptr,Datum.present,Datum.target,Option.bind_eq_bind,Option.bind_some]
      change (Address.field l.shift.table (.adt 1108 none) f).load mem = some v
      rw [Address.load,hdr]
      exact get
    change (HayateRustUllbcHeap.read mem p).bind (fun x => some (x,mem)) = _
    rw [read₀]
    rfl
  rw [copyField,step,assign,evaluate,take₀]
  simp only [Option.bind_eq_bind,Option.bind_some,HayateRustUllbc.Place.ty,cast]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupFields
