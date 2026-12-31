module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBindPaths
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathData
public import FormalProof4FHE.HasteBoots.HayateRustUllbcParameterSteps

@[expose] public section
/-!
# Model optional extension openings with independent dimensions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenFrame

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Address Root)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcDriver (Handler Receipt Next block invoke answer call run)
open HayateRustUllbcCall (Service Request Reply prepare)
open HayateRustUllbcExit (Dispose leave checked)
open HayateRustUllbcHashState (Bytes Output encode digest owner update Read)
open HayateRustUllbcHashCall (executed)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcLocalLibrary (Local library local_call replay)
open HayateRustUllbcTableServices (helpers)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcStack (handler Imports)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write replace store load_store root_eq)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcRelocate (value address push map_eq)
open HayateRustUllbcMirror (enter Mirror mirror)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcFixedServices (Codec Buffers standard owned range writeBytes lengthResult)
open NativeTranscript (utf8)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n t u l fuel gas depth : Nat}
    {mem after post out base cur changed : Heap} {r : Next S} {s s' : S}
    {bb : BasicBlock} {inv : Invocation} {req : Request} {ans : Reply}
    {h env : Handler S} {read : Read} {p : Local} {orders : Order S} {cleanup : Dispose}
    {lib : Imports S} {eval : HayateRustUllbcTableServices.Eval}
    {ev : Option Receipt} {vs xs : List Datum} {v y : Datum} {a b : Address}
    {msg data : Bytes} {pc : Option Nat}
variable {codec full : Codec} {buf : Buffers} {len : Option Nat} {z : Output}

open HayateRustUllbcFixedCalls (site raw)
open HayateRustUllbcFixedSteps (moves)
open HayateRustUllbcParameterServices (service libraryAt)
open HayateRustUllbcParameterCalls (request response sites decl)
open HayateRustUllbcParameterSteps (Ran replied assigned_result dst next)
open HayateRustUllbcFixedVisible (Visible visible Encoded)
open HayateRustUllbcFixedFrame (Start Ready Captured ptr view zeros rootAt)
open HayateRustUllbcHashState (update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
variable {n₀ d₀ : Nat} {bytes : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {expected dg : Output}

open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcPathData (Tree path path_owned owned_value)
open HayateRustUllbcExit (success)
open HayateRustUllbcVectors (items)
variable {row : List Datum} {ds : List Output}

abbrev method := extensionPath.id

/-- The option tag and the two array dimensions are independent. The
    success theorem recovers both equality checks from control flow. -/
structure Packet where
  ctx : Output
  round : Nat
  root : Output
  height : Nat
  width : Nat
  ids : List Nat
  sent : Bool
  rows : List (List Datum)
  aux : List Output
  context : Address
  commitment : Address
  indices : Address
  submission : Address
  errors : Datum

namespace Packet

def args (x : Packet) :=
  [Datum.pointer x.context none,.bits x.round,.pointer x.commitment none,.bits x.height,
    .bits x.width,.pointer x.indices (some x.ids.length),.pointer x.submission none,x.errors]

def content (x : Packet) := Datum.data 96 none [.vector (x.rows.map Datum.vector),path x.aux]
def option (x : Packet) := Datum.data 95 (some x.sent.toNat) (if x.sent then [x.content] else [])

def sourcePtr (x : Packet) := Address.field x.submission (.adt 95 (some 1)) 0
def opened (x : Packet) := address push x.sourcePtr
def blocks (x : Packet) := Address.field x.opened (.adt 96 none) 0
def proof (x : Packet) := Address.field x.opened (.adt 96 none) 1
def atRow (x : Packet) (n : Nat) := Address.element x.blocks n
def returned (x : Packet) := Datum.data 1115 (some 0) [.pointer x.opened none]

def leafArgs (x : Packet) (n i : Nat) (row : List Datum) :=
  [Datum.pointer (address push x.context) none,.bits x.round,.bits i,
    .pointer (x.atRow n) (some row.length)]

def tree (x : Packet) (ds : List Output) : Tree :=
  ⟨⟨address push x.commitment,x.height,address push x.indices,x.ids,
    .root (.localSlot 18),ds.length,x.proof⟩,x.root,ds,x.aux⟩

def words (x : Packet) := Address.slice (address push x.indices) x.ids.length

end Packet

def buffer (ds : List Output) := Datum.vector (ds.map digest)

structure Stored (x : Packet) (base : Heap) : Prop where
  ctx : x.context.load base = some (digest x.ctx)
  root : x.commitment.load base = some (digest x.root)
  ids : (Address.slice x.indices x.ids.length).load base = some (.array (x.ids.map Datum.bits))
  sent : x.submission.load base = some x.option
  localData : ∀ row ∈ x.rows, ∀ e ∈ row, Owned e
  round : x.round < 2^64
  height : x.height < 2^64
  width : x.width < 2^64
  length : x.ids.length < 2^64
  slots : ∀ i ∈ x.ids, i < 2^64
  count : x.rows.length < 2^64
  widths : ∀ row ∈ x.rows, row.length < 2^64
  proof : x.aux.length < 2^64

structure Initial (x : Packet) (base mem : Heap) : Prop where
  im : Mirror base mem
  ctx : mem (.localSlot 1) = .pointer (address push x.context) none
  round : mem (.localSlot 2) = .bits x.round
  root : mem (.localSlot 3) = .pointer (address push x.commitment) none
  height : mem (.localSlot 4) = .bits x.height
  width : mem (.localSlot 5) = .bits x.width
  ids : mem (.localSlot 6) = .pointer (address push x.indices) (some x.ids.length)
  sent : mem (.localSlot 7) = .pointer (address push x.submission) none

structure Frame (x : Packet) (base mem : Heap) : Prop extends Initial x base mem where
  some₀ : x.sent = true
  borrows : mem (.localSlot 10) = .pointer x.opened none

structure Cursor (x : Packet) (base mem : Heap) (n : Nat) (ds : List Output) : Prop
    extends Frame x base mem where
  index : mem (.localSlot 21) = .bits n
  leaves : mem (.localSlot 18) = buffer ds

theorem first (x : Packet) : Initial x base (enter method base x.args) :=
  ⟨mirror _ _ _,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenFrame
