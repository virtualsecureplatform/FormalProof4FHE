module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootSites
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStaticUse

@[expose] public section
/-!
# Source slices, layout and loop state for grouped leaf hashing
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkFrame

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
set_option maxHeartbeats 2000000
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
variable {n₀ d₀ : Nat} {bytes words : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {tree expected dg : Output}
open HayateRustUllbcExit (asserted readBits success)
open HayateRustUllbcBindFrame (equal equal_eq)
open HayateRustUllbcRootLoads (preserve less less_eq)
open HayateRustUllbcBulkServices
open HayateRustUllbcFixedServices (fixed)
open HayateRustUllbcStatic (image)
open TranscriptFrame (littleEndian)
variable {cb : Nat}

abbrev method := helper104.id
abbrev Scalar := Fin (2^64)

def gold (w : Scalar) := Datum.data 2 none [.bits w.val]

structure Row where
  start : Address
  vals : List Scalar

def Row.view (u : Row) := Datum.pointer u.start (some u.vals.length)
def Row.borrow (u : Row) := Datum.pointer (address push u.start) (some u.vals.length)

structure Group where
  ctx : Output
  idx : Nat
  context : Address
  blocks : Address
  rows : List Row

def Group.args (x : Group) :=
  [Datum.pointer x.context none,.bits x.idx,.pointer x.blocks (some x.rows.length)]

def Group.scalars (x : Group) := x.rows.flatMap Row.vals
def Group.total (x : Group) := x.scalars.length % 2^64
def Group.tagged (x : Group) := header (utf8 "WHG1") (List.ofFn x.ctx) x.idx x.total
def Group.addr (x : Group) := address push x.blocks
def Group.iter (x : Group) (n : Nat) := cursor x.addr x.rows.length n
def Group.element (x : Group) (n : Nat) := Address.element (.slice x.addr x.rows.length) n

def serializeWords (ws : List Scalar) := ws.flatMap fun w => littleEndian 8 w.val
def Group.buffer (x : Group) (k : Nat) :=
  x.tagged ++ serializeWords ((x.rows.take k).flatMap Row.vals)
def Group.vector (x : Group) (k : Nat) := Datum.vector (encode (x.buffer k))

structure Stored (x : Group) (cb : Nat) (base : Heap) : Prop where
  context : x.context.load base = some (digest x.ctx)
  blocks : (Address.slice x.blocks x.rows.length).load base =
    some (.array (x.rows.map Row.view))
  rows : ∀ u ∈ x.rows, (Address.slice u.start u.vals.length).load base =
    some (.array (u.vals.map gold))
  callback : base (.global 385) = image cb 385
  fits : x.rows.length < 2^64
  index : x.idx < 2^64
  sizes : ∀ u ∈ x.rows, u.vals.length < 2^64

structure Frame (x : Group) (base mem : Heap) : Prop where
  im : Mirror base mem
  ctx : mem (.localSlot 1) = .pointer (address push x.context) none
  idx : mem (.localSlot 2) = .bits x.idx
  blocks : mem (.localSlot 3) = .pointer x.addr (some x.rows.length)

structure Loop (x : Group) (cb : Nat) (base mem : Heap) (n : Nat) : Prop where
  im : Mirror base mem
  callback : mem (.localSlot 22) = .function cb
  buf : mem (.localSlot 24) = x.vector n
  iter : mem (.localSlot 43) = x.iter n
  le : n ≤ x.rows.length
  fits : (x.buffer n).length < 2^64

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkFrame
