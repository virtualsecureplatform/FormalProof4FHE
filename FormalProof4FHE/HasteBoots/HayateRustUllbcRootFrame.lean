module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBindPaths

@[expose] public section
/-!
# Represent the WHIR commitment scan and its four independently sized slices
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootFrame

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

abbrev method := commitRoots.id

def commitment (z : Output) := Datum.data 820 none [digest z]

/-- The five borrows retain their original addresses. Lengths are independent
    and are taken from the metadata of the supplied slices. -/
structure Batch where
  lift : Bool
  ctx : Output
  cs : List Output
  ts : List Output
  slots : List Nat
  counts : List Nat
  context : Address
  commitments : Address
  trees : Address
  indices : Address
  sizes : Address
  mismatch : Datum

def Batch.args (x : Batch) :=
  [Datum.bits x.lift.toNat,.pointer x.context none,
   .pointer x.commitments (some x.cs.length),.pointer x.trees (some x.ts.length),
   .pointer x.indices (some x.slots.length),.pointer x.sizes (some x.counts.length),x.mismatch]

def element (q : Address) (len n : Nat) := Address.element (.slice (address push q) len) n

def acc (x : Batch) (n : Nat) := Datum.vector ((x.cs.take n).map digest)
def result (xs : List Output) := Datum.data 326 (some 0) [.vector (xs.map digest)]

structure Stored (x : Batch) (base : Heap) : Prop where
  context : x.context.load base = some (digest x.ctx)
  commitments : (Address.slice x.commitments x.cs.length).load base =
    some (.array (x.cs.map commitment))
  trees : (Address.slice x.trees x.ts.length).load base = some (.array (x.ts.map digest))
  indices : (Address.slice x.indices x.slots.length).load base = some (.array (x.slots.map Datum.bits))
  sizes : (Address.slice x.sizes x.counts.length).load base = some (.array (x.counts.map Datum.bits))
  fits : x.cs.length < 2^64
  treeLen : x.ts.length < 2^64
  slotLen : x.slots.length < 2^64
  countLen : x.counts.length < 2^64

structure Frame (x : Batch) (base mem : Heap) : Prop where
  im : Mirror base mem
  flag : mem (.localSlot 1) = .bits x.lift.toNat
  ctx : mem (.localSlot 2) = .pointer (address push x.context) none
  cs : mem (.localSlot 3) = .pointer (address push x.commitments) (some x.cs.length)
  ts : mem (.localSlot 4) = .pointer (address push x.trees) (some x.ts.length)
  ix : mem (.localSlot 5) = .pointer (address push x.indices) (some x.slots.length)
  sz : mem (.localSlot 6) = .pointer (address push x.sizes) (some x.counts.length)

structure Cursor (x : Batch) (base mem : Heap) (n : Nat) : Prop extends Frame x base mem where
  seen : mem (.localSlot 8) = acc x n
  index : mem (.localSlot 11) = .bits n
  le : n ≤ x.cs.length

structure Active (x : Batch) (base mem : Heap) (n : Nat) : Prop extends Cursor x base mem n where
  live : n < x.cs.length

theorem first (x : Batch) : Frame x base (enter method base x.args) :=
  ⟨mirror _ _ _,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stored_result (ds : List Output) :
    HayateRustUllbcExit.success (result ds) = true := rfl

theorem result_inj {ds es : List Output} (same : result ds = result es) : ds = es := by
  have eq := Datum.vector.inj (List.cons.inj (Datum.data.inj same).2.2).1
  refine (List.map_injective_iff.mpr ?_) eq
  intro x y h
  have m := Datum.array.inj (List.cons.inj (Datum.data.inj h).2.2).1
  have f := List.ofFn_injective m
  funext i
  exact Fin.ext (Datum.bits.inj (congrFun f i))

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootFrame
