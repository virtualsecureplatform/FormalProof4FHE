module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRosterState

@[expose] public section
/-!
# Copy the context digest and retain the matching commitment pointer
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRosterPrepare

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
open HayateRustUllbcStackedServices renaming bytes → wordArray
open HayateRustUllbcDigestAdapters (field as_ref)
open TranscriptFrame (littleEndian)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWriteback (reply reply_iff)

open HayateRustUllbcRosterFrame
variable {f : Kind} {x : Batch} {e : Entry}
open HayateRustUllbcRosterState

def rootField (f : Kind) : Place :=
  .field (.deref (.slot 12 (if f = .stacked then 80630 else 26693))
    (if f = .stacked then 39854 else 8213)) (.adt (ownerId f) none) 1 44586

theorem read_root (st : Stored f x base) (im : Mirror base mem)
    (addr : mem (.localSlot 12) = x.ref n) (row : x.rows[n]? = some e)
    (kind : f ≠ .manifest) :
    HayateRustUllbcHeap.read mem (rootField f) = some (.pointer (address push e.root) none) := by
  have point := selected st im row
  have ptr₀ : HayateRustUllbcHeap.address mem (rootField f) =
      some (.field (x.element n) (.adt (ownerId f) none) 1) := by
    rw [← overwrite addr]
    cases f <;> rfl
  rw [HayateRustUllbcHeap.read,ptr₀,Option.bind_eq_bind,Option.bind_some,Address.load,point]
  cases f <;> first | contradiction | rfl

def prior (f : Kind) (x : Batch) (n : Nat) (e : Entry) (mem : Heap) :=
  replace (replace (replace mem (.localSlot 14) (ptr 2)) (.localSlot 12) (x.ref n))
    (.localSlot (flowSlot f)) (tested f e.result)

def copied (f : Kind) (x : Batch) (n : Nat) (e : Entry) (mem : Heap) :=
  edit (prior f x n e mem)
    [(23,.vacant),(23,digest e.result),(16,digest e.result),(23,.vacant),(24,.vacant)]

def prepared (f : Kind) (x : Batch) (n : Nat) (e : Entry) (mem : Heap) :=
  if f = .manifest then edit (prior f x n e mem)
    [(22,.vacant),(22,digest e.result),(15,digest e.result),(22,.vacant)]
  else edit (copied f x n e mem)
    [(24,.pointer (address push e.root) none),(16,.vacant),(24,.vacant),
      (15,Entry.pushed f e),(24,.vacant),(16,.vacant)]

def last (f : Kind) (x : Batch) (n : Nat) (e : Entry) (mem : Heap) :=
  edit (prepared f x n e mem) [(14,.vacant),(15,.vacant)]

def insert (f : Kind) :=
  Step.assign (.slot 24 28163) (.use (.copy (rootField f)) true)

def pair := Step.assign (.slot 15 44582)
  (.aggregate .tuple [(.move (.slot 16 1221)),(.move (.slot 24 28163))])

theorem body (st : Stored f x base) (fr : Pending f x base mem n e)
    (val : mem (.localSlot (flowSlot f)) = tested f e.result) :
    (raw (method f) 16).body.foldlM step mem = some (prepared f x n e mem) := by
  have eq : prior f x n e mem = mem := by
    unfold prior
    rw [overwrite fr.dst,overwrite fr.pointer,overwrite val]
  conv => lhs; rw [← eq]
  by_cases h : f = .manifest
  · subst f; rfl
  have mid : Mirror base (copied f x n e mem) := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases f <;> cases q <;> rfl
  have arg : copied f x n e mem (.localSlot 12) = x.ref n := by cases f <;> rfl
  have root := read_root st mid arg fr.row h
  have here : (raw (method f) 16).body.foldlM step (prior f x n e mem) =
      (step (copied f x n e mem) (insert f) >>= fun a =>
        step a pair >>= fun b => step b (.dead 24) >>= fun c => step c (.dead 16) >>= some) := by
    cases f <;> first | contradiction | rfl
  rw [here,insert,step,HayateRustUllbcRvalue.assign,HayateRustUllbcRvalue.evaluate,
    HayateRustUllbcMove.take,HayateRustUllbcHeap.operand,root]
  cases f <;> first | contradiction | rfl

theorem push_args (st : Stored f x base) (fr : Pending f x base mem n e)
    (val : mem (.localSlot (flowSlot f)) = tested f e.result) :
    moves (method f) 16 mem = some (request (method f) 16 [ptr 2,Entry.pushed f e],
      last f x n e mem) := by
  rw [moves,body st fr val]
  cases f <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRosterPrepare
