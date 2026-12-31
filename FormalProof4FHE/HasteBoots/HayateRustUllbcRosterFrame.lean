module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSlotGuards

@[expose] public section
/-!
# Inputs and outputs for ordered parameter and oracle context lists
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRosterFrame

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

inductive Kind
  | manifest
  | direct
  | stacked
  deriving DecidableEq

def method : Kind → Nat
  | .manifest => paramContexts.id
  | .direct => helper21.id
  | .stacked => helper98.id

def child : Kind → Nat
  | .stacked => stackDigest.id
  | _ => matrixContext.id

def resultSlot : Kind → Nat
  | .manifest => 17
  | _ => 18

def flowSlot : Kind → Nat
  | .manifest => 16
  | _ => 17

def discriminant : Kind → Nat
  | .manifest => 19
  | _ => 20

def later : Kind → Nat
  | .manifest => 26
  | _ => 28

def optionId : Kind → Nat
  | .manifest => 507
  | .direct => 700
  | .stacked => 880

def ownerId : Kind → Nat
  | .stacked => 631
  | _ => 161

def doneId : Kind → Nat
  | .manifest => 326
  | .direct => 536
  | .stacked => 1151

def answerOf (f : Kind) (z : Output) :=
  match f with
  | .stacked => HayateRustUllbcStackedFrame.mapped z
  | _ => HayateRustUllbcMatrixWrapper.wrapped z

def tested (f : Kind) (z : Output) :=
  Datum.data (if f = .stacked then 628 else 508) (some 0) [digest z]

structure Entry where
  param : Address
  root : Address
  result : Output

structure Batch where
  src : Address
  rows : List Entry

def Entry.input (f : Kind) (e : Entry) :=
  match f with
  | .manifest => Datum.pointer e.param none
  | _ => Datum.data (ownerId f) none [.pointer e.param none,.pointer e.root none]

def Entry.output (f : Kind) (e : Entry) :=
  match f with
  | .manifest => digest e.result
  | _ => Datum.tuple [digest e.result,.pointer e.root none]

def Entry.pushed (f : Kind) (e : Entry) :=
  match f with
  | .manifest => digest e.result
  | _ => Datum.tuple [digest e.result,.pointer (address push e.root) none]

def Batch.args (x : Batch) := [Datum.pointer x.src (some x.rows.length)]
def Batch.target (x : Batch) := address push x.src
def Batch.element (x : Batch) (n : Nat) := Address.element (.slice x.target x.rows.length) n
def Batch.ref (x : Batch) (n : Nat) := Datum.pointer (x.element n) none
def Batch.iterator (x : Batch) (n : Nat) := HayateRustUllbcBulkServices.cursor x.target x.rows.length n

def yielded (f : Kind) (x : Batch) (n : Nat) := Datum.data (optionId f) (some 1) [x.ref n]
def exhausted (f : Kind) := Datum.data (optionId f) (some 0) []
def prefixOf (f : Kind) (x : Batch) (n : Nat) := (x.rows.take n).map (Entry.pushed f)
def packed (f : Kind) (v : List Datum) := Datum.data (doneId f) (some 0) [.vector v]
def output (f : Kind) (x : Batch) := packed f (x.rows.map (Entry.pushed f))

structure Stored (f : Kind) (x : Batch) (base : Heap) : Prop where
  rows : (Address.slice x.src x.rows.length).load base = some (.array (x.rows.map (Entry.input f)))
  fits : x.rows.length < 2^64

structure Live (base mem : Heap) : Prop where
  im : Mirror base mem

structure Loop (f : Kind) (x : Batch) (base mem : Heap) (n : Nat) : Prop extends Live base mem where
  seen : mem (.localSlot 2) = .vector (prefixOf f x n)
  iter : mem (.localSlot 7) = x.iterator n
  le : n ≤ x.rows.length

structure Active (f : Kind) (x : Batch) (base mem : Heap) (n : Nat) (e : Entry) : Prop
    extends Live base mem where
  seen : mem (.localSlot 2) = .vector (prefixOf f x n)
  iter : mem (.localSlot 7) = x.iterator (n+1)
  row : x.rows[n]? = some e

variable {f : Kind} {x : Batch} {e : Entry}

/-- The call at the current index uses the borrowed parameter address.
    Results for different indices need not be distinct. -/
def Children (lib : Imports S) (cleanup : Dispose) (fuel : Nat)
    (f : Kind) (x : Batch) (base : Heap) : Prop :=
  ∀ {n : Nat} {e : Entry} {after d last state t}, x.rows[n]? = some e → Mirror base after →
    run (handler lib cleanup fuel d) cleanup (child f) fuel (some 0)
      (enter (child f) after [.pointer (address push e.param) none]) state = some (last,t) →
    last (.localSlot 0) = answerOf f e.result

theorem selected (st : Stored f x base) (im : Mirror base mem) (row : x.rows[n]? = some e) :
    (x.element n).load mem = some (value push (Entry.input f e)) := by
  have h := im.load (.slice x.src x.rows.length)
  rw [st.rows,Option.map_some,value,map_eq] at h
  change (Address.slice x.target x.rows.length).load mem =
    some (.array ((x.rows.map (Entry.input f)).map (value push))) at h
  rw [Batch.element,Address.load,h]
  simp only [Option.bind_eq_bind,Option.bind_some,Datum.elements,List.getElem?_map,
    row,Option.map_some]
  cases f <;> rfl

theorem prefix_more (row : x.rows[n]? = some e) :
    prefixOf f x (n+1) = prefixOf f x n ++ [Entry.pushed f e] := by
  obtain ⟨lt,hit⟩ := List.getElem?_eq_some_iff.mp row
  rw [prefixOf,List.take_succ_eq_append_getElem lt,hit,List.map_append]
  rfl

theorem exported {ds : List Entry} (slot : post (.localSlot 0) = packed f (ds.map (Entry.pushed f))) :
    reply (method f) mem vs post = some ⟨packed f (ds.map (Entry.output f)),[]⟩ := by
  rw [reply_iff,slot]
  refine ⟨?_,?_⟩
  · change (packed f _).present = some (value push (packed f _))
    have h : (ds.map (Entry.output f)).map (value push) = ds.map (Entry.pushed f) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro e _
      cases f <;> simp only [Function.comp_apply,Entry.output,Entry.pushed,value,map_eq,
        List.map_cons,List.map_nil,relocated]
    simp only [packed,value,map_eq,List.map_cons,List.map_nil,h]
    rfl
  cases f <;> exact .nil

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRosterFrame
