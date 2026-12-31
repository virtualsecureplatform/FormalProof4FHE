module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryGuards
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedServices

@[expose] public section
/-!
# Selection and alias checks for ordinary and stacked used sources
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedModel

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
variable {idx : Nat} {expected dg : Output}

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


open HayateRustUllbcRosterFrame (Entry Batch answerOf)
open HayateRustUllbcUsedServices (canonical)

inductive Backend where
  | direct
  | stacked
  deriving DecidableEq

def method : Backend → Nat
  | .direct => directUsed.id
  | .stacked => stackedUsed.id

def kind : Backend → HayateRustUllbcRosterFrame.Kind
  | .direct => .direct
  | .stacked => .stacked

def child (f : Backend) := HayateRustUllbcRosterFrame.child (kind f)

def optionId : Backend → Nat
  | .direct => 936
  | .stacked => 1007

structure Data where
  columns : Batch
  roots : Nat → Output
  mask : Address
  used : List Bool
  vals : Address
  rows : List (List Nat)

def gold (n : Nat) := Datum.data 2 none [.bits n]
def vector (xs : List Nat) := Datum.vector (xs.map gold)
def bits (js : List Nat) := Datum.vector (js.map Datum.bits)
def bit (b : Bool) := Datum.bits b.toNat

def Data.size (x : Data) := x.columns.rows.length
def Data.args (x : Data) := [Datum.pointer x.columns.src (some x.size),
  Datum.pointer x.mask (some x.used.length),Datum.pointer x.vals (some x.rows.length)]
def Data.mptr (x : Data) := address push x.mask
def Data.vptr (x : Data) := address push x.vals
def Data.component (x : Data) (n : Nat) := Address.element (.slice x.vptr x.rows.length) n
def Data.chosen (x : Data) (n : Nat) :=
  (((x.columns.rows.take n).zip x.used).filter (fun p => p.2)).map Prod.fst
def Data.anchor (x : Data) (n : Nat) := (x.chosen n).head?.map Entry.result

def Data.find (x : Data) (n : Nat) (js : List Nat) :=
  js.find? (fun j => decide (x.roots j = x.roots n))

def Data.reps (x : Data) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let js := x.reps n
    if x.used[n]? = some true ∧ x.find n js = none then js ++ [n] else js

def Data.previous (x : Data) (n : Nat) := x.find n (x.reps n)
def Data.indices (x : Data) := x.reps x.size

def EqualRows (x : Data) (j n : Nat) :=
  ∃ a b, x.rows[j]? = some a ∧ x.rows[n]? = some b ∧ a.map canonical = b.map canonical

def Compared (x : Data) (n : Nat) (e : Entry) :=
  ∀ z, x.anchor n = some z → z = e.result

def Checked (x : Data) (n : Nat) :=
  ∃ e b, x.columns.rows[n]? = some e ∧ x.used[n]? = some b ∧
    (b = true → Compared x n e ∧ ∀ j, x.previous n = some j → EqualRows x j n)

def Valid (x : Data) := x.indices ≠ [] ∧ ∀ i, i < x.size → Checked x i

def baseValue : Option Output → Datum
  | none => .data 934 (some 0) []
  | some z => .data 934 (some 1) [digest z]

def yielded (f : Backend) (x : Data) (n : Nat) :=
  Datum.data (optionId f) (some 1) [.tuple [.bits n,x.columns.ref n]]
def exhausted (f : Backend) := Datum.data (optionId f) (some 0) []
def mapped (z : Output) := Datum.data 629 (some 0) [digest z]
def branched (z : Output) := Datum.data 628 (some 0) [digest z]
def packed (js : List Nat) := Datum.data 786 (some 0) [bits js]

structure Stored (f : Backend) (x : Data) (base : Heap) : Prop where
  sources : HayateRustUllbcRosterFrame.Stored (kind f) x.columns base
  roots : ∀ (i : Nat) (e : Entry), x.columns.rows[i]? = some e →
    e.root.load base = some (HayateRustUllbcSlotFrame.wrap (x.roots i))
  mask : (Address.slice x.mask x.used.length).load base = some (.array (x.used.map bit))
  rows : (Address.slice x.vals x.rows.length).load base = some (.array (x.rows.map vector))
  flags : x.used.length < 2^64
  count : x.rows.length < 2^64
  fits : ∀ (i : Nat) (a : List Nat), x.rows[i]? = some a → a.length < 2^64

def Children (lib : Imports S) (cleanup : Dispose) (fuel : Nat)
    (f : Backend) (x : Data) (base : Heap) : Prop :=
  ∀ {n : Nat} {e : Entry} {after d last state t}, x.columns.rows[n]? = some e →
    x.used[n]? = some true → Mirror base after →
    run (handler lib cleanup fuel d) cleanup (child f) fuel (some 0)
      (enter (child f) after [.pointer (address push e.param) none]) state = some (last,t) →
    last (.localSlot 0) = answerOf (kind f) e.result

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedModel
