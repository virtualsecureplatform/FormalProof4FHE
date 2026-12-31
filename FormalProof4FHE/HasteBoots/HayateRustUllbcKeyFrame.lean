module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedGuards
public import FormalProof4FHE.HasteBoots.HayateRustUllbcKeyServices

@[expose] public section
/-!
# Public key memory, argument frames and column addresses
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcKeyFrame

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


open HayateRustUllbcKeyServices (columns shifted_columns)

inductive Side where
  | br | ks
  deriving DecidableEq

def Side.pick : Side → Nat → Nat → Nat
  | .br,a,_ => a
  | .ks,_,b => b

def method (f : Side) := f.pick mainOracles.id switchOracles.id
def wrapper (f : Side) := f.pick helper18.id helper19.id
abbrev child := matrixContext.id

def fieldAt (f : Side) (key : Address) (i : Nat) :=
  Address.field key (.adt (f.pick 71 72) none) i

def rootField (f : Side) (key : Address) := fieldAt f key (f.pick 0 2)
def keyField (f : Side) (setup : Address) := Address.field setup (.adt 24 none) (f.pick 1 2)

structure Input where
  param : Address
  key : Address
  roots : List Datum
  context : Output
  expected : Output

def Input.args (x : Input) := [Datum.pointer x.param none,.pointer x.key none]
def Input.shifted (x : Input) := Datum.pointer (address push x.param) none
def Input.descriptor (x : Input) := Datum.pointer (address push x.key) none
def Input.keys (x : Input) (f : Side) := address push (rootField f x.key)
def Input.span (x : Input) (f : Side) := Datum.pointer (x.keys f) (some x.roots.length)
def Input.batch (x : Input) (f : Side) := columns (address push x.param) (x.keys f) x.roots.length
def Input.values (x : Input) (f : Side) := columns x.param (rootField f x.key) x.roots.length

structure Stored (f : Side) (x : Input) (base : Heap) : Prop where
  context : (fieldAt f x.key 1).load base = some (digest x.context)
  roots : (rootField f x.key).load base = some (.vector x.roots)

structure Live (x : Input) (base mem : Heap) : Prop where
  im : Mirror base mem
  param : mem (.localSlot 1) = x.shifted
  key : mem (.localSlot 2) = x.descriptor

def packed (f : Side) (val : Datum) := Datum.data (f.pick 164 593) (some 0) [val]
def lifted (val : Datum) := Datum.data 163 (some 0) [val]
abbrev wrapped := HayateRustUllbcMatrixWrapper.wrapped
def mapped (f : Side) (z : Output) := Datum.data (f.pick 332 863) (some 0) [digest z]
def tested (f : Side) (z : Output) := Datum.data (f.pick 330 862) (some 0) [digest z]
def different (x : Input) := HayateRustUllbcRootCompare.different x.expected x.context

def Child (lib : Imports S) (cleanup : Dispose) (fuel : Nat) (x : Input) (base : Heap) :=
  ∀ {after d last state t}, Mirror base after →
    run (handler lib cleanup fuel d) cleanup child fuel (some 0)
      (enter child after [x.shifted]) state = some (last,t) →
    last (.localSlot 0) = wrapped x.expected

theorem exported {f : Side} {x : Input}
    (slot : post (.localSlot 0) = packed f (x.batch f)) :
    reply (method f) mem vs post = some ⟨packed f (x.values f),[]⟩ := by
  rw [reply_iff,slot]
  refine ⟨?_,?_⟩
  · change (packed f _).present = some (value push (packed f _))
    simp only [packed,Input.batch,Input.values,Input.keys,value,map_eq,List.map_cons,
      List.map_nil,shifted_columns]
    rfl
  cases f <;> exact .nil

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcKeyFrame
