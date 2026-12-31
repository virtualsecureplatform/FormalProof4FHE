module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcManifestGuards

@[expose] public section
/-!
# Fields and iterator of the two uniform context checks
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUniformFrame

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

open HayateRustUllbcManifestFrame (Input Live)
open HayateRustUllbcParameterServices (remaining)

inductive Side where
  | role0 | role2
  deriving DecidableEq

def Side.pick : Side → Nat → Nat → Nat
  | .role0,a,_ => a
  | .role2,_,b => b

def method (f : Side) := f.pick helper3.id helper22.id
abbrev child := matrixContext.id

/-- These are the compared fields in Rust iteration order, relative to
    the argument of the respective method. The reference is field zero. -/
def Side.order : Side → List (Fin 17)
  | .role0 => [1,2,3,4,10,6,7,8,9]
  | .role2 => [1,2,3,4]

def index (f : Side) (n : Nat) := f.order[n]?.getD 0

structure Test extends Input where
  hashes : Fin 17 → Output

def Test.args (x : Test) := x.toInput.args
def Test.ref (x : Test) := x.toInput.ref
def Test.anchor (x : Test) := x.hashes 0
def Test.current (x : Test) (f : Side) (n : Nat) := x.hashes (index f n)
def Test.todo (x : Test) (f : Side) := f.order.map x.ref
def Test.iter (x : Test) (f : Side) (n : Nat) := remaining ((x.todo f).drop n)

def Stored (f : Side) (x : Test) (base : Heap) :=
  match f with
  | .role0 => HayateRustUllbcManifestFrame.Stored x.toInput base
  | .role2 => x.key.load base = some (Datum.data 116 none
      (([0,1,2,3,4,5] : List (Fin 17)).map fun i => Datum.pointer (x.members i) none))

def Agrees (f : Side) (x : Test) :=
  ∀ n, n < f.order.length → x.current f n = x.anchor

abbrev LiveFrame (x : Test) := Live x.toInput
def result (f : Side) := Datum.data (f.pick 10 207) (some 0) [.tuple []]
abbrev wrapped := HayateRustUllbcMatrixWrapper.wrapped
def mapped (f : Side) (z : Output) := Datum.data (f.pick 304 863) (some 0) [digest z]
def tested (f : Side) (z : Output) := Datum.data (f.pick 303 862) (some 0) [digest z]
def yielded (f : Side) (x : Test) (n : Nat) :=
  Datum.data 302 (some 1) [x.ref (index f n)]
def exhausted := Datum.data 302 (some 0) []

def Child (lib : Imports S) (cleanup : Dispose) (fuel : Nat) (f : Side) (x : Test) (base : Heap) :=
  ∀ {after d last state t} (i : Fin 17), (i = 0 ∨ i ∈ f.order) → Mirror base after →
    run (handler lib cleanup fuel d) cleanup child fuel (some 0)
      (enter child after [x.ref i]) state = some (last,t) →
    last (.localSlot 0) = wrapped (x.hashes i)

structure StartFrame (x : Test) (base mem : Heap) : Prop extends Live x.toInput base mem where
  head : mem (.localSlot 2) = digest x.anchor

structure Picked (x : Test) (base mem : Heap) : Prop extends StartFrame x base mem where
  second : mem (.localSlot 13) = x.ref 1
  third : mem (.localSlot 14) = x.ref 2
  fourth : mem (.localSlot 15) = x.ref 3
  fifth : mem (.localSlot 16) = x.ref 4
  mono : mem (.localSlot 17) = x.ref 10

structure Six (x : Test) (base mem : Heap) : Prop extends Picked x base mem where
  sixth : mem (.localSlot 18) = x.ref 6

structure Seven (x : Test) (base mem : Heap) : Prop extends Six x base mem where
  seventh : mem (.localSlot 21) = x.ref 7

structure Eight (x : Test) (base mem : Heap) : Prop extends Seven x base mem where
  eighth : mem (.localSlot 24) = x.ref 8

structure Held (x : Test) (base mem : Heap) : Prop where
  im : Mirror base mem
  head : mem (.localSlot 2) = digest x.anchor

structure Loop (f : Side) (x : Test) (base mem : Heap) (n : Nat) : Prop extends Held x base mem where
  iter : mem (.localSlot (f.pick 30 17)) = x.iter f n
  bound : n ≤ f.order.length
  seen : ∀ i, i < n → x.current f i = x.anchor

structure Active (f : Side) (x : Test) (base mem : Heap) (n : Nat) : Prop extends Held x base mem where
  iter : mem (.localSlot (f.pick 30 17)) = x.iter f (n+1)
  bound : n < f.order.length
  seen : ∀ i, i < n → x.current f i = x.anchor

def differs (f : Side) (x : Test) (n : Nat) :=
  HayateRustUllbcRootCompare.different (x.current f n) x.anchor

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUniformFrame
