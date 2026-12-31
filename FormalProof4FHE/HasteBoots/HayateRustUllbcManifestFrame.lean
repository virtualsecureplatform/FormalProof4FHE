module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRosterGuards

@[expose] public section
/-!
# The seventeen parameter references used by the parent manifest
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcManifestFrame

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

abbrev method := parentContexts.id
abbrev child := paramContexts.id

/-- The six direct parameters, four product entries, one further parameter and
    six fields of the final group occupy consecutive positions in the slice. -/
def layout (d : Fin 17 → Datum) :=
  Datum.data 48 none [d 0,d 1,d 2,d 3,d 4,d 5,.array [d 6,d 7,d 8,d 9],d 10,
    .data 116 none [d 11,d 12,d 13,d 14,d 15,d 16]]

structure Input where
  key : Address
  members : Fin 17 → Address

def Input.args (x : Input) := [Datum.pointer x.key none]
def Input.shift (x : Input) (i : Fin 17) := address push (x.members i)
def Input.object (x : Input) := layout (fun i => .pointer (x.members i) none)
def Input.ref (x : Input) (i : Fin 17) := Datum.pointer (x.shift i) none
def Input.rows (x : Input) := List.ofFn x.ref
def Input.temporary := Address.root (.localSlot 6)
def childArgs := [Datum.pointer Input.temporary (some 17)]
def vectorOf (ds : List Output) := Datum.vector (ds.map digest)
def collected (ds : List Output) := Datum.data 326 (some 0) [vectorOf ds]
def returned (ds : List Output) := Datum.data 159 (some 0) [vectorOf ds]

variable {x : Input}

def Stored (x : Input) (base : Heap) := x.key.load base = some x.object

structure Live (x : Input) (base mem : Heap) : Prop where
  im : Mirror base mem
  arg : mem (.localSlot 1) = .pointer (address push x.key) none

structure Prepared (x : Input) (base mem : Heap) : Prop where
  im : Mirror base mem
  array : mem (.localSlot 6) = .array x.rows

def Child (lib : Imports S) (cleanup : Dispose) (fuel : Nat) (x : Input)
    (base : Heap) (ds : List Output) :=
  ∀ {after d last state t}, Prepared x base after →
    run (handler lib cleanup fuel d) cleanup child fuel (some 0)
      (enter child after childArgs) state = some (last,t) →
    last (.localSlot 0) = collected ds

theorem first (x : Input) (base : Heap) : Live x base (enter method base x.args) :=
  ⟨mirror _ _ _,rfl⟩

theorem object_load (st : Stored x base) (alive : Live x base mem) :
    (address push x.key).load mem = some (layout x.ref) := by
  have h := alive.im.load x.key
  rw [show x.key.load base = _ from st,Option.map_some] at h
  exact h

theorem slice_load (st : Prepared x base mem) :
    (Address.slice Input.temporary 17).load mem = some (.array x.rows) := by
  rw [Address.load,Input.temporary,Address.load,st.array]
  rfl

def route := [0,2,4,6,8,10,12]

def successor : Nat → Option Nat
  | 12 => none
  | j => some (j+2)

structure Six (x : Input) (base mem : Heap) : Prop extends Live x base mem where
  first₀ : mem (.localSlot 7) = x.ref 0
  second : mem (.localSlot 8) = x.ref 1
  third : mem (.localSlot 9) = x.ref 2
  fourth : mem (.localSlot 10) = x.ref 3
  fifth : mem (.localSlot 11) = x.ref 4
  sixth : mem (.localSlot 12) = x.ref 5

structure Seven (x : Input) (base mem : Heap) : Prop extends Six x base mem where
  seventh : mem (.localSlot 13) = x.ref 6

structure Eight (x : Input) (base mem : Heap) : Prop extends Seven x base mem where
  eighth : mem (.localSlot 16) = x.ref 7

structure Nine (x : Input) (base mem : Heap) : Prop extends Eight x base mem where
  ninth : mem (.localSlot 19) = x.ref 8

inductive Phase (x : Input) (base mem : Heap) (ds : List Output) : Option Nat → Prop
  | init (alive : Live x base mem) : Phase x base mem ds (some 0)
  | six (fr : Six x base mem) (ix : mem (.localSlot 14) = .bits 0) : Phase x base mem ds (some 2)
  | seven (fr : Seven x base mem) (ix : mem (.localSlot 17) = .bits 1) : Phase x base mem ds (some 4)
  | eight (fr : Eight x base mem) (ix : mem (.localSlot 20) = .bits 2) : Phase x base mem ds (some 6)
  | nine (fr : Nine x base mem) (ix : mem (.localSlot 23) = .bits 3) : Phase x base mem ds (some 8)
  | received (val : mem (.localSlot 2) = collected ds) : Phase x base mem ds (some 10)
  | mapped (val : mem (.localSlot 0) = returned ds) : Phase x base mem ds (some 12)
  | done (val : mem (.localSlot 0) = returned ds) : Phase x base mem ds none

def Advanced (x : Input) (base : Heap) (ds : List Output) (j : Nat) (r : Next S) :=
  r.pc = successor j ∧ Phase x base r.heap ds r.pc

theorem live (stage : Phase x base mem ds (some j)) : j ∈ route := by
  cases stage <;> decide

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcManifestFrame
