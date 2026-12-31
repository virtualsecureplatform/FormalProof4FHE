module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUniformGuards
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryServices

@[expose] public section
/-!
# Trusted parameters, dimensions and the enumerated source and helper roles
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryFrame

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

open HayateRustUllbcGeometryServices (dimensions dims validWidth defined short variablesFor
  ownedArray successDims badWidth enumerated someItem noItem pair)

abbrev method := helper17.id
abbrev child := matrixContext.id
abbrev wrapped := HayateRustUllbcMatrixWrapper.wrapped

structure Row where
  param : Address
  width : Nat
  vars : Nat
  result : Output

structure Input where
  key : Address
  config : Address
  rows : Nat → Row
  n : Nat
  lwe : Nat

def Input.cfg (x : Input) := address push x.config
def Input.args (x : Input) := [Datum.pointer x.key none,Datum.pointer x.config none]
def Input.ptr (x : Input) (i : Nat) := Datum.pointer (x.rows i).param none
def Input.ref (x : Input) (i : Nat) := Datum.pointer (address push (x.rows i).param) none
def Input.width (x : Input) := (x.rows 0).width
def Input.counts (x : Input) := dimensions x.n x.lwe x.width
def Input.dimAt (x : Input) (i : Nat) := x.counts[i]?.getD 0
def Input.refs (x : Input) := [x.ref 0,x.ref 1,x.ref 2,x.ref 3]
def Input.pairs (x : Input) := List.zipWith pair x.refs (x.counts.map Datum.bits)
def Input.iterator (x : Input) (n : Nat) := enumerated n (x.pairs.drop n)
def Input.object (x : Input) := Datum.data 308 none [x.ptr 0,x.ptr 1,x.ptr 2,x.ptr 3]

def slot (x : Input) (n : Nat) := someItem n (pair (x.ref n) (.bits (x.dimAt n)))
def tested (x : Input) := Datum.data 297 (some 0) [dims x.counts]
def result := Datum.data 10 (some 0) [.tuple []]
def mapped (z : Output) := Datum.data 304 (some 0) [digest z]
def branched (z : Output) := Datum.data 303 (some 0) [digest z]

def Regular (x : Input) := validWidth x.n x.width = true ∧ defined x.n x.lwe x.width

def Wide (x : Input) (i : Nat) :=
  if i % 2 = 0 then (x.rows i).width = x.width
  else 0 < (x.rows i).width ∧ (x.rows i).width ≤ x.width

def Checked (x : Input) (i : Nat) := Wide x i ∧ (x.rows i).vars = x.dimAt i
def Valid (x : Input) := Regular x ∧ ∀ i, i < 4 → Checked x i

structure Stored (x : Input) (base : Heap) : Prop where
  object : x.key.load base = some x.object
  cfg : ∃ b c d e, x.config.load base = some (.data 53 none [.bits x.n,.bits x.lwe,b,c,d,e])
  matrix : ∀ i, i < 4 → ∃ tail, (x.rows i).param.load base =
    some (.data 1 none (.bits (x.rows i).vars :: .bits (x.rows i).width :: tail))
  small : ∀ i, i < 4 → (x.rows i).width < 2^64 ∧ (x.rows i).vars < 2^64

def Child (lib : Imports S) (cleanup : Dispose) (fuel : Nat) (x : Input) (base : Heap) :=
  ∀ {after d last state t i}, i < 4 → Mirror base after →
    run (handler lib cleanup fuel d) cleanup child fuel (some 0)
      (enter child after [x.ref i]) state = some (last,t) →
    last (.localSlot 0) = wrapped (x.rows i).result

structure Live (x : Input) (base mem : Heap) : Prop where
  im : Mirror base mem
  key : mem (.localSlot 1) = .pointer (address push x.key) none
  cfg : mem (.localSlot 2) = .pointer x.cfg none

structure ReadyFrame (x : Input) (base mem : Heap) : Prop extends Live x base mem where
  width : mem (.localSlot 3) = .bits x.width

structure Held (x : Input) (base mem : Heap) (n : Nat) : Prop where
  im : Mirror base mem
  width : mem (.localSlot 3) = .bits x.width
  regular : Regular x
  seen : ∀ i, i < n → Checked x i

structure Loop (x : Input) (base mem : Heap) (n : Nat) : Prop extends Held x base mem n where
  iter : mem (.localSlot 24) = x.iterator n
  bound : n ≤ 4

structure Active (x : Input) (base mem : Heap) (n : Nat) : Prop extends Held x base mem n where
  iter : mem (.localSlot 24) = x.iterator (n+1)
  bound : n < 4

structure Point (x : Input) (base mem : Heap) (n : Nat) : Prop extends Active x base mem n where
  pointer : mem (.localSlot 30) = x.ref n
  count₀ : mem (.localSlot 31) = .bits (x.dimAt n)

variable {x : Input}

theorem initial (x : Input) (base : Heap) : Live x base (enter method base x.args) :=
  ⟨mirror _ _ _,rfl,rfl⟩

theorem current (x : Input) (lt : n < 4) :
    x.pairs.drop n = pair (x.ref n) (.bits (x.dimAt n)) :: x.pairs.drop (n+1) := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryFrame
