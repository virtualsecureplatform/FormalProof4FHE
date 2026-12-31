module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixWrapper
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenSites

@[expose] public section
/-!
# Frame invariant for the stacked virtual PCS context
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcStackedFrame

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

abbrev method := stackDigest.id

structure Input where
  holder : Address
  param : Address
  vars : Nat
  width : Nat

def Input.args (x : Input) := [Datum.pointer x.holder none]
def Input.obj (x : Input) :=
  Datum.data 627 none [.pointer x.param none,.bits x.vars,.bits x.width]

variable {x : Input}

structure Stored (x : Input) (base : Heap) : Prop where
  data : x.holder.load base = some x.obj
  vars : x.vars < 2^64
  width : x.width < 2^64

structure Live (x : Input) (base mem : Heap) : Prop where
  im : Mirror base mem
  arg : mem (.localSlot 1) = .pointer (address push x.holder) none

theorem first (x : Input) : Live x base (enter method base x.args) :=
  ⟨mirror _ _ _,rfl⟩

theorem load (st : Stored x base) (alive : Live x base mem) :
    (address push x.holder).load mem = some (.data 627 none
      [.pointer (address push x.param) none,.bits x.vars,.bits x.width]) := by
  rw [alive.im.load,st.data]
  rfl

def tag := utf8 "HasteBoots StackedVirtualPcs ctx v16"
def mapped (z : Output) := Datum.data 629 (some 0) [digest z]
def branched (z : Output) := Datum.data 628 (some 0) [digest z]
def viewDigest := Datum.pointer (field (rootAt 2)) (some 64)

def material (z : Output) := tag ++ List.ofFn z
def dimensions (z : Output) (x : Input) := material z ++ littleEndian 8 x.vars
def messageOf (z : Output) (x : Input) := dimensions z x ++ littleEndian 8 x.width
def result (read : Read) (z : Output) (x : Input) := read .shake (messageOf z x)

/-- The matrix child always runs from the same borrowed parameter. -/
def Child (lib : Imports S) (cleanup : Dispose) (fuel : Nat) (base : Heap)
    (x : Input) (z : Output) : Prop :=
  ∀ {after d last state t}, Mirror base after →
    run (handler lib cleanup fuel d) cleanup matrixContext.id fuel (some 0)
      (enter matrixContext.id after [.pointer (address push x.param) none]) state =
        some (last,t) →
    last (.localSlot 0) = HayateRustUllbcMatrixWrapper.wrapped z

def route := [0,2,4,5,6,9,13,16,18,19,20,21,22,23,24,25]
def successor : Nat → Option Nat
  | 0 => some 2 | 2 => some 4 | 4 => some 5 | 5 => some 6 | 6 => some 9
  | 9 => some 13 | 13 => some 16 | 16 => some 18 | 18 => some 19
  | 19 => some 20 | 20 => some 21 | 21 => some 22 | 22 => some 23
  | 23 => some 24 | 24 => some 25 | _ => none

inductive Phase (x : Input) (base : Heap) (z : Output) (read : Read) (mem : Heap) :
    Option Nat → Prop
  | init (alive : Live x base mem) : Phase x base z read mem (some 0)
  | received (alive : Live x base mem)
      (five : mem (.localSlot 5) = HayateRustUllbcMatrixWrapper.wrapped z) :
      Phase x base z read mem (some 2)
  | mapped (alive : Live x base mem) (four : mem (.localSlot 4) = mapped z) :
      Phase x base z read mem (some 4)
  | branched (alive : Live x base mem) (three : mem (.localSlot 3) = branched z) :
      Phase x base z read mem (some 5)
  | passed (alive : Live x base mem) (three : mem (.localSlot 3) = branched z) :
      Phase x base z read mem (some 6)
  | ready (alive : Live x base mem) (two : mem (.localSlot 2) = digest z) :
      Phase x base z read mem (some 9)
  | new (alive : Live x base mem) (two : mem (.localSlot 2) = digest z)
      (hash : mem (.localSlot 11) = owner .shake []) : Phase x base z read mem (some 13)
  | tagged (alive : Live x base mem) (two : mem (.localSlot 2) = digest z)
      (hash : mem (.localSlot 11) = owner .shake tag) : Phase x base z read mem (some 16)
  | borrowed (alive : Live x base mem) (two : mem (.localSlot 2) = digest z)
      (hash : mem (.localSlot 11) = owner .shake tag)
      (r : mem (.localSlot 18) = ptr 11) (v : mem (.localSlot 20) = viewDigest) :
      Phase x base z read mem (some 18)
  | chained (alive : Live x base mem) (hash : mem (.localSlot 11) = owner .shake (material z)) :
      Phase x base z read mem (some 19)
  | count (alive : Live x base mem) (hash : mem (.localSlot 11) = owner .shake (material z))
      (r : mem (.localSlot 23) = ptr 11) (v : mem (.localSlot 27) = wordArray x.vars) :
      Phase x base z read mem (some 20)
  | sized (alive : Live x base mem) (hash : mem (.localSlot 11) = owner .shake (dimensions z x)) :
      Phase x base z read mem (some 21)
  | width (hash : mem (.localSlot 11) = owner .shake (dimensions z x))
      (r : mem (.localSlot 31) = ptr 11) (v : mem (.localSlot 35) = wordArray x.width) :
      Phase x base z read mem (some 22)
  | full (hash : mem (.localSlot 11) = owner .shake (messageOf z x)) :
      Phase x base z read mem (some 23)
  | reset (out : mem (.localSlot 38) = digest (result read z x)) :
      Phase x base z read mem (some 24)
  | dropped (out : mem (.localSlot 0) = mapped (result read z x)) :
      Phase x base z read mem (some 25)
  | done (out : mem (.localSlot 0) = mapped (result read z x)) :
      Phase x base z read mem none

theorem live (stage : Phase x base z read mem (some j)) : j ∈ route := by
  cases stage <;> decide

def Seen (r : Next S) (j : Nat) (vs : List Datum) (ans : Reply) :=
  ∃ after, r.receipt = some ⟨after,request method j vs,ans⟩

def marked (j : Nat) (z : Output) (x : Input) (read : Read) (r : Next S) : Prop :=
  match j with
  | 9 => Seen r j [] ⟨owner .shake [],[]⟩
  | 13 => Seen r j [ptr 11,view 44 36] (update .shake tag (.tuple []))
  | 18 => Seen r j [ptr 11,viewDigest] (update .shake (material z) (.tuple []))
  | 20 => Seen r j [ptr 11,view 27 8] (update .shake (dimensions z x) (.tuple []))
  | 22 => Seen r j [ptr 11,view 35 8] (update .shake (messageOf z x) (.tuple []))
  | 23 => Seen r j [ptr 11] (update .shake [] (digest (result read z x)))
  | _ => True

def Advanced (x : Input) (base : Heap) (z : Output) (read : Read) (j : Nat) (r : Next S) :=
  r.pc = successor j ∧ Phase x base z read r.heap r.pc ∧ marked j z x read r

def movedHeap (j : Nat) (mem : Heap) := ((moves method j mem).map Prod.snd).getD mem

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcStackedFrame
