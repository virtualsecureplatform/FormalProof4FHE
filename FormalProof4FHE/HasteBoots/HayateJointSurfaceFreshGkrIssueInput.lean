module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrBindReturn

@[expose] public section
/-! State the actual request pointer, transcript, helper and one-repetition condition of the issue loop. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 62000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open Erasure (State written)
open HayateRustUllbcStore (replace)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcHashState (encode)
open HayateRustTokens (Token)
open Wire (Bytes)
open Loop.Wiring.Prelude (okValue)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {test : Heap → Prop} {compute : PairMethod} {label : Bytes}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
open Loop.Wiring.Prelude (ReadOnly)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
variable {pp : Addr} {q : Datum}
open Loop (Incoming uniqueFrom)
variable {ps : List (Passage S)} {p p' e : Passage S} {back : Incoming} {ev : Receipt}
    {a : Call α} {id tag : Nat}
open HayateRustUllbcEval (tagOrBits)
open HayateRustEntry (Entry)
open Parents (Nested Sends carries apart reborrow keeps)
open HayateRustUllbcEffects (base destination)
open HayateRustUllbcStore (away root_eq)
variable {ver : Entry} {b : Bool}
    {more dead cleanup marks₀ : List Nat} {inner m : Heap} {tx ℓ : Nat}

open Loop (Word)
variable {w h n₀ : Nat} {op : Nat → Datum} {r : Root}

variable {calls : BindGeometry lib ver}

def takePair : PureFn := fun _ args =>
  match args with
  | [.data 1115 (some 1) [v]] => some v
  | _ => none

structure IssueCalls (lib : Imports S) (ver : Entry) : Prop where
  binder : BindGeometry lib ver
  guard₀ : ∀ j, ImportAt lib (issueFor ver) j false issueKeep
  length : ReadOnlyAt lib (issueFor ver) 1 issueLength
  geometry : ReadOnlyAt lib (issueFor ver) 5 takePair
  count : ReadOnlyAt lib (issueFor ver) 30 repeatCount

theorem CostContract.issue_guard (cost : CostContract lib radix) (ver : Entry) (j : Nat) :
    ImportAt lib (issueFor ver) j false issueKeep := by
  refine cost.protect (by cases ver <;> decide) ?_
  cases ver <;> exact List.mem_cons_of_mem _ List.mem_cons_self

def UnitRequests (rows : List Datum) :=
  ∀ i, i < rows.length → ∃ k rs slots,
    rows[i]? = some (requestData (configData k rs 1) slots)

structure IssueArgs where
  tx : Nat
  cell : Nat
  helper : Addr
  root : Nat
  depth : Nat
  requests : List Datum

def IssueArgs.base (job : IssueArgs) := Addr.root (.allocation job.cell)
def IssueArgs.row (job : IssueArgs) (idx : Nat) := sliceEntry job.base job.requests idx

structure IssueArgs.Valid (job : IssueArgs) : Prop where
  data : job.tx ≠ job.cell
  params : job.tx ≠ job.root
  small : job.depth < 64
  positive : 0 < job.requests.length
  short : job.requests.length < 2^64
  one : UnitRequests job.requests

structure IssueInput (ver : Entry) (job : IssueArgs) (m : Heap) : Prop where
  transcript : m (.localSlot 1) = allocated job.tx
  helper : HelperAt ver 2 job.depth job.root job.helper m
  view : m (.localSlot 4) = endView job.base job.requests
  table : m (.allocation job.cell) = .vector job.requests
  degree : SixthDegree m

def issueBase := [1,2,4,6,7]
def issueRow := 12 :: issueBase
def activePair (n : Nat) := Datum.data 1115 (some 1) [geometryPair n]

structure IssueIndex (ver : Entry) (job : IssueArgs) (idx : Nat) (m : Heap) : Prop
    extends IssueInput ver job m where
  count : m (.localSlot 6) = .bits idx
  index : m (.localSlot 7) = .bits idx

structure IssueState (ver : Entry) (job : IssueArgs) (idx : Nat) (m : Heap) : Prop
    extends IssueIndex ver job idx m where
  pair : 0 < idx → m (.localSlot 5) = activePair job.depth

structure Issuing (ver : Entry) (job : IssueArgs) (idx : Nat) (m : Heap) : Prop
    extends IssueIndex ver job idx m where
  selected : m (.localSlot 12) = .pointer (job.row idx) none

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
