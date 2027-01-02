module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPointChallenge

@[expose] public section
/-! Install the transcript, vector and matrix-pair methods reached by a packed point draw. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Value)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcEffects (Change)
open HayateDesign (Setup)
open InputIndexedOracle (World)
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000
namespace MachineCode.Blocks.Fresh
open Erasure (Base State)
open Logged (Router)
open Loop.Wiring.Prelude (Radix Other)
open Cells (Output Choice)
variable {α S T : Type} {i j k d : Nat} {keep : List Nat} {b : Bool}
    {lib : Imports S} {mem : Heap} {req : Request} {xs : List Datum}
    {ans : Reply} {ch : Change} {it : DigestIter} {f : PureFn}
    {radix : Radix} {other : Other} {s : LinkServices α T}
    {machine : Imports (State α T)} {x y : Base T}
    {device : Imports (Base T)} {table : Router α T}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
open HayateFlow (Cursor)
open HayateRustTokens (Token)
open Wire (Bytes)
open NativeTranscript (utf8)
open HayateRustGkr (sourceName)
variable {tag : Erasure.Note α} {state : T} {initial stop₀ : Cursor}
    {ts : List Token} {logs : List Bytes} {out : Output i j mem req} {rule : ActionRule}
    {ad : StatementAdapters} {r : RosterMethods} {reader : PortReader α} {checker : PureFn}
    {test : Reply → Prop} {method : CostMethod} {a : ServiceAction α T i j mem req}
variable {schedule : InitialSchedule} {writer₀ : HeaderWriter}
open Erasure (written)
open Logged (Script Op)
open HayateRustUllbcHeap renaming Address → Addr
open HayateTypedInput (typed marker)
variable {D : Type} {v : D} {label : Bytes} {width n : Nat}
    {start stop : State α T} {respond : List Nat → D}
/-- A successful pair is a Rust MatrixPair with the two matrix fields.
The error arm is observable as a failed result. Its payload is discarded. -/
abbrev PairMethod := List Datum → Option (Except Unit (Datum × Datum))

def matrixPair (z : Datum × Datum) : Datum := .data 150 none [z.1,z.2]

def pairResult : Except Unit (Datum × Datum) → Datum
  | .ok z => .data 402 (some 0) [matrixPair z]
  | .error _ => .data 402 (some 1) [.tuple []]

def pairMethod (compute : PairMethod) : PureFn := fun m xs =>
  match xs with
  | [arg] => ((borrowSlice m arg).bind compute).map pairResult
  | _ => none

def quietEdit (edit : LocalEdit) : ImportRecord := fun m q ans ops =>
  edit m q.values = some ans ∧ ops = []

theorem records_edit (ordinary : Cells.deferred i j = false) (inner : Parents.monitored i = false)
    (edit : LocalEdit)
    (safe : ∀ {m xs ans}, edit m xs = some ans → Cells.Admissible m xs ans.changes) :
    RecordsMethod obj setup w x (quietEdit edit mem req)
      ((editAction (α := α) (T := T) (mem := mem) (req := req)
        ordinary inner edit safe).asChoice.method x) := by
  intro ans y tag ret
  rw [editAction] at ret
  split at ret
  · simp only [ServiceAction.asChoice,Choice.method] at ret
    cases ret
  rename_i actual hit
  simp only [ServiceAction.asChoice,Choice.method] at ret
  cases ret with
  | script run => cases run; exact ⟨[],[],rfl,hit,rfl⟩

structure PointMethods (machine : Imports (State α T)) (compute : PairMethod) : Prop where
  drop : machine.cleanup = Parents.discard
  empty : Records machine 51 0 (quietRead emptySources)
  draw : Records machine 51 4 primeRecord
  view : Records machine 51 7 (quietRead derefVec)
  pair : Records machine 51 11 (quietRead (pairMethod compute))
  append : Records machine 51 15 (quietEdit pushSources)

def LinkServices.pointSelect (s : LinkServices α T) (compute : PairMethod) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 51,0,_,_,_ => installRead rfl emptySources
  | 51,4,x,m,q => drawAt x m q
  | 51,7,_,_,_ => installRead rfl derefVec
  | 51,11,_,_,_ => installRead rfl (pairMethod compute)
  | 51,15,_,_,_ => editAction rfl rfl pushSources push_admissible
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.points (s : LinkServices α T) (compute : PairMethod) : LinkServices α T :=
  { s with base := { s.base with select := s.pointSelect compute } }

variable {compute : PairMethod} {test₀ : DigitTest} {dims : Dimensions}

theorem LinkServices.point_methods
    (ok : (linkTable radix other ad r reader checker
      ((((s.points compute).counted.inputTests test₀).cipher dims).gates.stamps.prepared
        writer₀ schedule radix)).Handles obj setup w device) :
    PointMethods (monitored (linkTable radix other ad r reader checker
      ((((s.points compute).counted.inputTests test₀).cipher dims).gates.stamps.prepared
        writer₀ schedule radix)) obj setup w device) compute := by
  refine ⟨ok.cleanup,?_,?_,?_,?_,?_⟩
  all_goals
    apply recorded_at ok
    intro x m q
    rw [link_select (by rfl)]
  · exact records_read (ordinary := rfl) emptySources
  · exact records_draw
  · exact records_read (ordinary := rfl) derefVec
  · exact records_read (ordinary := rfl) (pairMethod compute)
  exact records_edit rfl rfl pushSources push_admissible

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
