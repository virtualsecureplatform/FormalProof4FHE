module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPointScript

@[expose] public section
/-! Connect method responses with both the returned Rust cells and the active transcript session. -/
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
open Erasure (project after)
abbrev ImportRecord := Heap → Request → Reply → List Token → Prop

def Records (machine : Imports (State α T)) (i j : Nat) (spec : ImportRecord) :=
  ∀ start m q ans stop, machine.foreign i j start m q = some (ans,stop) →
    ∃ ops, spec m q ans ops ∧ Emits (written start).closed.length start stop ops ∧
      (written stop).closed = (written start).closed

def RecordsMethod (obj : Setup → Bool → Value α) (setup : Setup) (w : World)
    (x : Base T) (test : Reply → List Token → Prop) (mode : Logged.Method α T) :=
  ∀ ans y tag, mode.Responds obj setup w x ans y tag →
    ∃ logs ops, tag = .ordinary logs ops ∧ test ans ops

variable {spec : ImportRecord}

theorem recorded_at (ok : table.Handles obj setup w device)
    (sel : ∀ x m q, RecordsMethod obj setup w x (spec m q) (table.select i j x m q)) :
    Records (monitored table obj setup w device) i j spec := by
  intro x m q r y reply
  obtain ⟨⟨a,next⟩,called,eq⟩ := Option.map_eq_some_iff.mp reply
  cases eq
  obtain ⟨tag,ret⟩ := ok.response _ _ _ _ _ _ _ called
  simp only [Router.note,Logged.Method.run_iff.mpr ret]
  obtain ⟨_,ops,rfl,valid⟩ := sel _ _ _ _ _ _ ret
  refine ⟨ops,valid,?_,rfl⟩
  simpa only [ite_true] using! session_issue (written x).closed.length (written x) ops

def quietRead (f : PureFn) : ImportRecord := fun m q ans ops =>
  f m q.values = some ans.value ∧ ans.changes = [] ∧ ops = []

theorem records_read {ordinary : Cells.deferred i j = false} (f : PureFn) :
    RecordsMethod obj setup w x (quietRead f mem req)
      ((installRead (α := α) (T := T) ordinary f : ServiceAction α T i j mem req).asChoice.method x) := by
  intro ans y tag ret
  rw [installRead] at ret
  split at ret
  · rename_i d eq
    simp only [ServiceAction.asChoice,Choice.method] at ret
    cases ret with
    | script run =>
      cases run
      exact ⟨[],[],rfl,eq,rfl,rfl⟩
  simp only [ServiceAction.asChoice,Choice.method] at ret
  cases ret

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
