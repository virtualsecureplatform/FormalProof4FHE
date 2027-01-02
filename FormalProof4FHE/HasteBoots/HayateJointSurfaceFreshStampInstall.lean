module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampFinish

@[expose] public section
/-! Install the six silent operations of the parameter context loop without consuming a reply script. -/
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

abbrev LocalEdit := Heap → List Datum → Option Reply

def editAction (ordinary : Cells.deferred i j = false) (inner : Parents.monitored i = false)
    (edit : LocalEdit)
    (admissible : ∀ {m xs ans}, edit m xs = some ans → Cells.Admissible m xs ans.changes) :
    ServiceAction α T i j mem req :=
  match hit : edit mem req.values with
  | none => .reject
  | some ans => .silent ordinary ⟨ans,admissible hit,fun active => by simp [inner] at active⟩

theorem editAction_meets (ordinary : Cells.deferred i j = false)
    (inner : Parents.monitored i = false) (edit : LocalEdit)
    (admissible : ∀ {m xs ans}, edit m xs = some ans → Cells.Admissible m xs ans.changes) :
    (editAction (α := α) (T := T) (mem := mem) (req := req)
      ordinary inner edit admissible).meets (fun ans => edit mem req.values = some ans) := by
  rw [editAction]
  split
  · exact trivial
  rename_i ans hit
  exact hit

theorem installRead_meets (ordinary : Cells.deferred i j = false) (f : PureFn) :
    (installRead (α := α) (T := T) (mem := mem) (req := req) ordinary f).meets
      (fun ans => f mem req.values = some ans.value ∧ ans.changes = []) := by
  rw [installRead]
  split
  · rename_i v hit
    exact ⟨hit,rfl⟩
  exact trivial

def LinkServices.stampSelect (s : LinkServices α T) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 46,0,_,_,_ => installRead rfl stampLength
  | 46,2,_,_,_ => installRead rfl emptySources
  | 46,4,_,_,_ => installRead rfl iterSlice
  | 46,9,_,_,_ => editAction rfl rfl stampAdvance stamp_admissible
  | 46,12,_,_,_ => installRead rfl stampRead
  | 46,16,_,_,_ => editAction rfl rfl pushSources push_admissible
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.stamps (s : LinkServices α T) : LinkServices α T :=
  { s with base := { s.base with select := s.stampSelect } }

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
