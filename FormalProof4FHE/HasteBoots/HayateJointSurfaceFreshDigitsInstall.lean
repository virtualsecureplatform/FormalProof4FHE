module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitsPassed

@[expose] public section
/-! Install the query and digit readers and the two borrowed-input verification methods. -/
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
def LinkServices.inputSelect (s : LinkServices α T) (test : DigitTest) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 19,105,_,_,_ => installRead rfl derefVec
  | 19,108,_,_,_ => installRead rfl derefVec
  | 19,111,_,_,_ => installRead rfl (verifyInput test true)
  | 20,141,_,_,_ => installRead rfl derefVec
  | 20,146,_,_,_ => installRead rfl derefVec
  | 20,151,_,_,_ => installRead rfl derefVec
  | 20,154,_,_,_ => installRead rfl (verifyInput test false)
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.inputTests (s : LinkServices α T) (test : DigitTest) : LinkServices α T :=
  { s with base := { s.base with select := s.inputSelect test } }

theorem LinkServices.input_methods {test : DigitTest} {dims : Dimensions}
    (ok : (linkTable radix other ad r reader checker
      (((s.inputTests test).cipher dims).gates.stamps.prepared writer₀ schedule radix)).Handles
      obj setup w device) :
    InputChecks (monitored (linkTable radix other ad r reader checker
      (((s.inputTests test).cipher dims).gates.stamps.prepared writer₀ schedule radix))
      obj setup w device) test := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
