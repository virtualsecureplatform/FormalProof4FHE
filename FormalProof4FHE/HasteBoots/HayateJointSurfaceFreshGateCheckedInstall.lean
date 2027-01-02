module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateCheckedHeader

@[expose] public section
/-! Install the borrowed statement, output splitting and endpoint operations on the projected table. -/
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
def LinkServices.cipherSelect (s : LinkServices α T) (dims : Dimensions) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 5,76,_,_,_ => installRead rfl borrowStatement
  | 5,286,_,_,_ => installRead rfl derefVec
  | 6,286,_,_,_ => installRead rfl (takeOutputs .fused)
  | 7,364,_,_,_ => installRead rfl (takeOutputs .prefixed)
  | 19,0,_,_,_ => installRead rfl (checkedEndpoint dims true)
  | 19,23,_,_,_ => installRead rfl derefVec
  | 19,26,_,_,_ => installRead rfl derefVec
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.cipher (s : LinkServices α T) (dims : Dimensions) : LinkServices α T :=
  { s with base := { s.base with select := s.cipherSelect dims } }

def cipherStock (dims : Dimensions) (other : Other) : Other
  | 1075,m,xs => checkedEndpoint dims false m xs
  | fn,m,xs => other fn m xs

structure CipherMethods (lib : Imports S) (dims : Dimensions) : Prop where
  split : Splitting lib
  endpoint : ReadOnlyAt lib 5 286 derefVec
  single : DirectMethods lib dims

theorem LinkServices.cipher_methods {dims : Dimensions}
    (ok : (linkTable radix other ad r reader checker
      ((s.cipher dims).gates.stamps.prepared writer₀ schedule radix)).Handles obj setup w device) :
    CipherMethods (monitored (linkTable radix other ad r reader checker
      ((s.cipher dims).gates.stamps.prepared writer₀ schedule radix)) obj setup w device) dims := by
  refine ⟨⟨?_,?_⟩,?_,⟨?_,?_,?_⟩⟩
  · exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => rfl)
  · intro pre
    cases pre <;> exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => rfl)
  all_goals exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
