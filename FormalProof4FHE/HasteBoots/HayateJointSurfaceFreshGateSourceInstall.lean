module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateSourceService

@[expose] public section
/-! Install exact normalization at the direct, fused and prefixed Rust call sites. -/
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
def LinkServices.gateSelect (s : LinkServices α T) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 5,75,_,_,_ => installRead rfl (collectGates .direct16)
  | 6,87,_,_,_ => installRead rfl (collectGates .batch)
  | 7,112,_,_,_ => installRead rfl (collectGates .general17)
  | i,j,x,m,q => s.base.select i j x m q

def LinkServices.gates (s : LinkServices α T) : LinkServices α T :=
  { s with base := { s.base with select := s.gateSelect } }

theorem LinkServices.gather_methods
    (ok : (linkTable radix other ad r reader checker
      (s.gates.stamps.prepared writer₀ schedule radix)).Handles obj setup w device) :
    GatherMethods (monitored (linkTable radix other ad r reader checker
      (s.gates.stamps.prepared writer₀ schedule radix)) obj setup w device) := by
  intro v
  cases v <;> exact LinkServices.protected_read ok rfl rfl (fun _ _ _ => rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
