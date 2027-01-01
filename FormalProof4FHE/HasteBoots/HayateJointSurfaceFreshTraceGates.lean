module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTracePoints

@[expose] public section
/-! Group each reached challenge and zero-reader window by gate without discarding its surrounding tokens. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustCalls (Call Value Target)
open HayateRustMir (events Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustFlow (Follows Event Plan Stage)
open HayateRustRun (Line Across Effects)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateRustTokens (Token)

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Erasure (Base State watch written)
open Logged (Router)
variable {α T : Type} {i j n k l fuel depth : Nat} {a c : Call α}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop mid : State α T}
    {target : Target} {name : String} {em : Emission α (Base T)}
    {ts es : List (Line α (State α T))} {q : Line α (State α T)}
    {machine : Imports (State α T)} {us vs : List Token}
variable {point : Decode α (State α T)} {input : Input α (State α T)}
    {path : List (Passage (State α T))} {p : Passage (State α T)} {ref : SiteRef}
    {mem post : Heap} {xs : List Datum} {ans : Reply} {ev : Receipt}
open HayateRustSeries (flatten)
variable {plan : HayateRustFlow.Plan} {g : Visitor}
    {total transcript : Nat} {tail : List Datum}
    {select : Nat → Bool}
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
variable {v : Entry} {b : Bool} {packet : Datum} {radix : Radix} {other : Other}
    {pin : Nat} {parts : RoleTokens} {sites : RoleSites}
variable {f : Focus} {sectionAt inner outer : Window}
open Caller.Messages (turnList)
variable {frames : Fin total → Window} {raw : RoleTokens}
    {span : HayateRustRun.Span α (State α T)}
structure GateWindows (k : Nat) where
  queries : Fin k → Window
  products : Fin k → Window

def GateWindows.lead (r : GateWindows total) (i : Fin total) := (r.products i).before
def GateWindows.turn (r : GateWindows total) (i : Fin total) := (r.products i).stream
def GateWindows.digits (r : GateWindows total) (i : Fin total) := (r.queries i).all

inductive RotationFrames (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (parts : RoleTokens) :
    {k : Nat} → GateWindows k → Prop
  | direct {q : Window}
      (kind : input.api.kind = .direct16)
      (sample : PointRead machine point input 0 parts.lead q)
      (zero : FrameTape machine point input 25 0 parts.turn) :
      RotationFrames machine point input parts
        (k := 1) ⟨fun _ => q,fun _ => ⟨parts.lead,parts.turn,[]⟩⟩
  | fused {k : Nat} {r : GateWindows k}
      (kind : input.api.kind = .batch)
      (sample : ∀ i, PointRead machine point input 0 (r.lead i) (r.queries i))
      (steps : Visitor.Sequence machine point input .rotation 0 k parts.turn r.products) :
      RotationFrames machine point input parts r

inductive SwitchFrames (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (parts : RoleTokens) :
    {k : Nat} → GateWindows k → Prop
  | direct {q : Window}
      (kind : input.api.kind = .direct16)
      (sample : PointRead machine point input 1 parts.digits q)
      (zero : FrameTape machine point input 25 1 parts.turn) :
      SwitchFrames machine point input parts
        (k := 1) ⟨fun _ => q,fun _ => ⟨[],parts.turn,[]⟩⟩
  | batch {k : Nat} {r : GateWindows k}
      (kind : input.api.kind ≠ .direct16)
      (known : Visitor.Sequence machine point input .known 1 k parts.digits r.queries)
      (steps : Visitor.Sequence machine point input .extract 1 k parts.turn r.products) :
      SwitchFrames machine point input parts r

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
