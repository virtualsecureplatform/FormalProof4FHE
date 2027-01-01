module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraceLast

@[expose] public section
/-! Keep the last seven-coordinate point and the separate half challenge in their original slots. -/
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
variable {r : GateWindows total}
structure FinalSamples where
  before : List Token
  poly : List Token
  half : List Token
  after : List Token

def FinalSamples.window (z : FinalSamples) : Window :=
  ⟨z.before,z.poly ++ z.half,z.after⟩

def finalSamples (suffix : List Token) (es : List (Line α (State α T))) : FinalSamples :=
  let poly := cutCall 14 es
  let pair := cutCall 15 poly.rest
  ⟨suffix ++ poly.before 0,poly.tokens 0,pair.before 0,pair.tokens 0 ++ pair.after 0⟩

theorem final_samples_order (suffix : List Token) (es : List (Line α (State α T))) :
    (finalSamples suffix es).window.all = suffix ++ segmentTokens 0 es := by
  rw [split_call 0 14 es]
  rw [split_call 0 15 (cutCall 14 es).rest]
  simp only [finalSamples,FinalSamples.window,Window.all,Cut.before,Cut.tokens,Cut.after,
    List.append_assoc]

def FinalSamples.Source (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (z : FinalSamples) :=
  ∃ fuel depth start mem xs post ans stop a path suffix,
    VisitedFrame machine point input fuel depth 7 start mem xs post ans stop a path ∧
    let es := (sections (roleSites true .general17) (frameEvents point 7 a path)).last.rest
    (cutCall 14 es).Valid 14 ∧ (cutCall 15 (cutCall 14 es).rest).Valid 15 ∧
    z = finalSamples suffix es

variable {samples : FinalSamples}

set_option maxHeartbeats 24000000 in
theorem FinalSamples.Source.point_call (boundary : Cells.Boundary machine)
    (seen : Source machine point input samples) :
    FrameTape machine point input 51 0 samples.poly := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,_,visit,valid,_,rfl⟩ := seen
  let es := frameEvents point 7 a path
  have inside := (section_members (roleSites true .general17) es).2.2.2.2.2.2.more 14
  obtain ⟨q,mem,num,eq⟩ := valid.event inside (by decide) 0
  change FrameTape _ _ _ _ _
    ((cutCall 14 (sections (roleSites true .general17) es).last.rest).tokens 0)
  rw [eq]
  exact child_output (j := 288) boundary visit mem (by rw [num]; decide +kernel)
    (by rw [num]; rfl) _

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
