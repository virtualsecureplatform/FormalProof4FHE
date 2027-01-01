module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraceSequences

@[expose] public section
/-! Locate the accumulator call immediately before the monomial call at every rotation gate. -/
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
theorem fixed_next (order : Follows (⟨[],[l]⟩ :: plan) es) :
    ∃ x tail, es = ⟨l,true,x⟩ :: tail ∧ Follows plan tail := by
  cases order with
  | repeatCall _ here => cases here
  | advance x here rest =>
    rw [List.mem_singleton] at here
    exact ⟨x,_,by rw [here],rest⟩

theorem Focus.Read.cyclic_before
    (boundary : Cells.Boundary machine)
    (seen : Focus.Read machine point input .rotation n sectionAt) :
    ∃ pre body, sectionAt.before = pre ++ body ∧ FrameTape machine point input 10 n body := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,_,rfl,_⟩ := seen.parentFrame
  let es := frameEvents point Focus.rotation.parent a path
  have steps : Follows Caller.rotationStep.transcript es :=
    Focus.rotation.order (frame_control boundary visit)
  obtain ⟨borrow,_,one,steps⟩ := fixed_next (l := 3) (plan := Caller.rotationStep.transcript.drop 1) steps
  obtain ⟨publicInput,_,two,steps⟩ :=
    fixed_next (l := 4) (plan := Caller.rotationStep.transcript.drop 2) steps
  obtain ⟨acc,_,three,steps⟩ :=
    fixed_next (l := 1) (plan := Caller.rotationStep.transcript.drop 3) steps
  obtain ⟨mon,_,four,_⟩ :=
    fixed_next (l := 2) (plan := Caller.rotationStep.transcript.drop 4) steps
  have mem : (⟨1,true,acc⟩ : Line α (State α T)) ∈ es := by
    rw [one,two,three]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have reached := child_output (i := Focus.rotation.parent) (k := 10) boundary visit mem
    Focus.cyclic.certified.1 Focus.cyclic.certified.2.1 n
  refine ⟨issued n borrow.start borrow.stop ++ issued n publicInput.start publicInput.stop,
    _,?_,reached⟩
  change (cutCall 2 es).before n = _
  rw [one,two,three,four]
  change segmentTokens n [⟨3,true,borrow⟩,⟨4,true,publicInput⟩,⟨1,true,acc⟩] = _
  simp [segmentTokens,List.append_assoc]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
