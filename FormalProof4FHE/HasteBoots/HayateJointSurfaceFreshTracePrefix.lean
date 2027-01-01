module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraceFinal

@[expose] public section
/-! Recover the v17 final-accumulator sample interval after the monomial binding. -/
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
theorem RecordedRole.final_samples (boundary : Cells.Boundary machine)
    (run : RecordedRole machine point input true parts)
    (kind : input.api.kind = .general17) (suffix : List Token) :
    ∃ z, FinalSamples.Source machine point input z ∧
      suffix ++ parts.tail = z.window.all := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,_,rfl⟩ := run
  rw [kind] at visit ⊢
  let es := frameEvents point 7 a path
  let rest := (sections (roleSites true .general17) es).last.rest
  have order : Follows prefixed.plan es :=
    (library 7).certified (frame_control boundary visit)
  have pair : LabelsIn [14,15] rest := last_accumulator order
  have ⟨poly,more⟩ := cut_call (l := 14) (ids := [15]) (es := rest) pair
  have half := (cut_call (l := 15) (ids := []) (es := (cutCall 14 rest).rest) more).1
  exact ⟨_,⟨_,_,_,_,_,_,_,_,_,_,suffix,visit,poly,half,rfl⟩,
    (final_samples_order suffix rest).symm⟩

theorem ReaderRole.final_samples (boundary : Cells.Boundary machine)
    (run : ReaderRole machine point input true parts)
    (kind : input.api.kind = .general17) :
    ∃ z, FinalSamples.Source machine point input z ∧ parts.tail = z.window.all := by
  cases run with
  | singleRotation eq => rw [kind] at eq; contradiction
  | fused eq => rw [kind] at eq; contradiction
  | @prefixed _ win _ raw _ => exact raw.final_samples boundary kind win.after

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
