module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraceSequence

@[expose] public section
/-! Recover all three gate sequences on the reader-aligned role tapes. -/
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
theorem ReaderRole.rotation_sequence
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (src : Visitor.Source (monitored table obj setup w device) (decode table point) input total)
    (run : ReaderRole (monitored table obj setup w device) (decode table point) input true parts)
    (many : input.api.kind = .batch) :
    ∃ frames, Visitor.Sequence (monitored table obj setup w device) (decode table point)
      input .rotation 0 total parts.turn frames := by
  have order := (run.fused_raw many).last_calls (g := .rotation) boundary ok routing src
    (by rw [many]; rfl) (by rw [many]; rfl)
  exact order.sequence boundary ok routing

theorem ReaderRole.key_sequences
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (src : Visitor.Source (monitored table obj setup w device) (decode table point) input total)
    (run : ReaderRole (monitored table obj setup w device) (decode table point) input false parts)
    (many : input.api.kind ≠ .direct16) :
    ∃ inputs exits,
      Visitor.Sequence (monitored table obj setup w device) (decode table point)
        input .known 1 total parts.digits inputs ∧
      Visitor.Sequence (monitored table obj setup w device) (decode table point)
        input .extract 1 total parts.turn exits := by
  have recorded := run.key_raw many
  have digits := recorded.known_calls boundary ok routing src many
  have last := recorded.last_calls (g := .extract) boundary ok routing src
    (by cases eq : input.api.kind <;> first | rfl | exact (many eq).elim)
    (by cases eq : input.api.kind <;> first | rfl | exact (many eq).elim)
  obtain ⟨inputs,first⟩ := digits.sequence boundary ok routing
  obtain ⟨exits,late⟩ := last.sequence boundary ok routing
  exact ⟨_,_,first,late⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
