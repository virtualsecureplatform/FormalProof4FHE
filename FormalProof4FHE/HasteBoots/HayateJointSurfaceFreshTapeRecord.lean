module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTapeFields

@[expose] public section
/-! Recover the actual fields from each visited role and eliminate absent sessions. -/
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
variable {ids : List Nat} {plan : HayateRustFlow.Plan} {stage : Stage}
    {v : HayateRustEntry.Entry} {b : Bool}
open HayateRustVerifiers (role)
variable {parts : RoleTokens} {pieces : Sections α T}
def sessionIndex (b : Bool) := if b then 0 else 1

theorem role_index (b : Bool) (v : HayateRustEntry.Entry) :
    roleAt (sessionIndex b) (role b v) := by
  cases b <;> cases v <;> unfold roleAt <;> decide

/-- These pieces are computed solely from the reachable caller and its recorded events. -/
def RecordedRole (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (b : Bool) (parts : RoleTokens) :=
  let i := role b input.api.kind
  ∃ fuel depth x mem xs post ans y a ps,
    VisitedFrame machine point input fuel depth i x mem xs post ans y a ps ∧
    let cuts := sections (roleSites b input.api.kind) (frameEvents point i a ps)
    cuts.Valid (roleSites b input.api.kind) ∧
    parts = cuts.tokens (sessionIndex b) (written x).pending

theorem recorded_role
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (empty : portsOf input.start = []) (initial : written input.start = Erasure.Tape.empty)
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point) input
      fuel depth (role b input.api.kind) start mem xs post ans stop a path) :
    ∃ parts, RecordedRole (monitored table obj setup w device) (decode table point)
        input b parts ∧
      (written input.stop).closed[sessionIndex b]?.getD [] = parts.all := by
  obtain ⟨order,_,words⟩ :=
    role_tape boundary ok routing empty initial visit (role_index b input.api.kind)
  refine ⟨_,⟨_,_,_,_,_,_,_,_,_,_,visit,role_sections order,rfl⟩,?_⟩
  rw [words,sections_all,join_sections]

theorem RecordedRole.rotation (run : RecordedRole machine point input true parts) :
    parts.digits = [] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,valid,rfl⟩ := run
  have none := valid.2.1
  have h : (roleSites true input.api.kind).known = 0 := by
    cases input.api.kind <;> rfl
  rw [h,Cut.Valid,ite_eq_left rfl] at none
  simp only [Sections.tokens,Cut.before,Cut.tokens,none.1,none.2]
  rfl

theorem RecordedRole.no_accumulator (run : RecordedRole machine point input b parts)
    (absent : (roleSites b input.api.kind).accumulator = 0) :
    parts.lead = [] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,valid,rfl⟩ := run
  have none := valid.2.2.2.2.2.1
  rw [absent,Cut.Valid,ite_eq_left rfl] at none
  simp only [Sections.tokens,Cut.tokens,none.2]
  rfl

theorem RecordedRole.switch (run : RecordedRole machine point input false parts) :
    parts.lead = [] :=
  run.no_accumulator (by cases input.api.kind <;> rfl)

theorem RecordedRole.batch (run : RecordedRole machine point input true parts)
    (many : input.api.kind ≠ .direct16) : parts.lead = [] := by
  apply run.no_accumulator
  cases h : input.api.kind <;> first | rfl | exact (many h).elim

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
