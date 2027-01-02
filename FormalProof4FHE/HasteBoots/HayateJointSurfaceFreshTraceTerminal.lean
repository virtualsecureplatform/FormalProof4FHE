module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraceDirect

@[expose] public section
/-! Find the direct and counted-prefix terminal frames and the exact direct point spans. -/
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
theorem RecordedRole.last_child (boundary : Cells.Boundary machine)
    (run : RecordedRole machine point input b parts) (kind : input.api.kind = v)
    (loc : Located (role b v) (roleSites b v).last j)
    (link : ((library (role b v)).sites (roleSites b v).last).target = .body i) :
    RoleChild machine point input b v (roleSites b v).last j i parts.turn := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,valid,rfl⟩ := run
  rw [kind] at visit valid ⊢
  let es := frameEvents point (role b v) a path
  have live := (section_members (roleSites b v) es).2.2.2.2.2.2
  have nz : (roleSites b v).last ≠ 0 := by cases b <;> cases v <;> decide
  obtain ⟨q,seen,num,eq⟩ := valid.2.2.2.2.2.2.event live nz (sessionIndex b)
  change RoleChild _ _ _ _ _ _ _ _ ((sections (roleSites b v) es).last.tokens (sessionIndex b))
  rw [eq]
  rw [←num] at loc link
  obtain ⟨_,_,_,_,_,hit,event,_,data,child⟩ := child_at_event boundary visit seen loc link
  exact ⟨_,_,_,_,_,_,_,_,_,_,q,_,_,_,_,_,_,visit,seen,num,by rw [data]; rfl,
    hit,event,child,by rw [data]; rfl⟩

theorem RecordedRole.last_frame (boundary : Cells.Boundary machine)
    (run : RecordedRole machine point input b parts) (kind : input.api.kind = v)
    (loc : Located (role b v) (roleSites b v).last j)
    (link : ((library (role b v)).sites (roleSites b v).last).target = .body i) :
    FrameTape machine point input i (sessionIndex b) parts.turn :=
  (run.last_child boundary kind loc link).tape

set_option maxHeartbeats 24000000 in
theorem RecordedRole.monomial (boundary : Cells.Boundary machine)
    (run : RecordedRole machine point input true parts) (one : input.api.kind = .direct16) :
    FrameTape machine point input 11 0 parts.turn :=
  run.last_frame (j := 214) boundary one (by decide +kernel) rfl

set_option maxHeartbeats 24000000 in
theorem RecordedRole.prefixed (boundary : Cells.Boundary machine)
    (run : RecordedRole machine point input true parts) (v17 : input.api.kind = .general17) :
    FrameTape machine point input 12 0 parts.turn :=
  run.last_frame (j := 279) boundary v17 (by decide +kernel) rfl

set_option maxHeartbeats 24000000 in
theorem RecordedRole.extraction (boundary : Cells.Boundary machine)
    (run : RecordedRole machine point input false parts) (one : input.api.kind = .direct16) :
    FrameTape machine point input 25 1 parts.turn :=
  run.last_frame (j := 192) boundary one (by decide +kernel) rfl

set_option maxHeartbeats 24000000 in
theorem RecordedRole.known_direct (boundary : Cells.Boundary machine)
    (run : RecordedRole machine point input false parts) (one : input.api.kind = .direct16) :
    ∃ pre body, parts.digits = pre ++ body ∧ FrameTape machine point input 59 1 body := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,valid,rfl⟩ := run
  rw [one] at visit valid ⊢
  let es := frameEvents point (role false .direct16) a path
  have live := (section_members (roleSites false .direct16) es).2.1
  obtain ⟨q,seen,num,eq⟩ := valid.2.1.event live (by decide) 1
  refine ⟨_,_,rfl,?_⟩
  change FrameTape _ _ _ 59 1 ((sections (roleSites false .direct16) es).known.tokens 1)
  rw [eq]
  exact child_output (j := 92) boundary visit seen (by rw [num]; decide +kernel)
    (by rw [num]; rfl) _

set_option maxHeartbeats 24000000 in
theorem RecordedRole.cyclic (boundary : Cells.Boundary machine)
    (run : RecordedRole machine point input true parts) (one : input.api.kind = .direct16) :
    ∃ body post, parts.lead = body ++ post ∧ FrameTape machine point input 10 0 body := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,valid,rfl⟩ := run
  rw [one] at visit valid ⊢
  let es := frameEvents point (role true .direct16) a path
  have live := (section_members (roleSites true .direct16) es).2.2.2.2.2.1
  obtain ⟨q,seen,num,eq⟩ := valid.2.2.2.2.2.1.event live (by decide) 0
  refine ⟨_,_,rfl,?_⟩
  change FrameTape _ _ _ 10 0 ((sections (roleSites true .direct16) es).accumulator.tokens 0)
  rw [eq]
  exact child_output (j := 198) boundary visit seen (by rw [num]; decide +kernel)
    (by rw [num]; rfl) _

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
