module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateRoute

@[expose] public section
/-! Identify the three recorded role fields with the actual indexed Rust callback streams. -/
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
theorem RecordedRole.last_calls
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (src : Visitor.Source (monitored table obj setup w device) (decode table point) input total)
    (run : RecordedRole (monitored table obj setup w device) (decode table point) input b parts)
    (parent : role b input.api.kind = g.parent)
    (letter : (roleSites b input.api.kind).last = g.letter) :
    Visitor.Traversal (monitored table obj setup w device) (decode table point) input g
      (sessionIndex b) total parts.turn := by
  obtain ⟨_,_,start,_,_,_,_,_,a,path,visit,valid,rfl⟩ := run
  let es := frameEvents (decode table point) (role b input.api.kind) a path
  have live := (section_members (roleSites b input.api.kind) es).2.2.2.2.2.2
  have nz : (roleSites b input.api.kind).last ≠ 0 := by rw [letter]; cases g <;> decide
  obtain ⟨q,seen,tag,out⟩ := valid.2.2.2.2.2.2.event live nz (sessionIndex b)
  change Visitor.Traversal _ _ _ g _ total
    ((sections (roleSites b input.api.kind) es).last.tokens (sessionIndex b))
  rw [out]
  unfold es at seen
  rw [parent] at seen visit
  exact Visitor.traversal boundary ok routing src visit seen (tag.trans letter) _

theorem RecordedRole.known_calls
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (src : Visitor.Source (monitored table obj setup w device) (decode table point) input total)
    (run : RecordedRole (monitored table obj setup w device) (decode table point) input false parts)
    (many : input.api.kind ≠ .direct16) :
    Visitor.Traversal (monitored table obj setup w device) (decode table point) input .known
      1 total parts.digits := by
  obtain ⟨_,_,start,_,_,_,_,_,a,path,visit,valid,rfl⟩ := run
  let es := frameEvents (decode table point) (role false input.api.kind) a path
  have live := (section_members (roleSites false input.api.kind) es).2.1
  have parent : role false input.api.kind = Visitor.known.parent := by
    cases eq : input.api.kind <;> first | rfl | exact (many eq).elim
  have name : roleSites false input.api.kind = roleSites false .batch := by
    cases eq : input.api.kind <;> first | rfl | exact (many eq).elim
  have letter : (roleSites false input.api.kind).known = Visitor.known.letter := by
    rw [name]; rfl
  obtain ⟨q,seen,tag,out⟩ := valid.2.1.event live (by rw [letter]; decide) 1
  have order : Follows keyBatch.route es := by
    have graph := frame_control boundary visit
    unfold es
    rw [parent] at graph ⊢
    exact keyBatch.routed graph
  have empty := key_digits_gap order
  rw [←name] at empty
  change Visitor.Traversal _ _ _ .known 1 total
    (((sections (roleSites false input.api.kind) es).known.before 1) ++
     ((sections (roleSites false input.api.kind) es).known.tokens 1))
  rw [out,Cut.before,empty]
  unfold es at seen
  rw [parent] at seen visit
  exact Visitor.traversal boundary ok routing src visit seen (tag.trans letter) _

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
