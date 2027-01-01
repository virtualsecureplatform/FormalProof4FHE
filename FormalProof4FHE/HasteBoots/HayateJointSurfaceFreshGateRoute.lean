module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTapeContained

@[expose] public section
/-! Use the accepted control graph to strengthen the key and callback transcript plans. -/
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
theorem action_control (boundary : Cells.Boundary machine)
    (frame : Frame machine fuel depth i start mem xs post ans stop)
    (ret : passed i post)
    (trace : Execution (handler machine fuel depth) machine.cleanup i post stop
      (some 0) (enter i mem xs) start path) (point : Decode α (State α T)) (a : Call α) :
    HayateRustFlow.Accepts (library i).code (frameEvents point i a path) := by
  have steps := frame.walk boundary.cleanup.safe ret trace (by
    intro p member
    obtain ⟨before,rest,eq⟩ := List.append_of_mem member
    exact boundary.changes.safe (Loop.at_tail trace eq).1) (markAt point i a)
  have seen := HayateRustSimulation.accepting ⟨a,start,start⟩ (compiled_methods i).clean steps
    (onGuard := fun _ => true) (fun _ _ => rfl)
  unfold HayateRustSimulation.active at seen
  rw [(compiled_methods i).control] at seen
  exact HayateRustCalls.accepts_widen (fun _ mem => (List.mem_filter.mp mem).1) seen

theorem frame_control (boundary : Cells.Boundary machine)
    (visit : VisitedFrame machine point input fuel depth i start mem xs post ans stop a path) :
    HayateRustFlow.Accepts (library i).code (frameEvents point i a path) := by
  exact action_control boundary visit.2.1 visit.2.2.1 visit.2.2.2 point a

def afterLabel (l : Nat) : HayateRustFlow.Plan → Option HayateRustFlow.Plan
  | [] => none
  | p::ps =>
    if l ∈ p.loop then none else
    if p.must == [l] then some ps else
    if l ∈ p.must then none else afterLabel l ps

theorem after_label {rest : HayateRustFlow.Plan} (order : Follows plan es)
    (check : afterLabel l plan = some rest) :
    Follows rest (findCall l es).rest := by
  induction order with
  | nil => contradiction
  | @repeatCall p ps i t x here tail ih =>
    have neq : i ≠ l := by
      rintro rfl
      rw [afterLabel,ite_eq_left here] at check
      contradiction
    rw [findCall,ite_eq_right neq]
    exact ih check
  | @advance p ps i t x here tail ih =>
    rw [afterLabel] at check
    split at check
    · contradiction
    split at check
    · rename_i exactLabel
      cases check
      rw [beq_iff_eq.mp exactLabel,List.mem_singleton] at here
      rw [findCall,ite_eq_left here]
      exact tail
    split at check
    · contradiction
    rename_i away
    have ne : i ≠ l := by rintro rfl; contradiction
    rw [findCall,ite_eq_right ne]
    exact ih check

theorem key_digits_gap (order : Follows keyBatch.route es) :
    (sections (roleSites false .batch) es).known.gap = [] := by
  have later : Follows (⟨[],[6]⟩ :: keyBatch.route.drop 8) (findCall 5 es).rest :=
    after_label order rfl
  change (findCall 6 (findCall 5 es).rest).gap = []
  generalize (findCall 5 es).rest = logs at later ⊢
  cases later with
  | repeatCall _ here => cases here
  | advance _ here =>
    rw [List.mem_singleton] at here
    rw [findCall,ite_eq_left here]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
