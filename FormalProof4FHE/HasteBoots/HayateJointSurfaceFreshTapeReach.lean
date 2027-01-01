module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTapePrefix

@[expose] public section
/-! Relate every visited invocation to the entry transcript and the final persistent log. -/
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
theorem event_tree (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (frame : Frame (monitored table obj setup w device) fuel depth i start mem xs post ans stop)
    (ret : passed i post)
    (trace : Execution (handler (monitored table obj setup w device) fuel depth)
      device.cleanup i post stop (some 0) (enter i mem xs) start path)
    (seen : q ∈ events (journal i (markAt (decode table point) i a) path)) :
    RawTree (monitored table obj setup w device) fuel
      (Logged.effects obj setup w (emittedBy table w)) ((library i).sites q.letter).target
      q.data.call q.data.start q.data.stop := by
  have order := raw_order boundary frame ret trace
    (markAt (decode table point) i a) ⟨a,start,start⟩
  obtain ⟨p,member,ref,hit,letter,data⟩ := raw_source frame.top trace seen
  rw [order.passed q seen] at hit
  obtain ⟨pre,rest,pos⟩ := List.append_of_mem member
  have valid := (Loop.at_tail trace pos).1
  rw [letter,data,←(compiled_methods i).table]
  change RawTree _ _ _ (site i ref).target _ _ _
  cases dest : (site i ref).target with
  | foreign name => exact .foreign (leaf ok routing frame.top valid hit dest)
  | body j =>
    obtain ⟨_,_,_,_,_,_,child,success⟩ := valid.nested frame.top dest hit
    exact raw_tree boundary ok routing child success point _

theorem tape_reach (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (reach : Reach (monitored table obj setup w device) (decode table point) input
      i start mem xs ans stop a) :
    ExtendsTape input.start start ∧ ExtendsTape stop input.stop := by
  induction reach with
  | first => exact ⟨.refl _,.refl _⟩
  | @child fuel depth i k x y mem post xs ans a ps p ref ev _ frame ret trace seen
      hit _ _ ih =>
    have path := raw_across boundary frame.top trace (decode table point) a
    obtain ⟨first,last⟩ := extends_at path (raw_seen seen hit)
      (fun _ found => (event_tree boundary ok routing frame ret trace found).extendsTape)
    exact ⟨ih.1.trans first,last.trans ih.2⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
