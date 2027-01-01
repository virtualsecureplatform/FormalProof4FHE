module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTapeSelected

@[expose] public section
/-! A successful visitor emits precisely the concatenated callback tapes indexed by its bound. -/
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
def Visitor.Calls (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (g : Visitor) (n total transcript : Nat) (tail : List Datum)
    (us : List Token) :=
  ∃ spans : Fin total → HayateRustRun.Span α (State α T),
    (∀ i, Callback machine point input g i.val transcript tail (spans i)) ∧
    us = flatten (fun i => issued n (spans i).start (spans i).stop)

theorem Visitor.only_callbacks (g : Visitor) :
    keepsTraffic g.method (fun l => l == 1) (library g.method).plan = true := by
  cases g <;> decide +kernel

theorem Visitor.calls (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (safe : Storage (monitored table obj setup w device))
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point) input
      fuel depth g.method start mem xs post ans stop a path)
    (loaded : g.Loaded total transcript tail (enter g.method mem xs)) (n : Nat) :
    Calls (monitored table obj setup w device) (decode table point) input g n total
      transcript tail (issued n start stop) := by
  obtain ⟨size,turn⟩ := count_turns safe visit.2.2.2 visit.2.2.1 loaded
  have output := selected_tape boundary ok routing visit g.only_callbacks n
  have seq := event_order visit.2.2.2 (markAt (decode table point) g.method a)
  let f := markAt (decode table point) g.method a
  let charge := fun sp : HayateRustRun.Span α (State α T) => issued n sp.start sp.stop
  have split : issued n start stop = ((turns path).map f).flatMap charge := by
    rw [←seq,marks,List.flatMap_map]
    exact output
  subst total
  refine ⟨fun i => f (turns path)[i.val],?_,?_⟩
  · intro i
    have mem := (List.mem_filter.mp (List.getElem_mem (l := turns path) i.isLt)).1
    exact callback_frame boundary visit mem (turn i.val _ (List.getElem?_eq_getElem i.isLt))
  rw [split,flatten,List.flatMap_def]
  have eq := List.map_ofFn (f := fun i : Fin (turns path).length => (turns path)[i.val])
    (g := charge ∘ f)
  rw [List.ofFn_getElem] at eq
  rw [List.map_map,eq]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
