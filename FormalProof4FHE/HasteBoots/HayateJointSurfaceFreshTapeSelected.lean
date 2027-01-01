module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVisitorReceipt

@[expose] public section
/-! Discard only events proved silent and recover the emitted portion of any visited frame. -/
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
def keepsTraffic (i : Nat) (select : Nat → Bool) (plan : HayateRustFlow.Plan) :=
  plan.all fun stage => (stage.loop ++ stage.must).all fun l =>
    select l || (childTraffic i l).silent

theorem selected_label (order : Follows plan es) (safe : keepsTraffic i select plan = true)
    (seen : q ∈ es) : select q.letter = true ∨ (childTraffic i q.letter).silent = true := by
  unfold keepsTraffic at safe
  induction order with
  | nil => cases seen
  | repeatCall _ loop _ ih =>
    have good := safe
    rw [List.all_cons,Bool.and_eq_true] at good
    rcases List.mem_cons.mp seen with rfl | later
    · exact Bool.or_eq_true_iff.mp (List.all_eq_true.mp good.1 _
        (List.mem_append_left _ loop))
    exact ih safe later
  | advance _ must _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at safe
    rcases List.mem_cons.mp seen with rfl | later
    · exact Bool.or_eq_true_iff.mp (List.all_eq_true.mp safe.1 _
        (List.mem_append_right _ must))
    exact ih safe.2 later

theorem selected_tokens (n : Nat)
    (silent : ∀ q ∈ es, select q.letter ≠ true → written q.data.stop = written q.data.start) :
    segmentTokens n es = segmentTokens n (es.filter fun q => select q.letter) := by
  induction es with
  | nil => rfl
  | cons q es ih =>
    specialize ih (fun e mem => silent _ (List.mem_cons_of_mem _ mem))
    unfold segmentTokens at ih ⊢
    rw [List.flatMap_cons,List.filter_cons,ih]
    split
    · rw [List.flatMap_cons]
    · rename_i no
      rw [issued,silent _ List.mem_cons_self no,List.drop_length,List.nil_append]

theorem selected_tape (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point) input
      fuel depth i start mem xs post ans stop a path)
    (safe : keepsTraffic i select (library i).plan = true) (n : Nat) :
    issued n start stop = segmentTokens n
      ((frameEvents (decode table point) i a path).filter fun q => select q.letter) := by
  obtain ⟨_,frame,ret,trace⟩ := visit
  have order := raw_order boundary frame ret trace (markAt (decode table point) i a) ⟨a,start,start⟩
  have across := raw_across boundary frame.top trace (decode table point) a
  have output := emits_across (n := n) across
    (fun q h => (event_tree boundary ok routing frame ret trace h).emits n)
  rw [output.read]
  refine selected_tokens _ ?_
  intro q seen drop
  have quiet := (selected_label order safe seen).resolve_left drop
  exact ((event_tree boundary ok routing frame ret trace seen).sync.same quiet).2

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
