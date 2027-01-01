module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshInitialized

@[expose] public section
/-! Derive slot availability for the entire observed frame and any visited block. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model Guard Expr)
open HayateRustMir (Method Tick Register SiteRef events Walk)
open HayateRustOperands (Journal Ready evaluate)
open HayateRustAvailable (Timely Timeline Available Needed)
open HayateRustDataFlow (Stable Mode)
open HayateRustSimulation (Permitted accepting)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n fuel depth : Nat} {a c : Call α} {m : Model α}
    {reg : Journal α} {ref : SiteRef} {r : Register} {code : Method}
    {ticks before rest more : StepsOf α S} {g : Guard} {mode : Mode}
    {span : HayateRustRun.Span α S} {es : List Expr}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {pre ps tail : List (Passage S)}

/-- Validity of a branch comparison is enough. The graph and its
slot certificate supply readiness of all the operands at that point. -/
theorem from_walk (stable : HayateRustDataFlow.Stable (methods i) (library i).code)
    (run : Walk (methods i) 1 r ticks)
    (tests : ∀ g, Tick.test g ∈ ticks → ∃ j, HayateRustOperands.evaluate m a j g = true)
    (x : S) :
    Initialized (methods i) m a (fun _ => none) ticks := by
  obtain ⟨which,mask,fits,cert⟩ := HayateRustAvailable.verified stable a
  have allowed : Permitted which.keep ticks := by
    intro g seen
    obtain ⟨_,ok⟩ := tests g seen
    exact Mode.keep_ok fits ok
  have path := accepting ⟨a,x,x⟩ (compiled_methods i).clean run allowed
  unfold HayateRustSimulation.active at path
  rw [(compiled_methods i).control] at path
  have order := (library i).certified (HayateRustCalls.accepts_widen
    (fun _ mem => (List.mem_filter.mp mem).1) path)
  exact ⟨HayateRustAvailable.switches stable run,
    HayateRustAvailable.analyzed fits cert path,order.passed⟩

theorem frame_walk (boundary : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps) :
    Walk (methods i) 1 (observe (enter i mem xs)) (journal i (markAt pick i a) ps) := by
  obtain ⟨_,frame,passed,trace⟩ := visit
  apply frame.walk boundary.cleanup.safe passed trace
  intro p member
  obtain ⟨before,rest,eq⟩ := List.append_of_mem member
  exact boundary.changes.safe (Loop.at_tail trace eq).1

theorem Initialized.here
    (ok : Initialized (methods i) m a (fun _ => none) (journal i (markAt pick i a) ps))
    (pos : ps = pre ++ p :: tail) :
    Initialized (methods i) m a
      (scan (methods i) (fun _ => none) (journal i (markAt pick i a) pre))
      (p.notes i (markAt pick i a p) ++ journal i (markAt pick i a) tail) := by
  rw [pos,journal,List.flatMap_append,List.flatMap_cons] at ok
  exact ok.drop

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
