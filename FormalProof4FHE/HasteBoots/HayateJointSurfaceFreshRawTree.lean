module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRawEvents

@[expose] public section
/-! A tree of successful raw frames with actual child boundaries and monitored imports. -/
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
open HayateRustFlow (Follows Event Plan)
open HayateRustRun (Line Across Effects)
open HayateRustCalls (Target)
open HayateRustSimulation (events_append events_test)
variable {D : Type} {mark : D} {ts : List (Tick D)} {pc : Option Nat}
    {es₀ : List (Line α S)} {e : Line α S}
open Erasure (Base State watch written)
open Logged (Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : State α T}
    {point : Decode α (State α T)} {fx : Effects α S} {target : Target}

/-- The tree records the raw activation at every private node. Only
observable effects carry a semantic obligation at a foreign call. -/
inductive RawTree (lib : Imports S) (fuel : Nat) (fx : Effects α S) :
    Target → Call α → S → S → Prop
  | foreign {name : String} {c : Call α} {x y : S} (step : fx.leaf name c x y) :
      RawTree lib fuel fx (.foreign name) c x y
  | body {i depth : Nat} {c : Call α} {x y : S} {mem post : Heap}
      {xs : List Datum} {ans : Reply} {es : List (Line α S)}
      (frame : Frame lib fuel depth i x mem xs post ans y) (ret : passed i post)
      (order : Follows (library i).plan es) (bounds : Across x es y)
      (calls : ∀ e ∈ es, RawTree lib fuel fx ((library i).sites e.letter).target
        e.data.call e.data.start e.data.stop) :
      RawTree lib fuel fx (.body i) c x y

theorem raw_tree (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (frame : Frame (monitored table obj setup w device) fuel depth i start mem xs post ans stop)
    (ret : passed i post) (point : Decode α (State α T)) (c : Call α) :
    RawTree (monitored table obj setup w device) fuel
      (Logged.effects obj setup w (emittedBy table w)) (.body i) c start stop := by
  induction depth using Nat.strong_induction_on generalizing i start stop mem xs post ans c with
  | ind depth ih =>
    obtain ⟨ps,trace,_⟩ := frame.trace
    have order := raw_order boundary frame ret trace
      (markAt (decode table point) i c) ⟨c,start,start⟩
    refine .body frame ret order (raw_across boundary frame.top trace _ _) ?_
    intro e seen
    obtain ⟨p,member,ref,hit,letter,data⟩ := raw_source frame.top trace seen
    rw [order.passed e seen] at hit
    obtain ⟨pre,rest,pos⟩ := List.append_of_mem member
    have valid := (Loop.at_tail trace pos).1
    rw [letter,data,←(compiled_methods i).table]
    change RawTree _ _ _ (site i ref).target _ _ _
    cases dest : (site i ref).target with
    | foreign name => exact .foreign (leaf ok routing frame.top valid hit dest)
    | body j =>
      obtain ⟨ev,d,childPost,_,_,eq,child,success⟩ := valid.nested frame.top dest hit
      exact ih d (by omega) child success _

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
