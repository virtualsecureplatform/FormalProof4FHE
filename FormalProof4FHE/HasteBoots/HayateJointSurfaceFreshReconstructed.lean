module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshMatches

@[expose] public section
/-! Recover every required frame value on a successful evaluator path. -/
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
open HayateRustCalls (Value eval inputs)
open HayateRustOperands (fetch Preserved)
variable {env : Nat → Value α} {loose : Nat → Value α}
    {e : Expr} {idx : Nat} {out : Value α} {info : α}
variable {q : Projection α S} {letter : Nat} {name : String} {h : Handler S}
    {cleanup : HayateRustUllbcExit.Dispose}

variable {need : Requirement α S}

theorem Reconstructed.checks (data : Reconstructed q lib pick entry m need)
    (boundary : Cells.Boundary lib) (same : SameCalls q m pick)
    (valid : ∀ i a p letter name, name ∈ primitiveNames → need i a p letter name →
      m.primitive name (q.service i a letter name)) :
    FrameChecks lib pick entry m := by
  intro fuel depth i x mem xs post ans y a ps visit pre step tail pos
  have read := data _ _ _ _ _ _ _ _ _ _ _ visit step
    (by rw [pos];exact List.mem_append_right _ List.mem_cons_self)
  have here := (data.initialized boundary visit).here pos
  have top := visit.2.1.top
  have block := (Loop.at_tail visit.2.2.2 pos).1
  have prior := same.saved (a := a) visit.2.2.2 pos top
  refine ⟨read.comparisons same block top prior here,?_,?_⟩
  · intro ref reached
    obtain ⟨env,allowed,left⟩ := Allowed.extend q i a _ prior
    have values := read.values ref reached env allowed
    exact values.values allowed (marked block top reached) (fun h => by rw [same i h])
      left (here.call (block.sparse top _) reached)
  intro ref hit name dest special _ _ _
  rw [same.service (marked block top hit) dest special]
  exact valid i a step ref.letter name special (read.service ref hit name dest special)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
