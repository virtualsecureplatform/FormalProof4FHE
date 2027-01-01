module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshValues
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceSlots
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesLengths

@[expose] public section
/-! Infer all journal reads on the 92 projected methods from successful paths. -/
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

/-- Comparisons and the actual values read by a successful block.
The generated analysis determines whether their source slots are live. -/
structure OperandsAt (lib : Imports S) (pick : Decode α S) (m : Model α)
    (i : Nat) (a : Call α) (p : Passage S) (reg : Journal α) : Prop where
  branches : Comparisons (methods i) m a reg (p.notes i (markAt pick i a p))
  args : ∀ ref, Tick.call ref true (markAt pick i a p) ∈ p.notes i (markAt pick i a p) →
    Values i m a reg ref (pick i a p)
  helper : ∀ ref, Tick.call ref true (markAt pick i a p) ∈ p.notes i (markAt pick i a p) →
    ∀ name, (site i ref).target = .foreign name → name ∈ primitiveNames →
    ∀ ev, p.event = some ev →
      lib.foreign i p.number p.start ev.taken ev.request = some (ev.answer,p.stop) →
        m.primitive name (pick i a p)

def FrameValues (lib : Imports S) (pick : Decode α S) (m : Model α)
    (i : Nat) (a : Call α) (ps : List (Passage S)) :=
  ∀ pre p tail, ps = pre ++ p :: tail →
    OperandsAt lib pick m i a p
      (scan (methods i) (fun _ => none) (journal i (markAt pick i a) pre))

theorem FrameValues.admitted (checked : FrameValues lib pick m i a ps)
    (g : Guard) (test : Tick.test g ∈ journal i (markAt pick i a) ps) :
    ∃ reg, HayateRustOperands.evaluate m a reg g = true := by
  obtain ⟨p,member,inside⟩ := List.mem_flatMap.mp test
  obtain ⟨pre,tail,pos⟩ := List.append_of_mem member
  obtain ⟨before,after,cut⟩ := List.append_of_mem inside
  exact ⟨_,(checked pre p tail pos).branches before g after cut⟩

theorem FrameValues.facts (checked : FrameValues lib pick m i a ps)
    (boundary : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps)
    (pos : ps = pre ++ p :: tail) :
    Facts lib pick m i a p (scan (methods i) (fun _ => none)
      (journal i (markAt pick i a) pre)) := by
  have initialized := from_walk (slots_checked i) (frame_walk boundary visit) checked.admitted x
  have current := initialized.here pos
  have values := checked pre p tail pos
  refine ⟨values.branches.probes current,?_,values.helper⟩
  intro ref hit
  have valid := (Loop.at_tail visit.2.2.2 pos).1
  exact (values.args ref hit).inputs (current.call (valid.sparse visit.2.1.top _) hit)

def FrameChecks (lib : Imports S) (pick : Decode α S) (entry : Input α S) (m : Model α) :=
  ∀ fuel depth i x mem xs post ans y a ps,
    VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps →
      FrameValues lib pick m i a ps

theorem FrameChecks.local (checked : FrameChecks lib pick entry m)
    (boundary : Cells.Boundary lib) : Local lib pick entry m :=
  fun _ _ _ _ _ _ _ _ _ _ _ visit _ _ _ pos =>
    (checked _ _ _ _ _ _ _ _ _ _ _ visit).facts boundary visit pos

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
