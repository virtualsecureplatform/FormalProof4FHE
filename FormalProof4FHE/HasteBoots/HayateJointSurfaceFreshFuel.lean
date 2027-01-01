module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceRecordedTokens

@[expose] public section
/-! Determinism of recorded paths across successful Rust evaluator bounds. -/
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
open HayateRustUllbc (End)
open HayateRustUllbcExit (Dispose)
variable {outer inner : Handler S} {cleanup : Dispose} {exit : End} {event : Option Receipt}
    {pc : Option Nat} {gas limit : Nat} {qs : List (Passage S)} {other : Heap} {z : S}

/-- Every reply obtained with the smaller handler is preserved, including
mutations in memory and the output state. -/
def Sustains (outer inner : Handler S) :=
  ∀ i j x mem req ans y, inner i j x mem req = some (ans,y) →
    outer i j x mem req = some (ans,y)

theorem Sustains.observed (h : Sustains outer inner)
    (ok : Observed inner i j x mem exit post y event) :
    Observed outer i j x mem exit post y event := by
  cases ok with
  | localOnly _ eq => exact .localOnly _ eq
  | invoked ev dest unwind seen =>
    exact .invoked ev dest unwind
      ⟨seen.prepared,h _ _ _ _ _ _ _ seen.called,seen.present,seen.changed,seen.placed⟩

theorem Sustains.path (h : Sustains outer inner)
    (ok : Execution inner cleanup i post y pc mem x ps) :
    Execution outer cleanup i post y pc mem x ps := by
  induction ok with
  | done => exact .done
  | cons v _ ih =>
    exact .cons ⟨v.hit,v.project,v.aligned,v.localRun,h.observed v.called,v.leaves⟩ ih

theorem handler_grows (hf : fuel ≤ gas) (hd : depth ≤ limit) :
    Sustains (handler lib gas limit) (handler lib fuel depth) := by
  induction depth generalizing limit with
  | zero =>
    intro i j x mem req ans y reply
    unfold handler MachineCode.dispatch at reply ⊢
    cases kind : implementation i j req.func <;>
      simp only [kind,children] at reply ⊢
    · exact reply
    · contradiction
  | succ depth ih =>
    cases limit with
    | zero => contradiction
    | succ limit =>
      have grow := ih (Nat.le_of_succ_le_succ hd)
      intro i j x mem req ans y reply
      unfold handler MachineCode.dispatch at reply ⊢
      cases kind : implementation i j req.func <;> simp only [kind] at reply ⊢
      · exact reply
      obtain ⟨post,frame⟩ := child_iff.mp reply
      obtain ⟨ps,run,len⟩ := frame.trace
      exact child_iff.mpr ⟨post,frame.top,frame.size,
        (grow.path run).checked (len.trans hf),frame.returned⟩

/-- A frame has exactly one successful path, even when a second run
uses different fuel and recursion limits. -/
theorem path_unique
    (one : Execution (handler lib fuel depth) lib.cleanup i post y pc mem x ps)
    (two : Execution (handler lib gas limit) lib.cleanup i other z pc mem x qs) :
    post = other ∧ y = z ∧ ps = qs :=
  ((handler_grows (Nat.le_max_left fuel gas) (Nat.le_max_left depth limit)).path one).unique
    ((handler_grows (Nat.le_max_right fuel gas) (Nat.le_max_right depth limit)).path two)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
