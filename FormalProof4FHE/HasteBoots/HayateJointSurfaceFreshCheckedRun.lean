module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshChecklist

@[expose] public section
/-! Any one successful Rust return suffices for the local frame tests. -/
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
open HayateRustCalls (Value eval)
open HayateRustMir (markers checks)
variable {q : Projection α S} {env env' : Nat → Value α} {e : Expr} {u : Assembly α S}

def passedAt (lib : Imports S) (entry : Input α S) (fuel depth : Nat) :=
  children lib fuel depth (rootId entry.api) entry.start entry.heap
    (Port.arguments entry.api entry.gates) = some (Port.success,entry.stop)

theorem passedAt.trace (ok : passedAt lib entry fuel depth) :
    ∃ ps, Seed.Trace lib fuel (depth-2) (rootSeed entry) ps := by
  unfold passedAt at ok
  cases depth with
  | zero => contradiction
  | succ d =>
    obtain ⟨n,post,rfl,frame,passed⟩ := Port.frame ok
    obtain ⟨ps,trace,_⟩ := frame.trace
    exact ⟨ps,post,frame,passed,trace⟩

/-- Drop the public entry and its forwarding call to start the traversal
at the verified API. All other depths are determined by child links. -/
def inspectAt (lib : Imports S) (entry : Input α S) (pick : Decode α S)
    (fuel depth : Nat) := visits lib pick fuel (depth-2) (rootSeed entry)

theorem passedAt.checked (ok : passedAt lib entry fuel depth) :
    checkVisits u m pick (inspectAt lib entry pick fuel depth) ↔
      Evaluated u lib pick entry m := by
  obtain ⟨ps,trace⟩ := ok.trace
  exact check_iff trace

theorem passedAt.same {gas limit : Nat}
    (one : passedAt lib entry fuel depth) (two : passedAt lib entry gas limit) :
    checkVisits u m pick (inspectAt lib entry pick fuel depth) ↔
      checkVisits u m pick (inspectAt lib entry pick gas limit) :=
  one.checked.trans two.checked.symm

def CheckedRun (u : Assembly α S) (lib : Imports S) (pick : Decode α S)
    (entry : Input α S) (m : Model α) :=
  ∃ fuel depth, passedAt lib entry fuel depth ∧
    checkVisits u m pick (inspectAt lib entry pick fuel depth)

theorem checkedRun_iff :
    CheckedRun u lib pick entry m ↔
      (∃ fuel depth, passedAt lib entry fuel depth) ∧ Evaluated u lib pick entry m := by
  constructor
  · rintro ⟨f,d,pass,check⟩
    exact ⟨⟨_,_,pass⟩,pass.checked.mp check⟩
  · rintro ⟨⟨f,d,pass⟩,check⟩
    exact ⟨_,_,pass,pass.checked.mpr check⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
