module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTapeSlices

@[expose] public section
/-! Read every nested call's contribution as a contiguous segment of an opening. -/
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
theorem emitted_leaf
    (step : (Logged.effects obj setup w em).leaf name c start stop) (n : Nat) :
    ∃ us, Emits n start stop us := by
  by_cases port : name = verifyProjected
  · simp only [Logged.effects,port,ite_true] at step
    refine ⟨[],?_⟩
    unfold Emits
    rw [step.2.2,session_enter,List.append_nil]
  simp only [Logged.effects,ite_eq_right port] at step
  obtain ⟨us,_,_,_,_,sent⟩ := step.1
  refine ⟨if n = (written start).closed.length then us else [],?_⟩
  unfold Emits
  rw [sent,session_issue]

theorem RawTree.emits (tree : RawTree machine fuel (Logged.effects obj setup w em)
    target a start stop) (n : Nat) : Emits n start stop (issued n start stop) := by
  suffices ∃ us, Emits n start stop us by
    obtain ⟨us,h⟩ := this
    rw [h.read]
    exact h
  induction tree with
  | foreign step => exact emitted_leaf step n
  | @body i _ _ _ _ _ _ _ _ _ _ _ _ path _ ih =>
    refine path.fold (R := fun a b => ∃ us, Emits n a b us) (fun s => ⟨[],Emits.nil n s⟩) ?_ ih
    rintro a b c ⟨_,one⟩ ⟨_,two⟩
    exact ⟨_,one.then_emit two⟩

def segmentTokens (n : Nat) (ts : List (Line α (State α T))) :=
  ts.flatMap fun q => issued n q.data.start q.data.stop

theorem emits_across (path : Across start ts stop)
    (parts : ∀ q ∈ ts, Emits n q.data.start q.data.stop (issued n q.data.start q.data.stop)) :
    Emits n start stop (segmentTokens n ts) := by
  induction path with
  | nil => exact Emits.nil ..
  | cons _ _ _ _ ih =>
    exact (parts _ List.mem_cons_self).then_emit (ih (fun e h => parts e (List.mem_cons_of_mem _ h)))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
