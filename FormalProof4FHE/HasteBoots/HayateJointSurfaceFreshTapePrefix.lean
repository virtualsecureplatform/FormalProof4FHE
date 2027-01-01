module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTapeTree

@[expose] public section
/-! Preserve closed sessions and synchronize each opening counter throughout a call tree. -/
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
def InStep (x : State α T) :=
  (written x).closed.length = (watch x).openings.length

structure ExtendsTape (start stop : State α T) : Prop where
  past : ∀ n, n < (written start).closed.length → session n (written stop) = session n (written start)
  length : (written start).closed.length ≤ (written stop).closed.length
  aligned : InStep start → InStep stop

theorem ExtendsTape.refl (x : State α T) : ExtendsTape x x :=
  ⟨fun _ _ => rfl,le_rfl,id⟩

theorem ExtendsTape.trans (one : ExtendsTape start mid) (two : ExtendsTape mid stop) :
    ExtendsTape start stop :=
  ⟨fun n h => (two.past n (lt_of_lt_of_le h one.length)).trans (one.past n h),
    one.length.trans two.length,two.aligned ∘ one.aligned⟩

theorem leaf_extends
    (step : (Logged.effects obj setup w em).leaf name c start stop) : ExtendsTape start stop := by
  have synced := traffic_leaf step
  refine ⟨?_,by rw [synced.closed];omega,?_⟩
  · intro n past
    by_cases port : name = verifyProjected
    · simp only [Logged.effects,port,ite_true] at step
      rw [step.2.2,session_enter]
    simp only [Logged.effects,ite_eq_right port] at step
    obtain ⟨us,_,_,_,_,sent⟩ := step.1
    rw [sent,session_issue,ite_eq_right (Nat.ne_of_lt past),List.append_nil]
  unfold InStep
  intro eq
  rw [synced.closed,synced.logged,eq]

theorem RawTree.extendsTape (tree : RawTree machine fuel (Logged.effects obj setup w em)
    target a start stop) : ExtendsTape start stop := by
  induction tree with
  | foreign step => exact leaf_extends step
  | @body i _ _ _ _ _ _ _ _ _ _ _ _ path _ ih =>
    exact path.fold ExtendsTape.refl (fun x y => x.trans y) ih

theorem extends_at (path : Across start ts stop) (seen : q ∈ ts)
    (all : ∀ e ∈ ts, ExtendsTape e.data.start e.data.stop) :
    ExtendsTape start q.data.start ∧ ExtendsTape q.data.stop stop := by
  induction path with
  | nil => cases seen
  | cons _ _ _ rest ih =>
    have tail := fun e h => all e (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp seen with rfl | found
    · exact ⟨.refl _,rest.fold ExtendsTape.refl (fun x y => x.trans y) tail⟩
    obtain ⟨before,after⟩ := ih found tail
    exact ⟨(all _ List.mem_cons_self).trans before,after⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
