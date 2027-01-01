module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCostFrames

@[expose] public section
/-! Each output_reset is charged once. The context path has exactly one such site. -/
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
open HayateRustCalls (Site Expr)
open HayateLocations (Version)
open NativeTranscript (utf8)
open Wire (Bytes)
open Caller.Messages (mark marks marks_append parentTokens parent_append Gap)
open Caller.Accounting (spent spent_append)
open HayateParentBytes (secondary)
open HayateRustUllbcCall (Request)
open Logged (Script Op)
open Cells (Choice Services)

variable {D : Type} {plan : HayateRustFlow.Plan} {parts : RoleTokens} {b : Bool}
    {cuts : LookupCuts α T} {words : LookupTape} {f : Focus} {z : Window}
    {limit : Nat} {test : Nat → Bool} {rest : List (Line α (State α T))}
open HayateRustFlow (Accepts)
open HayateRustEntry (Entry)

theorem ActionTree.digest_cost (tree : ActionTree α T n i j us) (num : j = l)
    (foreign : ∃ name, ((library i).sites l).target = .foreign name)
    (rule : actionRule i l = .digest) (eq : siteBudget i l = 1) :
    spent us ≤ siteBudget i j := by
  obtain ⟨_,dest⟩ := foreign
  subst j
  have ok := tree.at_foreign dest
  rw [rule] at ok
  rw [eq]
  rcases digest_tokens ok with rfl | ⟨_,_,rfl⟩
  · exact Nat.zero_le _
  exact Nat.le_refl _

theorem ActionSource.context_charges (source : ActionSource table obj setup w device) :
    FrameCharges (monitored table obj setup w device) (decode table point) input 61 := by
  intro _ _ _ _ _ _ _ _ _ _ visit n q seen nz
  have num : q.letter = 7 := by simpa only [siteBudget,ne_eq,ite_eq_right_iff,
    one_ne_zero,imp_false,not_not] using nz
  exact (source.reached visit n q seen).digest_cost num ⟨_,rfl⟩ rfl rfl

theorem ActionSource.context_cost (source : ActionSource table obj setup w device) :
    FrameCost (monitored table obj setup w device) (decode table point) input 61 1 := by
  exact FrameCharges.fixed
    (plan := Caller.stackDigest.transcript) source source.context_charges Caller.stackDigest.order
    (by decide +kernel) (by decide +kernel)

theorem ActionSource.slot_charges (source : ActionSource table obj setup w device) :
    FrameCharges (monitored table obj setup w device) (decode table point) input 62 := by
  intro _ _ _ _ _ _ _ _ _ _ visit n q seen nz
  have num : q.letter = 5 := by simpa [siteBudget] using nz
  exact (source.reached visit n q seen).digest_cost num ⟨_,rfl⟩ rfl rfl

theorem ActionSource.slots_cost (source : ActionSource table obj setup w device)
    (count : BoundedCalls (monitored table obj setup w device) (decode table point) input 62 5 32) :
    FrameCost (monitored table obj setup w device) (decode table point) input 62 32 := by
  exact FrameCharges.repeated (limit := 1) source source.slot_charges count (fun _ => rfl)
    (by decide +kernel)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
