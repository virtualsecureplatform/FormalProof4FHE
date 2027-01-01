module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCostStacked

@[expose] public section
/-! Apply the measured site budgets to both lookup wrappers and their two parent gaps. -/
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

theorem LookupCuts.From.cost (source : ActionSource table obj setup w device)
    (counts : StackedCounts (monitored table obj setup w device) (decode table point) input)
    (run : From (monitored table obj setup w device) (decode table point) input n us cuts)
    (stacked : input.api.kind ≠ .direct16) :
    spent (cuts.fork.before n) ≤ 1088 ∧ spent (cuts.finish.after n) ≤ 32 := by
  have body : algebraFor input.api.kind = 24 := by
    cases h : input.api.kind with
    | direct16 => contradiction
    | _ => rfl
  unfold From at run
  rw [body] at run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,visit,rfl,_⟩ := run
  exact CostedPath.algebra ⟨⟨(library _).certified (frame_control source.boundary visit),
    source.reached visit n⟩,counts.algebra source visit n⟩

theorem Focus.Read.stacked_before (source : ActionSource table obj setup w device)
    (counts : StackedCounts (monitored table obj setup w device) (decode table point) input)
    (read : Focus.Read (monitored table obj setup w device) (decode table point) input
      .stackLookup n z) :
    spent z.before ≤ 33 := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,_,rfl,_⟩ := read.parentFrame
  have run : CostedPath n 22 Caller.stacked.transcript
      (frameEvents (decode table point) 22 a path) :=
    ⟨⟨Caller.stacked.order (frame_control source.boundary visit),source.reached visit n⟩,
      counts.wrapper source visit n⟩
  exact run.before (l := 2) (by decide +kernel) (by decide +kernel)

theorem Descent.Reached.stacked_pair (source : ActionSource table obj setup w device)
    (counts : StackedCounts (monitored table obj setup w device) (decode table point) input)
    {outer z : Window}
    (one : f.Read (monitored table obj setup w device) (decode table point) input n outer)
    (more : Reached (monitored table obj setup w device) (decode table point)
      input n (.next .stackLookup (.self 24)) z)
    (ok : f.beforeOK .bindings = true) :
    spent (outer.inside z).before ≤ 33 := by
  obtain ⟨_,_,two,last,_,rfl⟩ := more
  have free := binding_spent (one.before source ok .fused 1)
  simp only [Window.inside,spent_append,free,Nat.zero_add,last.1,show spent [] = 0 from rfl,
    Nat.add_zero]
  exact two.stacked_before source counts

theorem Descent.Reached.stacked_before (source : ActionSource table obj setup w device)
    (counts : StackedCounts (monitored table obj setup w device) (decode table point) input) {v : Entry}
    (run : Reached (monitored table obj setup w device) (decode table point)
      input n (lookupTrack b v) z) (stacked : v ≠ .direct16) :
    spent z.before ≤ 33 := by
  cases b <;> cases v <;> try contradiction
  all_goals
    obtain ⟨_,_,one,two,_,rfl⟩ := run
    exact stacked_pair source counts one two (by decide +kernel)

theorem LookupRole.stacked_charge (source : ActionSource table obj setup w device)
    (counts : StackedCounts (monitored table obj setup w device) (decode table point) input)
    (run : LookupRole (monitored table obj setup w device) (decode table point) input b parts words)
    (lifted : b = true → input.api.kind = .general17 →
      PrefixRoute (monitored table obj setup w device) (decode table point) input)
    (stacked : input.api.kind ≠ .direct16) :
    parts.Charged (2^16) := by
  obtain ⟨_,branch,cuts,reader,wrapper,body,rfl,rfl⟩ := run
  have quiet := reader.quiet source lifted .fused 1
  have before := wrapper.2.stacked_before source counts stacked
  have after := wrapper.2.after source (lookup_tracks _ _).2 .fused 1
  obtain ⟨early,late⟩ := body.cost source counts stacked
  exact quiet.account after ((Nat.add_le_add before early).trans (by decide))
    (late.trans (by decide))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
