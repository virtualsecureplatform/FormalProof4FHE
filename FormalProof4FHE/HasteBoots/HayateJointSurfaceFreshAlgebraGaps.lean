module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPrefixGuards

@[expose] public section
/-! Control certificate for the GKR child and the surrounding lookup checks. -/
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
variable {tags : List Bytes} {u v₀ : Base T} {mode : Logged.Method α T}
    {req : Request} {svc : Services α T} {tagged : Erasure.Note α}
    {radix : Loop.Wiring.Prelude.Radix} {other : Loop.Wiring.Prelude.Other}
    {ver : Version} {label payload : Bytes} {term : Token}
    {code : Script (Reply × T)}
variable {rule : ActionRule} {choice : Choice α T i j mem req}
    {D : Type} {init last : HayateFlow.Cursor} {result : D}
open Erasure (after instrument project)
variable {D₀ : Type} {data : D₀} {flag : Bool}
    {span : HayateRustRun.Span α (State α T)} {mark₀ : D₀}
variable {g : Visitor} {plan : HayateRustFlow.Plan} {stage : Stage}
    {f : Focus} {inner outer part : Window}
    {ps : List (Passage (State α T))}
open HayateRustFlow (Accepts)
variable {level : Extent} {key : String} {rest pre tail : List (Line α (State α T))}
    {cut : Cut α T} {test : Nat → Bool}
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
variable {b : Bool} {v : Entry} {parts : RoleTokens} {sites : RoleSites}
    {total : Nat} {frames : Fin total → Window} {r : GateWindows total}
    {z : Window} {track : Descent i j} {words : LookupTape}
variable {samples : FinalSamples} {suffix : List Token}
variable {cuts : LookupCuts α T}

/-- At these three cuts even a public append would change the child transcript. -/
structure LookupTape.Adjacent (words : LookupTape) : Prop where
  products : words.beforeRequests = []
  top : words.beforeTop = []
  close : words.beforeClose = []

structure LookupCuts.Clean (level : Extent) (n : Nat) (key : String) (cuts : LookupCuts α T) : Prop where
  first : level.Effect key (cuts.fork.before n)
  inside : (cuts.tape n).Adjacent
  last : level.Effect key (cuts.finish.after n)

def algebraChecks (level : Extent) (i : Nat) (plan : HayateRustFlow.Plan) :=
  let a := stepPlan 4 plan
  let b := stepPlan 5 a
  let c := stepPlan 6 b
  let d := stepPlan 15 c
  stepOK i 4 level plan && stepOK i 5 .silent a && stepOK i 6 .silent b &&
    (afterLabel 15 c).isSome && stepOK i 16 .silent d &&
    planAll (level.siteOK i) (stepPlan 16 d)

theorem ActionPath.algebra_clean (path : ActionPath n i plan es)
    (ok : algebraChecks level i plan = true) (ver : Version) (k : Nat) :
    (lookupCuts es).Clean level n (secondary ver k) := by
  simp only [algebraChecks,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
  obtain ⟨first,path⟩ := path.step a ver k
  obtain ⟨products,path⟩ := path.step b ver k
  obtain ⟨top,path⟩ := path.step c ver k
  obtain ⟨ps,found⟩ := Option.isSome_iff_exists.mp d
  have next := path.more found (by decide)
  have planEq : stepPlan 15 (stepPlan 6 (stepPlan 5 (stepPlan 4 plan))) = ps :=
    congrArg (fun o : Option HayateRustFlow.Plan => o.getD []) found
  rw [planEq] at e f
  obtain ⟨close,last⟩ := next.step e ver k
  exact ⟨first,⟨products,top,close⟩,last.full f ver k⟩

set_option maxHeartbeats 18000000 in
theorem algebra_checks (v : Entry) :
    algebraChecks .digests (algebraFor v) (library (algebraFor v)).plan = true := by
  cases v <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
