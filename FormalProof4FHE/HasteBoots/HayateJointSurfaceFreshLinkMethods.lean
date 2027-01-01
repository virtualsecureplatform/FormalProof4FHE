module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLinkRoute

@[expose] public section
/-! Recover all eight installed GKR boundary operations from successful service calls. -/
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
open HayateRustGkr (multiplicities expanded childName childContext sourceName)
open HayateRustUllbcCall (Request)
open HayateRustEntry (Entry)
open Cells (Choice Services)
open Loop Loop.Wiring Loop.Wiring.Prelude
variable {ad : StatementAdapters} {r : RosterMethods} {read : PortReader α} {checker : PureFn}
    {radix : Radix} {other : Other} {svc : Services α T} {s : LinkServices α T}
    {req : Request} {x : Base T}
def classicalReply : PureFn := fun _ _ => some (.bits 1)

structure LinkMethods (machine : Imports (State α T)) : Prop where
  counts : EmitsAt machine 67 0 (fun m q =>
    CountsAs (utf8 multiplicities) ((countArgument m q.values).map countEncoding))
  flat : EmitsAt machine 81 0 (fun m q =>
    CountsAs (utf8 expanded) ((flatArgument m q.values).map flatEncoding))
  terminal : ∀ v : Entry, EmitsAt machine (algebraFor v) 221 (fun m q =>
    CountsAs (utf8 sourceName) ((sourcesArgument m q.values).map sourcesEncoding))
  first : ReadOnlyAt machine 81 2 classicalReply
  last : ReadOnlyAt machine 71 0 classicalReply
  fork : EmitsAt machine 81 5 (fun _ _ ts => ts = forkOps)
  finish : EmitsAt machine 71 3 (fun _ _ ts => ts = closeOps)

set_option maxHeartbeats 12000000 in
theorem LinkServices.installed
    (ok : (linkTable radix other ad r read checker s).Handles obj setup w device) :
    LinkMethods (monitored (linkTable radix other ad r read checker s) obj setup w device) := by
  constructor
  · refine writes_at ok ?_
    intro x m q
    rw [link_select rfl,LinkServices.select]
    exact write_action _
  · refine writes_at ok ?_
    intro x m q
    rw [link_select rfl,LinkServices.select]
    exact write_action _
  · intro v
    refine writes_at ok ?_
    intro x m q
    cases v <;> rw [link_select rfl,algebraFor,LinkServices.select] <;>
      first | exact write_action _ | (intro h; cases h)
  · refine read_only_method ok ?_
    intro x m q
    rw [link_select rfl,LinkServices.select]
    rfl
  · refine read_only_method ok ?_
    intro x m q
    rw [link_select rfl,LinkServices.select]
    rfl
  · refine writes_at ok ?_
    intro x m q
    rw [link_select rfl,LinkServices.select]
    exact command_action fork_fixed _
  refine writes_at ok ?_
  intro x m q
  rw [link_select rfl,LinkServices.select]
  exact command_action close_fixed _

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
