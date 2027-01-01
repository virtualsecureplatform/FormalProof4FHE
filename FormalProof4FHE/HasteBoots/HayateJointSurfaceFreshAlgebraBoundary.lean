module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshAlgebraGaps

@[expose] public section
/-! Preserve the public message positions while narrowing both lookup wrappers. -/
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

structure RoleTokens.ParentOnly (key : String) (parts : RoleTokens) : Prop where
  pre : marks key parts.pre = []
  mid : marks key (parentTokens parts.mid) = []
  extra : marks key (parentTokens parts.extra) = []

theorem RoleTokens.Quiet.adjust (clean : parts.Quiet key)
    (prior : Extent.digests.Effect key z.before)
    (last : Extent.bindings.Effect key z.after)
    (inside : cuts.Clean .digests n key) :
    (parts.lookupAt (z.inside (cuts.window n))).ParentOnly key := by
  refine ⟨clean.pre,?_,?_⟩
  · exact Extent.Effect.join (level := .digests) (Gap.plain clean.mid).clean
      (prior.join inside.first)
  exact (inside.last.join (Gap.plain last).clean).join (Gap.plain clean.extra).clean

theorem LookupCuts.From.actions (source : ActionSource table obj setup w device)
    (run : From (monitored table obj setup w device) (decode table point) input n us cuts) :
    let i := algebraFor input.api.kind
    ∃ es : List (Line α (State α T)), ActionPath n i (library i).plan es ∧ cuts = lookupCuts es := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,visit,rfl,_⟩ := run
  exact ⟨_,⟨(library _).certified (frame_control source.boundary visit),source.reached visit n⟩,
    rfl⟩

theorem LookupRole.checked_intervals (source : ActionSource table obj setup w device)
    (run : LookupRole (monitored table obj setup w device) (decode table point) input b parts words)
    (lifted : b = true → input.api.kind = .general17 →
      PrefixRoute (monitored table obj setup w device) (decode table point) input)
    (ver : Version) (k : Nat) :
    parts.ParentOnly (secondary ver k) ∧ words.Adjacent := by
  obtain ⟨_,branch,cuts,reader,wrapper,body,rfl,rfl⟩ := run
  obtain ⟨es,path,rfl⟩ := body.actions source
  have inner := path.algebra_clean (algebra_checks _) ver k
  have tracks := lookup_tracks b input.api.kind
  have before := wrapper.2.before source (Bool.and_eq_true_iff.mp tracks.1).1 ver k
  have after := wrapper.2.after source tracks.2 ver k
  exact ⟨(reader.quiet source lifted ver k).adjust before after inner,inner.inside⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
