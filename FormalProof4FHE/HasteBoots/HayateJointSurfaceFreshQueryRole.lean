module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryBatchSource

@[expose] public section
/-! Choose clean switch windows with the same query draws and digit test for the accepted role. -/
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
set_option maxHeartbeats 6600000
set_option maxRecDepth 64000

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
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcRelocate (value push pop)
open Loop.Wiring.Prelude (ReadOnly okValue)
variable {compute : PairMethod} {num width : Nat} {tr pp : Addr} {out : Datum}
open NativeRootMessage (Digest)
open HayateRustRoles (singleGate)
variable {solo : Bool} {fields₀ : HeaderData} {packet : Datum} {digits : List Datum}
    {dims : Dimensions} {test₀ : DigitTest} {ids : Fin 4 → Digest}
    {safe : ReadOnly machine}
open Parents (Before)
open HayateRustMir (Tick)
open Loop.Wiring.Prelude (Transition)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
variable {pin : Nat} {ptr : Addr} {vs₀ : List Datum}
theorem SessionRole.query_visit (source : ActionSource table obj setup w device)
    (init : Started input)
    (run : SessionRole (monitored table obj setup w device) (decode table point) input false parts) :
    QueryVisit (monitored table obj setup w device) (decode table point)
      input (singleGate input.api.kind) parts.digits := by
  obtain ⟨_,_,_,_,read,_,_,_,rfl⟩ := run
  cases read with
  | singleKey _ raw _ _ =>
    have seen := raw.query_visit source init
    exact seen
  | batchKey _ raw =>
    have seen := raw.query_visit source init
    exact seen

theorem QuerySource.switch_frames (source : ActionSource table obj setup w device)
    (ctx : QuerySource (monitored table obj setup w device) (decode table point)
      input total num width compute dims test₀ fields₀ digits)
    (run : SessionRole (monitored table obj setup w device) (decode table point) input false parts)
    (old : SwitchFrames (monitored table obj setup w device) (decode table point) input parts r)
    (fit : total < 2^64) (ver : Version) :
    ∃ rs : GateWindows total, SwitchFrames (monitored table obj setup w device)
      (decode table point) input parts rs ∧ rs.Clean ver ∧
      QueriesAt (monitored table obj setup w device) (decode table point)
        input (singleGate input.api.kind) num width compute dims test₀ fields₀ digits rs.queries := by
  have visited := run.query_visit source ctx.start
  cases old with
  | direct kind _ zero =>
    have direct : true = singleGate input.api.kind := by rw [kind]; rfl
    rw [←direct] at visited ⊢
    obtain ⟨z,⟨eq,read⟩,queries⟩ := ctx.direct source visited direct
    exact ⟨_,.direct kind ⟨eq,read.body⟩ zero,
      fun _ => ⟨read.clean source reader_tracks.2.2.2 ver 1,rfl⟩,queries⟩
  | batch kind _ steps =>
    have many : false = singleGate input.api.kind := by
      cases h : input.api.kind <;> first | rfl | exact False.elim (kind h)
    rw [←many] at visited ⊢
    obtain ⟨q,known,queries⟩ := ctx.batch source visited many fit
    exact ⟨⟨q,r.products⟩,.batch kind known steps,fun i =>
      ⟨(known.read i).clean source callback_tracks.1 ver total,
        ((steps.read i).clean source callback_tracks.2.2 ver total).2⟩,queries⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
