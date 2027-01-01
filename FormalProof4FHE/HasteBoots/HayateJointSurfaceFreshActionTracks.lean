module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshActionParents

@[expose] public section
/-! Check the concrete point, zero-product and lookup paths against the Rust labels. -/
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

def Descent.bounded (level : Extent) (track : Descent i j) :=
  track.checks (Focus.beforeOK level) && track.checks (Focus.afterOK level)

def Window.Clean (key : String) (z : Window) :=
  marks key z.before = [] ∧ marks key z.after = []

theorem Descent.Reached.clean (source : ActionSource table obj setup w device)
    (seen : Reached (monitored table obj setup w device) (decode table point)
      input n track part)
    (valid : track.bounded .bindings = true) (ver : Version) (k : Nat) :
    part.Clean (secondary ver k) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp valid
  exact ⟨seen.before source a ver k,seen.after source b ver k⟩

set_option maxHeartbeats 20000000 in
theorem reader_tracks :
    monoTrack.bounded .bindings = true ∧ prefixTrack.bounded .bindings = true ∧
    cyclicTrack.bounded .bindings = true ∧ inputTrack.bounded .bindings = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem shared_tracks (b : Bool) : (directTrack b).bounded .bindings = true := by
  cases b <;> decide +kernel

set_option maxHeartbeats 20000000 in
theorem callback_tracks :
    Visitor.known.track.bounded .bindings = true ∧
    Visitor.rotation.track.checks (Focus.afterOK .bindings) = true ∧
    Visitor.extract.track.bounded .bindings = true := by
  decide +kernel

set_option maxHeartbeats 24000000 in
theorem lookup_tracks (b : Bool) (v : Entry) :
    (lookupTrack b v).bounded .digests = true ∧
    (lookupTrack b v).checks (Focus.afterOK .bindings) = true := by
  cases b <;> cases v <;> decide +kernel

theorem ReaderRole.quiet (source : ActionSource table obj setup w device)
    (run : ReaderRole (monitored table obj setup w device) (decode table point) input b parts)
    (lifted : b = true → input.api.kind = .general17 →
      PrefixRoute (monitored table obj setup w device) (decode table point) input)
    (ver : Version) (k : Nat) : RoleTokens.Quiet (secondary ver k) parts := by
  cases run with
  | @singleRotation p x y _ raw product _ =>
    obtain ⟨before,mid,extra⟩ := raw.quiet source lifted ver k
    obtain ⟨one,two⟩ := product.2.clean source (shared_tracks true) ver k
    constructor <;> simp only [RoleTokens.monoAt,RoleTokens.productAt,marks_append,before,mid,extra,
      one,two,List.nil_append]
  | @singleKey p x _ raw product _ =>
    obtain ⟨before,mid,extra⟩ := raw.quiet source lifted ver k
    obtain ⟨one,two⟩ := product.2.clean source (shared_tracks false) ver k
    constructor <;> simp only [RoleTokens.productAt,marks_append,before,mid,extra,one,two,List.nil_append]
  | fused _ raw | batchKey _ raw => exact raw.quiet source lifted ver k
  | prefixed _ raw last =>
    obtain ⟨before,mid,extra⟩ := raw.quiet source lifted ver k
    have one := (last.2.clean source reader_tracks.2.1 ver k).1
    constructor <;> simp only [RoleTokens.prefixAt,marks_append,before,mid,extra,one,List.nil_append]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
