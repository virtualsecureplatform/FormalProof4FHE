module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndWindows

@[expose] public section
/-! Collect the checked setup, submitted cells, zero-reader result format and real execution evidence. -/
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
variable {g₀ : TerminalCell} {gates : Fin total → TerminalCell}
    {checks : EndChecks} {nf : Nat} {terms : List Datum} {cfg₀ proof₀ : Addr}
    {endRows rows : List Datum} {sh pts : Datum}
variable {shape : ShapeBuilder} {cells : Fin 1 → TerminalCell}
    {vs₁ : Fin total → List Datum}
structure ExtractionSource (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (num width : Nat) (shape : ShapeBuilder) (checks : EndChecks)
    (gates : Fin total → TerminalCell) : Prop where
  start : Started input
  origin : ∃ packet fields₀ radix other ids dims test,
    CipherSource machine point input packet total fields₀ ∧
    SwitchChecks machine dims test radix other ∧ ShapeMethods machine shape other ∧
    StampOrigin machine input ids ∧
    (true = singleGate input.api.kind → ∀ i, (gates i).Single input.api packet fields₀) ∧
    (false = singleGate input.api.kind → ∃ endRows, extractionData input.api false packet endRows ∧
      ∀ i, (gates i).Indexed fields₀ endRows i.val)
  geometry : ProfileWords input.heap (.root (.allocation 0)) (keyWords num width)
  methods : FactorMethods machine checks
  visitor : RowMethods machine .extract
  stable : ∀ i, (gates i).Fixed
  layout : ∀ sh, shape num width = some sh →
    (∃ nf terms, sh = factorShape num width nf terms) ∧ value push sh = sh
  returns : ∀ sh, shape num width = some sh →
    ∀ i, ZeroDecodes machine point input sh (gates i).zero

def ExtractedAt (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (solo : Bool) (num width : Nat) (shape : ShapeBuilder)
    (checks : EndChecks) (gates : Fin total → TerminalCell) (frames : Fin total → Window)
    (pts : Datum) :=
  ∃ sh rows, shape num width = some sh ∧
    (if solo then ∀ i, pts = Datum.vector (rows i) else pts = queryVector rows) ∧
    ∀ i, (gates i).Outcome machine point input num width sh checks (frames i).body (rows i)

theorem fixed_query_vector
    (outcomes : ∀ i, (gates i).Outcome machine point input num width sh checks (frames i).body (vs₁ i)) :
    queryVector (fun i => (vs₁ i).map (value pop)) = queryVector vs₁ := by
  apply congrArg queryVector
  funext i
  obtain ⟨_,_,_,_,fixed⟩ := outcomes i
  exact fixed

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
