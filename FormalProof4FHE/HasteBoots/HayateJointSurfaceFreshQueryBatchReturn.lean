module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryBatchCollect

@[expose] public section
/-! Export the accumulated vector to the caller with the point proof for every row. -/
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
def queryVector (rows : Fin total → List Datum) :=
  Datum.vector ((List.ofFn rows).map Datum.vector)

theorem collected_queries (methods : QueryMethods machine compute)
    (std : ReadOnly machine) (safe : Storage machine) (stable : FixedPairs compute)
    (child : VisitedFrame machine point input fuel depth 64 start mem xs post ans stop a path)
    (loaded : Visitor.known.Loaded total (Visitor.keyCell pin) [] (enter 64 mem xs))
    (rows : Fin total → List Datum)
    (replies : queryReplies path = (List.ofFn rows).map queryRowReply)
    (results : ∀ i, PointReturned compute knownChallenge num width (frames i).body (.vector (rows i))) :
    ans.value = okValue 646 (queryVector rows) ∧
    SampledInputs false compute num width frames (queryVector rows) := by
  have out := QueryQueue.collect (g := .known)
    ⟨by intro h; contradiction,methods.empty,methods.push⟩ std safe child.2.2.2 child.2.2.1
    (.start rfl loaded) replies (.start rfl rfl)
  have exported := HayateRustUllbcBranchReads.present (reply_iff.mp child.2.1.returned).1
  constructor
  · rw [←HayateRustUllbcRelocate.back ans.value,←exported,out]
    change okValue 646 (value pop (queryVector rows)) = _
    rw [queryVector,value,HayateRustUllbcRelocate.map_eq,List.map_map,List.map_ofFn,List.map_ofFn]
    have eq : (value pop ∘ Datum.vector) ∘ rows = Datum.vector ∘ rows :=
      funext fun i => (results i).fixed stable pop
    rw [eq]
  intro i
  refine ⟨_,results i,?_⟩
  change ∃ vs, queryVector rows = .vector vs ∧ vs[i.val]? = some (.vector (rows i))
  exact ⟨_,rfl,by simp⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
