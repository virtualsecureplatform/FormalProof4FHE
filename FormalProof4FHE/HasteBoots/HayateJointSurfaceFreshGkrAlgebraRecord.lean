module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraBorrow

@[expose] public section
/-! Identify which submitted record a reached algebra call consumes using its session index. -/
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
variable {data : Bytes}
open HayateRustSource (count)
open HayateRustUllbcHeap renaming Address → Addr
open WhirProofBytes (Index Vec)
variable {matrix : Bool → Vec (Vec Index)} {packet : Datum} {ℓ tx : Nat}
theorem ActionSource.algebra_entry (source : ActionSource table obj setup w device)
    (init : Started input)
    (info : RowInputs (monitored table obj setup w device) input packet matrix k radix other)
    (reached : Reach (monitored table obj setup w device) (decode table point)
      input (algebraFor input.api.kind) start mem xs ans stop a)
    (now : (written start).closed.length = sessionIndex b)
    (layout : Addr → AlgebraArgs) (address : ∀ p, (layout p).proof = p)
    (data : ∀ ℓ (m : Heap), m (.allocation ℓ) = packet →
      (comparisonAddr input.api b ℓ).load m =
        some (algebraCell (layout (comparisonAddr input.api b ℓ)))) :
    ∃ ℓ tx, AlgebraEntry (layout (comparisonAddr input.api b ℓ)) ℓ tx
      (enter (algebraFor input.api.kind) mem xs) := by
  have flow := source.row_flow init info reached
  have active : algebraFor input.api.kind ∈ rowAlgebra := by cases input.api.kind <;> decide
  obtain ⟨b',_,clock,ℓ,tx,live,loaded,ptr⟩ := flow.algebra active
  have same : b' = b := by
    have eq := clock.symm.trans now
    cases b' <;> cases b <;> first | rfl | contradiction
  subst b'
  have slot : rowSlot (algebraFor input.api.kind) = 6 := by cases input.api.kind <;> rfl
  rw [slot] at ptr
  refine ⟨ℓ,tx,?_,live.transcript,algebra_plain_entry reached,?_,live.separate,?_⟩
  · rw [address,ptr]
  · rw [address]
    exact (comparison_address input.api b).root ℓ
  rw [address]
  exact data ℓ _ loaded

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
