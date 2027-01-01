module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWarmEvents

@[expose] public section
/-! A certified plan gives the correct pending tape at every private call, even across loop iterations. -/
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
open WhirProofBytes (Index Vec)
open WhirMultiProof (Raw)
open HayateRustRun (Span)
open HayateRustUllbcCall (Request)
open HayateRustAccepted (Surface)
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
open Parents (Nested)
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open HayateRustUllbcRelocate (push value)
variable {radix : Radix} {other : Other} {b : Bool} {v : Entry}
    {api : Surface} {ys : List Datum} {packet : Datum} {matrix : Vec (Vec Index)}
    {data : Bool → Vec (Vec Index)} {origin middle taken : Heap}
    {r s d len : Nat} {words : LookupTape}
open Caller.Accounting (spent spent_append)
open Caller.Messages (Gap HeaderBlock marks parentTokens marks_append parent_append)
variable {parts : RoleTokens} {ver : Version} {plan : HayateRustFlow.Plan} {label₀ : Bytes}
    {title : String} {tag : Erasure.Note α} {text₀ : Bytes}
    {e : Line α (State α T)} {f : Passage (State α T)} {z : Window}
open HayateRustFlow (Accepts)
variable {idx budget m : Nat} {level : Extent} {st : Erasure.Tape}
variable {prior₀ next₀ : Option Nat}
    {schedule : InitialSchedule} {tr : Target} {act : Span α (State α T)}

structure WarmEvent (i : Nat) (e : Line α (State α T)) : Prop where
  step : (childTraffic i e.letter).Sync e.data.start e.data.stop
  issued₀ : ∀ n, Emits n e.data.start e.data.stop (issued n e.data.start e.data.stop)
  part : IssuedWarm i e

def ReadyChild (i : Nat) (e : Line α (State α T)) :=
  ∀ k, ((library i).sites e.letter).target = .body k → WarmEntry k e.data.start

theorem WarmEvent.shift (ready : PendingBound prior₀ e.data.start)
    (event : WarmEvent i e) (step : warmStep i prior₀ next₀ e.letter = true) :
    ReadyChild i e ∧ PendingBound next₀ e.data.stop := by
  obtain ⟨begin₀,finish⟩ := Bool.and_eq_true_iff.mp step
  refine ⟨?_,ready.forward finish event.step event.issued₀ event.part⟩
  intro k picked
  rw [picked] at begin₀
  exact ready.enter begin₀

theorem warm_calls (order : Follows plan es) (seq : Across start es stop)
    (checked : warmPlan i plan = true) (ready : PendingBound (warmNote i plan) start)
    (steps : ∀ e ∈ es, WarmEvent i e) : ∀ e ∈ es, ReadyChild i e := by
  induction order generalizing start with
  | nil => exact fun e h => nomatch h
  | @repeatCall p ps l t x here tail ih =>
    cases seq
    have all := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (show (_ && _) = true from checked)).1
    have hit := List.all_eq_true.mp all.1 _ here
    have ⟨begin₀,more⟩ := WarmEvent.shift ready (steps _ List.mem_cons_self) hit
    intro e member
    rcases List.mem_cons.mp member with rfl | mem
    · exact begin₀
    exact ih (by assumption) checked more (fun e h => steps e (List.mem_cons_of_mem _ h)) e mem
  | @advance p ps l t x here tail ih =>
    cases seq
    rw [warmPlan] at checked
    obtain ⟨all,next⟩ := Bool.and_eq_true_iff.mp checked
    have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 _ here
    have ⟨begin₀,more⟩ := WarmEvent.shift ready (steps _ List.mem_cons_self) hit
    intro e member
    rcases List.mem_cons.mp member with rfl | mem
    · exact begin₀
    exact ih (by assumption) next more (fun e h => steps e (List.mem_cons_of_mem _ h)) e mem


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
