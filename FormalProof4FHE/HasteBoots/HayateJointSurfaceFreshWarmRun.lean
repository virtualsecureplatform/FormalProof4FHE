module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWarmStages

@[expose] public section
/-! Propagate the checked bound through each transcript event or the reset after an opening. -/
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

def PendingBound (prior : Option Nat) (x : State α T) :=
  ∀ n, prior = some n → Warm n (written x).pending

def WarmEntry (i : Nat) (x : State α T) :=
  indexedFrame i = true → Warm (warmBudget i) (written x).pending

theorem WarmEntry.begin (ok : WarmEntry i start) (top : i < count) :
    PendingBound (warmNote i (library i).plan) start := by
  intro n eq
  have rows := Bool.and_eq_true_iff.mp (List.all_eq_true.mp warm_table i (List.mem_range.mpr top))
  have info := (Option.all_eq_true _ _).mp rows.1 n eq
  obtain ⟨active,bound⟩ := Bool.and_eq_true_iff.mp info
  exact (ok active).relax (of_decide_eq_true bound)

theorem PendingBound.enter (ready : PendingBound prior₀ start)
    (site : warmEnter prior₀ (.body i) = true) : WarmEntry i start := by
  intro active
  simp only [warmEnter,active,Bool.not_true,Bool.false_or,Option.any_eq_true,
    decide_eq_true_eq] at site
  obtain ⟨n,eq,le⟩ := site
  exact (ready n eq).relax le

def IssuedWarm (i : Nat) (e : Line α (State α T)) :=
  ∀ m, warmPrice i e.letter = some m →
    Warm m (issued (written e.data.start).closed.length e.data.start e.data.stop)

theorem PendingBound.forward (ready : PendingBound prior₀ e.data.start)
    (site : warmLeave i e.letter prior₀ next₀ = true)
    (step : (childTraffic i e.letter).Sync e.data.start e.data.stop)
    (issued₀ : ∀ n, Emits n e.data.start e.data.stop (issued n e.data.start e.data.stop))
    (part : IssuedWarm i e) : PendingBound next₀ e.data.stop := by
  intro bound next
  subst next₀
  rcases Nat.eq_zero_or_pos (childTraffic i e.letter).ports with nil | more
  · simp only [warmLeave,nil,lt_self_iff_false,decide_false,Bool.false_or,
      Option.any_eq_true,decide_eq_true_eq] at site
    obtain ⟨n,prior,m,price,le⟩ := site
    have change := issued₀ (written e.data.start).closed.length
    unfold Emits at change
    have clock := step.closed
    rw [nil,Nat.add_zero] at clock
    simp only [session,clock,ite_true] at change
    rw [change]
    exact ((ready n prior).add (part m price)).relax le
  rw [(step.clear more).2]
  exact Warm.empty _


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
