module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWarmRun

@[expose] public section
/-! Derive each warmup step from the actual action tree, including both profile operations. -/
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

theorem ActionSource.issued_warm (source : ActionSource table obj setup w device)
    (installed : Constructors (monitored table obj setup w device))
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point)
      input fuel depth i start mem xs post ans stop a path)
    (seen : e ∈ frameEvents (decode table point) i a path) : IssuedWarm i e := by
  intro m price
  have call := source.reached visit (written e.data.start).closed.length e seen
  unfold warmPrice at price
  split at price
  · rename_i silent
    have quiet : issued (written e.data.start).closed.length e.data.start e.data.stop = [] :=
      call.effect (level := .silent) silent .fused 1
    rw [quiet]
    exact Warm.empty _
  split at price
  case isFalse => contradiction
  rename_i active
  simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at active
  split at price
  · rename_i profile
    cases price
    rcases Bool.or_eq_true_iff.mp profile with digest | parent
    · apply call.profile
      rw [beq_iff_eq.mp digest]
      rcases active with rfl | rfl | rfl <;> rfl
    refine CurrentFrame.parent_warm source installed
      (current_child (j := 37) source.boundary visit seen ?_ ?_ rfl)
    · rw [beq_iff_eq.mp parent]
      rcases active with rfl | rfl | rfl <;> decide +kernel
    rw [beq_iff_eq.mp parent]
    rcases active with rfl | rfl | rfl <;> rfl
  split at price
  case isFalse => contradiction
  rename_i suite
  cases price
  apply Warm.binding (label₀ := utf8 "HasteBoots merkle hash suite v1") (by decide +kernel)
  rw [beq_iff_eq.mp suite] at call
  rcases active with rfl | rfl | rfl <;> exact call.at_foreign rfl


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
