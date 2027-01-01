module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWarmCalls

@[expose] public section
/-! Read the pending transcript before either role from the actual public entry and its nested calls. -/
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

theorem ActionSource.warm_calls (source : ActionSource table obj setup w device)
    (installed : Constructors (monitored table obj setup w device))
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point)
      input fuel depth i start mem xs post ans stop a path)
    (prior₀ : WarmEntry i start)
    (seen : e ∈ frameEvents (decode table point) i a path) : ReadyChild i e := by
  obtain ⟨frame,ret,run⟩ := visit.2
  have order := raw_order source.boundary frame ret run
    (markAt (decode table point) i a) ⟨a,start,start⟩
  have checked := List.all_eq_true.mp warm_table i (List.mem_range.mpr frame.top)
  refine Fresh.warm_calls order (raw_across source.boundary frame.top run (decode table point) a)
    (Bool.and_eq_true_iff.mp checked).2 (prior₀.begin frame.top) ?_ e seen
  intro q here
  have tree := event_tree (point := point) (a := a)
    source.boundary source.ok source.routing frame ret run (q := q) here
  exact ⟨tree.sync,tree.emits,source.issued_warm installed visit here⟩

theorem ActionSource.warm_entry (source : ActionSource table obj setup w device)
    (init : Started input) (installed : Constructors (monitored table obj setup w device))
    (reached : Reach (monitored table obj setup w device) (decode table point)
      input i start mem xs ans stop a) : WarmEntry i start := by
  induction reached with
  | first =>
    intro _
    rw [init.tape]
    exact Warm.empty _
  | @child fuel depth i k x y mem post xs ans a ps p ref ev parent frame ret run member
      called link _ ih =>
    have visit : VisitedFrame (monitored table obj setup w device) (decode table point)
        input fuel depth i x mem xs post ans y a ps := ⟨parent,frame,ret,run⟩
    exact source.warm_calls installed visit ih (raw_seen member called) k (by
      rw [←(compiled_methods i).table]
      exact link)

theorem ActionSource.warm_role (source : ActionSource table obj setup w device)
    (init : Started input) (installed : Constructors (monitored table obj setup w device))
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point)
      input fuel depth (role b v) start mem xs post ans stop a path) :
    Warm 2 (written start).pending :=
  (source.warm_entry init installed visit.1 (by cases b <;> cases v <;> rfl)).relax
    (by cases b <;> cases v <;> decide)


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
