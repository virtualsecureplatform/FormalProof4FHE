module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshOperands

@[expose] public section
/-! Recover all Inspected checks from value expressions and actual helper returns. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model)
open HayateRustRun (Run Effects)
open HayateRustAccepted (Surface)
open HayateRustUllbc
open HayateRustUllbcProjection (Code Hook compile statements terminator)
open HayateRustUllbcValidation (blockOK table hookOK endOK)
open HayateRustMir (Block Register SiteRef)
open HayateRustOperands (Normal)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 42000
set_option exponentiation.threshold 1024

namespace MachineCode
variable {α S : Type} {i j : Nat} {raw : BasicBlock} {b : Block} {m : Model α} {fx : Effects α S}
    {a : Call α} {s : Surface} {x y : S}
open HayateRustUllbcHeap (Datum Heap Address Root operand read)
open HayateRustUllbcCall (Function Request Reply prepare resolve)
open HayateRustUllbcEffects (effects Change)
open HayateRustUllbcStore (write replace store root_eq)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcEval (tagOrBits unsigned)
open HayateRustUllbcExit (Dispose)
variable {k d n u fuel depth : Nat} {inv : Invocation} {req : Request} {ref : SiteRef}
    {mem tail post after : Heap} {v val : Datum} {xs : List Datum} {ans : Reply}
    {cleanup : Dispose} {pc : Option Nat} {op : ResultOp}
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcStore (rebuild away)
variable {slot : Root} {r : Register} {ptr : HayateRustUllbcHeap.Address} {src : Place} {arg : HayateRustUllbc.Operand}
    {args : List HayateRustUllbc.Operand} {tag : Nat} {rhs : HayateRustUllbc.Value} {st : HayateRustUllbc.Step} {ss : List HayateRustUllbc.Step}
open HayateRustUllbcRvalue (borrow aggregate)
open HayateRustUllbcHeap (address)
variable {x₀ x₁ : HayateRustUllbc.Operand} {expr : BinOp} {form : Aggregate} {cv : Cast}
open HayateRustMir (Statement Instruction Tick Steps Workers)
open HayateRustUllbcProjection (assignment lower)
variable {D : Type} {mark : D} {hook : Hook} {last : Bool} {stmt : Statement}
open HayateRustUllbcEffects (destination follow)
open HayateRustUllbcExit (leave readBits drop choose)
open HayateRustMir (Arm Method Terminator Exit markers)
open HayateRustJumps (Jump)
variable {code : Method} {term : Terminator} {exit : End} {cond : HayateRustUllbc.Operand}
    {ts us : List (Tick D)} {cs : List Change} {c : Change} {before : Heap}
open HayateRustUllbcResult (Payload transform)
open HayateRustMir (Callee Poll)
open HayateRustUllbcProjection (regular callee)
variable {f : Payload} {id : Nat} {input : Datum} {rest : List Datum}
variable {lib : Imports S} {h : Handler S} {child : Child S} {current updated resultHeap : Heap}
    {z : S} {meth : Callee}
variable {p p' : Passage S} {ps qs : List (Passage S)} {event : Option Receipt}
    {receipt : Receipt} {gas : Nat}
variable {flag : Bool} {data : D}
open HayateRustOperands (Journal Execute Executes Invoke)
open HayateRustRun (Line)
open HayateRustMir (events)
variable {reg reg' reg'' : Journal α} {instr instr' : List (Tick (HayateRustRun.Span α S))}
    {invoke₁ invoke₂ : Invoke α S} {base : S} {log : List (Line α S)}
    {action : Call α}
variable {view : View α S}
open HayateRustCalls (Guard)
namespace Blocks
open HayateRustOperands (Dispatch Ready evaluate)
variable {pick : Decode α S} {entry : Input α S}
namespace Fresh
variable {dst idx : Nat} {span : HayateRustRun.Span α S}
    {pre restSteps : List (Passage S)}

open Loop Loop.Wiring Loop.Wiring.Prelude
open Erasure (Base Annotation instrument Note)
open Logged (Router Script)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : Base T}
    {radix : Radix} {other : Other} {actions : Parents.ParentMethods T}
    {mode : Logged.Method α T} {tagged : Note α}
open Cells (Services Choice)
open Erasure (State project)
open HayateFlow (Cursor)
open HayateRustTokens (Token)
open Wire (Bytes)
variable {svc : Services α T} {name : String}
    {s₀ s₁ : State α T} {c : Call α}
variable {point : Decode α (State α T)} {step₀ : Passage (State α T)}
    {tokens : List Token} {chunks : List Bytes} {c' : Call α}

/-- The primitive clauses apply only to explicit public helpers. -/
def Limited (m : Model α) :=
  ∀ name c, name ∉ primitiveNames → m.primitive name c

structure Facts (lib : Imports S) (pick : Decode α S) (m : Model α)
    (i : Nat) (a : Call α) (p : Passage S) (reg : Journal α) : Prop where
  probes : Probes (methods i) m a reg (p.notes i (markAt pick i a p))
  inputs : ∀ ref, Tick.call ref true (markAt pick i a p) ∈ p.notes i (markAt pick i a p) →
    Inputs i m a reg ref (pick i a p)
  helper : ∀ ref, Tick.call ref true (markAt pick i a p) ∈ p.notes i (markAt pick i a p) →
    ∀ name, (site i ref).target = .foreign name → name ∈ primitiveNames →
    ∀ ev, p.event = some ev →
      lib.foreign i p.number p.start ev.taken ev.request = some (ev.answer,p.stop) →
        m.primitive name (pick i a p)

def Local (lib : Imports S) (pick : Decode α S) (entry : Input α S) (m : Model α) :=
  ∀ fuel depth i x mem xs post ans y a ps,
    VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps →
    ∀ pre p rest, ps = pre ++ p :: rest →
      Facts lib pick m i a p
        (scan (methods i) (fun _ => none) (journal i (markAt pick i a) pre))

theorem Facts.primitive (facts : Facts lib pick m i a p reg)
    (limited : Limited m) (top : i < count)
    (ok : p.Valid (handler lib fuel depth) lib.cleanup i)
    (hit : Tick.call ref true (markAt pick i a p) ∈ p.notes i (markAt pick i a p))
    (dest : (site i ref).target = .foreign name) : m.primitive name (pick i a p) := by
  by_cases special : name ∈ primitiveNames
  · have real := external_call top ok hit dest special
    obtain ⟨ev,event,run⟩ := invoked top ok hit real dest
    exact facts.helper _ hit _ dest special _ event run
  exact limited _ _ special

theorem checks (matchTable : table.Handles obj setup w device)
    (safe : Cells.Boundary (monitored table obj setup w device))
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (limited : Limited m) {entry : Input α (State α T)}
    (localData : Local (monitored table obj setup w device) (decode table point) entry m) :
    Checks (monitored table obj setup w device) (decode table point) entry m
      (Logged.effects obj setup w (emittedBy table w)) := by
  constructor
  · intro fuel depth i x mem xs post ans y a ps visit pre p rest pos
    have facts := localData _ _ _ _ _ _ _ _ _ _ _ visit _ _ _ pos
    have valid := (Loop.at_tail visit.2.2.2 pos).1
    have top := visit.2.1.top
    refine ⟨safe.changes,facts.probes.tests,?_,?_⟩
    · intro ref hit
      exact dispatch top visit.2.2.2 pos hit (facts.inputs ref hit)
    intro ref hit name dest
    exact ⟨facts.primitive limited top valid hit dest,
      leaf matchTable routing top valid hit dest⟩
  intro fuel depth i x mem xs post ans y a ps visit
  exact limited _ _ (internal visit.2.1.top)

theorem service_checks (ok : (assembled radix other svc).Handles obj setup w device)
    (limited : Limited m) {entry : Input α (State α T)}
    (localData : Local (monitored (assembled radix other svc) obj setup w device)
      (decode (assembled radix other svc) point) entry m) :
    Checks (monitored (assembled radix other svc) obj setup w device)
      (decode (assembled radix other svc) point) entry m
      (Logged.effects obj setup w (emittedBy (assembled radix other svc) w)) :=
  checks ok (svc.boundary ok) (route_table radix other svc) limited localData

end Fresh
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
