module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRouted

@[expose] public section
/-! Select only successful ordinary scripts and recover pre-call PCS arguments from the chosen method. -/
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

/-- Ordinary observations come from an actual script selected by the
method table, or a silent marker. The evaluator fixes the incoming and
outgoing Rust states, cursor and complete list of issued inputs. -/
def emittedBy (table : Router α T) (w : World) : Emission α (Base T) :=
  fun name _ start stop tokens chunks =>
    (start = stop ∧ tokens = [] ∧ chunks = []) ∨
    ∃ i j ref mem req code ans,
      reference (siteHooks i j) = some ref ∧ (site i ref).target = .foreign name ∧
      table.select i j start mem req = .script code ∧
      code.Returns w start.1 (ans,stop.2) stop.1 tokens chunks

def boundCall (fallback : Call α) : Logged.Method α T → Call α
  | .pcs _ _ _ _ args _ => args
  | _ => fallback

/-- At a PCS invocation the arguments are the pre-call record used by
the actual reader. Other sites use the operand interpretation. -/
def decode (table : Router α T) (point : Decode α (State α T)) :
    Decode α (State α T) := fun i a p =>
  match p.event with
  | some ev => boundCall (point i a p)
      (table.select i p.number (project p.start) ev.taken ev.request)
  | none => point i a p

theorem loaded {q : ByteOracle.Xof.Deferred.Request n} {pf : Vectors.Proof}
    {cur : Cursor} (eq : argumentsAt c cur = argumentsAt c' cur) (h : Loaded obj setup c' q pf) :
    Loaded obj setup c q pf := by
  simp only [argumentsAt,ArgumentsAt.mk.injEq] at eq
  obtain ⟨p,r,s,l,f,_⟩ := eq
  obtain ⟨sc,code,ctx,reg,role,rs,st,ls,pr,cap⟩ := h
  constructor
  all_goals
    simp only [p,r,s,l,f]
    assumption

theorem silent_marker (nameOK : name ≠ verifyProjected) :
    (Logged.effects obj setup w (emittedBy table w)).leaf name c s₀ s₀ := by
  have step : emittedBy table w name c (project s₀) (project s₀) [] [] := .inl ⟨rfl,rfl,rfl⟩
  have same := Logged.silent (obj := obj) (a := setup) (w := w) (x := s₀) nameOK step rfl
  rw [Cells.after_silent] at same
  exact same

end Fresh
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
