module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEmissions

@[expose] public section
/-! Recover the successful script or sized PCS opening from one concrete instrumented reply. -/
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

theorem response (real : reference (siteHooks i j) = some ref)
    (dest : (site i ref).target = .foreign name) (check : correctKind i j name = true)
    (chosen : table.select i j (project s₀) mem req = mode)
    (typed : Routed i j mode)
    (ret : mode.Responds obj setup w (project s₀) ans stop tagged) :
    (Logged.effects obj setup w (emittedBy table w)).leaf name (boundCall c mode) s₀
      (Erasure.after s₀ stop tagged) := by
  simp only [correctKind,real,Option.isSome_some,ite_true,Bool.and_eq_true,
    bne_iff_ne,beq_iff_eq] at check
  cases ret with
  | @script code r state final ts xs run =>
    have nonport : name ≠ verifyProjected := by
      intro eq
      have no : port i j = false := typed
      have same := check.2
      rw [eq,no] at same
      simp at same
    apply Logged.ordinary nonport _ run.sent (fun eq => (check.1 eq).elim)
    exact .inr ⟨i,j,ref,mem,req,code,ans,real,dest,chosen,run⟩
  | @pcs b v k goal task op f args reply doc small before same pass room requests state =>
    have yes : port i j = true := typed
    have pcs : name = verifyProjected := by simpa only [yes,beq_iff_eq] using check.2
    rw [pcs,boundCall]
    refine Logged.opening ?_ room
    exact ⟨loaded same pass.args,pass.raw,by rw [←before];exact pass.start,
      by rw [←before];exact pass.done,by rw [←before];exact pass.room,
      by rw [←before];exact pass.stop⟩

/-- The successful response determines the annotation even for a
device whose foreign calls merely implement the specified table. -/
theorem imported (ok : table.Handles obj setup w device)
    (real : reference (siteHooks i j) = some ref)
    (dest : (site i ref).target = .foreign name) (check : correctKind i j name = true)
    (typed : Routed i j (table.select i j (project s₀) mem req))
    (run : (instrument device (table.note obj setup w)).foreign i j s₀ mem req =
      some (ans,s₁)) :
    (Logged.effects obj setup w (emittedBy table w)).leaf name
      (boundCall c (table.select i j (project s₀) mem req)) s₀ s₁ := by
  obtain ⟨⟨r,next⟩,called,eq⟩ := Option.map_eq_some_iff.mp run
  cases eq
  obtain ⟨tag,ret⟩ := ok.response _ _ _ _ _ _ _ called
  simp only [Router.note,Logged.Method.run_iff.mpr ret]
  exact response real dest check rfl typed ret

end Fresh
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
