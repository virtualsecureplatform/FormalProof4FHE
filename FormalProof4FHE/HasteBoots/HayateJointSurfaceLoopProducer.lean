module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopBack

@[expose] public section
/-! Recover the foreign return value written to a local preflight slot. -/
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
namespace Loop
variable {target src dst : Nat}
variable {dgm : Diagram} {reqs : Demand}
open HayateRustMir (Destinations)

variable {fn : Nat}

/-- Retain the local destination and the declaration of a direct foreign
call. Calls delegated to another frame or to the Result interpreter do
not satisfy this test. -/
def externalSlot (i j : Nat) (inv : Invocation) : Option (Nat × Nat) :=
  match inv.dest,inv.func with
  | .slot d _,.direct fn _ =>
    match implementation i j (.direct fn),Results.lookup inv.func with
    | none,none => some (d,fn)
    | _,_ => none
  | _,_ => none

def producer (i j : Nat) : Option (Nat × Nat) := do
  let b ← source i j
  let .call inv .. := b.exit | none
  externalSlot i j inv

theorem direct_reply
    (slot : externalSlot i j inv = some (d,fn))
    (ok : InvocationAt (dispatch lib child) i j x mem inv req current ans updated after y) :
    req.func = .direct fn ∧ lib.foreign i j x current req = some (ans,y) ∧
      after = replace updated (.localSlot d) ans.value := by
  obtain ⟨arg,_,_,resolved,_⟩ := HayateRustUllbcCall.prepared ok.prepared
  unfold externalSlot at slot
  split at slot
  · rename_i d' ty f name dest func
    rw [func,resolve] at resolved
    have eq := (Prod.mk.inj (Option.some.inj resolved)).1.symm
    split at slot
    · rename_i target other
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj slot)
      have invoked := ok.called
      rw [dispatch,eq,target,arg,other] at invoked
      have placed := ok.placed
      rw [dest] at placed
      exact ⟨eq,invoked,(Option.some.inj
        (show some (replace updated (.localSlot d') ans.value) = some after from placed)).symm⟩
    contradiction
  contradiction

/-- A successful visit to this PC determines the real foreign request,
including the heap after argument moves. The value read by its
successor is the value in the reply, after all writebacks. -/
theorem produced (signature : producer i j = some (d,fn))
    (valid : p.Valid (dispatch lib child) lib.cleanup i) (here : p.number = j) :
    ∃ r, p.event = some r ∧ r.request.func = .direct fn ∧
      lib.foreign i j p.start r.taken r.request = some (r.answer,p.stop) ∧
      p.after = replace r.written (.localSlot d) r.answer.value ∧
      p.after (.localSlot d) = r.answer.value := by
  subst j
  simp only [producer,valid.hit,Option.bind_eq_bind,Option.bind_some] at signature
  cases ev : p.event with
  | none =>
    have empty := valid.called
    rw [ev] at empty
    have no := empty.absent.1
    cases e : p.raw.exit <;> rw [e] at no signature <;> contradiction
  | some r =>
    have visible := valid.called
    rw [ev] at visible
    obtain ⟨⟨dst,unwind,whereAt⟩,ok⟩ := visible.visible
    rw [whereAt] at signature
    obtain ⟨decl,invoke,store⟩ := direct_reply (d := d) (fn := fn) signature ok
    have leaveEq := valid.leaves
    rw [whereAt,leave] at leaveEq
    have same := (Prod.mk.inj (Option.some.inj leaveEq)).2.symm.trans store
    exact ⟨r,rfl,decl,invoke,same,by rw [same,root_eq]⟩

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
