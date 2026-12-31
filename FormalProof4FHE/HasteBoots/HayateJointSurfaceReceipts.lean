module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceCallSteps

@[expose] public section
/-! Recover a unique receipt for every call, including Rust operations omitted from the verifier graph. Return markers execute only at actual return blocks. -/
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

structure Receipt where
  inv : Invocation
  request : Request
  taken : Heap
  answer : Reply
  written : Heap

def quiet : End → Bool
  | .call .. => false
  | _ => true

inductive Observed (h : Handler S) (i j : Nat) (x : S) (mem : Heap) :
    End → Heap → S → Option Receipt → Prop
  | localOnly (exit : End) (noCall : quiet exit = true) : Observed h i j x mem exit mem x none
  | invoked (receipt : Receipt) (dest unwind : Nat) {after : Heap} {y : S}
      (ok : InvocationAt h i j x mem receipt.inv receipt.request receipt.taken
        receipt.answer receipt.written after y) :
      Observed h i j x mem (.call receipt.inv dest unwind) after y (some receipt)

variable {event : Option Receipt} {receipt : Receipt}

theorem observed (ok : call h i j x mem exit = some (after,y)) :
    ∃ event, Observed h i j x mem exit after y event := by
  cases exit with
  | call inv k u =>
    obtain ⟨req,taken,answer,written,exec⟩ := invoked (inv := inv) (i := i) (j := j)
      (h := h) (x := x) (mem := mem) ok
    exact ⟨_,.invoked ⟨inv,req,taken,answer,written⟩ k u exec⟩
  | _ => cases ok;exact ⟨_,.localOnly _ rfl⟩

theorem Observed.unique (one : Observed h i j x mem exit after y event)
    {other : Option Receipt} (two : Observed h i j x mem exit after y other) :
    event = other := by
  cases one with
  | localOnly exit silent =>
    cases two with
    | localOnly => rfl
    | invoked => contradiction
  | invoked a k u first =>
    cases a with
    | mk inv req cur ans mid =>
      cases other with
      | none => cases two with | localOnly _ impossible => contradiction
      | some b =>
        cases b
        cases two with
        | invoked _ _ _ second =>
          obtain ⟨eq1,eq2⟩ := Prod.mk.inj (Option.some.inj (first.prepared.symm.trans second.prepared))
          cases eq1
          cases eq2
          have eq := (Prod.mk.inj (Option.some.inj (first.called.symm.trans second.called))).1
          cases eq
          have eq := Option.some.inj (first.changed.symm.trans second.changed)
          cases eq
          rfl

def safeReceipt : Option Receipt → Prop
  | none => True
  | some ev => Plain ev.taken ev.request.values ev.answer.changes

def terminal : Terminator → List Instruction
  | .invoke d fn _ => fn.interpret d
  | .ret (some ref) => [.visit ref]
  | _ => []

def emitted (mark : D) (i j : Nat) (term : Terminator) : Option Receipt → List (Tick D)
  | some ev => callReports mark ev.answer.value (mode i j ev.inv)
  | none => match term with
    | .ret (some ref) => [.call ref true mark]
    | _ => []

theorem Observed.steps (top : i < count) (hit : source i j = some raw) (tr : Tracks mem r)
    (seen : Observed (dispatch lib child) i j x mem raw.exit after y event)
    (safe : safeReceipt event) (mark : D) :
    let t := terminator releaseLayout (siteHooks i j) raw.exit
    ∃ r', HayateRustMir.Steps (terminal t) r (emitted mark i j t event) r' ∧ Tracks after r' := by
  generalize eq : raw.exit = exit at *
  cases seen with
  | localOnly exit silent =>
    cases exit with
    | call => contradiction
    | ret =>
      cases siteHooks i j <;> first
        | exact ⟨_,.nil _,tr⟩
        | exact ⟨_,.cons (.visit _ _ _) (.nil _),tr⟩
    | _ => exact ⟨_,.nil _,tr⟩
  | invoked ev _ _ exec =>
    exact exec.steps (coherent top hit eq) (Results.consistent top hit eq) safe tr mark

theorem Observed.visible (seen : Observed h i j x mem exit after y (some receipt)) :
    (∃ d u, exit = .call receipt.inv d u) ∧
    InvocationAt h i j x mem receipt.inv receipt.request receipt.taken
      receipt.answer receipt.written after y := by
  cases seen with
  | invoked _ _ _ ok => exact ⟨⟨_,_,rfl⟩,ok⟩

theorem Observed.absent (seen : Observed h i j x mem exit after y none) :
    quiet exit = true ∧ after = mem ∧ y = x := by
  cases seen with
  | localOnly _ no => exact ⟨no,rfl,rfl⟩

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
